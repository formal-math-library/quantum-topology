/-
The middle levels of the height on Seifert blocks are surfaces of genus two.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Waldhausen.SurfaceGenus
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Parts
import Canon.Lemmas.Surface.EulerType

/-!
# The middle levels have genus two

A middle level is a regular level of a function on an oriented three-manifold; it is connected,
as the saddle surface is, and has Euler characteristic `-2`, so it has genus two.

## Main results

* `Manifold3.SeifertBlocks.IsSweep.isOfType_middle`
-/

open Set Function
open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks.IsSweep

open SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b} {ε t : ℝ} (hs : B.IsSweep ε)
include hs

/-- **A middle level is a closed orientable surface of genus two.** -/
theorem isOfType_middle (hε : ε ≤ 1 / 8) (hg : IsSaddleProfile (Sweep.profile ε))
    (ht : t ∈ Ioo (Sweep.lowSaddle ε) (Sweep.highSaddle ε)) :
    Surface.IsOfType ↥(B.height ε ⁻¹' {t}) 2 0 0 := by
  obtain ⟨h1, h2, h3⟩ := hs.values_ordered
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => B.height ε x - t :=
    ((contDiff_id.sub contDiff_const).contMDiff (f := fun y : ℝ => y - t)).comp
      (B.contMDiff_height ε)
  have hreg : ∀ x, B.height ε x - t = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => B.height ε y - t) x ≠ 0 := fun x hx h0 => by
    rw [sub_eq_zero] at hx
    refine hs.mfderiv_ne_zero (x := x) (by rw [hx]; constructor <;> linarith [ht.1, ht.2])
      (by rw [hx]; exact ht.1.ne') (by rw [hx]; exact ht.2.ne) ?_
    have h := (((B.contMDiff_height ε x).mdifferentiableAt (by simp)).hasMFDerivAt.sub
      (hasMFDerivAt_const t x)).mfderiv
    exact (sub_zero _).symm.trans (h.symm.trans h0)
  have hside : Canon.Chartwise.IsCompactSide fun x => B.height ε x - t :=
    ⟨hd, hreg, (isClosed_le continuous_const hd.continuous).isCompact⟩
  have hset : {x : M | B.height ε x - t = 0} = {x : M | B.height ε x = t} :=
    Set.ext fun x => sub_eq_zero
  obtain ⟨g, hgen⟩ := WaldhausenSphere.exists_hasGenus o.toOther hside
    (hset ▸ hs.isConnected_middle hε hg ht)
  let e : {x : M // B.height ε x - t = 0} ≃ₜ ↥(B.height ε ⁻¹' {t}) := Homeomorph.setCongr hset
  have hL : Surface.IsOfType ↥(B.height ε ⁻¹' {t}) g 0 0 := hgen.of_homeomorph e
  obtain ⟨e'⟩ := hs.nonempty_homeomorph_middle hε hg ht
  obtain ⟨N, -, hχ⟩ := hg.euler_saddleSurface
  have h := hL.eulerCharacteristic_eq_of_punctured
  rw [show eulerCharacteristic ↥(B.height ε ⁻¹' {t}) = -2 from
    (eulerCharacteristic_eq_of_homeomorph e').symm.trans hχ] at h
  obtain rfl : g = 2 := by push_cast at h; omega
  exact hL

end Manifold3.SeifertBlocks.IsSweep

end
