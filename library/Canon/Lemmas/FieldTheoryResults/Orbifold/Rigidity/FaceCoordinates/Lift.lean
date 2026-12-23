/-
Maps into a manifold read back in injective coordinates.
-/
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Maps read back in coordinates

A map into a manifold is read back by coordinates that are injective on an open set where they are
local diffeomorphisms: the map read back is smooth and has the differential read back.  A map that
is smooth near a closed set is near it a map smooth on the whole space.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.contDiffAt_invFunOn_comp`: maps read back.
* `FieldTheoryResults.Orbifold.Rigidity.exists_contDiff_eventuallyEq`: maps continued to the space.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X]

/-- **A map read back in coordinates** that are injective on an open set. -/
theorem contDiffAt_invFunOn_comp {T : E' → X} {O : Set E'} (hO : IsOpen O) (hinj : InjOn T O)
    {g : E → X} {p : E'} (hp : p ∈ O) (hT : IsLocalDiffeomorphAt 𝓘(ℝ, E') J ∞ T p) {x : E}
    (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) J ∞ g y) (hgx : g x = T p) :
    invFunOn T O (g x) = p ∧ (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun y => invFunOn T O (g y)) y) ∧
      (∀ᶠ y in 𝓝 x, invFunOn T O (g y) ∈ O ∧ T (invFunOn T O (g y)) = g y) ∧
      ∀ w, mfderiv 𝓘(ℝ, E') J T p (fderiv ℝ (fun y => invFunOn T O (g y)) x w) =
        mfderiv 𝓘(ℝ, E) J g x w := by
  obtain ⟨Φ, hpΦ, hTΦ⟩ := hT
  have ht : g x ∈ Φ.target := by
    rw [hgx, hTΦ hpΦ]
    exact Φ.map_source hpΦ
  have hsymm : ContMDiffAt J 𝓘(ℝ, E') ∞ Φ.symm (g x) :=
    Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds ht)
  have hback : Φ.symm (g x) = p := by
    rw [hgx, hTΦ hpΦ]
    exact Φ.left_inv hpΦ
  have hev : ∀ᶠ y in 𝓝 x, g y ∈ Φ.target ∧ Φ.symm (g y) ∈ O :=
    hg.self_of_nhds.continuousAt ((Φ.open_target.eventually_mem ht).and
      (hsymm.continuousAt (by rw [hback]; exact hO.mem_nhds hp)))
  have heq : ∀ y, g y ∈ Φ.target → Φ.symm (g y) ∈ O →
      T (Φ.symm (g y)) = g y ∧ invFunOn T O (g y) = Φ.symm (g y) := fun y h1 h2 => by
    have h3 : T (Φ.symm (g y)) = g y := (hTΦ (Φ.map_target h1)).trans (Φ.right_inv h1)
    exact ⟨h3, (congrArg (invFunOn T O) h3).symm.trans (hinj.leftInvOn_invFunOn h2)⟩
  have hF : (fun y => invFunOn T O (g y)) =ᶠ[𝓝 x] Φ.symm ∘ g :=
    hev.mono fun y hy => (heq y hy.1 hy.2).2
  have hval : invFunOn T O (g x) = p := hF.self_of_nhds.trans hback
  have hds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun y => invFunOn T O (g y)) y := by
    filter_upwards [hg, hev, eventually_eventually_nhds.2 hF] with y hy hy' hyF
    exact (contMDiffAt_iff_contDiffAt.1 ((Φ.symm.contMDiffOn.contMDiffAt
      (Φ.open_target.mem_nhds hy'.1)).comp y hy)).congr_of_eventuallyEq hyF
  refine ⟨hval, hds, hev.mono fun y hy => ?_, fun w => ?_⟩
  · rw [(heq y hy.1 hy.2).2]
    exact ⟨hy.2, (heq y hy.1 hy.2).1⟩
  · have hcomp : (T ∘ fun y => invFunOn T O (g y)) =ᶠ[𝓝 x] g := hev.mono fun y hy => by
      rw [Function.comp_apply, (heq y hy.1 hy.2).2]
      exact (heq y hy.1 hy.2).1
    have hTd : MDifferentiableAt 𝓘(ℝ, E') J T (invFunOn T O (g x)) := by
      rw [hval]
      exact (Φ.mdifferentiableAt (by simp) hpΦ).congr_of_eventuallyEq
        (eventually_of_mem (Φ.open_source.mem_nhds hpΦ) hTΦ)
    have h1 := hcomp.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := J)
    rw [mfderiv_comp x hTd (hds.self_of_nhds.differentiableAt (by simp)).mdifferentiableAt,
      mfderiv_eq_fderiv] at h1
    rw [← hval, ← h1]
    rfl

/-- A map smooth near a closed set is near it a map smooth on the whole space. -/
theorem exists_contDiff_eventuallyEq [FiniteDimensional ℝ E] {f : E → E'} {K U : Set E}
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ e : E → E', ContDiff ℝ ∞ e ∧ ∀ x ∈ K, e =ᶠ[𝓝 x] f := by
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := ⊤)
    hU.isClosed_compl hK (disjoint_compl_left.mono_right hKU)
  refine ⟨fun y => χ y • f y, contDiff_iff_contDiffAt.2 fun y => ?_,
    fun x hx => (h1.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy => by simp [hy]⟩
  by_cases hy : y ∈ U
  · exact (contMDiffAt_iff_contDiffAt.1 χ.contMDiff.contMDiffAt).smul
      (hf.contDiffAt (hU.mem_nhds hy))
  · exact (contDiffAt_const (c := (0 : E'))).congr_of_eventuallyEq
      ((h0.filter_mono (nhds_le_nhdsSet hy)).mono fun z hz => by simp [hz])

end FieldTheoryResults.Orbifold.Rigidity

end
