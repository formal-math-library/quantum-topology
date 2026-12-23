/-
Invariant vector fields descend along local diffeomorphisms.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Invariant vector fields

## Main results

* `Checks.ChernSimonsMetric.exists_contMDiff_of_isLocalDiffeomorph`
-/

open scoped Manifold ContDiff
open Function

noncomputable section

namespace Checks.ChernSimonsMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- **Invariant vector fields descend**: a vector field whose images under a surjective local
diffeomorphism depend only on the image point comes from a vector field. -/
theorem exists_contMDiff_of_isLocalDiffeomorph {Φ : N → M} (hΦ : IsLocalDiffeomorph I' I ∞ Φ)
    (hsurj : Surjective Φ) {v : (y : N) → TangentSpace I' y}
    (hv : ContMDiff I' I'.tangent ∞ fun y => (⟨y, v y⟩ : TangentBundle I' N))
    (hinv : ∀ y z, Φ y = Φ z → (mfderiv I' I Φ y (v y) : E) = mfderiv I' I Φ z (v z)) :
    ∃ f : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, f x⟩ : TangentBundle I M)) ∧
        ∀ y, mfderiv I' I Φ y (v y) = f (Φ y) := by
  let f : (x : M) → TangentSpace I x := fun x =>
    (mfderiv I' I Φ (surjInv hsurj x) (v (surjInv hsurj x)) : E)
  have hfΦ : ∀ y, mfderiv I' I Φ y (v y) = f (Φ y) := fun y =>
    hinv y _ (surjInv_eq hsurj _).symm
  refine ⟨f, fun x => ?_, hfΦ⟩
  obtain ⟨y, rfl⟩ := hsurj x
  obtain ⟨Ψ, hy, hΨ⟩ := hΦ y
  have hjy : Φ y ∈ Ψ.target := by
    rw [hΨ hy]
    exact Ψ.map_source hy
  refine (((hΦ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hv).contMDiffAt.comp _
    (Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hjy))).congr_of_eventuallyEq ?_
  filter_upwards [Ψ.open_target.mem_nhds hjy] with z hz
  have hz' : Φ (Ψ.invFun z) = z := (hΨ (Ψ.map_target hz)).trans (Ψ.right_inv hz)
  show (⟨z, f z⟩ : TangentBundle I M) =
    ⟨Φ (Ψ.invFun z), mfderiv I' I Φ (Ψ.invFun z) (v (Ψ.invFun z))⟩
  conv_lhs => rw [← hz']
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (hfΦ _).symm)

end Checks.ChernSimonsMetric

end
