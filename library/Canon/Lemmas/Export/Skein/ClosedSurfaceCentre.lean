/-
The skein algebra of a closed surface at a root of unity: its centre.
-/
import Canon.Lemmas.Skein.Centre.ClosedAdjoin

/-!
# The skein algebra of a closed surface at a root of unity

For a closed oriented surface, charted over any model, and a root of unity whose order is not
divisible by four, every Chebyshev–Frobenius homomorphism is injective with the centre as image.

## Main results

* `Export.injective_and_range_eq_center_of_isOfType`
-/

open scoped Manifold ContDiff

namespace Export

attribute [local instance 2000] ContMDiffAdd.toIsManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) {g : ℕ} (hF : Surface.IsOfType F g 0 0)

include hF in
/-- A Chebyshev–Frobenius homomorphism of a closed surface at a root of unity whose order
is not divisible by four is injective with image the centre. -/
theorem injective_and_range_eq_center_of_isOfType {ζ : ℂˣ} (h4 : ¬ 4 ∣ orderOf ζ) {N : ℕ}
    (hN : N = orderOf (ζ ^ 4)) {ε : ℂˣ} (hε : ε = ζ ^ (N ^ 2))
    (Ch : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ε →ₐ[ℂ]
      Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ζ)
    (hCh : Skein.IsChebyshevFrobenius N Ch.toLinearMap) :
    Function.Injective Ch ∧
      Ch.range = Subalgebra.center ℂ (Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ζ) := by
  subst hN hε
  have := hF.compactSpace
  refine ⟨(Skein.SkeinAlgebra.injective_and_center_le_range_of_isOfType o hF ζ h4 rfl rfl Ch
    hCh).1, ?_⟩
  have h := Skein.SkeinAlgebra.center_eq_adjoin_of_isOfType_closed o hF ζ h4 Ch hCh
  have he : {C : Set F | Surface.IsPeripheralLoop C} = ∅ :=
    Set.eq_empty_of_forall_notMem fun C => Surface.not_isPeripheralLoop_of_compactSpace C
  rw [h, he, Set.image_empty, Set.union_empty, ← AlgHom.coe_range, Algebra.adjoin_eq]

end Export
