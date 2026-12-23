import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Replaced

/-!
# Completions along a map

A map of diagrams of uple Segal spaces over Segal's category extends to a map of completions of the
underlying fold Segal spaces, and these are symmetric monoidal when the diagrams are.

## Main results

* `HigherCat.Bridge.exists_completion_map`, `exists_completion_map_underlyingSegal`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat

namespace HigherCat.Bridge

/-- A map of diagrams of fold Segal spaces with Kan levels extends to completions of their
values. -/
theorem exists_completion_map {n : ℕ} {J : Type*} [Category J]
    {Z' Z : J ⥤ NUpleSimplicialSpace.{u} n} (ψ : Z' ⟶ Z)
    (hZ' : ∀ j, IsNFoldSegal (Z'.obj j)) (kZ' : ∀ j k, SSet.KanComplex ((Z'.obj j).obj k))
    (hZ : ∀ j, IsNFoldSegal (Z.obj j)) (kZ : ∀ j k, SSet.KanComplex ((Z.obj j).obj k)) :
    ∃ (B' B : J ⥤ NUpleSimplicialSpace.{u} n) (i' : Z' ⟶ B') (i : Z ⟶ B) (F : B' ⟶ B),
      (∀ j, IsCompletion (i'.app j)) ∧ (∀ j, IsCompletion (i.app j)) ∧ i' ≫ F = ψ ≫ i := by
  obtain ⟨L, η, hL⟩ := Canon.MultiSimplicialSpace.exists_completion_functor.{u} n
  have key : ∀ X : NUpleSimplicialSpace.{u} n, IsNFoldSegal X →
      (∀ k, SSet.KanComplex (X.obj k)) → IsCompletion (η.app X) := fun X hX kX ↦
    have hc := Canon.MultiSimplicialSpace.isCompletion_of_completionCells
      (canon_isNFoldSegalSpace hX kX) (hL _).1 (hL _).2
    ⟨hX, isCompleteNFoldSegal_of_canon hc.isComplete, isDwyerKanEquivalence_of_universal hc⟩
  exact ⟨Z' ⋙ L, Z ⋙ L, Functor.whiskerLeft Z' η, Functor.whiskerLeft Z η,
    Functor.whiskerRight ψ L, fun j ↦ key _ (hZ' j) (kZ' j), fun j ↦ key _ (hZ j) (kZ j),
    NatTrans.ext (funext fun j ↦ (η.naturality (ψ.app j)).symm)⟩

/-- What makes the completions of the values of a diagram symmetric monoidal. -/
structure IsSegalGamma {n : ℕ} (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop where
  /-- The values are uple Segal spaces. -/
  isNUpleSegal : ∀ j, IsNUpleSegal (Y.obj j)
  /-- Their levels are Kan complexes. -/
  kanComplex : ∀ j K, SSet.KanComplex ((Y.obj j).obj K)
  /-- The Segal maps are weak homotopy equivalences. -/
  segal : ∀ (m : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ), IsWeakEquivalence
    (Pi.lift fun β : Fin m ↦ (Y.map (SegalGamma.segalMorphism m β)).app K)

/-- A map of diagrams of uple Segal spaces extends to symmetric monoidal completions. -/
theorem exists_completion_map_underlyingSegal {n : ℕ} [NeZero n]
    {Y' Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (φ : Y' ⟶ Y)
    (hY' : IsSegalGamma Y') (hY : IsSegalGamma Y) :
    ∃ (B' B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (i' : Y' ⋙ underlyingSegal n ⟶ B')
      (i : Y ⋙ underlyingSegal n ⟶ B) (F : B' ⟶ B),
      (∀ j, IsCompletion (i'.app j)) ∧ (∀ j, IsCompletion (i.app j)) ∧
        IsSymmetricMonoidalComplete B' ∧ IsSymmetricMonoidalComplete B ∧
        i' ≫ F = Functor.whiskerRight φ (underlyingSegal n) ≫ i := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred (NeZero.ne n)).symm⟩
  have seg : ∀ {Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}, IsSegalGamma Z →
      ∀ j, IsNFoldSegal ((Z ⋙ underlyingSegal (n + 1)).obj j) := fun hZ j ↦
    isNFoldSegal_underlyingSegal _ _ (hZ.kanComplex j) (hZ.isNUpleSegal j)
  have kan : ∀ {Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}, IsSegalGamma Z →
      ∀ j k, SSet.KanComplex (((Z ⋙ underlyingSegal (n + 1)).obj j).obj k) := fun hZ j k ↦
    (seg hZ j).1.kanComplex_obj 0 k.unop
  obtain ⟨B', B, i', i, F, hi', hi, h⟩ := exists_completion_map
    (Functor.whiskerRight φ (underlyingSegal (n + 1))) (seg hY') (kan hY') (seg hY) (kan hY)
  exact ⟨B', B, i', i, F, hi', hi,
    isSymmetricMonoidalComplete_of_isCompletion_underlyingSegal i' hi' hY'.kanComplex hY'.segal,
    isSymmetricMonoidalComplete_of_isCompletion_underlyingSegal i hi hY.kanComplex hY.segal, h⟩

end HigherCat.Bridge
