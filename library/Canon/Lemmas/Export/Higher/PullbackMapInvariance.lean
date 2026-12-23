import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# Pullbacks of Kan fibrations are invariant under weak equivalences

Strict pullbacks of Kan fibrations between Kan complexes are homotopy fibre products, so a map of
cospans by weak homotopy equivalences induces one of strict pullbacks.

## Main results

* `Export.isWeakEquivalence_of_isPullback_cospan`: invariance for chosen pullback squares.
* `Export.isWeakEquivalence_pullback_map`: invariance for `pullback.map`.
-/

universe u

open CategoryTheory Limits HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen

namespace Export

variable {X Y Z X' Y' Z' : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
  [SSet.KanComplex X'] [SSet.KanComplex Y'] [SSet.KanComplex Z'] {f : X ⟶ Z} {g : Y ⟶ Z}
  {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} [Fibration f] [Fibration f'] {α : X ⟶ X'} {β : Y ⟶ Y'}
  {γ : Z ⟶ Z'}

/-- A map of pullback squares of Kan fibrations between Kan complexes which is a weak homotopy
equivalence on the cospans is one on the corners. -/
theorem isWeakEquivalence_of_isPullback_cospan (hα : IsWeakEquivalence α)
    (hβ : IsWeakEquivalence β) (hγ : IsWeakEquivalence γ) (hf : f ≫ γ = α ≫ f')
    (hg : g ≫ γ = β ≫ g') {W W' : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {a' : W' ⟶ X'}
    {b' : W' ⟶ Y'} (h : IsPullback a b f g) (h' : IsPullback a' b' f' g') {ω : W ⟶ W'}
    (ha : ω ≫ a' = a ≫ α) (hb : ω ≫ b' = b ≫ β) : IsWeakEquivalence ω := by
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst h') ?_
  have e : ω ≫ hoPullback.lift h'.w = hoPullback.lift h.w ≫ hoPullback.map α β γ hf hg := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ ha hb
  rw [e]
  exact (isWeakEquivalence_hoPullback_lift_of_fibration_fst h).comp
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hα hβ hγ hf hg)

/-- The map of pullbacks of Kan fibrations between Kan complexes induced by weak homotopy
equivalences of cospans is a weak homotopy equivalence. -/
theorem isWeakEquivalence_pullback_map (hα : IsWeakEquivalence α) (hβ : IsWeakEquivalence β)
    (hγ : IsWeakEquivalence γ) (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    IsWeakEquivalence (pullback.map f g f' g' α β γ hf hg) :=
  isWeakEquivalence_of_isPullback_cospan hα hβ hγ hf hg (IsPullback.of_hasPullback f g)
    (IsPullback.of_hasPullback f' g') (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end Export
