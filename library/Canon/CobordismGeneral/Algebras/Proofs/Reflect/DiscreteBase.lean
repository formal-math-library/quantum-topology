import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.Lemmas.HigherCat.Discrete

/-!
# Homotopy fibre products with a discrete second side

A map of homotopy fibre products that is the identity on a discrete second side is a weak
equivalence as soon as it is one on the homotopy fibres over the points.

## Main results

* `CobordismGeneral.Algebras.isWeakEquivalence_hoPullback_map_of_points`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat Limits HomotopicalAlgebra
  SSet.modelCategoryQuillen

namespace CobordismGeneral.Algebras

variable {X Z X' Z' : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Z] [SSet.KanComplex X']
  [SSet.KanComplex Z'] {I : Type u} {g : X ⟶ Z} {d : discrete.obj I ⟶ Z} {g' : X' ⟶ Z'}
  {d' : discrete.obj I ⟶ Z'} (α : X ⟶ X') (γ : Z ⟶ Z') (h₁ : g ≫ γ = α ≫ g')
  (h₂ : d ≫ γ = 𝟙 _ ≫ d')

/-- A map of homotopy fibre products with the same discrete second side is a weak equivalence
when it is one on the homotopy fibres over the points. -/
theorem isWeakEquivalence_hoPullback_map_of_points
    (h : ∀ i : I, IsWeakEquivalence (hoPullback.map (f := g)
      (g := SSet.const (X := Δ[0]) (Y := discrete.obj I) i ≫ d) (f' := g')
      (g' := SSet.const (X := Δ[0]) (Y := discrete.obj I) i ≫ d') α (𝟙 _) γ h₁
      (by rw [Category.assoc, h₂, Category.id_comp, Category.id_comp]))) :
    IsWeakEquivalence (hoPullback.map α (𝟙 _) γ h₁ h₂) := by
  have := discrete_kanComplex.{u} I
  have := fibration_hoPullback_snd g d
  have := fibration_hoPullback_snd g' d'
  have := kanComplex_hoPullback g d
  have := kanComplex_hoPullback g' d'
  refine isWeakEquivalence_of_isWeakEquivalence_fibres (p := hoPullback.snd g d)
    (q := hoPullback.snd g' d') (by rw [hoPullback.map_snd, Category.comp_id])
    fun i => ⟨i, rfl, _, _, _, _, _, _, _,
      isPullback_hoPullback_map_snd_of_eq (SSet.const i) g d
        (g' := SSet.const (X := Δ[0]) (Y := discrete.obj I) i ≫ d) (by simp),
      isPullback_hoPullback_map_snd_of_eq (SSet.const i) g' d'
        (g' := SSet.const (X := Δ[0]) (Y := discrete.obj I) i ≫ d') (by simp),
      ?_, h i⟩
  rw [hoPullback.map_comp, hoPullback.map_comp]
  exact hoPullback.map_congr _ _ (by simp) (by simp) (by simp)

end CobordismGeneral.Algebras
