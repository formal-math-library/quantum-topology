import Canon.AlgebraicTopology.Quasicategory.Enriched.Basic.Sanity
import Canon.AlgebraicTopology.Quasicategory.Enriched.ChangeOfEnrichment
import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra.Sanity

/-!
# Tests for the change of enrichment
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

namespace ComplementaryLemmas.ChangeOfEnrichment

variable {U V W : SSet.{u}} {o : U ⟶ deltaOpNerve.{u}} {p : V ⟶ deltaOpNerve.{u}}
  {q : W ⟶ deltaOpNerve.{u}}

/-- The algebra of `F_* C` is the composite of `F` with the algebra of `C`; fails if `F_* C`
forgets the algebra. -/
theorem toHom_changeOfEnrichment (F : V ⟶ W) (hF : IsGeneralizedOperadMap p q F)
    (C : CategoricalAlgebraOnSpace p) :
    (changeOfEnrichment F hF C).toHom = C.toHom ≫ F := by
  have h (G : operatorsOn C.obj ⟶ W) (hG : G ≫ q = operatorsOnSpace C.obj) :
      relativeFunctorSpace.toHom (relativeFunctorSpace.ofHom G hG) = G := by
    rw [relativeFunctorSpace.toHom, homOfVertex, relativeFunctorSpace.ofHom, ← yonedaEquiv_comp,
      Equiv.symm_apply_apply, Limits.pullback.lift_fst, MonoidalClosed.uncurry_curry,
      lift_fst_assoc, Category.id_comp]
  exact h (C.toHom ≫ F) (by rw [Category.assoc, hF.1, toHom_proj])

/-- A V-∞-category is determined by its space of objects and the functor of its algebra. -/
theorem ext_toHom {S : SSet.{u}} {h h' : S.KanComplex} {a b : (enrichedCategoriesOn S p) _⦋0⦌}
    (e : (⟨S, h, a⟩ : CategoricalAlgebraOnSpace p).toHom =
      (⟨S, h', b⟩ : CategoricalAlgebraOnSpace p).toHom) :
    (⟨S, h, a⟩ : CategoricalAlgebraOnSpace p) = ⟨S, h', b⟩ := by
  have hb := toHom_proj (⟨S, h', b⟩ : CategoricalAlgebraOnSpace p)
  obtain rfl : a = b := Subtype.ext
    ((relativeFunctorSpace.existsUnique_toHom _ hb).unique e rfl)
  rfl

/-- The V-functor that is the identity on objects, between two V-∞-categories on the same space
of objects with the same algebra. -/
def homOfEq {S : SSet.{u}} {h h' : S.KanComplex} {a b : (enrichedCategoriesOn S p) _⦋0⦌}
    (e : (⟨S, h, a⟩ : CategoricalAlgebraOnSpace p).toHom =
      (⟨S, h', b⟩ : CategoricalAlgebraOnSpace p).toHom) :
    (⟨S, h, a⟩ : CategoricalAlgebraOnSpace p).Hom ⟨S, h', b⟩ where
  map := 𝟙 S
  trans := fst _ _ ≫ (⟨S, h, a⟩ : CategoricalAlgebraOnSpace p).toHom
  trans_zero := by rw [ι₀_fst_assoc]
  trans_one := by rw [ι₁_fst_assoc, operatorsOnSpaceMap_id, Category.id_comp, e]
  trans_over := by rw [Category.assoc, toHom_proj]

/-- `𝟙_* C = C`. -/
theorem changeOfEnrichment_id (C : CategoricalAlgebraOnSpace p)
    (h : IsGeneralizedOperadMap p p (𝟙 V)) : changeOfEnrichment (𝟙 V) h C = C :=
  ext_toHom ((toHom_changeOfEnrichment _ h C).trans (Category.comp_id _))

/-- `(F ≫ G)_* C = G_* (F_* C)`: the change of enrichment is a functor of the lax monoidal
functor. -/
theorem changeOfEnrichment_comp (F : U ⟶ V) (hF : IsGeneralizedOperadMap o p F) (G : V ⟶ W)
    (hG : IsGeneralizedOperadMap p q G) (h : IsGeneralizedOperadMap o q (F ≫ G))
    (C : CategoricalAlgebraOnSpace o) :
    changeOfEnrichment (F ≫ G) h C = changeOfEnrichment G hG (changeOfEnrichment F hF C) :=
  ext_toHom ((toHom_changeOfEnrichment (F ≫ G) h C).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ G) (toHom_changeOfEnrichment F hF C).symm).trans
      (toHom_changeOfEnrichment G hG (changeOfEnrichment F hF C)).symm)))

variable {X Y Z : MonoidalCategoricalAlgebra.{u}}

section Doubling

open EnrichedBasicZ

/-- Doubling is a lax monoidal functor `(ℤ, +) ⟶ (ℤ, +)`. -/
theorem isGeneralizedOperadMap_double : IsGeneralizedOperadMap qZ qZ doubleSection :=
  ⟨doubleSection_qZ, fun _ _ => isCocartesianEdge_elemProj _⟩

/-- Doubling sends `C_φ` to `C_{2φ}`. -/
theorem toHom_double : (changeOfEnrichment doubleSection isGeneralizedOperadMap_double
    (zPotentialCategoricalAlgebra potential)).toHom =
      (zPotentialCategoricalAlgebra fun x => 2 * potential x).toHom :=
  (toHom_changeOfEnrichment doubleSection isGeneralizedOperadMap_double
    (zPotentialCategoricalAlgebra potential)).trans
      ((congrArg (· ≫ doubleSection) (zPotentialCategoricalAlgebra_toHom potential)).trans
        ((twoObjectFunctor_double potential).symm.trans
          (zPotentialCategoricalAlgebra_toHom fun x => 2 * potential x).symm))

end Doubling

end ComplementaryLemmas.ChangeOfEnrichment

end
