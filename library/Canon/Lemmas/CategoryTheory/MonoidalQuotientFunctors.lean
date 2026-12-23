/-
Isomorphisms of functors on quotients of monoidal categories.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.BraidedQuotient
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Functors on quotients of monoidal categories

An isomorphism between the composites of two functors with the projection to a quotient by relations
between morphisms is an isomorphism of the functors.

## Main definitions

* `CategoryTheory.MonoidalQuotient.isoOfFunctorComp`: this isomorphism.
-/

universe v₂ u₂ v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CategoryTheory.MonoidalQuotient

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {r : HomRel C}

/-- The projection from a braided category is braided. -/
instance [BraidedCategory C] : (functor r).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

variable {D : Type u₂} [Category.{v₂} D] {F G : MonoidalQuotient r ⥤ D}

/-- An isomorphism of the composites with the projection is an isomorphism of the functors. -/
def isoOfFunctorComp (α : functor r ⋙ F ≅ functor r ⋙ G) : F ≅ G :=
  NatIso.ofComponents (fun X => α.app X.as) fun f => by
    induction f using hom_induction with | _ f =>
    exact α.hom.naturality f

variable [MonoidalCategory D] [F.Monoidal] [G.Monoidal]

variable (F) in
/-- The projection does not change the unit comparison of a functor. -/
theorem ε_functor_comp : ε (functor r ⋙ F) = ε F :=
  (comp_ε (functor r) F).trans ((congrArg (ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _))

variable (F) in
/-- The projection does not change the comparison of a functor with tensor products. -/
theorem μ_functor_comp (X Y : C) :
    μ (functor r ⋙ F) X Y = μ F ((functor r).obj X) ((functor r).obj Y) :=
  (comp_μ (functor r) F X Y).trans
    ((congrArg (μ F ((functor r).obj X) ((functor r).obj Y) ≫ ·) (F.map_id _)).trans
      (Category.comp_id _))

theorem isMonoidal_isoOfFunctorComp (α : functor r ⋙ F ≅ functor r ⋙ G)
    [h : NatTrans.IsMonoidal α.hom] : NatTrans.IsMonoidal (isoOfFunctorComp α).hom where
  unit := by
    have h' := h.unit
    rw [ε_functor_comp, ε_functor_comp] at h'
    exact h'
  tensor X Y := by
    have h' := h.tensor X.as Y.as
    rw [μ_functor_comp, μ_functor_comp] at h'
    exact h'

end CategoryTheory.MonoidalQuotient
