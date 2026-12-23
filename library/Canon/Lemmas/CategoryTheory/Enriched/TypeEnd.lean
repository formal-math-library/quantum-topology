import Canon.CategoryTheory.Enriched.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Enriched ends over sets

For functors `F`, `G` enriched over the category of sets, from a small category `D` to any
category `M`, the enriched end `∫_d M(F d, G d)` exists: it is the set of the families of
morphisms `F d ⟶ G d` that are natural in `d`.

* `CategoryTheory.hasEnrichedEnd_of_type`: the existence of the end.
-/

universe w u

namespace CategoryTheory

open MonoidalCategory

variable {D : Type w} [EnrichedCategory (Type w) D] {M : Type u} [EnrichedCategory (Type w) M]

/-- The set of the families of morphisms `F d ⟶ G d` natural in `d`, for functors enriched over
sets: the end `∫_d M(F d, G d)`. -/
def TypeEnd (F G : EnrichedFunctor (Type w) D M) : Type w :=
  { s : ∀ d : D, (F.obj d ⟶[Type w] G.obj d) // ∀ (X Y : D) (u : X ⟶[Type w] Y),
      eComp (Type w) (F.obj X) (F.obj Y) (G.obj Y) (F.map X Y u, s Y) =
        eComp (Type w) (F.obj X) (G.obj X) (G.obj Y) (s X, G.map X Y u) }

/-- The set `TypeEnd F G` represents the natural families graded by a set. -/
def typeEndRepresentableBy (F G : EnrichedFunctor (Type w) D M) :
    (enrichedNatTransYoneda F G).RepresentableBy (TypeEnd F G) where
  homEquiv :=
    { toFun := fun f =>
        { app := fun d => ↾fun a => (f a).1 d
          naturality := fun X Y => ConcreteCategory.hom_ext _ _ fun x => (f x.1).2 X Y x.2 }
      invFun := fun σ => ↾fun a => ⟨fun d => σ.app d a, fun X Y u =>
        ConcreteCategory.congr_hom (σ.naturality X Y) ⟨a, u⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

/-- Over sets, the enriched end of two enriched functors from a small category exists. -/
theorem hasEnrichedEnd_of_type (F G : EnrichedFunctor (Type w) D M) : HasEnrichedEnd F G :=
  (typeEndRepresentableBy F G).isRepresentable

end CategoryTheory
