/-
The category of elements of a functor to the Burnside category.
-/
import Canon.Lemmas.Burnside.IsoOver

/-!
# The category of elements

A functor `F` from a category `C` to the Burnside category has a category of elements: its objects
are the elements of the finite sets `F c`, and its morphisms are the elements of the correspondences
`F f`, which lead from their source to their target.

* `Burnside.Elements F`: the category of elements.
-/

universe v₁ u₁ u

open CategoryTheory

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C]

/-- The **category of elements** of a functor `F` to the Burnside category. Its objects are the
elements of the finite sets `F c`, for all objects `c`. -/
def Elements (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) : Type max u₁ u :=
  Σ c : C, (F.obj ⟨c⟩).carrier

namespace Elements

variable {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}}

/-- The morphisms from `x` to `y` in the category of elements: a morphism `f` from the object of `x`
to the object of `y`, with an element of the correspondence `F f` that leads from `x` to `y`. -/
def Hom (x y : Elements F) : Type max v₁ u :=
  Σ f : x.1 ⟶ y.1, {a : (F.map f.toLoc).carrier //
    (F.map f.toLoc).source a = x.2 ∧ (F.map f.toLoc).target a = y.2}

/-- The composite of two elements by the composition 2-morphism of `F`. -/
def Hom.comp {x y z : Elements F} (p : Hom x y) (q : Hom y z) : Hom x z :=
  ⟨p.1 ≫ q.1, (compHom F p.1 q.1 _ rfl).toEquiv
      (Correspondence.compMk q.2.1 p.2.1 (p.2.2.2.trans q.2.2.1.symm)),
    (source_compHom F _ _ _ rfl _).trans p.2.2.1, (target_compHom F _ _ _ rfl _).trans q.2.2.2⟩

/-- Two morphisms over the same morphism of `C` are equal if their elements are. -/
private theorem mk_eq_mk {x y : Elements F} {f : x.1 ⟶ y.1} {a b : {a : (F.map f.toLoc).carrier //
      (F.map f.toLoc).source a = x.2 ∧ (F.map f.toLoc).target a = y.2}}
    (h : a.1 = b.1) : (⟨f, a⟩ : Hom x y) = ⟨f, b⟩ :=
  congrArg (Sigma.mk f) (Subtype.ext h)

/-- The composite in terms of a morphism that is equal to the composite in `C`. -/
private theorem comp_eq {x y z : Elements F} (p : Hom x y) (q : Hom y z) {f : x.1 ⟶ z.1}
    (h : p.1 ≫ q.1 = f) : p.comp q = ⟨f, (compHom F p.1 q.1 f h).toEquiv
      (Correspondence.compMk q.2.1 p.2.1 (p.2.2.2.trans q.2.2.1.symm)),
      (source_compHom F _ _ _ h _).trans p.2.2.1, (target_compHom F _ _ _ h _).trans q.2.2.2⟩ := by
  subst h
  rfl

instance : Category (Elements F) where
  Hom := Hom
  id x := ⟨𝟙 x.1, (F.mapId ⟨x.1⟩).toEquiv x.2, (F.mapId ⟨x.1⟩).source_comm _,
    (F.mapId ⟨x.1⟩).target_comm _⟩
  comp := Hom.comp
  id_comp p := (comp_eq _ p (Category.id_comp p.1)).trans
    (mk_eq_mk (compHom_id_left_apply F p.1 p.2.1 _ _))
  comp_id p := (comp_eq p _ (Category.comp_id p.1)).trans
    (mk_eq_mk (compHom_id_right_apply F p.1 p.2.1 _ _))
  assoc p q r := (comp_eq (p.comp q) r (Category.assoc p.1 q.1 r.1)).trans
    (mk_eq_mk (compHom_assoc_apply F p.1 q.1 r.1 rfl rfl _ rfl p.2.1 q.2.1 r.2.1 _ _ _ _))

end Elements

end Burnside
