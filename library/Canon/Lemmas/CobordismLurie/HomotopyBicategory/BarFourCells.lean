import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.BarHom

/-!
# The 4-morphisms of a fourfold bar construction

The space of arrows between two objects of the (n+1)-fold bar construction of a commutative monoid
`A` is its n-fold bar construction. So the 4-morphisms between two parallel 3-morphisms of the
fourfold bar construction are the elements of `A`, and no two of them are joined by a path.

## Main definitions and results

* `Supplements.homSpaceIso`: isomorphic spaces have isomorphic spaces of arrows.
* `Supplements.homSpaceIsoBar`: the spaces of arrows of a bar construction.
* `Supplements.twoCells_mk_eq_mk_iff`: no two of its arrows between arrows are joined by a path.
* `Supplements.nonempty_fourCells_equiv`: the 4-morphisms are the elements of `A`.
-/

universe u

namespace Supplements

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace

section Iso

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- A map equal to the identity gives the identity on spaces of arrows. -/
private theorem homSpaceMapOfEq_eq_id {f : X ⟶ X} (hf : f = 𝟙 X) {x y : X.Obj}
    (hx : objMap f x = x) (hy : objMap f y = y) :
    homSpaceMapOfEq f hx hy = 𝟙 (X.homSpace x y) := by
  subst hf
  exact homSpaceMapOfEq_id x y hx hy

/-- Isomorphic (n+1)-uple simplicial spaces have isomorphic spaces of arrows. -/
noncomputable def homSpaceIso (e : X ≅ Y) (x y : X.Obj) :
    X.homSpace x y ≅ Y.homSpace (objMap e.hom x) (objMap e.hom y) :=
  have h (z : X.Obj) : objMap e.inv (objMap e.hom z) = z :=
    congrArg (fun f : X ⟶ X => objMap f z) e.hom_inv_id
  have h' (z : Y.Obj) : objMap e.hom (objMap e.inv z) = z :=
    congrArg (fun f : Y ⟶ Y => objMap f z) e.inv_hom_id
  { hom := homSpaceMapOfEq e.hom rfl rfl
    inv := homSpaceMapOfEq e.inv (h x) (h y)
    hom_inv_id := (homSpaceMapOfEq_comp _ _ _ _ _ _ (h x) (h y)).symm.trans
      (homSpaceMapOfEq_eq_id e.hom_inv_id _ _)
    inv_hom_id := (homSpaceMapOfEq_comp _ _ _ _ _ _ (h' _) (h' _)).symm.trans
      (homSpaceMapOfEq_eq_id e.inv_hom_id _ _) }

end Iso

/-- Two points of a space over a set with different images are not joined by a path. -/
theorem eq_of_mk_eq_mk_of_injective {K : SSet.{u}} {S : Type u} (φ : K ⟶ discrete.obj S)
    (hφ : Function.Injective (φ.app (op ⦋0⦌))) {p q : K _⦋0⦌}
    (h : SSet.π₀.mk p = SSet.π₀.mk q) : p = q :=
  hφ (congrArg (SSet.π₀.lift (fun z => φ.app (op ⦋0⦌) z)
    fun _ _ e => (e.map φ).src_eq.symm.trans (e.map φ).tgt_eq) h)

variable {A : Type u} [AddCommMonoid A]

/-- The spaces of arrows of a space isomorphic to the (n+1)-fold bar construction are isomorphic to
the n-fold one. -/
noncomputable def homSpaceIsoBar {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (e : X ≅ bar (n + 1) A) (x y : X.Obj) : X.homSpace x y ≅ bar n A :=
  homSpaceIso e x y ≪≫ barHomIso A _ _

section TwoCells

variable {n : ℕ} {V : NUpleSimplicialSpace.{u} (n + 2)} (e : V ≅ bar (n + 2) A) {x y : V.Obj}
  {f g : (V.homSpace x y).Obj}

include e in
/-- No two arrows between arrows of a space isomorphic to a bar construction are joined by a
path. -/
theorem twoCells_mk_eq_mk_iff {p q : ((V.homSpace x y).homSpace f g).Obj} :
    SSet.π₀.mk (X := mapSpace (V.homSpace x y).zeroSlice (objZero _ f) (objZero _ g)) p =
      SSet.π₀.mk q ↔ p = q :=
  let i := (homSpaceIsoBar (homSpaceIsoBar e x y) f g).app (op (zeroIndex n))
  ⟨eq_of_mk_eq_mk_of_injective i.hom (i.app (op ⦋0⦌)).toEquiv.injective, congrArg SSet.π₀.mk⟩

end TwoCells

/-- The labellings of the grid without sides are the elements of `A`. -/
def barZeroEquiv (K : (Fin 0 → SimplexCategory)ᵒᵖ) : (barSet 0 A).obj K ≃ A where
  toFun c := c.1 (fun i => i.elim0) fun i => i.elim0
  invFun a := ⟨fun _ _ => a, fun _ _ ⟨i, _⟩ => i.elim0, fun i => i.elim0⟩
  left_inv c := Subtype.ext (funext fun _ => funext fun _ =>
    congrArg₂ c.1 (funext fun i => i.elim0) (funext fun i => i.elim0))
  right_inv _ := rfl

/-- The points of a space isomorphic to the set `A` are the elements of `A`. -/
theorem nonempty_obj_equiv {V : NUpleSimplicialSpace.{u} 0} (e : V ≅ bar 0 A) :
    Nonempty (V.Obj ≃ A) :=
  ⟨(((e.app (op (zeroIndex 0))).app (op ⦋0⦌)).toEquiv).trans (barZeroEquiv _)⟩

/-- **The 4-morphisms** between two parallel 3-morphisms of the fourfold bar construction of `A` are
the elements of `A`. -/
theorem nonempty_fourCells_equiv {W : NUpleSimplicialSpace.{u} 4} (e : W ≅ bar 4 A) {x y : W.Obj}
    {f f' : (W.homSpace x y).Obj} {g g' : ((W.homSpace x y).homSpace f f').Obj}
    (h h' : (((W.homSpace x y).homSpace f f').homSpace g g').Obj) :
    Nonempty (((((W.homSpace x y).homSpace f f').homSpace g g').homSpace h h').Obj ≃ A) :=
  nonempty_obj_equiv
    (homSpaceIsoBar (homSpaceIsoBar (homSpaceIsoBar (homSpaceIsoBar e x y) f f') g g') h h')

end Supplements
