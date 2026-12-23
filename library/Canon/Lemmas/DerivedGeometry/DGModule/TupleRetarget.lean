import Canon.DerivedGeometry.DG.OperatorCategory
import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.DerivedGeometry.DG.TupleSimplices
import Mathlib.CategoryTheory.NatIso

/-!
# Changing the algebras of a diagram of tuples along isomorphisms

A diagram of tuples whose algebras are isomorphic to a given diagram of algebras and whose
positions agree with given pointed finite sets is isomorphic to one whose algebras and positions
are the given ones, by restriction of scalars.

## Main definitions and results

* `DerivedGeometry.ModuleTuple.retarget G θ N h`: the diagram, with `retargetIso`;
* `DerivedGeometry.ModuleTuple.retarget_toAlgebra`, `retarget_toFinPtd`: its projections.
-/

universe w' w u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.ModuleTuple

variable {k : Type v} [CommRing k]

/-- A tuple with its scalars restricted along a map of algebras, and its positions renamed. -/
abbrev changeObj (X : ModuleTuple.{u} k) {A : CommDGAlgCat.{u} k} (e : A ⟶ X.alg) {n : FinPtd.{u}}
    (h : n = X.index) : ModuleTuple.{u} k where
  alg := A
  index := n
  obj a := (X.obj (h ▸ a)).restrictScalars e.hom

/-- Restriction of scalars along an isomorphism does not change a tuple. -/
theorem exists_changeIso (X : ModuleTuple.{u} k) {A : CommDGAlgCat.{u} k} (e : A ≅ X.alg)
    {n : FinPtd.{u}} (h : n = X.index) :
    ∃ t : changeObj X e.hom h ≅ X, t.hom.algHom = e.hom ∧ t.inv.algHom = e.inv ∧
      t.hom.indexHom = eqToHom h ∧ t.inv.indexHom = eqToHom h.symm := by
  subst h
  refine ⟨{ hom := ⟨e.hom, 𝟙 _, fun a => MultilinearMap.ofSemilinear e.hom.hom
              (changeObj X e.hom rfl).obj a (fibre_id a) (X.obj a) (AddMonoidHom.id _) (fun hu => hu)
              (fun _ _ => rfl) fun _ => rfl⟩
            inv := ⟨e.inv, 𝟙 _, fun a => MultilinearMap.ofSemilinear e.inv.hom X.obj a (fibre_id a)
              ((changeObj X e.hom rfl).obj a) (AddMonoidHom.id _) (fun hu => hu)
              (fun r x => ?_) fun _ => rfl⟩
            hom_inv_id := ?_
            inv_hom_id := ?_ }, rfl, rfl, rfl, rfl⟩
  · exact congrArg (· • (show (X.obj a).carrier from x))
      (congrArg (fun g : X.alg ⟶ X.alg => g.hom.toAlgHom r) e.inv_hom_id).symm
  all_goals refine Hom.ext ?_ (Category.id_comp _) fun j x => ?_
  · exact e.hom_inv_id
  · change ((crossing (𝟙 X.index : X.index ⟶ X.index) _ _).negOnePow : ℤ) • (x j).val = (x j).val
    rw [show crossing (𝟙 X.index : X.index ⟶ X.index) _ _ = 0 from Koszul.crossing_id_eq_zero _ _,
      Int.negOnePow_zero, Units.val_one, one_smul]
  · exact e.inv_hom_id
  · change ((crossing (𝟙 X.index : X.index ⟶ X.index) _ _).negOnePow : ℤ) • (x j).val = (x j).val
    rw [show crossing (𝟙 X.index : X.index ⟶ X.index) _ _ = 0 from Koszul.crossing_id_eq_zero _ _,
      Int.negOnePow_zero, Units.val_one, one_smul]

variable {C : Type w} [Category.{w'} C] (G : C ⥤ ModuleTuple.{u} k) {A : C ⥤ CommDGAlgCat.{u} k}
  (θ : A ≅ G ⋙ toAlgebra) (N : C ⥤ FinPtd.{u}) (h : N = G ⋙ toFinPtd)

/-- The isomorphism of a value with its change of scalars. -/
def changeAt (c : C) :
    G.obj c ≅ changeObj (G.obj c) (θ.app c).hom (Functor.congr_obj h c : N.obj c = _) :=
  (exists_changeIso (G.obj c) (θ.app c) (Functor.congr_obj h c)).choose.symm

/-- The diagram with the given algebras and positions. -/
def retarget : C ⥤ ModuleTuple.{u} k :=
  G.copyObj _ (changeAt G θ N h)

/-- The diagram is isomorphic to the given one. -/
def retargetIso : G ≅ retarget G θ N h :=
  G.isoCopyObj _ _

/-- The algebras of the diagram are the given ones. -/
theorem retarget_toAlgebra : retarget G θ N h ⋙ toAlgebra = A := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun c d f => heq_of_eq ?_
  have hc := (exists_changeIso (G.obj c) (θ.app c) (Functor.congr_obj h c)).choose_spec
  have hd := (exists_changeIso (G.obj d) (θ.app d) (Functor.congr_obj h d)).choose_spec
  change (changeAt G θ N h c).inv.algHom ≫ (G.map f).algHom ≫ (changeAt G θ N h d).hom.algHom =
    A.map f
  rw [show (changeAt G θ N h c).inv.algHom = _ from hc.1,
    show (changeAt G θ N h d).hom.algHom = _ from hd.2.1]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (θ.hom.naturality f).symm)).trans
    ((Category.assoc _ _ _).trans ((congrArg (A.map f ≫ ·) (θ.app d).hom_inv_id).trans
      (Category.comp_id _)))

/-- The positions of the diagram are the given ones. -/
theorem retarget_toFinPtd : retarget G θ N h ⋙ toFinPtd = N := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun c d f => heq_of_eq ?_
  have hc := (exists_changeIso (G.obj c) (θ.app c) (Functor.congr_obj h c)).choose_spec
  have hd := (exists_changeIso (G.obj d) (θ.app d) (Functor.congr_obj h d)).choose_spec
  change (changeAt G θ N h c).inv.indexHom ≫ (G.map f).indexHom ≫
    (changeAt G θ N h d).hom.indexHom = N.map f
  rw [show (changeAt G θ N h c).inv.indexHom = _ from hc.2.2.1,
    show (changeAt G θ N h d).hom.indexHom = _ from hd.2.2.2]
  exact (Functor.congr_hom h f).symm

end DerivedGeometry.ModuleTuple
