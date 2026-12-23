/-
The values of the cells of the Deligne product on pure tensors.
-/
import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal
import Canon.Lemmas.DeligneMonoidal.IsEqToHom
import Canon.Lemmas.DeligneMonoidal.SymmetricAxioms

/-!
# The Deligne product on pure tensors

* `Deligne.tensorBox`: the functors `(x, y) ↦ x ⊠ y` with `(F ⊗ G)(x ⊠ y) = F x ⊠ G y`.
* The components of every structure cell at pure tensors are identities.
-/

universe w v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.FinSemisimpleLinCat.Deligne

variable {k : Type w} [Field k] [IsAlgClosed k]

variable (k) in
/-- The functors of pure tensors, with the identities `(F ⊗ G)(x ⊠ y) = F x ⊠ G y`. -/
noncomputable def tensorBox : DeligneBox (assocData.{w, v, u} k) where
  box C D := DeligneSum.box k C.carrier D.carrier
  isDeligneProduct C D := DeligneSum.isKaroubiDeligneProduct_box k C.carrier D.carrier
  boxMap {C C' D D'} F G := NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} f =>
    ((Category.comp_id _).trans (tensorHom_map_box F G f.1 f.2)).trans (Category.id_comp _).symm
  boxMap_map₂ η θ x y := (Category.comp_id _).trans
    ((tensorHom₂_app η θ x y).trans (Category.id_comp _).symm)
  boxMap_id C D x y := tensorId_hom_app x y
  boxMap_comp {C C' C'' D D' D''} F F' G G' x y := by
    refine (congrArg (· ≫ _) (tensorComp_inv_app F F' G G' x y)).trans
      ((Category.id_comp _).trans ?_)
    let p := (DeligneSum.box k C'.carrier D'.carrier).obj (F.functor.obj x, G.functor.obj y)
    change 𝟙 ((tensorHom F' G').functor.obj p) =
      (tensorHom F' G').functor.map (𝟙 p) ≫ 𝟙 ((tensorHom F' G').functor.obj p)
    exact ((Category.comp_id _).trans ((tensorHom F' G').functor.map_id p)).symm

theorem IsEqToHom.assocInvPure {C D E : FinSemisimpleLinCat.{w, v, u} k} {x : C} {y : D} {z : E}
    {e : ((assocData k).assocApp C D E).functor.obj
        ((tensorBox k).pure ((tensorBox k).pure x y) z) ≅
      (tensorBox k).pure x ((tensorBox k).pure y z)}
    (he : IsEqToHom e.hom) : IsEqToHom ((tensorBox k).assocInvPure e).hom :=
  (he.symm_hom.map _).comp
    ((eqAlong_assocUnit ((Functor.const C.carrier).obj x) ((Functor.const C.carrier).obj y)
      ((Functor.const C.carrier).obj z)).inv x)

theorem IsEqToHom.braidInvPure {C D : FinSemisimpleLinCat.{w, v, u} k} {x : C} {y : D}
    {e : ((braiding k).bApp D C).functor.obj ((tensorBox k).pure y x) ≅ (tensorBox k).pure x y}
    (he : IsEqToHom e.hom) : IsEqToHom ((tensorBox k).braidInvPure (braiding k) e).hom :=
  (he.symm_hom.map _).comp
    ((eqAlong_braidUnit ((Functor.const C.carrier).obj y)
      ((Functor.const C.carrier).obj x)).inv x)

end CategoryTheory.FinSemisimpleLinCat.Deligne
