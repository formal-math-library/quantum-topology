import Canon.CategoryTheory.Bicategory.Linear.DeligneStructure
import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal.Sanity
import Canon.Lemmas.DeligneMonoidal.BoxDense
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Tests for the existence of the symmetric monoidal bicategory of linear categories

* The instance applies over the algebraic closure of `ℚ`.
* The choice among the structures is harmless: any two, over any field, agree in their products,
  units, tensors of functors, associators, unitors and braidings, up to equivalences which
  respect pure tensors.
-/

namespace CategoryTheory.FinSemisimpleLinCat

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w v u

/-- The instance applies over the algebraic closure of `ℚ`. -/
theorem nonempty_deligneSymMonBicat_algebraicClosure :
    Nonempty (DeligneSymMonBicat.{0, 0, 0} (AlgebraicClosure ℚ)) :=
  inferInstance

section Comparison

variable {k : Type w} [Field k] (V V' : DeligneSymMonBicat.{w, v, u} k)

/-- A 1-cell is an equivalence of categories whose inverse is a 1-cell. -/
theorem exists_inverse_of_isEquivalence {C D : FinSemisimpleLinCat.{w, v, u} k}
    (F : C.carrier ≌ D.carrier) [F.functor.Additive] [F.functor.Linear k] :
    ∃ G : D ⟶ C, Nonempty (𝟙 C ≅ ({ functor := F.functor } : C ⟶ D) ≫ G) ∧
      Nonempty (G ≫ ({ functor := F.functor } : C ⟶ D) ≅ 𝟙 D) := by
  have : F.inverse.Additive := F.inverse_additive
  exact ⟨{ functor := F.inverse }, ⟨Hom.isoMk F.unitIso⟩, ⟨Hom.isoMk F.counitIso⟩⟩

/-- Any two Deligne symmetric monoidal structures agree: there are equivalences `e` between
their products and `u` between their units which carry pure tensors to pure tensors and the
generator to the generator, and which commute up to isomorphism with the tensor of functors, the
associators, the unitors and the braidings. -/
theorem DeligneSymMonBicat.exists_comparison :
    ∃ (e : ∀ C D : FinSemisimpleLinCat.{w, v, u} k,
        V.monoidal.tensorObj C D ⟶ V'.monoidal.tensorObj C D)
      (i : V.monoidal.tensorUnit.unit ⟶ V'.monoidal.tensorUnit.unit),
      (∀ C D, (equivalenceClass _).mem (e C D)) ∧ (equivalenceClass _).mem i ∧
      (∀ C D, Nonempty (V.box.box C D ⋙ (e C D).functor ≅ V'.box.box C D)) ∧
      Nonempty (i.functor.obj V.unitObj ≅ V'.unitObj) ∧
      (∀ (C C' D D' : FinSemisimpleLinCat.{w, v, u} k) (f : C ⟶ C') (g : D ⟶ D'),
        Nonempty (V.monoidal.tensorHom f g ≫ e C' D' ≅ e C D ≫ V'.monoidal.tensorHom f g)) ∧
      (∀ A B C : FinSemisimpleLinCat.{w, v, u} k, Nonempty
        (V.monoidal.assocApp A B C ≫ e A (V.monoidal.tensorObj B C) ≫
            V'.monoidal.tensorHom (𝟙 A) (e B C) ≅
          e (V.monoidal.tensorObj A B) C ≫ V'.monoidal.tensorHom (e A B) (𝟙 C) ≫
            V'.monoidal.assocApp A B C)) ∧
      (∀ C, Nonempty (e V.monoidal.tensorUnit.unit C ≫ V'.monoidal.tensorHom i (𝟙 C) ≫
        V'.monoidal.tensorUnit.lApp C ≅ V.monoidal.tensorUnit.lApp C)) ∧
      (∀ C, Nonempty (e C V.monoidal.tensorUnit.unit ≫ V'.monoidal.tensorHom (𝟙 C) i ≫
        V'.monoidal.tensorUnit.rApp C ≅ V.monoidal.tensorUnit.rApp C)) ∧
      ∀ C D, Nonempty (V.symmetric.braiding.bApp C D ≫ e D C ≅
        e C D ≫ V'.symmetric.braiding.bApp C D) := by
  choose F hFa hFl hF using fun C D => V.box.exists_equivalence V'.box C D
  let e : ∀ C D : FinSemisimpleLinCat.{w, v, u} k,
      V.monoidal.tensorObj C D ⟶ V'.monoidal.tensorObj C D :=
    fun C D => { functor := (F C D).functor, additive := hFa C D, linear := hFl C D }
  have he : ∀ C D, (equivalenceClass _).mem (e C D) := fun C D =>
    have := hFa C D
    have := hFl C D
    exists_inverse_of_isEquivalence (F C D)
  let c : ∀ C D, V.box.box C D ⋙ (e C D).functor ≅ V'.box.box C D := fun C D => (hF C D).some
  let U := V.monoidal.tensorUnit.unit
  let U' := V'.monoidal.tensorUnit.unit
  obtain ⟨E, ⟨εu⟩, ⟨εc⟩⟩ := he U U'
  let r := V'.monoidal.tensorUnit.rightUnitor
  let i : U ⟶ U' := r.inv.app U ≫ E ≫ V.monoidal.tensorUnit.lApp U'
  let ru : 𝟙 (V'.monoidal.tensorObj U U') ≅ r.hom.app U ≫ r.inv.app U :=
    { hom := r.unit.hom.as.app U
      inv := r.unit.inv.as.app U
      hom_inv_id := congrArg (fun m => m.as.app U) r.unit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app U) r.unit.inv_hom_id }
  let rc : r.inv.app U ≫ r.hom.app U ≅ 𝟙 U :=
    { hom := r.counit.hom.as.app U
      inv := r.counit.inv.as.app U
      hom_inv_id := congrArg (fun m => m.as.app U) r.counit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app U) r.counit.inv_hom_id }
  let l := V.monoidal.tensorUnit.leftUnitor
  let lu : 𝟙 (V.monoidal.tensorObj U U') ≅ l.hom.app U' ≫ l.inv.app U' :=
    { hom := l.unit.hom.as.app U'
      inv := l.unit.inv.as.app U'
      hom_inv_id := congrArg (fun m => m.as.app U') l.unit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app U') l.unit.inv_hom_id }
  let lc : l.inv.app U' ≫ l.hom.app U' ≅ 𝟙 U' :=
    { hom := l.counit.hom.as.app U'
      inv := l.counit.inv.as.app U'
      hom_inv_id := congrArg (fun m => m.as.app U') l.counit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app U') l.counit.inv_hom_id }
  let x0 : V.monoidal.tensorObj U U' := V.box.pure V.unitObj V'.unitObj
  let y0 : V'.monoidal.tensorObj U U' := V'.box.pure V.unitObj V'.unitObj
  let ie : i.functor.obj V.unitObj ≅ V'.unitObj :=
    (E ≫ V.monoidal.tensorUnit.lApp U').functor.mapIso
        ((r.inv.app U).functor.mapIso (V'.rightPure V.unitObj).symm ≪≫
          (appIso ru y0).symm ≪≫ ((c U U').app (V.unitObj, V'.unitObj)).symm) ≪≫
      (V.monoidal.tensorUnit.lApp U').functor.mapIso (appIso εu x0).symm ≪≫
        V.leftPure V'.unitObj
  refine ⟨e, i, he, ?_, fun C D => ⟨c C D⟩, ⟨ie⟩, fun C C' D D' f g => ?_, fun A B C => ?_,
    fun C => ?_, fun C => ?_, fun C D => ?_⟩
  · exact (equivalenceClass _).comp_mem ⟨r.hom.app U, ⟨rc.symm⟩, ⟨ru.symm⟩⟩
      ((equivalenceClass _).comp_mem ⟨e U U', ⟨εc.symm⟩, ⟨εu.symm⟩⟩
        ⟨l.inv.app U', ⟨lu⟩, ⟨lc⟩⟩)
  · exact ⟨Hom.isoMk ((V.box.isDeligneProduct C D).isLinearDense.liftIso
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (V.box.boxMap f g) _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (c C' D') ≪≫
        (V'.box.boxMap f g).symm ≪≫ Functor.isoWhiskerRight (c C D).symm _ ≪≫
        Functor.associator _ _ _))⟩
  · let L := (V.box.box A B).prod (𝟭 C.carrier) ⋙ V.box.box _ C
    let P := prod.associator A.carrier B.carrier C.carrier
    let s1 : L ⋙ (V.monoidal.assocApp A B C ≫ e A _ ≫ V'.monoidal.tensorHom (𝟙 A) (e B C)).functor ≅
        P ⋙ ((𝟭 A.carrier).prod (V.box.box B C ⋙ (e B C).functor) ⋙ V'.box.box A _) :=
      Functor.isoWhiskerRight (V.assocPureIso A B C)
          (e A _ ≫ V'.monoidal.tensorHom (𝟙 A) (e B C)).functor ≪≫
        Functor.isoWhiskerLeft (P ⋙ (𝟭 A.carrier).prod (V.box.box B C))
          (Functor.isoWhiskerRight (c A _) (V'.monoidal.tensorHom (𝟙 A) (e B C)).functor ≪≫
            V'.box.boxMap (𝟙 A) (e B C))
    let s2 : L ⋙ (e _ C ≫ V'.monoidal.tensorHom (e A B) (𝟙 C) ≫
          V'.monoidal.assocApp A B C).functor ≅
        ((V.box.box A B ⋙ (e A B).functor).prod (𝟭 C.carrier) ⋙ V'.box.box _ C) ⋙
          (V'.monoidal.assocApp A B C).functor :=
      Functor.isoWhiskerLeft ((V.box.box A B).prod (𝟭 C.carrier))
          (Functor.isoWhiskerRight (c _ C) (V'.monoidal.tensorHom (e A B) (𝟙 C) ≫
            V'.monoidal.assocApp A B C).functor ≪≫
            Functor.isoWhiskerRight (V'.box.boxMap (e A B) (𝟙 C))
              (V'.monoidal.assocApp A B C).functor)
    let t1 : (𝟭 A.carrier).prod (V.box.box B C ⋙ (e B C).functor) ≅
        (𝟭 A.carrier).prod (V'.box.box B C) := NatIso.prod (Iso.refl _) (c B C)
    let t2 : (V.box.box A B ⋙ (e A B).functor).prod (𝟭 C.carrier) ≅
        (V'.box.box A B).prod (𝟭 C.carrier) := NatIso.prod (c A B) (Iso.refl _)
    exact ⟨Hom.isoMk ((V.box.isLinearDense_triple A B C).liftIso
      (s1 ≪≫ Functor.isoWhiskerLeft P (Functor.isoWhiskerRight t1 (V'.box.box A _)) ≪≫
        (V'.assocPureIso A B C).symm ≪≫
        Functor.isoWhiskerRight (Functor.isoWhiskerRight t2 (V'.box.box _ C)).symm
          (V'.monoidal.assocApp A B C).functor ≪≫ s2.symm))⟩
  · let q : Prod.sectR V.unitObj C.carrier ⋙ i.functor.prod (𝟭 C.carrier) ≅
        Prod.sectR V'.unitObj C.carrier :=
      NatIso.ofComponents (fun y => Iso.prod ie (Iso.refl y))
        fun f => Prod.ext
        (by simp [Prod.sectR, Functor.prod]) (by simp [Prod.sectR, Functor.prod])
    exact ⟨Hom.isoMk ((V.isLinearDense_left C).liftIso
      (Functor.isoWhiskerLeft (Prod.sectR V.unitObj C.carrier)
          (Functor.isoWhiskerRight (c U C) (V'.monoidal.tensorHom i (𝟙 C) ≫
            V'.monoidal.tensorUnit.lApp C).functor ≪≫
            Functor.isoWhiskerRight (V'.box.boxMap i (𝟙 C))
              (V'.monoidal.tensorUnit.lApp C).functor) ≪≫
        Functor.isoWhiskerRight q (V'.box.box U' C ⋙ (V'.monoidal.tensorUnit.lApp C).functor) ≪≫
        V'.leftPureIso C ≪≫ (V.leftPureIso C).symm))⟩
  · let q : Prod.sectL C.carrier V.unitObj ⋙ (𝟭 C.carrier).prod i.functor ≅
        Prod.sectL C.carrier V'.unitObj :=
      NatIso.ofComponents (fun y => Iso.prod (Iso.refl y) ie)
        fun f => Prod.ext
        (by simp [Prod.sectL, Functor.prod]) (by simp [Prod.sectL, Functor.prod])
    exact ⟨Hom.isoMk ((V.isLinearDense_right C).liftIso
      (Functor.isoWhiskerLeft (Prod.sectL C.carrier V.unitObj)
          (Functor.isoWhiskerRight (c C U) (V'.monoidal.tensorHom (𝟙 C) i ≫
            V'.monoidal.tensorUnit.rApp C).functor ≪≫
            Functor.isoWhiskerRight (V'.box.boxMap (𝟙 C) i)
              (V'.monoidal.tensorUnit.rApp C).functor) ≪≫
        Functor.isoWhiskerRight q (V'.box.box C U' ⋙ (V'.monoidal.tensorUnit.rApp C).functor) ≪≫
        V'.rightPureIso C ≪≫ (V.rightPureIso C).symm))⟩
  · exact ⟨Hom.isoMk ((V.box.isDeligneProduct C D).isLinearDense.liftIso
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (NatIso.ofComponents (fun p : C.carrier × D.carrier =>
          V.braidPure p.1 p.2) (fun f => V.braidPure_natural f.1 f.2) :
            V.box.box C D ⋙ (V.symmetric.braiding.bApp C D).functor ≅
              Prod.swap C.carrier D.carrier ⋙ V.box.box D C) _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (c D C) ≪≫
        (NatIso.ofComponents (fun p : C.carrier × D.carrier =>
          V'.braidPure p.1 p.2) (fun f => V'.braidPure_natural f.1 f.2) :
            V'.box.box C D ⋙ (V'.symmetric.braiding.bApp C D).functor ≅
              Prod.swap C.carrier D.carrier ⋙ V'.box.box D C).symm ≪≫
        Functor.isoWhiskerRight (c C D).symm _ ≪≫ Functor.associator _ _ _))⟩

end Comparison

end CategoryTheory.FinSemisimpleLinCat
