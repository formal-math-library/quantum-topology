/-
The image of a pseudomonoid of linear categories under the identity homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.PseudomonoidImage
import Canon.Lemmas.DelignePseudomonoid.Calculus
import Canon.Lemmas.Bicategory.IdentitySymmetricHomomorphism

/-!
# The image under the identity homomorphism

For a balanced pseudomonoid of `LinCat^ss_k`, the isomorphisms on objects given by the cells of
its image under the identity symmetric monoidal homomorphism are those given by its own cells.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

/-- Identities drop out of the composite that computes the associator of an image. -/
theorem collapse {B B' A : Type*} [Category B] [Category B'] [Category A] {U U' : A} {b : B'}
    {c : B} (L : U ⟶ U') (G : B ⥤ A) (F : B' ⥤ B) {d : B'} {W : A}
    (a : U' ⟶ G.obj (F.obj b)) (T : b ⟶ d) (T' : F.obj d ⟶ c) (R : G.obj c ⟶ W) :
    L ≫ (𝟙 U' ≫ a ≫ 𝟙 _ ≫ 𝟙 _) ≫ ((G.map (F.map (𝟙 b)) ≫ 𝟙 _) ≫ 𝟙 _) ≫
        G.map (F.map T ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ T' ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _ ≫ G.map (𝟙 c)) ≫ R =
      L ≫ a ≫ G.map (F.map T ≫ T') ≫ R := by
  simp

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u} k)

/-- A tensor product of identity 2-cells is an identity. -/
theorem tensorHomIso_refl {C C' D D' : FinSemisimpleLinCat.{w, v, u} k} (F : C ⟶ C')
    (G : D ⟶ D') :
    V.monoidal.tensorHomIso (Iso.refl F) (Iso.refl G) = Iso.refl (V.monoidal.tensorHom F G) :=
  Iso.ext (V.monoidal.tensor.map₂_id (F ×ₘ G))

/-- The twist of the image is the twist. -/
theorem appIso_mapTwist_id {A : FinSemisimpleLinCat.{w, v, u} k} (t : 𝟙 A ≅ 𝟙 A) (x : A) :
    (appIso (C := A) (D := A) ((SymBicatId.monoidalId V.monoidal.tensorUnit).toPseudofunctor.mapTwist t) x).hom =
      (appIso t x).hom :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- The braiding of the image gives the isomorphisms of the braiding. -/
theorem braidObj_id {A : FinSemisimpleLinCat.{w, v, u} k} {m : V.monoidal.tensorObj A A ⟶ A}
    (c : m ≅ V.symmetric.braiding.bApp A A ≫ m) (x y : A) :
    (appIso (TensorComparison.mapBraid (SymBicatId.braidedId V.symmetric).χ.hom (SymBicatId.braidedId V.symmetric).u c) (V.box.pure x y) ≪≫
        ((SymBicatId.monoidalId V.monoidal.tensorUnit).χApp A A ≫ m).functor.mapIso
          (V.braidPure x y)).hom =
      (appIso c (V.box.pure x y) ≪≫ m.functor.mapIso (V.braidPure x y)).hom := by
  have h : ∀ p, NatTrans.app (TensorComparison.mapBraid (SymBicatId.braidedId V.symmetric).χ.hom (SymBicatId.braidedId V.symmetric).u c).hom p =
      NatTrans.app c.hom p := fun p => by
    change (NatTrans.app c.hom p ≫ 𝟙 _) ≫ 𝟙 _ ≫ m.functor.map (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp
    exact Category.comp_id _
  exact congrArg (· ≫ m.functor.map (V.braidPure x y).hom) (h (V.box.pure x y))

/-- The isomorphisms on objects of an associator cell for `1 ≫ m` which is that of `m` conjugated
by the comparisons of the tensor product are those of `m`. -/
theorem assocObj_id_comp {A : FinSemisimpleLinCat.{w, v, u} k}
    (m : V.monoidal.tensorObj A A ⟶ A)
    (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m)
    (α' : V.monoidal.tensorHom (𝟙 _ ≫ m) (𝟙 A) ≫ 𝟙 _ ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) (𝟙 _ ≫ m) ≫ 𝟙 _ ≫ m)
    (x y z : A)
    (h : appIso α' (V.box.pure (V.box.pure x y) z) =
      m.functor.mapIso (appIso (V.monoidal.tensorCompRight (𝟙 (V.monoidal.tensorObj A A)) m A)
          (V.box.pure (V.box.pure x y) z)) ≪≫
        appIso α ((V.monoidal.tensorHom (𝟙 (V.monoidal.tensorObj A A)) (𝟙 A)).functor.obj
          (V.box.pure (V.box.pure x y) z)) ≪≫
        m.functor.mapIso ((V.monoidal.tensorHom (𝟙 A) m).functor.mapIso
          ((V.monoidal.assocApp A A A).functor.mapIso
              (appIso (V.monoidal.tensorIdIso (V.monoidal.tensorObj A A) A)
                (V.box.pure (V.box.pure x y) z)) ≪≫
            (appIso (V.monoidal.tensorIdIso A (V.monoidal.tensorObj A A))
              ((V.monoidal.assocApp A A A).functor.obj (V.box.pure (V.box.pure x y) z))).symm)) ≪≫
        (m.functor.mapIso (appIso (V.monoidal.tensorCompLeft A (𝟙 (V.monoidal.tensorObj A A)) m)
          ((V.monoidal.assocApp A A A).functor.obj (V.box.pure (V.box.pure x y) z)))).symm) :
    ((𝟙 (V.monoidal.tensorObj A A) ≫ m).functor.mapIso (V.box.mapPure (𝟙 (V.monoidal.tensorObj A A) ≫ m) (𝟙 A) (V.box.pure x y) z).symm ≪≫
        appIso α' (V.box.pure (V.box.pure x y) z) ≪≫
        (𝟙 (V.monoidal.tensorObj A A) ≫ m).functor.mapIso
          ((V.monoidal.tensorHom (𝟙 A) (𝟙 (V.monoidal.tensorObj A A) ≫ m)).functor.mapIso (V.assocPure x y z) ≪≫
            V.box.mapPure (𝟙 A) (𝟙 (V.monoidal.tensorObj A A) ≫ m) x (V.box.pure y z))).hom =
      (m.functor.mapIso (V.box.mapPure m (𝟙 A) (V.box.pure x y) z).symm ≪≫
          appIso α (V.box.pure (V.box.pure x y) z) ≪≫
          m.functor.mapIso
            ((V.monoidal.tensorHom (𝟙 A) m).functor.mapIso (V.assocPure x y z) ≪≫
              V.box.mapPure (𝟙 A) m x (V.box.pure y z))).hom := by
  refine congrArg Iso.hom ?_
  rw [h, appIso_tensorCompRight_pure,
    appIso_of_iso α (V.box.mapPure (𝟙 (V.monoidal.tensorObj A A)) (𝟙 A) (V.box.pure x y) z),
    appIso_tensorIdIso_pure,
    appIso_of_iso (V.monoidal.tensorIdIso A (V.monoidal.tensorObj A A)) (V.assocPure x y z),
    appIso_of_iso (V.monoidal.tensorCompLeft A (𝟙 (V.monoidal.tensorObj A A)) m)
      (V.assocPure x y z),
    appIso_tensorIdIso_pure, appIso_tensorCompLeft_pure]
  simp only [categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj,
    Functor.id_obj, mapIso_comp, mapIso_id, Functor.mapIso_trans, Functor.mapIso_symm,
    Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc,
    Iso.symm_self_id, Iso.trans_refl]

/-- The isomorphisms on objects of a left unit cell for `1 ≫ m` and `1 ≫ e` which is that of `m`
and `e` conjugated by the comparisons of the tensor product are those of `m` and `e`. -/
theorem leftUnitObj_id_comp {A : FinSemisimpleLinCat.{w, v, u} k}
    (m : V.monoidal.tensorObj A A ⟶ A) (e : V.monoidal.tensorUnit.unit ⟶ A)
    (l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A)
    (l' : V.monoidal.tensorHom (𝟙 _ ≫ e) (𝟙 A) ≫ 𝟙 _ ≫ m ≅ V.monoidal.tensorUnit.lApp A)
    (x : A)
    (h : appIso l' (V.box.pure V.unitObj x) =
      m.functor.mapIso (appIso (V.monoidal.tensorCompRight (𝟙 V.monoidal.tensorUnit.unit) e A)
          (V.box.pure V.unitObj x)) ≪≫
        appIso l ((V.monoidal.tensorHom (𝟙 V.monoidal.tensorUnit.unit) (𝟙 A)).functor.obj
          (V.box.pure V.unitObj x)) ≪≫
        (V.monoidal.tensorUnit.lApp A).functor.mapIso
          (appIso (V.monoidal.tensorIdIso V.monoidal.tensorUnit.unit A)
            (V.box.pure V.unitObj x))) :
    ((𝟙 (V.monoidal.tensorObj A A) ≫ m).functor.mapIso (V.box.mapPure (𝟙 _ ≫ e) (𝟙 A) V.unitObj x).symm ≪≫
        appIso l' (V.box.pure V.unitObj x) ≪≫ V.leftPure x).hom =
      (m.functor.mapIso (V.box.mapPure e (𝟙 A) V.unitObj x).symm ≪≫
        appIso l (V.box.pure V.unitObj x) ≪≫ V.leftPure x).hom := by
  refine congrArg Iso.hom ?_
  rw [h, appIso_tensorCompRight_pure,
    appIso_of_iso l (V.box.mapPure (𝟙 V.monoidal.tensorUnit.unit) (𝟙 A) V.unitObj x),
    appIso_tensorIdIso_pure]
  simp only [categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj,
    Functor.id_obj, mapIso_comp, mapIso_id, Functor.mapIso_trans, Functor.mapIso_symm,
    Iso.trans_assoc, Iso.symm_self_id_assoc]

/-- The isomorphisms on objects of a right unit cell for `1 ≫ m` and `1 ≫ e` which is that of `m`
and `e` conjugated by the comparisons of the tensor product are those of `m` and `e`. -/
theorem rightUnitObj_id_comp {A : FinSemisimpleLinCat.{w, v, u} k}
    (m : V.monoidal.tensorObj A A ⟶ A) (e : V.monoidal.tensorUnit.unit ⟶ A)
    (r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A)
    (r' : V.monoidal.tensorHom (𝟙 A) (𝟙 _ ≫ e) ≫ 𝟙 _ ≫ m ≅ V.monoidal.tensorUnit.rApp A)
    (x : A)
    (h : appIso r' (V.box.pure x V.unitObj) =
      m.functor.mapIso (appIso (V.monoidal.tensorCompLeft A (𝟙 V.monoidal.tensorUnit.unit) e)
          (V.box.pure x V.unitObj)) ≪≫
        appIso r ((V.monoidal.tensorHom (𝟙 A) (𝟙 V.monoidal.tensorUnit.unit)).functor.obj
          (V.box.pure x V.unitObj)) ≪≫
        (V.monoidal.tensorUnit.rApp A).functor.mapIso
          (appIso (V.monoidal.tensorIdIso A V.monoidal.tensorUnit.unit)
            (V.box.pure x V.unitObj))) :
    ((𝟙 (V.monoidal.tensorObj A A) ≫ m).functor.mapIso (V.box.mapPure (𝟙 A) (𝟙 _ ≫ e) x V.unitObj).symm ≪≫
        appIso r' (V.box.pure x V.unitObj) ≪≫ V.rightPure x).hom =
      (m.functor.mapIso (V.box.mapPure (𝟙 A) e x V.unitObj).symm ≪≫
        appIso r (V.box.pure x V.unitObj) ≪≫ V.rightPure x).hom := by
  refine congrArg Iso.hom ?_
  rw [h, appIso_tensorCompLeft_pure,
    appIso_of_iso r (V.box.mapPure (𝟙 A) (𝟙 V.monoidal.tensorUnit.unit) x V.unitObj),
    appIso_tensorIdIso_pure]
  simp only [categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj,
    Functor.id_obj, mapIso_comp, mapIso_id, Functor.mapIso_trans, Functor.mapIso_symm,
    Iso.trans_assoc, Iso.symm_self_id_assoc]

variable (P : Pseudomonoid V.monoidal)

/-- The component of the cell which moves the multiplication past the comparison of the
identity homomorphism, on the left. -/
theorem app_mapMulLeft_id {X : FinSemisimpleLinCat.{w, v, u} k}
    {Y : FinSemisimpleLinCat.{w, v, u} k} (g : Y ⟶ X) (f : X ⟶ P.carrier)
    (p : V.monoidal.tensorObj Y P.carrier) :
    NatTrans.app (TensorComparison.mapMulLeft (SymBicatId.monoidalId V.monoidal.tensorUnit).χ.hom P g f).hom p =
      P.mul.functor.map (NatTrans.app (V.monoidal.tensorCompRight g f P.carrier).hom p) := by
  change P.mul.functor.map (NatTrans.app (V.monoidal.tensorCompRight g f P.carrier).hom p) ≫
    (𝟙 _ ≫ P.mul.functor.map (𝟙 _) ≫ 𝟙 _) ≫
      P.mul.functor.map (NatTrans.app (V.monoidal.tensorHomIso (Iso.refl f)
          (Iso.refl (𝟙 P.carrier)).symm).hom _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        (𝟙 _ ≫ P.mul.functor.map ((V.monoidal.tensorHom f (𝟙 P.carrier)).functor.map (𝟙 _))) ≫
          𝟙 _ = _
  rw [show (Iso.refl (𝟙 P.carrier)).symm = Iso.refl _ from rfl, tensorHomIso_refl]
  simp only [Iso.refl_hom, app_id, Functor.map_id, Category.id_comp, Category.comp_id]
  erw [Functor.map_id, Category.comp_id]

/-- The component of the cell which moves the multiplication past the comparison of the
identity homomorphism, on the right. -/
theorem app_mapMulRight_id {X : FinSemisimpleLinCat.{w, v, u} k}
    {Y : FinSemisimpleLinCat.{w, v, u} k} (g : Y ⟶ X) (f : X ⟶ P.carrier)
    (p : V.monoidal.tensorObj P.carrier Y) :
    NatTrans.app (TensorComparison.mapMulRight (SymBicatId.monoidalId V.monoidal.tensorUnit).χ.hom P g f).hom p =
      P.mul.functor.map (NatTrans.app (V.monoidal.tensorCompLeft P.carrier g f).hom p) := by
  change P.mul.functor.map (NatTrans.app (V.monoidal.tensorCompLeft P.carrier g f).hom p) ≫
    (𝟙 _ ≫ P.mul.functor.map (𝟙 _) ≫ 𝟙 _) ≫
      P.mul.functor.map (NatTrans.app (V.monoidal.tensorHomIso
          (Iso.refl (𝟙 P.carrier)).symm (Iso.refl f)).hom _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        (𝟙 _ ≫ P.mul.functor.map ((V.monoidal.tensorHom (𝟙 P.carrier) f).functor.map (𝟙 _))) ≫
          𝟙 _ = _
  rw [show (Iso.refl (𝟙 P.carrier)).symm = Iso.refl _ from rfl, tensorHomIso_refl]
  simp only [Iso.refl_hom, app_id, Functor.map_id, Category.id_comp, Category.comp_id]
  erw [Functor.map_id, Category.comp_id]

/-- The associator of the image gives the isomorphisms of the associator. -/
theorem assocObj_id (x y z : P.carrier) :
    let M := TensorComparison.mapMul (SymBicatId.monoidalId V.monoidal.tensorUnit).χ.hom P
    (M.functor.mapIso (V.box.mapPure M (𝟙 _) (V.box.pure x y) z).symm ≪≫
        appIso (TensorComparison.mapAssoc (SymBicatId.monoidalId V.monoidal.tensorUnit).χ.hom P (SymBicatId.monoidalId V.monoidal.tensorUnit).ω)
          (V.box.pure (V.box.pure x y) z) ≪≫
        M.functor.mapIso ((V.monoidal.tensorHom (𝟙 _) M).functor.mapIso (V.assocPure x y z) ≪≫
          V.box.mapPure (𝟙 _) M x (V.box.pure y z))).hom =
      (P.mul.functor.mapIso (V.box.mapPure P.mul (𝟙 _) (V.box.pure x y) z).symm ≪≫
        appIso P.assoc (V.box.pure (V.box.pure x y) z) ≪≫
        P.mul.functor.mapIso ((V.monoidal.tensorHom (𝟙 _) P.mul).functor.mapIso
          (V.assocPure x y z) ≪≫ V.box.mapPure (𝟙 _) P.mul x (V.box.pure y z))).hom := by
  let A := P.carrier
  let χ := (SymBicatId.monoidalId V.monoidal.tensorUnit).χApp A A
  let q : V.monoidal.tensorObj (V.monoidal.tensorObj A A) A := V.box.pure (V.box.pure x y) z
  have h : (appIso (TensorComparison.mapAssoc (SymBicatId.monoidalId V.monoidal.tensorUnit).χ.hom P (SymBicatId.monoidalId V.monoidal.tensorUnit).ω) q).hom =
      (P.mul.functor.mapIso (appIso (V.monoidal.tensorCompRight χ P.mul A) q) ≪≫
        appIso P.assoc ((V.monoidal.tensorHom χ (𝟙 A)).functor.obj q) ≪≫
        P.mul.functor.mapIso ((V.monoidal.tensorHom (𝟙 A) P.mul).functor.mapIso
          ((V.monoidal.assocApp A A A).functor.mapIso
              (appIso (V.monoidal.tensorIdIso (V.monoidal.tensorObj A A) A) q) ≪≫
            (appIso (V.monoidal.tensorIdIso A (V.monoidal.tensorObj A A))
              ((V.monoidal.assocApp A A A).functor.obj q)).symm)) ≪≫
        (P.mul.functor.mapIso (appIso (V.monoidal.tensorCompLeft A χ P.mul)
          ((V.monoidal.assocApp A A A).functor.obj q))).symm).hom := by
    simp only [TensorComparison.mapAssoc, bicategoricalIsoComp,
      BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso]
    have hR := congrArg Iso.inv (Iso.ext (V.app_mapMulRight_id P χ P.mul
        ((V.monoidal.assocApp A A A).functor.obj q)) :
      appIso (TensorComparison.mapMulRight (SymBicatId.monoidalId V.monoidal.tensorUnit).χ.hom P χ P.mul)
        ((V.monoidal.assocApp A A A).functor.obj q) =
      P.mul.functor.mapIso (appIso (V.monoidal.tensorCompLeft A χ P.mul)
        ((V.monoidal.assocApp A A A).functor.obj q)))
    change NatTrans.app (TensorComparison.mapMulLeft (SymBicatId.monoidalId V.monoidal.tensorUnit).χ.hom P χ P.mul).hom q ≫
      (𝟙 _ ≫ NatTrans.app P.assoc.hom _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
      ((P.mul.functor.map ((V.monoidal.tensorHom (𝟙 A) P.mul).functor.map
        ((V.monoidal.assocApp A A A).functor.map (𝟙 _))) ≫ 𝟙 _) ≫ 𝟙 _) ≫
      P.mul.functor.map ((V.monoidal.tensorHom (𝟙 A) P.mul).functor.map
        ((V.monoidal.assocApp A A A).functor.map
            (NatTrans.app (V.monoidal.tensorIdIso (V.monoidal.tensorObj A A) A).hom q) ≫
          𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
          NatTrans.app (V.monoidal.tensorIdIso A (V.monoidal.tensorObj A A)).inv _ ≫ 𝟙 _)) ≫
      (𝟙 _ ≫ 𝟙 _ ≫ P.mul.functor.map ((V.monoidal.tensorHom (𝟙 A) P.mul).functor.map (𝟙 _))) ≫
      (appIso (TensorComparison.mapMulRight (SymBicatId.monoidalId V.monoidal.tensorUnit).χ.hom P χ P.mul)
        ((V.monoidal.assocApp A A A).functor.obj q)).inv = _
    erw [V.app_mapMulLeft_id, hR]
    exact collapse _ (V.monoidal.tensorHom (𝟙 A) P.mul ≫ P.mul).functor
      (V.monoidal.assocApp A A A).functor _ _ _ _
  exact V.assocObj_id_comp P.mul P.assoc _ x y z (Iso.ext h)

/-- The left unitor of the image gives the isomorphisms of the left unitor. -/
theorem leftUnitObj_id (x : P.carrier) :
    let M := TensorComparison.mapMul (SymBicatId.monoidalId V.monoidal.tensorUnit).χ.hom P
    let U := TensorComparison.mapOne P (SymBicatId.monoidalId V.monoidal.tensorUnit).ι.hom
    (M.functor.mapIso (V.box.mapPure U (𝟙 _) V.unitObj x).symm ≪≫
        appIso (TensorComparison.mapLeftUnit (SymBicatId.monoidalId V.monoidal.tensorUnit).χ.hom P (SymBicatId.monoidalId V.monoidal.tensorUnit).γ)
          (V.box.pure V.unitObj x) ≪≫ V.leftPure x).hom =
      (P.mul.functor.mapIso (V.box.mapPure P.one (𝟙 _) V.unitObj x).symm ≪≫
        appIso P.leftUnit (V.box.pure V.unitObj x) ≪≫ V.leftPure x).hom := by
  refine V.leftUnitObj_id_comp P.mul P.one P.leftUnit _ x (Iso.ext ?_)
  change NatTrans.app (TensorComparison.mapMulLeft (SymBicatId.monoidalId V.monoidal.tensorUnit).χ.hom P
      (𝟙 V.monoidal.tensorUnit.unit) P.one).hom (V.box.pure V.unitObj x) ≫
    (𝟙 _ ≫ NatTrans.app P.leftUnit.hom _) ≫
    ((V.monoidal.tensorUnit.lApp P.carrier).functor.map
      (NatTrans.app (V.monoidal.tensorIdIso V.monoidal.tensorUnit.unit P.carrier).hom _) ≫
        𝟙 _) ≫ 𝟙 _ = _
  erw [V.app_mapMulLeft_id, Category.id_comp, Category.comp_id, Category.comp_id]
  rfl

/-- The right unitor of the image gives the isomorphisms of the right unitor. -/
theorem rightUnitObj_id (x : P.carrier) :
    let M := TensorComparison.mapMul (SymBicatId.monoidalId V.monoidal.tensorUnit).χ.hom P
    let U := TensorComparison.mapOne P (SymBicatId.monoidalId V.monoidal.tensorUnit).ι.hom
    (M.functor.mapIso (V.box.mapPure (𝟙 _) U x V.unitObj).symm ≪≫
        appIso (TensorComparison.mapRightUnit (SymBicatId.monoidalId V.monoidal.tensorUnit).χ.hom P (SymBicatId.monoidalId V.monoidal.tensorUnit).δ)
          (V.box.pure x V.unitObj) ≪≫ V.rightPure x).hom =
      (P.mul.functor.mapIso (V.box.mapPure (𝟙 _) P.one x V.unitObj).symm ≪≫
        appIso P.rightUnit (V.box.pure x V.unitObj) ≪≫ V.rightPure x).hom := by
  refine V.rightUnitObj_id_comp P.mul P.one P.rightUnit _ x (Iso.ext ?_)
  change NatTrans.app (TensorComparison.mapMulRight (SymBicatId.monoidalId V.monoidal.tensorUnit).χ.hom P
      (𝟙 V.monoidal.tensorUnit.unit) P.one).hom (V.box.pure x V.unitObj) ≫
    (𝟙 _ ≫ NatTrans.app P.rightUnit.hom _) ≫
    (V.monoidal.tensorUnit.rApp P.carrier).functor.map
      (NatTrans.app (V.monoidal.tensorIdIso P.carrier V.monoidal.tensorUnit.unit).hom _) ≫
        𝟙 _ ≫ 𝟙 _ = _
  erw [V.app_mapMulRight_id, Category.id_comp, Category.comp_id, Category.comp_id]
  rfl

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
