/-
The naturality 2-cell of the Serre automorphisms at an identity.
-/
import Canon.Lemmas.Bicategory.SerreNatComp

/-!
# The naturality 2-cell of the Serre automorphisms at an identity
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two identity squares side by side are the identity square of the composite. -/
theorem sqPaste2_sqId {a b c : B} (x₁ : a ⟶ b) (x₂ : b ⟶ c) :
    FullyDualPair.sqPaste2 (FullyDualPair.sqId x₁) (FullyDualPair.sqId x₂) =
      FullyDualPair.sqId (x₁ ≫ x₂) := by
  ext
  simp only [FullyDualPair.sqPaste2, FullyDualPair.sqId, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- The identity square of an identity, read in the two directions. -/
theorem sqId_symm_id (a : B) :
    𝟙 (𝟙 a) ▷ 𝟙 a ≫ (FullyDualPair.sqId (𝟙 a)).symm.hom =
      (FullyDualPair.sqId (𝟙 a)).hom ≫ 𝟙 a ◁ 𝟙 (𝟙 a) := by
  simp only [FullyDualPair.sqId, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C]

open MonoidalBicategory

/-- The naturality square of a strong transformation at an identity is the identity square, up
to the unit constraints on the legs. -/
theorem StrongTrans.naturality_sqId {F G : B ⥤ᵖ C} (η : StrongTrans F G) (a : B) :
    (F.mapId a).inv ▷ η.app a ≫ (η.naturality (𝟙 a)).hom =
      (FullyDualPair.sqId (η.app a)).hom ≫ η.app a ◁ (G.mapId a).inv := by
  have h := η.naturality_id a
  rw [← cancel_mono (η.app a ◁ (G.mapId a).hom), Category.assoc, h]
  simp [FullyDualPair.sqId]

/-- A pseudofunctor carries identity squares to identity squares, up to its unit constraints on
the legs. -/
theorem mapSq_sqId (F : B ⥤ᵖ C) {a b : B} (x : a ⟶ b) :
    (F.mapId a).inv ▷ F.map x ≫ (F.mapSq (FullyDualPair.sqId x)).hom =
      (FullyDualPair.sqId (F.map x)).hom ≫ F.map x ◁ (F.mapId b).inv := by
  simp only [mapSq, FullyDualPair.sqId, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Category.assoc]
  rw [F.mapComp_id_right_hom, F.mapComp_id_left_inv]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp_assoc,
    Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.id_comp]

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Bicategory.TensorAssociator

open MonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

/-- The tensor pseudofunctor of `S` sends the identity 2-cell of a pair of 1-cells `x` and `y` to
the identity 2-cell of `S.tensorHom x y`. -/
theorem tensor_map₂_id_id {a b c d : M} (x : a ⟶ b) (y : c ⟶ d) :
    S.tensor.map₂ (𝟙 x ×ₘ 𝟙 y) = 𝟙 (S.tensorHom x y) :=
  S.tensor.map₂_id (x ×ₘ y)

/-- The tensor of two identity squares is the identity square, up to the unit constraints of
the tensor on the legs. -/
theorem tensorNat_sqId {a b c d : M} (x : a ⟶ b) (y : c ⟶ d) :
    (S.tensorIdIso a c).inv ▷ S.tensorHom x y ≫
        (S.tensorNat (FullyDualPair.sqId x) (FullyDualPair.sqId y)).hom =
      (FullyDualPair.sqId (S.tensorHom x y)).hom ≫ S.tensorHom x y ◁ (S.tensorIdIso b d).inv :=
  S.tensor.mapSq_sqId (x ×ₘ y)

end CategoryTheory.Bicategory.TensorAssociator

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)


/-- The naturality square of the inverse right unitor at an identity. -/
theorem rInvNat_id (X : B) :
    𝟙 (𝟙 X) ▷ M.tensorUnit.rInvApp X ≫ (M.rInvNat (𝟙 X)).hom =
      (FullyDualPair.sqId (M.tensorUnit.rInvApp X)).hom ≫
        M.tensorUnit.rInvApp X ◁ (M.tensorIdIso X M.tensorUnit.unit).inv := by
  have e := M.tensorUnit.rightUnitor.inv.naturality_sqId X
  have e' : (((Prod.sectL B M.tensorUnit.unit).toPseudofunctor.comp M.tensor).mapId X).inv =
      (M.tensorIdIso X M.tensorUnit.unit).inv := by
    refine Eq.trans (b := (M.tensorIdIso X M.tensorUnit.unit).inv ≫
      M.tensor.map₂ (𝟙 ((Prod.sectL B M.tensorUnit.unit).map (𝟙 X)))) rfl ?_
    exact (whisker_eq _ (M.tensor.map₂_id _)).trans (Category.comp_id _)
  rw [e'] at e
  exact e

/-- The naturality square of the right unitor at an identity. -/
theorem rNat_id (X : B) :
    (M.tensorIdIso X M.tensorUnit.unit).inv ▷ M.tensorUnit.rApp X ≫ (M.tensorUnit.rNat (𝟙 X)).hom =
      (FullyDualPair.sqId (M.tensorUnit.rApp X)).hom ≫ M.tensorUnit.rApp X ◁ 𝟙 (𝟙 X) := by
  have e := M.tensorUnit.rightUnitor.hom.naturality_sqId X
  have e' : (((Prod.sectL B M.tensorUnit.unit).toPseudofunctor.comp M.tensor).mapId X).inv =
      (M.tensorIdIso X M.tensorUnit.unit).inv := by
    refine Eq.trans (b := (M.tensorIdIso X M.tensorUnit.unit).inv ≫
      M.tensor.map₂ (𝟙 ((Prod.sectL B M.tensorUnit.unit).map (𝟙 X)))) rfl ?_
    exact (whisker_eq _ (M.tensor.map₂_id _)).trans (Category.comp_id _)
  rw [e'] at e
  exact e

/-- The unit constraint of `A ⊗ (B ⊗ C)` through the unit constraints of the tensor. -/
theorem tensorRightAssoc_mapId_inv (X Y Z : B) :
    ((tensorRightAssoc M.tensor).mapId ((X, Y), Z)).inv =
      (M.tensorIdIso X (M.tensorObj Y Z)).inv ≫
        M.tensor.map₂ (𝟙 (𝟙 X) ×ₘ (M.tensorIdIso Y Z).inv) := by
  refine Eq.trans (b := ((M.tensorIdIso X (M.tensorObj Y Z)).inv ≫
        M.tensor.map₂ (𝟙 (𝟙 X) ×ₘ (M.tensorIdIso Y Z).inv)) ≫
      (((Pseudofunctor.id B).prod M.tensor).comp M.tensor).map₂
        (𝟙 ((Prod.reassoc B B B).map (𝟙 ((X, Y), Z))))) rfl ?_
  rw [PrelaxFunctor.map₂_id]
  exact Category.comp_id _

/-- The naturality square of the associator at identities. -/
theorem assocNat_id (X Y Z : B) :
    ((M.tensorIdIso (M.tensorObj X Y) Z).inv ≫
          M.tensor.map₂ ((M.tensorIdIso X Y).inv ×ₘ 𝟙 (𝟙 Z))) ▷ M.assocApp X Y Z ≫
        (M.assocNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom =
      (FullyDualPair.sqId (M.assocApp X Y Z)).hom ≫
        M.assocApp X Y Z ◁ ((M.tensorIdIso X (M.tensorObj Y Z)).inv ≫
          M.tensor.map₂ (𝟙 (𝟙 X) ×ₘ (M.tensorIdIso Y Z).inv)) := by
  have e := M.associator.hom.naturality_sqId ((X, Y), Z)
  rw [M.tensorRightAssoc_mapId_inv] at e
  exact e

/-- The naturality square of the inverse associator at identities. -/
theorem assocInvNat_id (X Y Z : B) :
    ((M.tensorIdIso X (M.tensorObj Y Z)).inv ≫
          M.tensor.map₂ (𝟙 (𝟙 X) ×ₘ (M.tensorIdIso Y Z).inv)) ▷ M.assocInvApp X Y Z ≫
        (M.assocInvNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom =
      (FullyDualPair.sqId (M.assocInvApp X Y Z)).hom ≫
        M.assocInvApp X Y Z ◁ ((M.tensorIdIso (M.tensorObj X Y) Z).inv ≫
          M.tensor.map₂ ((M.tensorIdIso X Y).inv ×ₘ 𝟙 (𝟙 Z))) := by
  have e := M.associator.inv.naturality_sqId ((X, Y), Z)
  rw [M.tensorRightAssoc_mapId_inv] at e
  exact e

end CategoryTheory.Bicategory.MonoidalBicategory

namespace CategoryTheory.Bicategory.Braiding

open MonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (β : Braiding S)

/-- The naturality square of the braiding at identities. -/
theorem bNat_id (A B : M) :
    (S.tensorIdIso A B).inv ▷ β.bApp A B ≫ (β.bNat (𝟙 A) (𝟙 B)).hom =
      (FullyDualPair.sqId (β.bApp A B)).hom ≫ β.bApp A B ◁ (S.tensorIdIso B A).inv := by
  have e := β.hom.naturality_sqId (A, B)
  have e' : (((Prod.swap M M).toPseudofunctor.comp S.tensor).mapId (A, B)).inv =
      (S.tensorIdIso B A).inv := by
    refine Eq.trans (b := (S.tensorIdIso B A).inv ≫
        S.tensor.map₂ (𝟙 ((Prod.swap M M).map (𝟙 (A, B))))) rfl ?_
    exact (whisker_eq _ (S.tensor.map₂_id _)).trans (Category.comp_id _)
  rw [e'] at e
  exact e

end CategoryTheory.Bicategory.Braiding

namespace CategoryTheory.Bicategory.SymMonBicat.AdjointDualPair.TransportAlong

open MonoidalBicategory

variable {C : SymMonBicat.{w, v, u}} (D : C.AdjointDualPair)

/-- The comparison of the evaluations of the identity transport. -/
def idEvIso :
    D.pair.ev ≅ C.monoidal.tensorHom (𝟙 D.pair.left) (𝟙 D.pair.right) ≫ D.pair.ev :=
  (λ_ D.pair.ev).symm ≪≫
    whiskerRightIso (C.monoidal.tensorIdIso D.pair.left D.pair.right).symm D.pair.ev

/-- The comparison of the right adjoints of the identity transport. -/
def idEvRIso :
    D.evR ≫ C.monoidal.tensorHom (𝟙 D.pair.left) (𝟙 D.pair.right) ≅ D.evR :=
  whiskerLeftIso D.evR (C.monoidal.tensorIdIso D.pair.left D.pair.right) ≪≫ ρ_ D.evR

/-- The comparison `idEvRIso D` of the right adjoints is, up to unitors, the mate of the inverse of
the comparison `idEvIso D` of the evaluations. -/
theorem id_mate :
    (idEvRIso D).hom ≫ (λ_ D.evR).inv =
      mateEquiv D.adj D.adj ((idEvIso D).inv ≫ (ρ_ D.pair.ev).inv) := by
  have e : (idEvIso D).inv ≫ (ρ_ D.pair.ev).inv =
      (C.monoidal.tensorIdIso D.pair.left D.pair.right).hom ▷ D.pair.ev ≫
        ((λ_ D.pair.ev).hom ≫ (ρ_ D.pair.ev).inv) ≫
        D.pair.ev ◁ 𝟙 (𝟙 C.monoidal.tensorUnit.unit) := by
    simp [idEvIso]
  rw [e, mateEquiv_whisker, mateEquiv_leftUnitor_hom_rightUnitor_inv]
  simp [idEvRIso]

/-- The identity transport of duality data: the identity 1-cell between the duals, with the
unit constraint of the tensor as comparison 2-cells. -/
abbrev id : D.TransportAlong D (𝟙 D.pair.left) :=
  ⟨𝟙 D.pair.right, idEvIso D, idEvRIso D, id_mate D⟩

/-- The square of the right adjoints of the identity transport is the identity square. -/
theorem id_evRSq :
    𝟙 (𝟙 C.monoidal.tensorUnit.unit) ▷ D.evR ≫ (id D).evRSq.hom =
      (FullyDualPair.sqId D.evR).hom ≫
        D.evR ◁ (C.monoidal.tensorIdIso D.pair.left D.pair.right).inv := by
  show _ ≫ (λ_ D.evR ≪≫ (idEvRIso D).symm).hom = _
  simp [idEvRIso, FullyDualPair.sqId]

/-- The square of the evaluations of the identity transport is the identity square. -/
theorem id_evSq :
    (C.monoidal.tensorIdIso D.pair.left D.pair.right).inv ▷ D.pair.ev ≫ (id D).evSq.hom =
      (FullyDualPair.sqId D.pair.ev).hom ≫ D.pair.ev ◁ 𝟙 (𝟙 C.monoidal.tensorUnit.unit) := by
  show _ ≫ ((idEvIso D).symm ≪≫ (ρ_ D.pair.ev).symm).hom = _
  simp [idEvIso, FullyDualPair.sqId]

/-- The second of the seven squares of `serreNaturality` for the identity transport. -/
theorem id_sq₂ :
    (C.monoidal.tensorIdIso D.pair.left C.monoidal.tensorUnit.unit).inv ▷
          C.monoidal.tensorHom (𝟙 D.pair.left) D.evR ≫
        (C.monoidal.tensorNat (FullyDualPair.sqId (𝟙 D.pair.left)).symm (id D).evRSq).hom =
      (FullyDualPair.sqId (C.monoidal.tensorHom (𝟙 D.pair.left) D.evR)).hom ≫
        C.monoidal.tensorHom (𝟙 D.pair.left) D.evR ◁
          ((C.monoidal.tensorIdIso D.pair.left
              (C.monoidal.tensorObj D.pair.left D.pair.right)).inv ≫
            C.monoidal.tensor.map₂ (𝟙 (𝟙 D.pair.left) ×ₘ
              (C.monoidal.tensorIdIso D.pair.left D.pair.right).inv)) := by
  have h := C.monoidal.tensorNat_legs (sqId_symm_id D.pair.left) (id_evRSq D)
  have h' := C.monoidal.tensorNat_sqId (𝟙 D.pair.left) D.evR
  rw [C.monoidal.tensor_map₂_id_id, id_whiskerRight, Category.id_comp] at h
  rw [h, ← Category.assoc, h', Category.assoc, ← whiskerLeft_comp]

/-- The fourth of the seven squares of `serreNaturality` for the identity transport. -/
theorem id_sq₄ :
    ((C.monoidal.tensorIdIso (C.monoidal.tensorObj D.pair.left D.pair.left) D.pair.right).inv ≫
          C.monoidal.tensor.map₂ ((C.monoidal.tensorIdIso D.pair.left D.pair.left).inv ×ₘ
            𝟙 (𝟙 D.pair.right))) ▷
          C.monoidal.tensorHom (C.symmetric.braiding.bApp D.pair.left D.pair.left)
            (𝟙 D.pair.right) ≫
        (C.monoidal.tensorNat (C.symmetric.braiding.bNat (𝟙 D.pair.left) (𝟙 D.pair.left))
          (FullyDualPair.sqId (𝟙 D.pair.right)).symm).hom =
      (FullyDualPair.sqId (C.monoidal.tensorHom
          (C.symmetric.braiding.bApp D.pair.left D.pair.left) (𝟙 D.pair.right))).hom ≫
        C.monoidal.tensorHom (C.symmetric.braiding.bApp D.pair.left D.pair.left)
            (𝟙 D.pair.right) ◁
          ((C.monoidal.tensorIdIso (C.monoidal.tensorObj D.pair.left D.pair.left)
              D.pair.right).inv ≫
            C.monoidal.tensor.map₂ ((C.monoidal.tensorIdIso D.pair.left D.pair.left).inv ×ₘ
              𝟙 (𝟙 D.pair.right))) := by
  rw [comp_whiskerRight, Category.assoc,
    C.monoidal.tensorNat_legs (C.symmetric.braiding.bNat_id D.pair.left D.pair.left)
      (sqId_symm_id D.pair.right), ← Category.assoc,
    C.monoidal.tensorNat_sqId, Category.assoc, ← whiskerLeft_comp]

/-- The sixth of the seven squares of `serreNaturality` for the identity transport. -/
theorem id_sq₆ :
    ((C.monoidal.tensorIdIso D.pair.left
            (C.monoidal.tensorObj D.pair.left D.pair.right)).inv ≫
          C.monoidal.tensor.map₂ (𝟙 (𝟙 D.pair.left) ×ₘ
            (C.monoidal.tensorIdIso D.pair.left D.pair.right).inv)) ▷
          C.monoidal.tensorHom (𝟙 D.pair.left) D.pair.ev ≫
        (C.monoidal.tensorNat (FullyDualPair.sqId (𝟙 D.pair.left)).symm (id D).evSq).hom =
      (FullyDualPair.sqId (C.monoidal.tensorHom (𝟙 D.pair.left) D.pair.ev)).hom ≫
        C.monoidal.tensorHom (𝟙 D.pair.left) D.pair.ev ◁
          (C.monoidal.tensorIdIso D.pair.left C.monoidal.tensorUnit.unit).inv := by
  have h := C.monoidal.tensorNat_legs (sqId_symm_id D.pair.left) (id_evSq D)
  rw [C.monoidal.tensor_map₂_id_id, whiskerLeft_id, Category.comp_id] at h
  rw [comp_whiskerRight, Category.assoc, h, C.monoidal.tensorNat_sqId]

/-- The naturality 2-cell of the Serre automorphism for the identity transport is the identity
square of the Serre automorphism: `s_1 = 1` up to the unitors. -/
theorem serreNaturality_id : (id D).serreNaturality = FullyDualPair.sqId D.serre := by
  refine (sqPaste7_eq_of_legs (C.monoidal.rInvNat_id _) (id_sq₂ D)
    (C.monoidal.assocInvNat_id _ _ _) (id_sq₄ D) (C.monoidal.assocNat_id _ _ _) (id_sq₆ D)
    (C.monoidal.rNat_id _)).trans ?_
  simp only [sqPaste5_eq, sqPaste2_sqId]
  rfl

/-- The identity 1-cell respects every trivialisation of the Serre automorphism, for the
identity transport. -/
theorem serreNaturality_id_triv (t : D.serre ≅ 𝟙 D.pair.left) :
    𝟙 D.pair.left ◁ t.hom ≫ (ρ_ (𝟙 D.pair.left)).hom =
      (id D).serreNaturality.hom ≫ t.hom ▷ 𝟙 D.pair.left ≫ (λ_ (𝟙 D.pair.left)).hom := by
  rw [serreNaturality_id]
  simp only [FullyDualPair.sqId, Iso.trans_hom, Iso.symm_hom]
  bicategory

end CategoryTheory.Bicategory.SymMonBicat.AdjointDualPair.TransportAlong
