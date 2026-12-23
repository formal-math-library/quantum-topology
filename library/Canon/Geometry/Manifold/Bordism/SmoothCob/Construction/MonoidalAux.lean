import Canon.Geometry.Manifold.Bordism.SmoothCob.Construction.Sum
import Canon.Geometry.Manifold.Bordism.SmoothCob.Construction.Cylinder
import Mathlib.CategoryTheory.Monoidal.Category

open Set Topology CategoryTheory Module Manifold ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace SmoothCob

namespace SumObject

open EmptyBordism

variable {n : ℕ}

local notation "ℰ" => SmoothCob.smoothEmbeddingCompDiffeo _

/-- The associativity diffeomorphism `(X ⊔ Y) ⊔ Z ≅ X ⊔ (Y ⊔ Z)`, orientation-preserving. -/
def assocDiffeo (X Y Z : SmoothCob.{u} n) :
    OrientedDiffeo (sumObj (sumObj X Y) Z).toManifold (sumObj X (sumObj Y Z)).toManifold where
  toDiffeo := Diffeomorph.sumAssoc (𝓡 n) X.toManifold ∞ Y.toManifold Z.toManifold
  isPreservedBy := SumOrientation.isPreservedBy_sumAssoc _ _ _
  isPreservedBy_symm := SumOrientation.isPreservedBy_sumAssoc_symm _ _ _

/-- The swap `X ⊔ Y ≅ Y ⊔ X`, orientation-preserving. -/
def commDiffeo (X Y : SmoothCob.{u} n) :
    OrientedDiffeo (sumObj X Y).toManifold (sumObj Y X).toManifold where
  toDiffeo := Diffeomorph.sumComm (𝓡 n) X.toManifold ∞ Y.toManifold
  isPreservedBy := SumOrientation.isPreservedBy_swap _ _
  isPreservedBy_symm := SumOrientation.isPreservedBy_swap _ _

/-- `X ⊔ ∅ ≅ X`, orientation-preserving. -/
def rightUnitDiffeo (X : SmoothCob.{u} n) :
    OrientedDiffeo (sumObj X (emptyObj n)).toManifold X.toManifold :=
  haveI : IsEmpty (emptyObj.{u} n).toManifold := isEmpty_empty.{u} n
  { toDiffeo := Diffeomorph.sumEmpty (𝓡 n) X.toManifold ∞ (M' := (emptyObj.{u} n).toManifold)
    isPreservedBy := SumOrientation.isPreservedBy_sumElim (g := isEmptyElim) contMDiff_id
      (fun x => isEmptyElim x) (SumOrientation.isPreservedBy_id _)
      (SumOrientation.isPreservedBy_of_isEmpty _ _ _)
    isPreservedBy_symm := SumOrientation.isPreservedBy_inl _ _ }

/-- `∅ ⊔ X ≅ X`, orientation-preserving. -/
def leftUnitDiffeo (X : SmoothCob.{u} n) :
    OrientedDiffeo (sumObj (emptyObj n) X).toManifold X.toManifold :=
  (commDiffeo _ _).trans (rightUnitDiffeo X)

/-- `⊔` commutes with re-parametrisation. -/
theorem tensorClass_reparClass {Y₀ Y₁ Y₀' Y₁' Z₀ Z₁ Z₀' Z₁' : SmoothCob.{u} n}
    (g₀ : OrientedDiffeo Z₀.toManifold Y₀.toManifold)
    (g₁ : OrientedDiffeo Z₁.toManifold Y₁.toManifold)
    (g₀' : OrientedDiffeo Z₀'.toManifold Y₀'.toManifold)
    (g₁' : OrientedDiffeo Z₁'.toManifold Y₁'.toManifold) (a : Y₀ ⟶ Y₁) (a' : Y₀' ⟶ Y₁') :
    tensorClass (reparClass ℰ g₀ g₁ a) (reparClass ℰ g₀' g₁' a') =
      reparClass ℰ (X₀' := sumObj Z₀ Z₀') (X₁' := sumObj Z₁ Z₁') (sumCongr g₀ g₀')
        (sumCongr g₁ g₁') (tensorClass a a') := by
  obtain ⟨W, rfl⟩ := Quot.exists_rep a
  obtain ⟨W', rfl⟩ := Quot.exists_rep a'
  refine Quot.sound ⟨Diffeomorph.refl _ _ _, SmoothCob.isPreservedBy_id _, ?_, ?_⟩ <;>
    funext x <;> rcases x with x | x <;> rfl

/-- Associativity of `⊔` on classes, up to re-parametrisation by the associativity maps. -/
theorem reparClass_tensorClass_assoc {X₀ X₁ Y₀ Y₁ Z₀ Z₁ : SmoothCob.{u} n}
    (a : X₀ ⟶ X₁) (b : Y₀ ⟶ Y₁) (c : Z₀ ⟶ Z₁) :
    reparClass ℰ (assocDiffeo X₀ Y₀ Z₀).symm (assocDiffeo X₁ Y₁ Z₁).symm
      (tensorClass (tensorClass a b) c) = tensorClass a (tensorClass b c) := by
  obtain ⟨W, rfl⟩ := Quot.exists_rep a
  obtain ⟨W', rfl⟩ := Quot.exists_rep b
  obtain ⟨W'', rfl⟩ := Quot.exists_rep c
  refine Quot.sound ⟨Diffeomorph.sumAssoc (𝓑 n) W.W ∞ W'.W W''.W,
    SumOrientation.isPreservedBy_sumAssoc _ _ _, ?_, ?_⟩ <;>
    funext x <;> rcases x with x | x | x <;> rfl

/-- The identity of the empty object is the class of an empty cobordism. -/
theorem exists_isEmpty_id :
    ∃ U : Cobordism (empty.{u} n) (empty n), IsEmpty U.W ∧
      (U.toClass : emptyObj n ⟶ emptyObj n) = 𝟙 (emptyObj n) := by
  obtain ⟨U, ⟨F, -, -⟩, hU⟩ := idIsCylinder (emptyObj.{u} n)
  exact ⟨U, ⟨fun w => (isEmpty_empty.{u} n).false (F.symm w).1⟩, hU⟩

/-- `𝟙_∅ ⊗ a` re-parametrised by the left unit maps is `a`. -/
theorem reparClass_tensorClass_id_left {X Y : SmoothCob.{u} n} (a : X ⟶ Y) :
    reparClass ℰ (leftUnitDiffeo X).symm (leftUnitDiffeo Y).symm
      (tensorClass (𝟙 (emptyObj n)) a) = a := by
  obtain ⟨U, hUe, hU⟩ := exists_isEmpty_id (n := n)
  rw [← hU]
  obtain ⟨W, rfl⟩ := Quot.exists_rep a
  refine Quot.sound ⟨(Diffeomorph.sumComm (𝓑 n) U.W ∞ W.W).trans
    (Diffeomorph.sumEmpty (𝓑 n) W.W ∞), ?_, ?_, ?_⟩
  · convert SumOrientation.isPreservedBy_sumElim (f := (isEmptyElim : U.W → W.W)) (g := id)
      (fun x => isEmptyElim x) contMDiff_id (SumOrientation.isPreservedBy_of_isEmpty U.orientation
      W.orientation _) (SumOrientation.isPreservedBy_id W.orientation) using 1
    all_goals try rfl
    refine heq_of_eq (funext fun x => ?_); rcases x with x | x
    · exact isEmptyElim x
    · rfl
  · funext x; rfl
  · funext x; rfl

/-- `a ⊗ 𝟙_∅` re-parametrised by the right unit maps is `a`. -/
theorem reparClass_tensorClass_id_right {X Y : SmoothCob.{u} n} (a : X ⟶ Y) :
    reparClass ℰ (rightUnitDiffeo X).symm (rightUnitDiffeo Y).symm
      (tensorClass a (𝟙 (emptyObj n))) = a := by
  obtain ⟨U, hUe, hU⟩ := exists_isEmpty_id (n := n)
  rw [← hU]
  obtain ⟨W, rfl⟩ := Quot.exists_rep a
  refine Quot.sound ⟨Diffeomorph.sumEmpty (𝓑 n) W.W ∞ (M' := U.W), ?_, ?_, ?_⟩
  · exact SumOrientation.isPreservedBy_sumElim (g := isEmptyElim) contMDiff_id
      (fun x => isEmptyElim x) (SumOrientation.isPreservedBy_id _)
      (SumOrientation.isPreservedBy_of_isEmpty _ _ _)
  · funext x; rfl
  · funext x; rfl

/-- The distributivity diffeomorphism `(Y ⊕ Y') × [0, 1] ≅ Y × [0, 1] ⊕ Y' × [0, 1]`. -/
def prodDistrib (Y Y' : ClosedOrientedManifold.{u} n) :
    Diffeomorph (𝓑 n) (𝓑 n) ((Y ⊕ Y') × unitInterval) (Y × unitInterval ⊕ Y' × unitInterval) ∞
    where
  toEquiv := Equiv.sumProdDistrib Y Y' unitInterval
  contMDiff_toFun := by
    rintro ⟨y | y, t⟩
    · have hs : ContMDiff (𝓑 n) (𝓑 n) ∞ (fun p : (Y ⊕ Y') × unitInterval =>
          (Sum.inl (Sum.elim id (fun _ => y) p.1, p.2) : Y × unitInterval ⊕ Y' × unitInterval)) :=
        ContMDiff.inl.comp ((ContMDiff.sumElim contMDiff_id contMDiff_const).prodMap contMDiff_id)
      refine (hs (Sum.inl y, t)).congr_of_eventuallyEq ?_
      have ho : IsOpen {p : (Y ⊕ Y') × unitInterval | p.1 ∈ range Sum.inl} :=
        (isOpen_range_inl).preimage continuous_fst
      filter_upwards [ho.mem_nhds ⟨y, rfl⟩] with p hp
      obtain ⟨z, hz⟩ := hp
      obtain ⟨p1, p2⟩ := p
      simp only at hz
      subst hz
      rfl
    · have hs : ContMDiff (𝓑 n) (𝓑 n) ∞ (fun p : (Y ⊕ Y') × unitInterval =>
          (Sum.inr (Sum.elim (fun _ => y) id p.1, p.2) : Y × unitInterval ⊕ Y' × unitInterval)) :=
        ContMDiff.inr.comp ((ContMDiff.sumElim contMDiff_const contMDiff_id).prodMap contMDiff_id)
      refine (hs (Sum.inr y, t)).congr_of_eventuallyEq ?_
      have ho : IsOpen {p : (Y ⊕ Y') × unitInterval | p.1 ∈ range Sum.inr} :=
        (isOpen_range_inr).preimage continuous_fst
      filter_upwards [ho.mem_nhds ⟨y, rfl⟩] with p hp
      obtain ⟨z, hz⟩ := hp
      obtain ⟨p1, p2⟩ := p
      simp only at hz
      subst hz
      rfl
  contMDiff_invFun := ContMDiff.sumElim (ContMDiff.inl.prodMap contMDiff_id)
    (ContMDiff.inr.prodMap contMDiff_id)

/-- A sum of mapping cylinders of `φ`, `φ'` is a mapping cylinder of `Sum.map φ φ'`. -/
theorem isMappingCylinderFun_cobordismSum {Y₀ Y₁ Y₀' Y₁' : ClosedOrientedManifold.{u} n}
    {V : Cobordism Y₀ Y₁} {V' : Cobordism Y₀' Y₁'} {φ : Y₀ → Y₁} {φ' : Y₀' → Y₁'}
    (h : V.IsMappingCylinderFun φ) (h' : V'.IsMappingCylinderFun φ') :
    (cobordismSum V V').IsMappingCylinderFun (Sum.map φ φ') := by
  obtain ⟨F, h0, h1⟩ := h
  obtain ⟨F', h0', h1'⟩ := h'
  refine ⟨(prodDistrib Y₀ Y₀').trans (Diffeomorph.sumCongr F F'), ?_, ?_⟩
  · rintro (y | y)
    · exact congrArg Sum.inl (h0 y)
    · exact congrArg Sum.inr (h0' y)
  · rintro (y | y)
    · exact congrArg Sum.inl (h1 y)
    · exact congrArg Sum.inr (h1' y)

/-- `𝟙 ⊗ 𝟙 = 𝟙`: the disjoint union of two identity classes is the identity class. -/
theorem tensorIdEq (Y Y' : SmoothCob.{u} n) :
    tensorClass (𝟙 Y) (𝟙 Y') = 𝟙 (sumObj Y Y') := by
  obtain ⟨U, hU₁, hU₂⟩ := idIsCylinder Y
  obtain ⟨U', hU₁', hU₂'⟩ := idIsCylinder Y'
  obtain ⟨V, hV₁, hV₂⟩ := idIsCylinder (sumObj Y Y')
  rw [← hU₂, ← hU₂', ← hV₂]
  have h := isMappingCylinderFun_cobordismSum hU₁ hU₁'
  rw [Sum.map_id_id] at h
  exact Quot.sound (cylinderUnique _ _ _ Function.surjective_id h hV₁)

/-- `[U_ψ] ⊗ [U_χ] = [U_{ψ ⊕ χ}]`. -/
theorem tensorClass_cylClass {Y₀ Y₀' Z₀ Z₀' : SmoothCob.{u} n}
    (ψ : OrientedDiffeo Y₀'.toManifold Y₀.toManifold)
    (χ : OrientedDiffeo Z₀'.toManifold Z₀.toManifold) :
    tensorClass (cylClass ℰ ψ) (cylClass ℰ χ) =
      cylClass ℰ (X₀ := sumObj Y₀ Z₀) (X₀' := sumObj Y₀' Z₀') (sumCongr ψ χ) := by
  erw [cylClass, cylClass, tensorClass_reparClass, tensorIdEq, cylClass]
  exact reparClass_congr (fun x => by rcases x with x | x <;> rfl) (fun _ => rfl) _

/-- `[U_ψ] ⊗ 𝟙 = [U_{ψ ⊕ 1}]`. -/
theorem tensorClass_cylClass_id {Y₀ Y₀' : SmoothCob.{u} n}
    (ψ : OrientedDiffeo Y₀'.toManifold Y₀.toManifold) (Z : SmoothCob.{u} n) :
    tensorClass (cylClass ℰ ψ) (𝟙 Z) =
      cylClass ℰ (X₀ := sumObj Y₀ Z) (X₀' := sumObj Y₀' Z) (sumCongr ψ (.refl Z.toManifold)) := by
  rw [← tensorClass_cylClass, cylClass_refl]

/-- `𝟙 ⊗ [U_ψ] = [U_{1 ⊕ ψ}]`. -/
theorem id_tensorClass_cylClass {Y₀ Y₀' : SmoothCob.{u} n} (Z : SmoothCob.{u} n)
    (ψ : OrientedDiffeo Y₀'.toManifold Y₀.toManifold) :
    tensorClass (𝟙 Z) (cylClass ℰ ψ) =
      cylClass ℰ (X₀ := sumObj Z Y₀) (X₀' := sumObj Z Y₀') (sumCongr (.refl Z.toManifold) ψ) := by
  rw [← tensorClass_cylClass, cylClass_refl]

/-- The cylinder isomorphism `[U_ψ] : Y₀ ≅ Y₀'` of an oriented diffeomorphism `ψ : Y₀' ≅ Y₀`. -/
def cylIso {Y₀ Y₀' : SmoothCob.{u} n} (ψ : OrientedDiffeo Y₀'.toManifold Y₀.toManifold) :
    Y₀ ≅ Y₀' where
  hom := cylClass ℰ ψ
  inv := cylClass ℰ ψ.symm
  hom_inv_id := cylClass_comp_cylClass_symm ψ
  inv_hom_id := by
    rw [cylClass_comp_cylClass, ← cylClass_refl (hE := ℰ)]
    exact reparClass_congr (fun _ => rfl) (fun y => ψ.toDiffeo.symm_apply_apply y) _

/-- Naturality of the associator. -/
theorem assoc_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : SmoothCob.{u} n} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    tensorClass (tensorClass f₁ f₂) f₃ ≫ cylClass ℰ (assocDiffeo Y₁ Y₂ Y₃).symm =
      cylClass ℰ (assocDiffeo X₁ X₂ X₃).symm ≫ tensorClass f₁ (tensorClass f₂ f₃) := by
  rw [← reparClass_tensorClass_assoc f₁ f₂ f₃, cylClass_comp_reparClass]

/-- Naturality of the left unitor. -/
theorem leftUnit_naturality {X Y : SmoothCob.{u} n} (f : X ⟶ Y) :
    tensorClass (𝟙 (emptyObj n)) f ≫ cylClass ℰ (leftUnitDiffeo Y).symm =
      cylClass ℰ (leftUnitDiffeo X).symm ≫ f := by
  conv_rhs => rw [← reparClass_tensorClass_id_left f]
  rw [cylClass_comp_reparClass]

/-- Naturality of the right unitor. -/
theorem rightUnit_naturality {X Y : SmoothCob.{u} n} (f : X ⟶ Y) :
    tensorClass f (𝟙 (emptyObj n)) ≫ cylClass ℰ (rightUnitDiffeo Y).symm =
      cylClass ℰ (rightUnitDiffeo X).symm ≫ f := by
  conv_rhs => rw [← reparClass_tensorClass_id_right f]
  rw [cylClass_comp_reparClass]

/-- The pentagon identity for the cylinder associators. -/
theorem pentagon_cyl (W X Y Z : SmoothCob.{u} n) :
    tensorClass (cylClass ℰ (assocDiffeo W X Y).symm) (𝟙 Z) ≫
        cylClass ℰ (assocDiffeo W (sumObj X Y) Z).symm ≫
          tensorClass (𝟙 W) (cylClass ℰ (assocDiffeo X Y Z).symm) =
      cylClass ℰ (assocDiffeo (sumObj W X) Y Z).symm ≫
        cylClass ℰ (assocDiffeo W X (sumObj Y Z)).symm := by
  rw [tensorClass_cylClass_id, id_tensorClass_cylClass, cylClass_comp_cylClass,
    cylClass_comp_cylClass, cylClass_comp_cylClass]
  exact reparClass_congr (fun _ => rfl) (fun x => by rcases x with x | x | x | x <;> rfl) _

/-- The triangle identity for the cylinder associator and unitors. -/
theorem triangle_cyl (X Y : SmoothCob.{u} n) :
    cylClass ℰ (assocDiffeo X (emptyObj n) Y).symm ≫
        tensorClass (𝟙 X) (cylClass ℰ (leftUnitDiffeo Y).symm) =
      tensorClass (cylClass ℰ (rightUnitDiffeo X).symm) (𝟙 Y) := by
  rw [tensorClass_cylClass_id, id_tensorClass_cylClass, cylClass_comp_cylClass]
  exact reparClass_congr (fun _ => rfl) (fun x => by rcases x with x | x <;> rfl) _

/-- The data `(⊔, ∅, [U_assoc], [U_unit])` of the disjoint-union monoidal structure on
`SmoothCob n`: `⊗` is `sumObj` on objects and `tensorClass` on morphisms, whiskering is `⊗` with
an identity, the unit is the empty manifold, and the associator and unitors are the cylinder
isomorphisms of the canonical diffeomorphisms. -/
@[instance_reducible]
def monoidalStruct : MonoidalCategoryStruct (SmoothCob.{u} n) where
  tensorObj := sumObj
  whiskerLeft := fun X _ _ f => tensorClass (𝟙 X) f
  whiskerRight := fun f Y => tensorClass f (𝟙 Y)
  tensorHom := fun f g => tensorClass f g
  tensorUnit := emptyObj n
  associator := fun X Y Z => cylIso (assocDiffeo X Y Z).symm
  leftUnitor := fun X => cylIso (leftUnitDiffeo X).symm
  rightUnitor := fun X => cylIso (rightUnitDiffeo X).symm

end SumObject

end SmoothCob
