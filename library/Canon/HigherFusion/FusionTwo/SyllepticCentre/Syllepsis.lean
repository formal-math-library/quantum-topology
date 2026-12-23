import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Mate
import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Cancellation
import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Cells

/-!
# The double braiding in a sylleptic monoidal bicategory

A syllepsis trivialises the double braiding of any two objects, naturally and compatibly with the
tensor product. So every object of a sylleptic monoidal bicategory lies in its sylleptic centre.

## Main results

* `Supplements.trivialiseTensor_fullTwistIso`: compatibility with the tensor product.
* `Supplements.commutesWith_fullTwistIso`: naturality in both objects.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Supplements

namespace UnitCentre

section Hexagon

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e f t : B} {p₁ : a ⟶ t} {p₂ : b ⟶ t}
  {p₃ : c ⟶ t} {p₄ : d ⟶ t} {p₅ : e ⟶ t} {p₆ : f ⟶ t}

section Equivalences

variable {x₁ : a ≌ b} {x₂ : b ≌ c} {x₃ : c ≌ d} {y₁ : a ≌ e} {y₂ : e ≌ f} {y₃ : f ≌ d}

/-- The conjugate of a hexagon of equivalences. -/
def mateH (σ : x₁.hom ≫ x₂.hom ≫ x₃.hom ≅ y₁.hom ≫ y₂.hom ≫ y₃.hom) :
    (x₃.inv ≫ x₂.inv) ≫ x₁.inv ⟶ (y₃.inv ≫ y₂.inv) ≫ y₁.inv :=
  (conjugateIsoEquiv ((adj y₁).comp ((adj y₂).comp (adj y₃)))
    ((adj x₁).comp ((adj x₂).comp (adj x₃))) σ).inv

/-- The conjugate of a hexagon of equivalences respects triangles. -/
theorem respects_mateH {φ₁ : x₁.hom ≫ p₂ ≅ p₁} {φ₂ : x₂.hom ≫ p₃ ≅ p₂} {φ₃ : x₃.hom ≫ p₄ ≅ p₃}
    {ψ₁ : y₁.hom ≫ p₅ ≅ p₁} {ψ₂ : y₂.hom ≫ p₆ ≅ p₅} {ψ₃ : y₃.hom ≫ p₄ ≅ p₆}
    {σ : x₁.hom ≫ x₂.hom ≫ x₃.hom ≅ y₁.hom ≫ y₂.hom ≫ y₃.hom}
    (h : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ (triComp ψ₂ ψ₃)) σ.hom) :
    Respects (triComp (triComp (invTri x₃ φ₃) (invTri x₂ φ₂)) (invTri x₁ φ₁))
      (triComp (triComp (invTri y₃ ψ₃) (invTri y₂ ψ₂)) (invTri y₁ ψ₁)) (mateH σ) :=
  Slice.Hom₂.respects (F := (edge (invTri x₃ φ₃) ≫ edge (invTri x₂ φ₂)) ≫ edge (invTri x₁ φ₁))
    (G := (edge (invTri y₃ ψ₃) ≫ edge (invTri y₂ ψ₂)) ≫ edge (invTri y₁ ψ₁))
    (mateH (x₁ := sliceEquiv x₁ φ₁) (x₂ := sliceEquiv x₂ φ₂) (x₃ := sliceEquiv x₃ φ₃)
      (y₁ := sliceEquiv y₁ ψ₁) (y₂ := sliceEquiv y₂ ψ₂) (y₃ := sliceEquiv y₃ ψ₃)
      (Slice.isoMk (F := edge φ₁ ≫ edge φ₂ ≫ edge φ₃) (G := edge ψ₁ ≫ edge ψ₂ ≫ edge ψ₃) σ h))

end Equivalences

variable {x₁ : a ⟶ b} {x₂ x₂' : b ⟶ c} {x₃ : c ⟶ d} {y₁ y₁' : a ⟶ e} {y₂ : e ⟶ f} {y₃ y₃' : f ⟶ d}

/-- The hexagonator that a syllepsis gives, for any cells in a bicategory. -/
def sylHex (σ₂ : x₂ ⟶ x₂') (κ : (x₁ ≫ x₂') ≫ x₃ ⟶ (y₁' ≫ y₂) ≫ y₃') (σ₁ : y₁' ⟶ y₁)
    (σ₃ : y₃' ⟶ y₃) : x₁ ≫ x₂ ≫ x₃ ⟶ y₁ ≫ y₂ ≫ y₃ :=
  𝟙 _ ⊗≫ (x₁ ◁ σ₂) ▷ x₃ ⊗≫ κ ⊗≫ σ₁ ▷ (y₂ ≫ y₃') ⊗≫ (y₁ ≫ y₂) ◁ σ₃ ⊗≫ 𝟙 _

/-- It respects triangles. -/
theorem respects_sylHex {φ₁ : x₁ ≫ p₂ ≅ p₁} {φ₂ : x₂ ≫ p₃ ≅ p₂} {φ₂' : x₂' ≫ p₃ ≅ p₂}
    {φ₃ : x₃ ≫ p₄ ≅ p₃} {ψ₁ : y₁ ≫ p₅ ≅ p₁} {ψ₁' : y₁' ≫ p₅ ≅ p₁} {ψ₂ : y₂ ≫ p₆ ≅ p₅}
    {ψ₃ : y₃ ≫ p₄ ≅ p₆} {ψ₃' : y₃' ≫ p₄ ≅ p₆} {σ₂ : x₂ ⟶ x₂'} (h₂ : Respects φ₂ φ₂' σ₂)
    {κ : (x₁ ≫ x₂') ≫ x₃ ⟶ (y₁' ≫ y₂) ≫ y₃'}
    (hκ : Respects (triComp (triComp φ₁ φ₂') φ₃) (triComp (triComp ψ₁' ψ₂) ψ₃') κ)
    {σ₁ : y₁' ⟶ y₁} (h₁ : Respects ψ₁' ψ₁ σ₁) {σ₃ : y₃' ⟶ y₃} (h₃ : Respects ψ₃' ψ₃ σ₃) :
    Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ (triComp ψ₂ ψ₃)) (sylHex σ₂ κ σ₁ σ₃) :=
  Slice.Hom₂.respects (F := edge φ₁ ≫ edge φ₂ ≫ edge φ₃) (G := edge ψ₁ ≫ edge ψ₂ ≫ edge ψ₃)
    (sylHex (x₂' := edge φ₂') (y₁' := edge ψ₁') (y₃' := edge ψ₃') (Slice.Hom₂.mk σ₂ h₂)
      (Slice.Hom₂.mk κ hκ) (Slice.Hom₂.mk σ₁ h₁) (Slice.Hom₂.mk σ₃ h₃))

/-- An invertible 2-cell respects the triangle at its source that it gives. -/
theorem respects_trans {g h : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} (σ : g ≅ h) (φ : h ≫ q ≅ p) :
    Respects (whiskerRightIso σ q ≪≫ φ) φ σ.hom := by
  simp [Respects]

/-- The counit respects triangles, for another 1-cell in the place of the inverse. -/
theorem respects_trans_counit (E : a ≌ b) {g : b ⟶ a} (σ : g ≅ E.inv) {p : a ⟶ t} {q : b ⟶ t}
    (φ : E.hom ≫ q ≅ p) :
    Respects (triComp (whiskerRightIso σ p ≪≫ invTri E φ) φ) (λ_ q)
      (σ.hom ▷ E.hom ≫ E.counit.hom) :=
  ((respects_trans σ (invTri E φ)).whiskerRight φ).comp (respects_counit E φ)

end Hexagon

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {β : Braiding S}

/-- The braiding of two objects, as an equivalence. -/
abbrev braidE (β : Braiding S) (A B : M) : S.tensorObj A B ≌ S.tensorObj B A where
  hom := β.bApp A B
  inv := β.bInvApp A B
  unit := Equivalence.unitAppIso β (A, B)
  counit := β.bCounitIso A B
  left_triangle := Iso.ext (β.bAdjunction A B).left_triangle

/-- The inverse associator at three objects, as an equivalence. -/
abbrev assocInvE (S : TensorAssociator M) (A B C : M) :
    S.tensorObj A (S.tensorObj B C) ≌ S.tensorObj (S.tensorObj A B) C where
  hom := S.assocInvApp A B C
  inv := S.assocApp A B C
  unit := (S.assocCounitIso A B C).symm
  counit := (S.assocUnitIso A B C).symm
  left_triangle := Iso.ext (S.assocInvAdjunction A B C).left_triangle

/-- The conjugate of the hexagonator `R` is the conjugate of a hexagon of equivalences. -/
theorem hexRConj_inv (H : Hexagonators β) (A B C : M) :
    (H.hexRConj A B C).inv =
      mateH (x₁ := assocE S A B C) (x₂ := braidE β A (S.tensorObj B C)) (x₃ := assocE S B C A)
        (y₁ := tensorRightE S (braidE β A B) C) (y₂ := assocE S B A C)
        (y₃ := tensorLeftE S B (braidE β A C)) (H.hexR A B C) := by
  have h₁ : adj (tensorRightE S (braidE β A B) C) =
      S.tensorAdjunction (β.bAdjunction A B) (Adjunction.id C) :=
    Adjunction.ext (tensorAdjunction_unit_right (braidE β A B) C).symm
      (tensorAdjunction_counit_right (braidE β A B) C).symm
  have h₂ : adj (tensorLeftE S B (braidE β A C)) =
      S.tensorAdjunction (Adjunction.id B) (β.bAdjunction A C) :=
    Adjunction.ext (tensorAdjunction_unit_left B (braidE β A C)).symm
      (tensorAdjunction_counit_left B (braidE β A C)).symm
  unfold mateH
  rw [h₁, h₂]
  rfl

/-- The conjugate of the hexagonator `S` is the conjugate of a hexagon of equivalences. -/
theorem hexSConj_inv (H : Hexagonators β) (A B C : M) :
    (H.hexSConj A B C).inv =
      mateH (x₁ := assocInvE S A B C) (x₂ := braidE β (S.tensorObj A B) C) (x₃ := assocInvE S C A B)
        (y₁ := tensorLeftE S A (braidE β B C)) (y₂ := assocInvE S A C B)
        (y₃ := tensorRightE S (braidE β A C) B) (H.hexS A B C) := by
  have h₁ : adj (tensorRightE S (braidE β A C) B) =
      S.tensorAdjunction (β.bAdjunction A C) (Adjunction.id B) :=
    Adjunction.ext (tensorAdjunction_unit_right (braidE β A C) B).symm
      (tensorAdjunction_counit_right (braidE β A C) B).symm
  have h₂ : adj (tensorLeftE S A (braidE β B C)) =
      S.tensorAdjunction (Adjunction.id A) (β.bAdjunction B C) :=
    Adjunction.ext (tensorAdjunction_unit_left A (braidE β B C)).symm
      (tensorAdjunction_counit_left A (braidE β B C)).symm
  unfold mateH
  rw [h₁, h₂]
  rfl

/-- The image of a counit, for another 1-cell in the place of the inverse. -/
theorem mapCounit_eq {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] (F : B ⥤ᵖ C) {a b : B}
    (E : a ≌ b) {f : b ⟶ a} (σ : f ≅ E.inv) {x : F.obj b ⟶ F.obj b} (i : F.map (𝟙 b) ⟶ x) :
    (F.mapComp f E.hom).inv ≫ F.map₂ (σ.hom ▷ E.hom ≫ E.counit.hom) ≫ i =
      F.map₂ σ.hom ▷ F.map E.hom ≫ (F.mapComp E.inv E.hom).inv ≫ F.map₂ E.counit.hom ≫ i := by
  simp

/-- The counit of an equivalence tensored with an object on the right, for another 1-cell in the
place of the inverse. -/
theorem rightCounit_eq {a b : M} (E : a ≌ b) {f : b ⟶ a} (σ : f ≅ E.inv) (Z : M) :
    (rightComp f E.hom Z).inv ≫ rightMap₂ (σ.hom ▷ E.hom ≫ E.counit.hom) Z ≫
        (S.tensorIdIso b Z).hom =
      (S.tensorHomIso σ (Iso.refl (𝟙 Z))).hom ▷ S.tensorHom E.hom (𝟙 Z) ≫
        (tensorRightE S E Z).counit.hom := by
  refine (mapCounit_eq (tensorRightBy S Z) E σ _).trans (congrArg (fun z => _ ≫ z) ?_)
  show ((S.tensor.mapComp (E.inv ×ₘ 𝟙 Z) (E.hom ×ₘ 𝟙 Z)).inv ≫
    S.tensor.map₂ (𝟙 (E.inv ≫ E.hom) ×ₘ (λ_ (𝟙 Z)).hom)) ≫
      S.tensor.map₂ (E.counit.hom ×ₘ 𝟙 (𝟙 Z)) ≫ (S.tensorIdIso b Z).hom = _
  rw [Category.assoc, ← S.tensor.map₂_comp_assoc]
  refine (congrArg (fun z => _ ≫ S.tensor.map₂ z ≫ _) ?_).trans (Category.assoc _ _ _).symm
  exact Prod.ext (Category.id_comp _) (Category.comp_id _)

/-- The same on the left. -/
theorem leftCounit_eq (Z : M) {a b : M} (E : a ≌ b) {f : b ⟶ a} (σ : f ≅ E.inv) :
    (leftComp Z f E.hom).inv ≫ leftMap₂ Z (σ.hom ▷ E.hom ≫ E.counit.hom) ≫
        (S.tensorIdIso Z b).hom =
      (S.tensorHomIso (Iso.refl (𝟙 Z)) σ).hom ▷ S.tensorHom (𝟙 Z) E.hom ≫
        (tensorLeftE S Z E).counit.hom := by
  refine (mapCounit_eq (tensorLeftBy S Z) E σ _).trans (congrArg (fun z => _ ≫ z) ?_)
  show ((S.tensor.mapComp (𝟙 Z ×ₘ E.inv) (𝟙 Z ×ₘ E.hom)).inv ≫
    S.tensor.map₂ ((ρ_ (𝟙 Z)).hom ×ₘ 𝟙 (E.inv ≫ E.hom))) ≫
      S.tensor.map₂ (𝟙 (𝟙 Z) ×ₘ E.counit.hom) ≫ (S.tensorIdIso Z b).hom = _
  rw [Category.assoc, ← S.tensor.map₂_comp_assoc]
  refine (congrArg (fun z => _ ≫ S.tensor.map₂ z ≫ _) ?_).trans (Category.assoc _ _ _).symm
  exact Prod.ext ((Category.comp_id _).trans unitors_equal.symm) (Category.id_comp _)

end UnitCentre

open UnitCentre

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {β : Braiding S}
  {H : Hexagonators β}

/-- The trivialisation by a syllepsis is compatible with the tensor product. -/
theorem trivialiseTensor_fullTwistIso (σ : Syllepsis β) (hσ : σ.CompatR H) (x y z : M) :
    trivialiseTensor (σ.fullTwistIso x) y z = trivialiseFactors H (σ.fullTwistIso x) y z := by
  obtain ⟨m, hm⟩ := exists_triComp_left (triComp (Iso.refl _) (Iso.refl _))
    (whiskerRightIso (H.hexS y z x).symm (𝟙 _) ≪≫
      triComp (Iso.refl _) (triComp (Iso.refl _) (Iso.refl _)))
  have hS : Respects (triComp (Iso.refl _) (triComp (Iso.refl _) (Iso.refl _)))
      (triComp m (triComp (Iso.refl _) (Iso.refl _))) (H.hexS y z x).hom := by
    rw [hm]
    simp [Respects]
  have h := respects_mateH (x₁ := assocInvE S y z x) (x₂ := braidE β (S.tensorObj y z) x)
    (x₃ := assocInvE S x y z) (y₁ := tensorLeftE S y (braidE β z x)) (y₂ := assocInvE S y x z)
    (y₃ := tensorRightE S (braidE β y x) z) hS
  rw [← hexSConj_inv] at h
  have hR := (hσ x y z).symm.subst (motive := Respects _ _)
    (respects_sylHex (respects_trans (σ.app x (S.tensorObj y z)) _) h
      (respects_trans (S.tensorHomIso (σ.app x y) (Iso.refl (𝟙 z))) _).inverse
      (respects_trans (S.tensorHomIso (Iso.refl (𝟙 y)) (σ.app x z)) _).inverse)
  have h₀ := respects_trans_counit (braidE β (S.tensorObj y z) x) (σ.app x (S.tensorObj y z))
    (q := S.assocInvApp x y z ≫ 𝟙 _) (Iso.refl _)
  have h₁ := (rightCounit_eq (braidE β y x) (σ.app x y) z).symm.subst (motive := Respects _ _)
    (respects_trans_counit (tensorRightE S (braidE β y x) z) _ (q := 𝟙 _) (Iso.refl _))
  have h₂ := (leftCounit_eq y (braidE β z x) (σ.app x z)).symm.subst (motive := Respects _ _)
    (respects_trans_counit (tensorLeftE S y (braidE β z x)) _ m)
  exact cell_eq (isEquivalence_id _)
    (Slice.Hom₂.respects (whole (cell₂₀ h₀)
      (cell₂₀ (respects_counit (assocInvE S x y z) _))))
    (Slice.Hom₂.respects (factors (cell₀₂ (respects_counit (assocInvE S y z x) _).inverse)
      (cell₃₃ hR) (cell₃₃ hS) (cell₂₀ h₂) (cell₂₀ (respects_counit (assocInvE S y x z) _))
      (cell₂₀ h₁)))

/-- The trivialisation by a syllepsis is natural in both objects. -/
theorem commutesWith_fullTwistIso (σ : Syllepsis β) {x x' y y' : M} (f : x ⟶ x') (g : y ⟶ y') :
    CommutesWith (doubleBraiding β) (p := (x, y)) (p' := (x', y')) (σ.fullTwistIso x y)
      (σ.fullTwistIso x' y') (f ×ₘ g) := by
  have h : SquareComm (pasteNat (β.bNat f g) (β.bNat g f)) (idNat (S.tensorHom f g))
      (σ.fullTwistIso x y).hom (σ.fullTwistIso x' y').hom :=
    (SquareComm.whiskerRight (σ.naturality f g) (β.bNat g f)).comp
      (β.counit.hom.as.naturality (g ×ₘ f))
  have e : ((doubleBraiding β).naturality (a := (x, y)) (b := (x', y')) (f ×ₘ g)).hom =
      (pasteNat (β.bNat f g) (β.bNat g f)).hom := by
    simp [doubleBraiding, pasteNat]
    rfl
  unfold CommutesWith
  rw [e]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ (λ_ _).hom) h.symm).trans ?_)
  simp [idNat]
  rfl

end Supplements
