import Canon.Lemmas.Bicategory.EndFunctorIso
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.Bicategory.WhiskerEquivalence

/-!
# Conjugates as squares

Let `e` be an adjoint equivalence. Isomorphisms between the conjugate of `f` by `e` and `g` are the
same as squares between `g` and `f` whose horizontal sides are `e`.

## Main definitions

* `CategoryTheory.Bicategory.Equivalence.conjCancel`: the square between the conjugate of `f` and
  `f`.
* `CategoryTheory.Bicategory.Equivalence.conjSquare`: isomorphisms of conjugates are squares.

## Main results

* `CategoryTheory.Bicategory.Equivalence.conjSquare_squareComm`: the squares of isomorphic
  conjugates correspond to one another.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Bicategory.Equivalence

variable {C : Type u} [Bicategory.{w, v} C]

section Square

variable {a b : C} (e : Bicategory.Equivalence a b) {f f' : b ⟶ b} {g g' : a ⟶ a}

/-- The conjugate of `f` followed by `e` is `e` followed by `f`. -/
def conjCancel (f : b ⟶ b) : (e.hom ≫ f ≫ e.inv) ≫ e.hom ≅ e.hom ≫ f :=
  α_ _ _ _ ≪≫ whiskerLeftIso e.hom (α_ _ _ _ ≪≫ whiskerLeftIso f e.counit ≪≫ ρ_ f)

/-- The squares are natural. -/
theorem conjCancel_naturality (η : f ⟶ f') :
    (e.hom ◁ η ▷ e.inv) ▷ e.hom ≫ (e.conjCancel f').hom = (e.conjCancel f).hom ≫ e.hom ◁ η := by
  calc _ = 𝟙 _ ⊗≫ e.hom ◁ (η ▷ (e.inv ≫ e.hom) ≫ f' ◁ e.counit.hom) ⊗≫ 𝟙 _ := by
        simp only [conjCancel, Iso.trans_hom, whiskerLeftIso_hom]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        simp only [conjCancel, Iso.trans_hom, whiskerLeftIso_hom]
        bicategory

/-- The unit constraint of conjugation is carried to the square of an identity. -/
theorem unit_conjCancel :
    (e.unit.hom ≫ e.hom ◁ (λ_ e.inv).inv) ▷ e.hom ≫ (e.conjCancel (𝟙 b)).hom =
      (λ_ e.hom).hom ≫ (ρ_ e.hom).inv := by
  calc _ = 𝟙 _ ⊗≫ leftZigzag e.unit.hom e.counit.hom ⊗≫ 𝟙 _ := by
        simp only [conjCancel, leftZigzag, Iso.trans_hom, whiskerLeftIso_hom]
        bicategory
    _ = _ := by
        rw [e.left_triangle_hom]
        bicategory

/-- The composition constraint of conjugation is carried to the square of a composite. -/
theorem comp_conjCancel (f f' : b ⟶ b) :
    (e.endFunctorCompIso f f').hom ▷ e.hom ≫ (e.conjCancel (f ≫ f')).hom =
      (sqVPaste (e.conjCancel f) (e.conjCancel f')).hom := by
  calc _ = 𝟙 _ ⊗≫ e.hom ◁ f ◁ (e.counit.hom ▷ (f' ≫ e.inv ≫ e.hom) ≫
        𝟙 b ◁ f' ◁ e.counit.hom) ⊗≫ 𝟙 _ := by
        simp only [conjCancel, endFunctorCompIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        simp only [sqVPaste, conjCancel, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory

/-- Isomorphisms from the conjugate of `f` by `e` to `g` are the same as squares between `g` and
`f`. -/
def conjSquare : (e.hom ≫ f ≫ e.inv ≅ g) ≃ (g ≫ e.hom ≅ e.hom ≫ f) where
  toFun i := whiskerRightIso i.symm e.hom ≪≫ e.conjCancel f
  invFun s :=
    ((whiskerRightIsoEquiv e.unit e.counit _ _).symm (s ≪≫ (e.conjCancel f).symm)).symm
  left_inv i := congrArg Iso.symm (a₂ := i.symm) <| (Equiv.symm_apply_eq _).2 <| Iso.ext <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (e.conjCancel f).hom_inv_id).trans <|
      Category.comp_id _
  right_inv s := Iso.ext <|
    (congrArg (fun i : g ≫ e.hom ≅ (e.hom ≫ f ≫ e.inv) ≫ e.hom => i.hom ≫ (e.conjCancel f).hom)
      ((whiskerRightIsoEquiv e.unit e.counit _ _).apply_symm_apply _)).trans (by simp)

theorem conjSquare_apply (i : e.hom ≫ f ≫ e.inv ≅ g) :
    e.conjSquare i = whiskerRightIso i.symm e.hom ≪≫ e.conjCancel f :=
  rfl

/-- The square of a composite. -/
theorem conjSquare_trans (i : e.hom ≫ f ≫ e.inv ≅ g) (j : g ≅ g') :
    e.conjSquare (i ≪≫ j) = whiskerRightIso j.symm e.hom ≪≫ e.conjSquare i :=
  Iso.ext (by simp [conjSquare_apply])

/-- An isomorphism carries the square of a conjugate to its own. -/
theorem legsComm_conjSquare (i : e.hom ≫ f ≫ e.inv ≅ g) :
    LegsComm (e.conjCancel f) (e.conjSquare i) i.hom (𝟙 f) := by
  simp [LegsComm, conjSquare_apply]

end Square

section Transformation

variable {I A A' : C} (e : Bicategory.Equivalence I A)
  (e' : Bicategory.Equivalence I A') {t : A ⟶ A'} (m : e.hom ≫ t ≅ e'.hom) {φ : A ⟶ A}
  {ψ : A' ⟶ A'} (ν : φ ≫ t ≅ t ≫ ψ)

/-- `conjIso` followed by the counit of `e'` is the counit of `e` followed by `ν`. -/
theorem conjIso_counit : (e.conjIso e' m ν).hom ▷ (e.hom ≫ t) ⊗≫
      e'.hom ◁ ψ ◁ (e'.inv ◁ m.hom ≫ e'.counit.hom) ⊗≫ 𝟙 _ =
    𝟙 _ ⊗≫ e.hom ◁ φ ◁ e.counit.hom ▷ t ⊗≫ e.hom ◁ ν.hom ⊗≫ m.hom ▷ ψ := by
  calc _ = 𝟙 _ ⊗≫ e.hom ◁ φ ◁ (e.invMate e' m).hom ▷ (e.hom ≫ t) ⊗≫
        e.hom ◁ ν.hom ▷ (e'.inv ≫ e.hom ≫ t) ⊗≫
        (m.hom ▷ (ψ ≫ e'.inv ≫ e.hom ≫ t) ≫
          e'.hom ◁ (ψ ◁ (e'.inv ◁ m.hom ≫ e'.counit.hom))) ⊗≫ 𝟙 _ := by
        simp only [conjIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ φ ◁ (e.invMate e' m).hom ▷ (e.hom ≫ t) ⊗≫
        e.hom ◁ (ν.hom ▷ (e'.inv ≫ e.hom ≫ t) ≫
          (t ≫ ψ) ◁ (e'.inv ◁ m.hom ≫ e'.counit.hom)) ⊗≫ m.hom ▷ ψ := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ φ ◁ ((e.invMate e' m).hom ▷ e.hom ▷ t ⊗≫ t ◁ e'.inv ◁ m.hom ⊗≫
          t ◁ e'.counit.hom) ⊗≫ e.hom ◁ ν.hom ⊗≫ m.hom ▷ ψ := by
        rw [← whisker_exchange]
        bicategory
    _ = _ := by
        rw [invMate_counit]
        bicategory

/-- The squares of isomorphic conjugates correspond to one another. -/
theorem conjSquare_squareComm {g : I ⟶ I} (i : e'.hom ≫ ψ ≫ e'.inv ≅ g) :
    SquareComm (pasteNat (e.conjSquare (e.conjIso e' m ν ≪≫ i)) ν) (e'.conjSquare i) m.hom
      m.hom := by
  unfold SquareComm
  calc _ = 𝟙 _ ⊗≫ (g ◁ m.hom ≫ i.inv ▷ e'.hom) ⊗≫ e'.hom ◁ ψ ◁ e'.counit.hom ⊗≫ 𝟙 _ := by
        simp only [conjSquare_apply, conjCancel, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory
    _ = i.inv ▷ (e.hom ≫ t) ≫ ((e.conjIso e' m ν).inv ≫ (e.conjIso e' m ν).hom) ▷ (e.hom ≫ t) ⊗≫
        e'.hom ◁ ψ ◁ (e'.inv ◁ m.hom ≫ e'.counit.hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, Iso.inv_hom_id]
        bicategory
    _ = i.inv ▷ (e.hom ≫ t) ≫ (e.conjIso e' m ν).inv ▷ (e.hom ≫ t) ≫
        ((e.conjIso e' m ν).hom ▷ (e.hom ≫ t) ⊗≫
          e'.hom ◁ ψ ◁ (e'.inv ◁ m.hom ≫ e'.counit.hom) ⊗≫ 𝟙 _) := by
        bicategory
    _ = _ := by
        rw [conjIso_counit]
        simp only [pasteNat, conjSquare_apply, conjCancel, Iso.trans_hom, Iso.symm_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv]
        bicategory

end Transformation

end CategoryTheory.Bicategory.Equivalence
