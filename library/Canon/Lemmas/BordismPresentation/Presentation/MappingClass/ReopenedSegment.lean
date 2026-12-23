/-
The handle loop with a tube cut open and joined again in place of a twist.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardGenus
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# A segment cut open and joined again

Between a unit and a multiplication the associator is a 2-cell before the multiplication, by the
triangle equation.  So the two seams of a segment absorb the cells which cut the middle circle
open and join it again, and by pivotality what is left is `η†` followed by `η`.

## Main results

* `BordismPresentation.openSeam_split`, `closeSeam_split`, `seam_split`: seams with a loop which
  factors through a 1-cell carrying the associator.
* `BordismPresentation.segment_reopen`: a segment cut open and joined again is `η† ≫ η`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation

open Planar

section Seams

variable {B : Type u} [Bicategory.{w, v} B] {a b b₁ b₂ c : B} {m : b ⟶ a} {d : a ⟶ b}
  {d₁ : b ⟶ b₁} {m₁ : b₁ ⟶ b} {a₀ : b₁ ⟶ b₂} {n : b₂ ⟶ b} {g : b₁ ⟶ c} {h : c ⟶ b₁}
  {α : m₁ ≫ m ≅ a₀ ≫ n ≫ m} {β : h ≫ m₁ ≅ h ≫ a₀ ≫ n}

/-- The inverse of a 2-cell which `h` carries before `m` is carried there too. -/
private theorem whiskerLeft_inv_eq (hβ : h ◁ α.hom = 𝟙 _ ⊗≫ β.hom ▷ m ⊗≫ 𝟙 _) :
    h ◁ α.inv = 𝟙 _ ⊗≫ β.inv ▷ m ⊗≫ 𝟙 _ := by
  rw [← cancel_epi (h ◁ α.hom), ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, hβ]
  calc 𝟙 _ = 𝟙 _ ⊗≫ (β.hom ≫ β.inv) ▷ m ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = _ := by bicategory

/-- An open seam with a cell into a 1-cell carrying the associator before `m`: the counit first,
then the cell. -/
theorem openSeam_split (hβ : h ◁ α.hom = 𝟙 _ ⊗≫ β.hom ▷ m ⊗≫ 𝟙 _) (ηd : m ≫ d ⟶ 𝟙 b)
    (u₁ : 𝟙 b ⟶ d₁ ≫ m₁) (p : 𝟙 b₁ ⟶ g ≫ h) :
    openSeam ηd u₁ α.hom ≫ d₁ ◁ ((λ_ (a₀ ≫ n)).inv ≫ p ▷ (a₀ ≫ n)) =
      ηd ⊗≫ u₁ ⊗≫ d₁ ◁ p ▷ m₁ ⊗≫ (d₁ ≫ g) ◁ β.hom ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ u₁ ▷ (m ≫ d) ⊗≫ d₁ ◁ α.hom ▷ d ⊗≫
        d₁ ◁ (𝟙 b₁ ◁ ((a₀ ≫ n) ◁ ηd) ≫ p ▷ ((a₀ ≫ n) ≫ 𝟙 b)) ⊗≫ 𝟙 _ := by
        simp only [openSeam]; bicategory
    _ = 𝟙 _ ⊗≫ u₁ ▷ (m ≫ d) ⊗≫ d₁ ◁ (𝟙 b₁ ◁ α.hom ≫ p ▷ (a₀ ≫ n ≫ m)) ▷ d ⊗≫
        (d₁ ≫ g ≫ h ≫ a₀ ≫ n) ◁ ηd ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u₁ ▷ (m ≫ d) ⊗≫ d₁ ◁ p ▷ (m₁ ≫ m) ▷ d ⊗≫ (d₁ ≫ g) ◁ (h ◁ α.hom) ▷ d ⊗≫
        (d₁ ≫ g ≫ h ≫ a₀ ≫ n) ◁ ηd ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((u₁ ⊗≫ d₁ ◁ p ▷ m₁ ⊗≫ (d₁ ≫ g) ◁ β.hom ⊗≫ 𝟙 (d₁ ≫ g ≫ h ≫ a₀ ≫ n)) ▷
        (m ≫ d) ≫ (d₁ ≫ g ≫ h ≫ a₀ ≫ n) ◁ ηd) ⊗≫ 𝟙 _ := by
        rw [hβ]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A cell out of a 1-cell carrying the associator before `m`, then a closed seam: the cell, then
the unit. -/
theorem closeSeam_split (hβ : h ◁ α.hom = 𝟙 _ ⊗≫ β.hom ▷ m ⊗≫ 𝟙 _) (η : 𝟙 b ⟶ m ≫ d)
    (c₁ : d₁ ≫ m₁ ⟶ 𝟙 b) (q : g ≫ h ⟶ 𝟙 b₁) :
    d₁ ◁ (q ▷ (a₀ ≫ n) ≫ (λ_ (a₀ ≫ n)).hom) ≫ closeSeam η c₁ α.inv =
      𝟙 _ ⊗≫ (d₁ ≫ g) ◁ β.inv ⊗≫ d₁ ◁ q ▷ m₁ ⊗≫ c₁ ⊗≫ η := by
  calc _ = 𝟙 _ ⊗≫ d₁ ◁ (q ▷ ((a₀ ≫ n) ≫ 𝟙 b) ≫ 𝟙 b₁ ◁ ((a₀ ≫ n) ◁ η)) ⊗≫
        d₁ ◁ α.inv ▷ d ⊗≫ c₁ ▷ (m ≫ d) ⊗≫ 𝟙 _ := by
        simp only [closeSeam]; bicategory
    _ = 𝟙 _ ⊗≫ (d₁ ≫ g ≫ h ≫ a₀ ≫ n) ◁ η ⊗≫
        d₁ ◁ (q ▷ (a₀ ≫ n ≫ m) ≫ 𝟙 b₁ ◁ α.inv) ▷ d ⊗≫ c₁ ▷ (m ≫ d) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (d₁ ≫ g ≫ h ≫ a₀ ≫ n) ◁ η ⊗≫ (d₁ ≫ g) ◁ (h ◁ α.inv) ▷ d ⊗≫
        d₁ ◁ q ▷ (m₁ ≫ m) ▷ d ⊗≫ c₁ ▷ (m ≫ d) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((d₁ ≫ g ≫ h ≫ a₀ ≫ n) ◁ η ≫
        (𝟙 _ ⊗≫ (d₁ ≫ g) ◁ β.inv ⊗≫ d₁ ◁ q ▷ m₁ ⊗≫ c₁) ▷ (m ≫ d)) ⊗≫ 𝟙 _ := by
        rw [whiskerLeft_inv_eq hβ]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A loop which factors through a 1-cell carrying the associator before `m` splits the two
seams. -/
theorem seam_split (hβ : h ◁ α.hom = 𝟙 _ ⊗≫ β.hom ▷ m ⊗≫ 𝟙 _) (ηd : m ≫ d ⟶ 𝟙 b)
    (η : 𝟙 b ⟶ m ≫ d) (u₁ : 𝟙 b ⟶ d₁ ≫ m₁) (c₁ : d₁ ≫ m₁ ⟶ 𝟙 b)
    (p : 𝟙 b₁ ⟶ g ≫ h) (q : g ≫ h ⟶ 𝟙 b₁) :
    openSeam ηd u₁ α.hom ≫ d₁ ◁ inLoop (p ≫ q) (a₀ ≫ n) ≫ closeSeam η c₁ α.inv =
      ηd ≫ (u₁ ≫ d₁ ◁ inLoop (p ≫ q) m₁ ≫ c₁) ≫ η := by
  calc _ = (openSeam ηd u₁ α.hom ≫ d₁ ◁ ((λ_ (a₀ ≫ n)).inv ≫ p ▷ (a₀ ≫ n))) ≫
        d₁ ◁ (q ▷ (a₀ ≫ n) ≫ (λ_ (a₀ ≫ n)).hom) ≫ closeSeam η c₁ α.inv := by
        simp only [inLoop, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    _ = ηd ⊗≫ u₁ ⊗≫ d₁ ◁ p ▷ m₁ ⊗≫ (d₁ ≫ g) ◁ (β.hom ≫ β.inv) ⊗≫
        d₁ ◁ q ▷ m₁ ⊗≫ c₁ ⊗≫ η := by
        rw [openSeam_split hβ, closeSeam_split hβ]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; simp only [inLoop]; bicategory

/-- The comparison of a 1-cell before an inverse equivalence with the 1-cell before it. -/
def carriedShift {X X' Y Y' : B} {T : X ⟶ Y} {h' : X' ⟶ Y'} {A₀ : Y ⟶ Y'} {A₁ : Y' ⟶ Y}
    {I₀ : X ⟶ X'} {I₁ : X' ⟶ X} (unitA : 𝟙 Y ≅ A₀ ≫ A₁) (counitI : I₁ ≫ I₀ ≅ 𝟙 X')
    (nat : T ≫ A₀ ≅ I₀ ≫ h') : h' ≫ A₁ ≅ I₁ ≫ T :=
  (λ_ _).symm ≪≫ whiskerRightIso counitI.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso nat.symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso T unitA.symm ≪≫ ρ_ T)

/-- The comparison of `mL` and `A₁ ≫ mR` after `h'`, from those of `T ≫ mR` and `T ≫ A₀ ≫ mL`
with one 1-cell. -/
def carriedInverse {X X' Y Y' W : B} {T : X ⟶ Y} {h' : X' ⟶ Y'} {A₀ : Y ⟶ Y'} {A₁ : Y' ⟶ Y}
    {I₀ : X ⟶ X'} {I₁ : X' ⟶ X} {mR : Y ⟶ W} {mL : Y' ⟶ W} {r : X ⟶ W}
    (unitA : 𝟙 Y ≅ A₀ ≫ A₁) (counitA : A₁ ≫ A₀ ≅ 𝟙 Y') (counitI : I₁ ≫ I₀ ≅ 𝟙 X')
    (nat : T ≫ A₀ ≅ I₀ ≫ h') (R : T ≫ mR ≅ r) (M : T ≫ A₀ ≫ mL ≅ r) :
    h' ≫ mL ≅ h' ≫ A₁ ≫ mR :=
  whiskerLeftIso h' ((λ_ _).symm ≪≫ whiskerRightIso counitA.symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (carriedShift unitA counitI nat) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (R ≪≫ M.symm).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (carriedShift unitA counitI nat).symm _ ≪≫ α_ _ _ _

/-- A 2-cell carried before `m` at the source of a comparison of equivalences is carried there at
the target of the inverse comparison. -/
theorem carriedInverse_spec {X X' Y Y' W W' : B} {T : X ⟶ Y} {h' : X' ⟶ Y'} {A₀ : Y ⟶ Y'}
    {A₁ : Y' ⟶ Y} {I₀ : X ⟶ X'} {I₁ : X' ⟶ X} {mR : Y ⟶ W} {mL : Y' ⟶ W} {k : W ⟶ W'}
    {r : X ⟶ W} (unitA : 𝟙 Y ≅ A₀ ≫ A₁) (counitA : A₁ ≫ A₀ ≅ 𝟙 Y')
    (counitI : I₁ ≫ I₀ ≅ 𝟙 X') (nat : T ≫ A₀ ≅ I₀ ≫ h') (γ : mR ≫ k ≅ A₀ ≫ mL ≫ k)
    (R : T ≫ mR ≅ r) (M : T ≫ A₀ ≫ mL ≅ r)
    (hM : (T ◁ γ.hom ⊗≫ M.hom ▷ k) = 𝟙 _ ⊗≫ R.hom ▷ k) :
    h' ◁ ((λ_ (mL ≫ k)).inv ≫ counitA.inv ▷ (mL ≫ k) ≫ (α_ _ _ _).hom ≫ A₁ ◁ γ.inv) =
      𝟙 _ ⊗≫ (carriedInverse unitA counitA counitI nat R M).hom ▷ k ⊗≫ 𝟙 _ := by
  have hγ : T ◁ γ.hom = 𝟙 _ ⊗≫ (R ≪≫ M.symm).hom ▷ k ⊗≫ 𝟙 _ := by
    calc T ◁ γ.hom = T ◁ γ.hom ⊗≫ (M.hom ≫ M.inv) ▷ k ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
      _ = (T ◁ γ.hom ⊗≫ M.hom ▷ k) ⊗≫ M.inv ▷ k ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [hM, Iso.trans_hom, Iso.symm_hom]; bicategory
  simp only [carriedInverse, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  generalize carriedShift unitA counitI nat = e'
  calc _ = 𝟙 _ ⊗≫ h' ◁ counitA.inv ▷ (mL ≫ k) ⊗≫
          ((h' ≫ A₁) ◁ γ.inv ≫ (e'.hom ≫ e'.inv) ▷ (mR ≫ k)) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ h' ◁ counitA.inv ▷ (mL ≫ k) ⊗≫
          ((h' ≫ A₁) ◁ γ.inv ≫ e'.hom ▷ (mR ≫ k)) ⊗≫ e'.inv ▷ (mR ≫ k) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ h' ◁ counitA.inv ▷ (mL ≫ k) ⊗≫ e'.hom ▷ (A₀ ≫ mL ≫ k) ⊗≫
          I₁ ◁ (T ◁ γ.inv) ⊗≫ e'.inv ▷ (mR ≫ k) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by
        rw [whiskerLeft_inv_eq hγ, Iso.trans_inv, Iso.symm_inv]
        bicategory

end Seams

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- After a unit on the middle factor, the comparison of the two products of three factors, by
the unitors. -/
def assocInvMiddleUnit : N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.unit (𝟙 D.obj)) ≫
      N.monoidal.tensorHom (𝟙 D.obj) D.mul ≅
    N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.unit (𝟙 D.obj)) ≫
      N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj) :=
  carriedInverse (N.monoidal.assocUnitIso _ _ _)
    (N.monoidal.assocCounitIso _ _ _)
    (N.monoidal.assocCounitIso D.obj N.monoidal.tensorUnit.unit D.obj)
    (N.monoidal.assocNat (𝟙 D.obj) D.unit (𝟙 D.obj))
    ((N.monoidal.tensorCompRight (N.monoidal.tensorHom (𝟙 D.obj) D.unit) D.mul D.obj).symm ≪≫
      N.monoidal.tensorHomIso D.rightUnit (Iso.refl (𝟙 D.obj)))
    ((α_ _ _ _).symm ≪≫
      whiskerRightIso (N.monoidal.assocNat (𝟙 D.obj) D.unit (𝟙 D.obj)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((N.monoidal.tensorCompLeft D.obj
        (N.monoidal.tensorHom D.unit (𝟙 D.obj)) D.mul).symm ≪≫
          N.monoidal.tensorHomIso (Iso.refl (𝟙 D.obj)) D.leftUnit) ≪≫
      N.monoidal.twoUnitors.middleApp D.obj D.obj)

/-- **The triangle equation through the inverse associativity equivalence**: after a unit on the
middle factor the associator is a 2-cell before the multiplication. -/
theorem whiskerLeft_assocInv
    (hT : Pseudomonoid.TriangleLaw N.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit
      D.rightUnit) :
    N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.unit (𝟙 D.obj)) ◁
        (Pseudomonoid.assocInv D.mul D.assoc).hom =
      𝟙 _ ⊗≫ (assocInvMiddleUnit D).hom ▷ D.mul ⊗≫ 𝟙 _ := by
  refine carriedInverse_spec (N.monoidal.assocUnitIso _ _ _)
    (N.monoidal.assocCounitIso _ _ _)
    (N.monoidal.assocCounitIso D.obj N.monoidal.tensorUnit.unit D.obj)
    (N.monoidal.assocNat (𝟙 D.obj) D.unit (𝟙 D.obj)) D.assoc
    ((N.monoidal.tensorCompRight (N.monoidal.tensorHom (𝟙 D.obj) D.unit) D.mul D.obj).symm ≪≫
      N.monoidal.tensorHomIso D.rightUnit (Iso.refl (𝟙 D.obj)))
    ((α_ _ _ _).symm ≪≫
      whiskerRightIso (N.monoidal.assocNat (𝟙 D.obj) D.unit (𝟙 D.obj)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((N.monoidal.tensorCompLeft D.obj
        (N.monoidal.tensorHom D.unit (𝟙 D.obj)) D.mul).symm ≪≫
          N.monoidal.tensorHomIso (Iso.refl (𝟙 D.obj)) D.leftUnit) ≪≫
      N.monoidal.twoUnitors.middleApp D.obj D.obj) ?_
  refine Eq.trans ?_ hT
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- The hole of the middle circle: cut open by `μ†` on the first factor of the second input. -/
abbrev cutOpen :
    𝟙 (N.monoidal.tensorObj D.obj (N.monoidal.tensorObj D.obj D.obj)) ⟶
      N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.counit (𝟙 D.obj)) ≫
        N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.unit (𝟙 D.obj)) :=
  N.monoidal.leftTensorUnit D.obj (N.monoidal.rightTensorUnit D.muDagger D.obj)

/-- The hole of the middle circle closed by `μ`. -/
abbrev cutClose :
    N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.counit (𝟙 D.obj)) ≫
        N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.unit (𝟙 D.obj)) ⟶
      𝟙 (N.monoidal.tensorObj D.obj (N.monoidal.tensorObj D.obj D.obj)) :=
  N.monoidal.leftTensorCounit D.obj (N.monoidal.rightTensorCounit D.mu D.obj)

/-- A loop of `μ†` followed by `μ` on the middle circle is the hole cut open and closed. -/
theorem reopenedLoop_eq :
    pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj))
        (pairLoop N.monoidal.toTensorAssociator (D.muDagger ≫ D.mu) (𝟙 (𝟙 D.obj))) =
      cutOpen D ≫ cutClose D := by
  have hin := rightTensor_hole N.monoidal.toTensorAssociator D.muDagger D.mu (Z := D.obj) (𝟙 _)
  rw [pairLoop_id, inLoop_id, inLoop_id, whiskerLeft_id, whiskerLeft_id, Category.id_comp,
    Category.id_comp] at hin
  have hout := leftTensor_hole N.monoidal.toTensorAssociator
    (N.monoidal.rightTensorUnit D.muDagger D.obj) (N.monoidal.rightTensorCounit D.mu D.obj)
    (𝟙 _) D.obj
  rw [pairLoop_id, inLoop_id, inLoop_id, whiskerLeft_id, whiskerLeft_id, Category.id_comp,
    Category.id_comp] at hout
  rw [hout, hin]

/-- By pivotality a bubble cut open and joined again on the second input is trivial. -/
theorem reopened_bubble (hP : D.bubble (D.muDagger ≫ D.mu) (𝟙 _) = 𝟙 _) :
    N.monoidal.leftTensorUnit D.obj D.epsilonDagger ≫
      N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
        inLoop (cutOpen D ≫ cutClose D) (N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
      N.monoidal.leftTensorCounit D.obj D.epsilon = 𝟙 _ := by
  rw [← reopenedLoop_eq, leftTensor_hole, ← bubble_eq_inLoop, hP, pairLoop_id]

/-- **A segment cut open and joined again** is `η†` followed by `η`. -/
theorem segment_reopen (h : D.IsRibbon) :
    D.frobeniusatorLeftInv ≫ D.middleCircle (D.muDagger ≫ D.mu) ≫ D.frobeniusatorLeft =
      D.etaDagger ≫ D.eta := by
  have hT := triangleLaw_of_isRibbon h
  have hP := (pivotalityLaw_of_isRibbon h).1
  rw [middleCircle_eq, frobeniusatorLeftInv_eq_openSeam, frobeniusatorLeft_eq_closeSeam,
    reopenedLoop_eq, seam_split (whiskerLeft_assocInv D hT), reopened_bubble D hP,
    Category.id_comp]

end BordismPresentation
