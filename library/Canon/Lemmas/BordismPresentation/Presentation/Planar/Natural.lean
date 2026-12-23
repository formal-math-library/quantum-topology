/-
The loop of a torus is natural in the multiplication.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Module
import Canon.Lemmas.BordismPresentation.Presentation.Planar.SlideLoop
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The loops of a torus slide through the pants

A cell `X` of `m ≫ Δ` gives a loop of the torus, by a hole before it and one after it; the twist
`A` is the loop of the inverse of II.  If `X` is linear for the multiplication on a side, the
torus slid to that side carries the loop of `X` to the loop of `X` at that input.

## Main definitions

* `BordismPresentation.Planar.torusLoop`: the loop of the torus made with a cell of `m ≫ Δ`.
* `BordismPresentation.Planar.IsLinearLeft`, `IsLinearRight`: a cell of `m ≫ Δ` commutes with a
  multiplication on the left, on the right.

## Main results

* `iotaR_torusLoop`, `iotaL_torusLoop`, `dehnTwistA_eq_torusLoop`.
* `IsLinearLeft.inv`, `IsLinearRight.inv`: linearity passes to the inverse cell.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Planar

open MappingClass

section Seam

variable {B : Type*} [Bicategory B] {a b b₁ b₂ : B} {m : b ⟶ a} {d : a ⟶ b}
  {d₁ : b ⟶ b₁} {m₁ : b₁ ⟶ b} {a₀ : b₁ ⟶ b₂} {n : b₂ ⟶ b}
  (φ : d₁ ≫ a₀ ≫ n ≅ m ≫ d) (α : m₁ ≫ m ≅ a₀ ≫ n ≫ m)

/-- Cells which pass a seam have inverses which pass it. -/
theorem slideCommutes_inv (X : m ≫ d ≅ m ≫ d) (X' : m₁ ≫ d₁ ≅ m₁ ≫ d₁)
    (hX : 𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ (a₀ ≫ n) ◁ X.hom ⊗≫ α.inv ▷ d ⊗≫ 𝟙 (m₁ ≫ m ≫ d) =
      𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ φ.inv ⊗≫ X'.hom ▷ (a₀ ≫ n) ⊗≫
        m₁ ◁ φ.hom ⊗≫ 𝟙 (m₁ ≫ m ≫ d)) :
    𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ (a₀ ≫ n) ◁ X.inv ⊗≫ α.inv ▷ d ⊗≫ 𝟙 (m₁ ≫ m ≫ d) =
      𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ φ.inv ⊗≫ X'.inv ▷ (a₀ ≫ n) ⊗≫
        m₁ ◁ φ.hom ⊗≫ 𝟙 (m₁ ≫ m ≫ d) := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ (a₀ ≫ n) ◁ (X.inv ≫ X.hom) ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ φ.inv ⊗≫
        X'.inv ▷ (a₀ ≫ n) ⊗≫ m₁ ◁ φ.hom ⊗≫ 𝟙 (m₁ ≫ m ≫ d) := by
      rw [X.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (a₀ ≫ n) ◁ X.inv ⊗≫
        (𝟙 ((a₀ ≫ n) ≫ m ≫ d) ⊗≫ (a₀ ≫ n) ◁ X.hom ⊗≫ α.inv ▷ d ⊗≫ 𝟙 (m₁ ≫ m ≫ d)) ⊗≫
        m₁ ◁ φ.inv ⊗≫ X'.inv ▷ (a₀ ≫ n) ⊗≫ m₁ ◁ φ.hom ⊗≫ 𝟙 (m₁ ≫ m ≫ d) := by bicategory
    _ = 𝟙 _ ⊗≫ (a₀ ≫ n) ◁ X.inv ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ φ.inv ⊗≫ X'.hom ▷ (a₀ ≫ n) ⊗≫
        m₁ ◁ (φ.hom ≫ φ.inv) ⊗≫ X'.inv ▷ (a₀ ≫ n) ⊗≫ m₁ ◁ φ.hom ⊗≫
          𝟙 (m₁ ≫ m ≫ d) := by
      rw [hX]; bicategory
    _ = 𝟙 _ ⊗≫ (a₀ ≫ n) ◁ X.inv ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ φ.inv ⊗≫
        (X'.hom ≫ X'.inv) ▷ (a₀ ≫ n) ⊗≫ m₁ ◁ φ.hom ⊗≫ 𝟙 (m₁ ≫ m ≫ d) := by
      rw [φ.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (a₀ ≫ n) ◁ X.inv ⊗≫ α.inv ▷ d ⊗≫ m₁ ◁ (φ.inv ≫ φ.hom) ⊗≫
        𝟙 (m₁ ≫ m ≫ d) := by
      rw [X'.hom_inv_id]; bicategory
    _ = _ := by rw [φ.inv_hom_id]; bicategory

end Seam

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- The loop of the torus made with a cell of `m ≫ Δ`. -/
abbrev torusLoop (X : D.mul ≫ D.comul ⟶ D.mul ≫ D.comul) : torus D ⟶ torus D :=
  holeLoop D.epsilonDagger D.epsilon (𝟙 _ ⊗≫ D.comul ◁ X ▷ D.mul ⊗≫ 𝟙 _)

/-- `A` is the loop of the inverse of II. -/
theorem dehnTwistA_eq_torusLoop : D.dehnTwistA = torusLoop D D.dehnTwistIIInv := by
  simp only [ModularObjectData.dehnTwistA, torusLoop, holeLoop]
  bicategory

/-- The loop of II itself. -/
theorem torusLoop_eq (X : D.mul ≫ D.comul ⟶ D.mul ≫ D.comul) :
    torusLoop D X = 𝟙 _ ⊗≫ D.epsilonDagger ▷ (D.comul ≫ D.mul) ⊗≫ D.comul ◁ X ▷ D.mul ⊗≫
      (D.comul ≫ D.mul) ◁ D.epsilon ⊗≫ 𝟙 _ := by
  simp only [torusLoop, holeLoop]
  bicategory

/-- A cell of `m ≫ Δ` commutes with a multiplication on the left: after the associator it is the
cell tensored with an identity on the left, conjugated by the left Frobeniusator. -/
def IsLinearLeft (X : D.mul ≫ D.comul ⟶ D.mul ≫ D.comul) : Prop :=
  𝟙 ((N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
      D.mul ≫ D.comul) ⊗≫
      (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ◁ X ⊗≫
      (Pseudomonoid.assocInv D.mul D.assoc).inv ▷ D.comul ⊗≫
      𝟙 (N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul ≫ D.comul) =
    𝟙 ((N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
      D.mul ≫ D.comul) ⊗≫
      (Pseudomonoid.assocInv D.mul D.assoc).inv ▷ D.comul ⊗≫
      N.monoidal.tensorHom (𝟙 D.obj) D.mul ◁ D.frobeniusatorLeftInv ⊗≫
      ((N.monoidal.tensorCompLeft D.obj D.mul D.comul).inv ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) X ≫
          (N.monoidal.tensorCompLeft D.obj D.mul D.comul).hom) ▷
        (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ⊗≫
      N.monoidal.tensorHom (𝟙 D.obj) D.mul ◁ D.frobeniusatorLeft ⊗≫
      𝟙 (N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul ≫ D.comul)

/-- A cell of `m ≫ Δ` commutes with a multiplication on the right: after the associator it is the
cell tensored with an identity on the right, conjugated by the right Frobeniusator. -/
def IsLinearRight (X : D.mul ≫ D.comul ⟶ D.mul ≫ D.comul) : Prop :=
  𝟙 ((N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
      D.mul ≫ D.comul) ⊗≫
      (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ◁ X ⊗≫
      D.assoc.inv ▷ D.comul ⊗≫
      𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul ≫ D.comul) =
    𝟙 ((N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
      D.mul ≫ D.comul) ⊗≫
      D.assoc.inv ▷ D.comul ⊗≫
      N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ D.frobeniusatorRightInv ⊗≫
      ((N.monoidal.tensorCompRight D.mul D.comul D.obj).inv ≫
        tensorMap₂ N.monoidal.tensor X (𝟙 (𝟙 D.obj)) ≫
          (N.monoidal.tensorCompRight D.mul D.comul D.obj).hom) ▷
        (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ⊗≫
      N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ D.frobeniusatorRight ⊗≫
      𝟙 (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul ≫ D.comul)

variable {D} (h : D.IsRibbon) {X : D.mul ≫ D.comul ⟶ D.mul ≫ D.comul}

/-- **`iotaR` carries the loop of a linear cell.** -/
theorem iotaR_torusLoop (hX : IsLinearLeft D X) :
    D.mul ◁ torusLoop D X ≫ (iotaR h).hom =
      (iotaR h).hom ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (torusLoop D X) ▷ D.mul := by
  have hB := biadjointLaw_of_isRibbon h
  have e := slide_holeLoop (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h))
    (Pseudomonoid.assocInv D.mul D.assoc) D.epsilonDagger D.etaDagger D.eta D.epsilon
    hB.2.2.1.2 hB.1.1 (N.monoidal.leftTensorUnit D.obj D.epsilonDagger)
    (N.monoidal.leftTensorCounit D.obj D.epsilon) (frobeniusatorLeft_eq_closeSeam D)
    (frobeniusatorLeftInv_eq_openSeam D) X _ hX
  simp only [iotaR, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% e, tensorMap₂_holeLoop_right]
  simp

/-- **`iotaL` carries the loop of a linear cell.** -/
theorem iotaL_torusLoop (hX : IsLinearRight D X) :
    D.mul ◁ torusLoop D X ≫ (iotaL h).hom =
      (iotaL h).hom ≫
        tensorMap₂ N.monoidal.tensor (torusLoop D X) (𝟙 (𝟙 D.obj)) ▷ D.mul := by
  have hB := biadjointLaw_of_isRibbon h
  have e := slide_holeLoop (frobeniusatorRightIso D (rigidityLaw_of_isRibbon h))
    D.assoc D.epsilonDagger D.etaDagger D.eta D.epsilon
    hB.2.2.1.2 hB.1.1 (N.monoidal.rightTensorUnit D.epsilonDagger D.obj)
    (N.monoidal.rightTensorCounit D.epsilon D.obj) (frobeniusatorRight_eq_closeSeam D)
    (frobeniusatorRightInv_eq_openSeam D) X _ hX
  simp only [iotaL, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% e, tensorMap₂_holeLoop_left]
  simp


/-- The inverse of a cell linear on the left is linear on the left. -/
theorem IsLinearLeft.inv (hR : D.RigidityLaw) {e : D.mul ≫ D.comul ≅ D.mul ≫ D.comul}
    (he : IsLinearLeft D e.hom) : IsLinearLeft D e.inv := by
  simpa [IsLinearLeft, TensorAssociator.tensorHomIso, frobeniusatorLeftIso] using
    slideCommutes_inv (frobeniusatorLeftIso D hR) (Pseudomonoid.assocInv D.mul D.assoc) e
    ((N.monoidal.tensorCompLeft D.obj D.mul D.comul).symm ≪≫
      N.monoidal.tensorHomIso (Iso.refl (𝟙 D.obj)) e ≪≫
        N.monoidal.tensorCompLeft D.obj D.mul D.comul) he

/-- The inverse of a cell linear on the right is linear on the right. -/
theorem IsLinearRight.inv (hR : D.RigidityLaw) {e : D.mul ≫ D.comul ≅ D.mul ≫ D.comul}
    (he : IsLinearRight D e.hom) : IsLinearRight D e.inv := by
  simpa [IsLinearRight, TensorAssociator.tensorHomIso, frobeniusatorRightIso] using
    slideCommutes_inv (frobeniusatorRightIso D hR) D.assoc e
    ((N.monoidal.tensorCompRight D.mul D.comul D.obj).symm ≪≫
      N.monoidal.tensorHomIso e (Iso.refl (𝟙 D.obj)) ≪≫
        N.monoidal.tensorCompRight D.mul D.comul D.obj) he

end BordismPresentation.Planar
