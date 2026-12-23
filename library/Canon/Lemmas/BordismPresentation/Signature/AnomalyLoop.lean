/-
The anomaly on the cylinder passes the multiplication and the comultiplication.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.BubbleAssoc

/-!
# The anomaly on the cylinder as a loop of the generators

In a modular object the anomaly on the cylinder, the bubble with the twist on one factor, is a
loop of the object which passes the multiplication and the comultiplication: at the end with one
wire it is the same as on either wire of the end with two.  For the multiplication this is the
locality of making a hole, carried to the other wire by the braiding; for the comultiplication,
adjoint to the multiplication, it follows by the zigzags.  Pushed out of a bubble it composes with
the anomaly of the inverse twist to the identity, by Modularity and Pivotality.

## Main results

* `BordismPresentation.Signature.outLoop_mul_bubble_twist`, `outLoop_mul_bubble_twist'`.
* `BordismPresentation.Signature.bubble_twistInv_comp_bubble_twist`: it is invertible.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Signature

open Planar

section Adjoint

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- A loop which passes a 1-cell passes its adjoint in the other direction. -/
theorem inLoop_eq_outLoop_of_adjoint {d : a ⟶ b} {m : b ⟶ a} {η : 𝟙 b ⟶ m ≫ d}
    {ε : d ≫ m ⟶ 𝟙 a} (hz : rightZigzag η ε = (ρ_ d).hom ≫ (λ_ d).inv)
    {x : 𝟙 a ⟶ 𝟙 a} {y : 𝟙 b ⟶ 𝟙 b} (h : outLoop m x = inLoop y m) :
    inLoop x d = outLoop d y := by
  have hd : outLoop d y ▷ m ≫ ε = ε ≫ outLoop (𝟙 a) x := by
    rw [outLoop_whiskerRight, ← h, ← outLoop_comp₂]
    exact outLoop_natural ε x
  calc inLoop x d = (ρ_ d).inv ≫ rightZigzag η ε ≫ (λ_ d).hom ≫ inLoop x d := by simp [hz]
    _ = 𝟙 d ⊗≫ d ◁ η ⊗≫ (ε ≫ outLoop (𝟙 a) x) ▷ d ⊗≫ 𝟙 d := by
        rw [outLoop_one, inLoop_one]
        simp only [rightZigzag, inLoop]
        bicategory
    _ = 𝟙 d ⊗≫ d ◁ η ⊗≫ (outLoop d y ▷ m ≫ ε) ▷ d ⊗≫ 𝟙 d := by rw [hd]
    _ = 𝟙 d ⊗≫ (d ◁ η ≫ outLoop d y ▷ (m ≫ d)) ⊗≫ ε ▷ d ⊗≫ 𝟙 d := by bicategory
    _ = 𝟙 d ⊗≫ outLoop d y ⊗≫ rightZigzag η ε ⊗≫ 𝟙 d := by
        rw [whisker_exchange]
        simp only [rightZigzag]
        bicategory
    _ = outLoop d y := by rw [hz]; bicategory

end Adjoint

variable {N : SymMonBicat.{w, v, u}} {D : ModularObjectData N}

/-- The anomaly on the cylinder passes the multiplication, onto the first wire. -/
theorem outLoop_mul_bubble_twist (hD : D.IsRibbon) :
    outLoop D.mul (D.bubble D.twist.hom (𝟙 _)) =
      inLoop (pairLoop N.monoidal.toTensorAssociator (D.bubble D.twist.hom (𝟙 _)) (𝟙 _)) D.mul :=
  bubble_mul D (rigidityLaw_of_isRibbon hD) (biadjointLaw_of_isRibbon hD) _

/-- The anomaly on the cylinder passes the multiplication, onto the second wire. -/
theorem outLoop_mul_bubble_twist' (hD : D.IsRibbon) :
    outLoop D.mul (D.bubble D.twist.hom (𝟙 _)) =
      inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) (D.bubble D.twist.hom (𝟙 _))) D.mul := by
  rw [← cancel_mono D.braid.hom, outLoop_natural, inLoop_natural, outLoop_comp₂,
    outLoop_mul_bubble_twist hD, ← outLoop_whiskerRight, ← inLoop_bApp, ← inLoop_comp₁]

/-- The anomaly on the cylinder is invertible: the anomaly of the inverse twist is its inverse. -/
theorem bubble_twistInv_comp_bubble_twist (hD : D.IsModular) :
    D.bubble D.twist.inv (𝟙 _) ≫ D.bubble D.twist.hom (𝟙 _) = 𝟙 _ ∧
      D.bubble D.twist.hom (𝟙 _) ≫ D.bubble D.twist.inv (𝟙 _) = 𝟙 _ := by
  set ξ := D.bubble D.twist.hom (𝟙 _) with hξ
  have h : D.bubble D.twist.inv ξ = D.bubble D.twist.inv (𝟙 _) ≫ ξ := by
    rw [bubble_eq_inLoop, bubble_eq_inLoop]
    conv_lhs => rw [← Category.comp_id D.twist.inv, ← Category.id_comp ξ, pairLoop_comp,
      inLoop_comp, hξ, ← outLoop_mul_bubble_twist' hD.1, whiskerLeft_comp, ← outLoop_comp₂,
      Category.assoc, outLoop_natural, outLoop_one, inLoop_one]
    simp only [Category.assoc, ← hξ]
  have h₁ : D.bubble D.twist.inv (𝟙 _) ≫ ξ = 𝟙 _ := by
    rw [← h, hξ, ← bubble_assoc D (rigidityLaw_of_isRibbon hD.1) (biadjointLaw_of_isRibbon hD.1),
      hD.2.2, (pivotalityLaw_of_isRibbon hD.1).1]
  refine ⟨h₁, ?_⟩
  rw [← inLoop_one ξ, inLoop_natural, inLoop_one]
  exact h₁

end BordismPresentation.Signature
