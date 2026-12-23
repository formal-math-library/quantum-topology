/-
The evaluation of a torus before a pair of copants.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.HoleLantern
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Position
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Slide
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The evaluation of a torus before `Δ`

The inverse segment twist is its own rotation.  So the evaluation of a torus after `m`, given by
the lantern between the holes, is the bend of the evaluation of a torus before `Δ`, and bending
loses nothing.

## Main results

* `BordismPresentation.MappingClass.rotate_inLoop`: a loop at the source of a cell turns into
  one at the target of its rotation.
* `BordismPresentation.MappingClass.isHoleValue`: the evaluation of a torus before `Δ`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {m : b ⟶ a} {d : a ⟶ b}
  (εd : 𝟙 a ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 b) (η : 𝟙 b ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 a)

/-- A loop at the source turns into a loop at the target. -/
theorem rotate_inLoop (l : 𝟙 b ⟶ 𝟙 b) (X : m ≫ d ⟶ m ≫ d) :
    rotate εd ηd η ε (inLoop l (m ≫ d) ≫ X) =
      outLoop (m ≫ d) l ≫ rotate εd ηd η ε X := by
  have e : (η ⊗≫ (m ◁ εd) ▷ d ⊗≫ 𝟙 ((m ≫ d) ≫ m ≫ d)) ≫ inLoop l (m ≫ d) ▷ (m ≫ d) =
      inLoop l (𝟙 b) ≫ (η ⊗≫ (m ◁ εd) ▷ d ⊗≫ 𝟙 ((m ≫ d) ≫ m ≫ d)) := by
    rw [← inLoop_comp₁, ← inLoop_natural]
  simp only [rotate]
  calc _ = 𝟙 _ ⊗≫ (m ≫ d) ◁ ((η ⊗≫ (m ◁ εd) ▷ d ⊗≫ 𝟙 ((m ≫ d) ≫ m ≫ d)) ≫
        inLoop l (m ≫ d) ▷ (m ≫ d)) ⊗≫ (m ≫ d) ◁ X ▷ (m ≫ d) ⊗≫
          m ◁ ε ▷ (d ≫ m ≫ d) ⊗≫ ηd ▷ (m ≫ d) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [e]; simp only [inLoop, outLoop]; bicategory

/-- A cell of `d` whose bend is a loop before `m` followed by one after it. -/
theorem eq_loops_of_bend (hd' : leftZigzag εd ηd = (λ_ d).hom ≫ (ρ_ d).inv) (Z : d ⟶ d)
    (P : 𝟙 b ⟶ 𝟙 b) (t : 𝟙 a ≅ 𝟙 a)
    (e : 𝟙 m ⊗≫ m ◁ εd ⊗≫ m ◁ Z ▷ m ⊗≫ ηd ▷ m ⊗≫ 𝟙 m = inLoop P m ≫ outLoop m t.hom) :
    Z = inLoop t.hom d ≫ outLoop d P := by
  have hb : inLoop t.inv d ≫ Z = outLoop d P := by
    refine Position.eq_outLoop_of_bend εd ηd hd' _ _ ?_
    calc _ = 𝟙 m ⊗≫ m ◁ (εd ≫ inLoop t.inv (d ≫ m)) ⊗≫ m ◁ Z ▷ m ⊗≫ ηd ▷ m ⊗≫ 𝟙 m := by
          rw [inLoop_comp₁]; bicategory
      _ = outLoop m t.inv ≫ (𝟙 m ⊗≫ m ◁ εd ⊗≫ m ◁ Z ▷ m ⊗≫ ηd ▷ m ⊗≫ 𝟙 m) := by
          rw [← inLoop_natural]; simp only [inLoop, outLoop]; bicategory
      _ = _ := by
          rw [e, outLoop_natural_assoc, ← outLoop_comp, t.inv_hom_id, outLoop_id,
            Category.comp_id]
  rw [← hb, ← Category.assoc, ← inLoop_comp, t.hom_inv_id, inLoop_id, Category.id_comp]

end Plain

variable {N : SymMonBicat.{w, v, u}} {D : ModularObjectData N}

/-- **The evaluation of a torus before `Δ`.** -/
theorem isHoleValue (hD : D.IsAnomalyFree)
    (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid) :
    IsHoleValue D := by
  have h := hD.1.1
  have hR := rigidityLaw_of_isRibbon h
  have hB := biadjointLaw_of_isRibbon h
  set p₁ := pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 (𝟙 D.obj)) with hp₁
  set p₂ := pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) D.twist.inv with hp₂
  have he : (leftTube D).hom = D.comul ◁ inLoop p₁ D.mul := rfl
  have hrot : rotate D.epsilonDagger D.etaDagger D.eta D.epsilon D.dehnTwistIIInv =
      D.dehnTwistIIInv := by
    rw [Position.dehnTwistIIInv_eq, rotate_segmentLoopLeft D hR hB,
      ← (segmentLoopLeft_eq_right h).2]
  set Z := 𝟙 D.comul ⊗≫ D.epsilonDagger ▷ D.comul ⊗≫
    D.comul ◁ (inLoop (p₂ ≫ p₁) (D.mul ≫ D.comul) ≫ D.dehnTwistIIInv) ⊗≫
      D.epsilon ▷ D.comul ⊗≫ 𝟙 D.comul with hZ
  have key := holeAfter_tubes hD hH
  simp only [aut_mul_hom, aut_inv_hom, beforeHom_hom, carryHom_inv, sourceHom_hom] at key
  have hs : ∀ x : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj)), (sourceHom D.mul x).inv =
      inLoop x.inv D.mul := fun x => carryHom_inv _ _
  rw [hs] at key
  have hbend : 𝟙 D.mul ⊗≫ D.mul ◁ D.epsilonDagger ⊗≫ D.mul ◁ Z ▷ D.mul ⊗≫
      D.etaDagger ▷ D.mul ⊗≫ 𝟙 D.mul = inLoop (p₂ ≫ p₁) D.mul ≫ outLoop D.mul D.twist.hom := by
    rw [hZ, ← Position.hole_rotate D.epsilonDagger D.etaDagger D.eta D.epsilon hB.1.1,
      rotate_inLoop, hrot, outLoop_natural, inLoop_comp, Category.assoc]
    refine Eq.trans ?_ key
    simp only [holeAfter]
    rw [show (beforeHom D.mul (torus D) (rightTube D)).inv = D.mul ◁ (rightTube D).inv from rfl,
      show (afterHom (D.mul ≫ D.comul) D.mul (segmentTwist D h)).inv =
        D.dehnTwistIIInv ▷ D.mul from rfl, he, rightTube_inv_eq]
    simp only [inLoop, outLoop]
    bicategory
  have hloops := eq_loops_of_bend D.epsilonDagger D.etaDagger hB.2.2.1.1 Z _ D.twist hbend
  unfold IsHoleValue
  calc _ = 𝟙 D.comul ⊗≫ D.epsilonDagger ▷ D.comul ⊗≫
        D.comul ◁ (D.dehnTwistIIInv ≫ inLoop (p₁ ≫ p₂) (D.mul ≫ D.comul)) ⊗≫
          D.epsilon ▷ D.comul ⊗≫ 𝟙 D.comul := by
        rw [he, rightTube_inv_eq, ← hp₂, inLoop_comp]
        simp only [inLoop]
        bicategory
    _ = Z := by
        rw [← inLoop_natural, hZ]
        congr 6
        simp [p₁, p₂, ← pairLoop_comp]
    _ = _ := by
        rw [hloops, ← outLoop_comp, ← hp₁, ← hp₂]
        simp [p₁, p₂, ← pairLoop_comp]

end BordismPresentation.MappingClass
