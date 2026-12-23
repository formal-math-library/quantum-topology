/-
The first handle of a component just inserted.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardInterchange
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.BubbleAssoc
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# A handle just inserted

The cut of a segment twist by a hole next to it is a bubble on one factor.  Hence a handle just
inserted, twisted at a tube and then along its loop, is a handle inserted with that tube cut open
and joined again, for either sign of the two twists alike.  So the half twist which exchanges the
two feet of a new handle fixes it.

## Main results

* `BordismPresentation.cut_segment`: a segment twist next to a hole.
* `BordismPresentation.StandardHandle.epsilonDagger_dehnTwistA`: the loop fixes a new handle.
* `BordismPresentation.StandardHandle.epsilonDagger_rightTube_dehnTwistA`,
  `epsilonDagger_rightTube_dehnTwistAInv`: the two twists.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation

open Planar

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The middle circle is a loop of the three inputs of the pasting. -/
theorem middleCircle_eq (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    D.middleCircle x = N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
      inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _)
        (pairLoop N.monoidal.toTensorAssociator x (𝟙 (𝟙 D.obj))))
        (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) := by
  rw [inLoop_comp₁, inLoop_assocInvApp, outLoop_whiskerRight]
  simp only [ModularObjectData.middleCircle, inLoop, pairLoop, ModularObjectData.factorLoop]
  bicategory

/-- **A segment twist next to a hole.**  With a loop also at the other side of the hole it is
closed to the bubble of the two on the second factor. -/
theorem cut_segment (hB : D.BiadjointLaw) (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    𝟙 D.mul ⊗≫ D.mul ◁ D.epsilonDagger ⊗≫
      (D.frobeniusatorLeftInv ≫ D.middleCircle x ≫ D.frobeniusatorLeft ≫
        outLoop (D.mul ≫ D.comul) (pairLoop N.monoidal.toTensorAssociator (𝟙 _) y)) ▷ D.mul ⊗≫
        D.mul ◁ D.epsilon ⊗≫ 𝟙 D.mul =
      inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) (D.bubble x y)) D.mul := by
  obtain ⟨⟨hl, -⟩, -, ⟨-, hr⟩, -, -⟩ := hB
  have hx : D.middleCircle x ≫ outLoop _ (pairLoop N.monoidal.toTensorAssociator (𝟙 _) y) =
      N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
        inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _)
          (pairLoop N.monoidal.toTensorAssociator x y))
          (N.monoidal.assocInvApp D.obj D.obj D.obj ≫
            N.monoidal.tensorHom D.mul (𝟙 D.obj)) := by
    rw [middleCircle_eq, outLoop_comp₂, ← whiskerLeft_comp, outLoop_comp₂, outLoop_tensor_second,
      ← outLoop_whiskerRight, inLoop_comp₁, inLoop_comp₁, ← pairLoop_id,
      ← inLoop_assocInvApp, ← comp_whiskerRight, ← inLoop_comp, ← pairLoop_comp, ← pairLoop_comp]
    simp
  rw [← outLoop_natural D.frobeniusatorLeft, ← Category.assoc (D.middleCircle x), hx,
    bubble_eq_inLoop, ← leftTensor_hole]
  refine Eq.trans ?_ (paste_middle D.epsilonDagger D.etaDagger D.eta D.epsilon hr hl
    (N.monoidal.leftTensorUnit D.obj D.epsilonDagger)
    (N.monoidal.leftTensorCounit D.obj D.epsilon) (Pseudomonoid.assocInv D.mul D.assoc) _)
  rw [frobeniusatorLeftInv_eq_openSeam, frobeniusatorLeft_eq_closeSeam]

namespace StandardHandle

open MappingClass

/-- A handle just inserted, its second tube twisted by `y`, then twisted along the loop by a
segment twist by `x`. -/
theorem epsilonDagger_insert_segment (hB : D.BiadjointLaw) (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    D.epsilonDagger ≫
      D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) y) D.mul ≫
      (𝟙 _ ⊗≫ D.epsilonDagger ▷ (D.comul ≫ D.mul) ⊗≫
        D.comul ◁ (D.frobeniusatorLeftInv ≫ D.middleCircle x ≫ D.frobeniusatorLeft) ▷ D.mul ⊗≫
          (D.comul ≫ D.mul) ◁ D.epsilon ⊗≫ 𝟙 _) =
      D.epsilonDagger ≫ D.comul ◁
        inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) (D.bubble x y)) D.mul := by
  rw [← cut_segment D hB x y]
  have hZ : ∀ w : D.mul ≫ D.comul ⟶ D.mul ≫ D.comul,
      D.frobeniusatorLeftInv ≫ D.middleCircle x ≫ D.frobeniusatorLeft ≫ w =
        (D.frobeniusatorLeftInv ≫ D.middleCircle x ≫ D.frobeniusatorLeft) ≫ w := fun w => by
    simp only [Category.assoc]
  rw [hZ]
  generalize D.frobeniusatorLeftInv ≫ D.middleCircle x ≫ D.frobeniusatorLeft = Z
  generalize pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) y = e
  calc _ = D.epsilonDagger ⊗≫ (𝟙 D.obj ◁ (D.comul ◁ inLoop e D.mul) ≫
        D.epsilonDagger ▷ (D.comul ≫ D.mul)) ⊗≫ D.comul ◁ Z ▷ D.mul ⊗≫
          (D.comul ≫ D.mul) ◁ D.epsilon ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (D.epsilonDagger ▷ 𝟙 D.obj ≫ (D.comul ≫ D.mul) ◁ D.epsilonDagger) ⊗≫
        D.comul ◁ ((D.mul ≫ D.comul) ◁ inLoop e D.mul ≫ Z ▷ D.mul) ⊗≫
          (D.comul ≫ D.mul) ◁ D.epsilon ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, ← whisker_exchange D.epsilonDagger D.epsilonDagger]
        bicategory
    _ = D.epsilonDagger ⊗≫ D.comul ◁ (D.mul ◁ D.epsilonDagger) ⊗≫
        D.comul ◁ ((Z ≫ outLoop (D.mul ≫ D.comul) e) ▷ D.mul) ⊗≫
          D.comul ◁ (D.mul ◁ D.epsilon) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, ← outLoop_whiskerRight]
        bicategory
    _ = _ := by bicategory

/-- **The loop of a handle fixes the cell which inserts it.** -/
theorem epsilonDagger_dehnTwistA (h : D.IsAnomalyFree) :
    D.epsilonDagger ≫ D.dehnTwistA = D.epsilonDagger := by
  have e := epsilonDagger_insert_segment D (biadjointLaw_of_isRibbon h.1.1) D.twist.inv (𝟙 _)
  rw [bubble_twistInv_eq_id D h, pairLoop_id, inLoop_id, whiskerLeft_id, Category.id_comp,
    Category.comp_id] at e
  exact e

/-- `A` with the segment twist the other way round, its inverse in a modular object. -/
abbrev dehnTwistAInv : D.comul ≫ D.mul ⟶ D.comul ≫ D.mul :=
  𝟙 _ ⊗≫ D.epsilonDagger ▷ (D.comul ≫ D.mul) ⊗≫ D.comul ◁ D.dehnTwistII ▷ D.mul ⊗≫
    (D.comul ≫ D.mul) ◁ D.epsilon ⊗≫ 𝟙 _

/-- The second tube of the torus cut open and joined again. -/
abbrev reopenTube : D.comul ≫ D.mul ⟶ D.comul ≫ D.mul :=
  D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) (D.muDagger ≫ D.mu)) D.mul

/-- **A handle just inserted, twisted at its second tube and along its loop.** -/
theorem epsilonDagger_rightTube_dehnTwistA (h : D.IsModular) :
    D.epsilonDagger ≫ (rightTube D).hom ≫ D.dehnTwistA = D.epsilonDagger ≫ reopenTube D := by
  obtain ⟨hrbn, -, hM⟩ := h
  have hB := biadjointLaw_of_isRibbon hrbn
  rw [reopenTube, ← hM, ← epsilonDagger_insert_segment D hB]
  rfl

/-- **The same with both twists the other way.**  It gives the same cell. -/
theorem epsilonDagger_rightTube_dehnTwistAInv (h : D.IsModular) :
    D.epsilonDagger ≫ (rightTube D).inv ≫ dehnTwistAInv D = D.epsilonDagger ≫ reopenTube D := by
  obtain ⟨hrbn, hM, -⟩ := h
  have hB := biadjointLaw_of_isRibbon hrbn
  rw [reopenTube, ← hM, ← epsilonDagger_insert_segment D hB]
  have hi : (rightTube D).inv =
      D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.inv) D.mul := by
    show D.comul ◁ (((λ_ D.mul).inv ≫
      (ModularObjectData.factorLoop (𝟙 _) D.twist.inv) ▷ D.mul) ≫ (λ_ D.mul).hom) = _
    simp only [inLoop, Category.assoc]
    rfl
  rw [hi]
  rfl

/-- A handle just inserted twisted by an automorphism of the torus which does not change it. -/
theorem genus_torusAt_congr {x y : Aut (torus D)}
    (h : D.epsilonDagger ≫ x.hom = D.epsilonDagger ≫ y.hom) (a : ℕ) :
    genus D a ≫ (surfaceHom D (a + 1) (torusAt D (a + 1) 1 x)).hom =
      genus D a ≫ (surfaceHom D (a + 1) (torusAt D (a + 1) 1 y)).hom := by
  have e : ∀ z : Aut (torus D),
      genus D a ≫ (surfaceHom D (a + 1) (torusAt D (a + 1) 1 z)).hom =
        D.unit ◁ ((λ_ (tower D a)).inv ≫ (D.epsilonDagger ≫ z.hom) ▷ tower D a) ▷ D.counit :=
    fun z => by
      show genus D a ≫ D.unit ◁ (z.hom ▷ tower D a) ▷ D.counit = _
      dsimp only [genus, surface, tower]
      simp
  rw [e, e, h]

/-- **The half twist exchanging the two feet fixes a new handle.**  Here `b` is `A`, with the
inverse as inverse. -/
theorem epsilonDagger_halfTwist (h : D.IsModular) (b : Aut (torus D))
    (hb : b.hom = D.dehnTwistA) (hb' : b.inv = dehnTwistAInv D) :
    D.epsilonDagger ≫ (rightTube D * b * b * rightTube D).hom = D.epsilonDagger := by
  have e := epsilonDagger_rightTube_dehnTwistA D h
  rw [← epsilonDagger_rightTube_dehnTwistAInv D h, ← hb, ← hb'] at e
  simp only [aut_mul_hom]
  calc D.epsilonDagger ≫ (rightTube D).hom ≫ b.hom ≫ b.hom ≫ (rightTube D).hom
      = (D.epsilonDagger ≫ (rightTube D).hom ≫ b.hom) ≫ b.hom ≫ (rightTube D).hom := by
        simp only [Category.assoc]
    _ = (D.epsilonDagger ≫ (rightTube D).inv ≫ b.inv) ≫ b.hom ≫ (rightTube D).hom :=
        congrArg (· ≫ b.hom ≫ (rightTube D).hom) e
    _ = D.epsilonDagger := by
        erw [Category.assoc, Category.assoc, b.inv_hom_id_assoc, (rightTube D).inv_hom_id,
          Category.comp_id]

end StandardHandle

end BordismPresentation
