/-
The twists which fix the belt of a new handle pass the handle.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Frame
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardGenus
import Mathlib.Algebra.Group.Subgroup.Defs
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The stabiliser of a new handle

An automorphism of the target of a cell passes it from a group of automorphisms of the source
when the cell followed by it is one of that group followed by the cell; these form a subgroup.
A new handle, twisted at its second tube and along its loop, has that tube as belt: it is passed
by the twist of the tube, by the half twist, by the twist of the tube joining it to the next
torus and by the twists of the other tori.

## Main definitions

* `BordismPresentation.StandardHandle.passing`: the automorphisms which pass a cell.
* `BordismPresentation.StandardHandle.tubeHandle`: a new handle with the tube as belt.

## Main results

* `BordismPresentation.segment_eq_outLoop_of_unit`: a segment twist with a cup at an input.
* `BordismPresentation.StandardHandle.tubeHandle_rightTube`, `tubeHandle_flip`,
  `tubeHandle_joinTube`, `tubeHandle_beforeHom`: what passes the new handle.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation

open Planar

section General

variable {B : Type*} [Bicategory B]

/-- Cells which agree after `h` agree next to a loop which factors through `h`. -/
theorem inLoop_comp_congr {a c d : B} {g : a ⟶ c} {h : c ⟶ a} (p : 𝟙 a ⟶ g ≫ h)
    (q : g ≫ h ⟶ 𝟙 a) {f f' : a ⟶ d} {X Y : f ⟶ f'} (hXY : h ◁ X = h ◁ Y) :
    inLoop (p ≫ q) f ≫ X = inLoop (p ≫ q) f ≫ Y := by
  have e : ∀ Z : f ⟶ f', inLoop (p ≫ q) f ≫ Z =
      (λ_ f).inv ≫ p ▷ f ≫ (α_ g h f).hom ≫ g ◁ (h ◁ Z) ≫ (α_ g h f').inv ≫ q ▷ f' ≫
        (λ_ f').hom := fun Z => by
    calc inLoop (p ≫ q) f ≫ Z = 𝟙 f ⊗≫ p ▷ f ⊗≫ (q ▷ f ≫ 𝟙 a ◁ Z) ⊗≫ 𝟙 f' := by
          simp only [inLoop]; bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  rw [e X, e Y, hXY]

end General

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- **A segment twist with a cup at its second input** is the twist of the second output. -/
theorem segment_eq_outLoop_of_unit (hR : D.RigidityLaw) (hL : D.RibbonLaw)
    (hB : D.BiadjointLaw) :
    N.monoidal.tensorHom (𝟙 D.obj) D.unit ◁ D.dehnTwistII =
      N.monoidal.tensorHom (𝟙 D.obj) D.unit ◁
        outLoop (D.mul ≫ D.comul) (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.hom) := by
  let F := N.monoidal.tensorHom (𝟙 D.obj) D.unit
  let G := N.monoidal.tensorHom (𝟙 D.obj) D.comul
  have hswap : F ◁ outLoop G (pairLoop N.monoidal.toTensorAssociator (𝟙 _)
        (pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 _))) =
      F ◁ outLoop G (pairLoop N.monoidal.toTensorAssociator (𝟙 _)
        (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.hom)) := by
    rw [← outLoop_comp₂, ← outLoop_comp₂,
      ← cancel_mono (N.monoidal.tensorCompLeft D.obj D.unit D.comul).inv,
      outLoop_natural, outLoop_natural, ← tensorMap₂_outLoop_right, ← tensorMap₂_outLoop_right,
      MappingClass.outLoop_unit_comul D hL hB]
  have hmid : F ◁ D.middleCircle D.twist.hom =
      F ◁ outLoop (G ≫ N.monoidal.assocInvApp D.obj D.obj D.obj ≫
          N.monoidal.tensorHom D.mul (𝟙 D.obj))
        (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.hom) := by
    rw [middleCircle_eq, outLoop_comp₂ G, outLoop_comp₂, outLoop_tensor_second,
      ← outLoop_whiskerRight (N.monoidal.assocInvApp D.obj D.obj D.obj), ← pairLoop_id,
      ← inLoop_assocInvApp, ← inLoop_comp₁, ← outLoop_whiskerRight, ← outLoop_whiskerRight]
    show F ◁ (outLoop G _ ▷ _) = F ◁ (outLoop G _ ▷ _)
    rw [← cancel_epi (α_ _ _ _).hom, ← cancel_mono (α_ _ _ _).inv, Category.assoc, Category.assoc,
      ← whisker_assoc, ← whisker_assoc, hswap]
  rw [ModularObjectData.dehnTwistII, whiskerLeft_comp, whiskerLeft_comp, hmid,
    ← whiskerLeft_comp, ← whiskerLeft_comp, outLoop_natural, ← Category.assoc, hR.1.2,
    Category.id_comp]

/-- A tube cut open and joined again turns a segment twist next to it into the twist of the
tube's other half. -/
theorem inLoop_reopen_segment (hR : D.RigidityLaw) (hL : D.RibbonLaw) (hB : D.BiadjointLaw) :
    inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) (D.muDagger ≫ D.mu))
        (D.mul ≫ D.comul) ≫ D.dehnTwistII =
      inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) (D.muDagger ≫ D.mu))
        (D.mul ≫ D.comul) ≫
      outLoop (D.mul ≫ D.comul) (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.hom) := by
  have e : pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) (D.muDagger ≫ D.mu) =
      N.monoidal.leftTensorUnit D.obj D.muDagger ≫ N.monoidal.leftTensorCounit D.obj D.mu := by
    have := leftTensor_hole N.monoidal.toTensorAssociator D.muDagger D.mu (𝟙 _) D.obj
    rw [pairLoop_id, inLoop_id, inLoop_id, whiskerLeft_id, whiskerLeft_id, Category.id_comp,
      Category.id_comp] at this
    exact this.symm
  rw [e]
  exact inLoop_comp_congr _ _ (segment_eq_outLoop_of_unit D hR hL hB)

namespace StandardHandle

open MappingClass

/-- The automorphisms of the target which pass a cell, each coming out as an automorphism of the
source in the subgroup `R`. -/
def passing {C : Type*} [Category C] {X Y : C} (c : X ⟶ Y) (R : Subgroup (Aut X)) :
    Subgroup (Aut Y) where
  carrier := {g | ∃ f ∈ R, f.hom ≫ c = c ≫ g.hom}
  one_mem' := ⟨1, R.one_mem, (Category.id_comp c).trans (Category.comp_id c).symm⟩
  mul_mem' := by
    rintro g g' ⟨f, hR, hf⟩ ⟨f', hR', hf'⟩
    refine ⟨f * f', R.mul_mem hR hR', ?_⟩
    rw [aut_mul_hom, aut_mul_hom, Category.assoc, hf, ← Category.assoc, hf', Category.assoc]
  inv_mem' := by
    rintro g ⟨f, hR, hf⟩
    refine ⟨f⁻¹, R.inv_mem hR, ?_⟩
    rw [aut_inv_hom, aut_inv_hom]
    exact (Iso.inv_comp_eq f).2 (((Iso.eq_comp_inv g).2 hf.symm).trans (Category.assoc _ _ _))

/-- A tube cut open and joined again absorbs the twist of that tube. -/
theorem reopenTube_rightTube (h : D.IsModular) :
    reopenTube D ≫ (rightTube D).hom = reopenTube D := by
  have hθ : (D.muDagger ≫ D.mu) ≫ D.twist.hom = D.muDagger ≫ D.mu := by
    rw [Category.assoc]
    refine congrArg (D.muDagger ≫ ·) ?_
    have hu : outLoop D.unit D.twist.hom = 𝟙 D.unit := by
      rw [outLoop, (twistUnit_of_isRibbon h.1)]
      simp
    calc D.mu ≫ D.twist.hom = D.mu ≫ outLoop (𝟙 _) D.twist.hom := by
          rw [outLoop_one, inLoop_one]
      _ = outLoop (D.counit ≫ D.unit) D.twist.hom ≫ D.mu := (outLoop_natural _ _).symm
      _ = D.mu := by rw [outLoop_comp₂, hu, whiskerLeft_id]; exact Category.id_comp _
  show D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) (D.muDagger ≫ D.mu)) D.mul
      ≫ D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.hom) D.mul = _
  rw [← whiskerLeft_comp, ← inLoop_comp, ← pairLoop_comp, hθ, Category.comp_id]

variable (b : Aut (torus D))

/-- A new handle with the tube as belt: inserted, twisted at the tube and along the loop. -/
def tubeHandle (a : ℕ) : surface D a ⟶ surface D (a + 1) :=
  genus D a ≫ (surfaceHom D (a + 1) (torusAt D (a + 1) 1 (b * rightTube D))).hom

/-- The handle with the tube as belt does not see the twist of the tube. -/
theorem tubeHandle_rightTube (h : D.IsModular) (hb : b.hom = D.dehnTwistA) (a : ℕ) :
    tubeHandle D b a ≫ (surfaceHom D (a + 1) (torusAt D (a + 1) 1 (rightTube D))).hom =
      tubeHandle D b a := by
  have e : D.epsilonDagger ≫ (rightTube D * (b * rightTube D)).hom =
      D.epsilonDagger ≫ (b * rightTube D).hom := by
    simp only [aut_mul_hom, Category.assoc]
    rw [hb, ← Category.assoc (rightTube D).hom, ← Category.assoc D.epsilonDagger,
      epsilonDagger_rightTube_dehnTwistA D h, Category.assoc]
    exact congrArg (D.epsilonDagger ≫ ·) (reopenTube_rightTube D h)
  rw [tubeHandle, Category.assoc, ← aut_mul_hom, ← map_mul, ← map_mul]
  exact genus_torusAt_congr D e a

/-- The half twist exchanging the two feet fixes the handle with the tube as belt. -/
theorem tubeHandle_flip (h : D.IsModular) (hb : b.hom = D.dehnTwistA)
    (hb' : b.inv = dehnTwistAInv D) (a : ℕ) :
    tubeHandle D b a ≫ (surfaceHom D (a + 1)
      (torusAt D (a + 1) 1 (b * rightTube D * rightTube D * b))).hom = tubeHandle D b a := by
  rw [tubeHandle, Category.assoc, ← aut_mul_hom, ← map_mul, ← map_mul]
  refine genus_torusAt_congr D ?_ a
  rw [show b * rightTube D * rightTube D * b * (b * rightTube D) =
      b * rightTube D * (rightTube D * b * b * rightTube D) by group,
    aut_mul_hom, ← Category.assoc, epsilonDagger_halfTwist D h b hb hb']

/-- The handle with the tube as belt is a handle inserted with that tube cut open. -/
theorem tubeHandle_eq (h : D.IsModular) (hb : b.hom = D.dehnTwistA) (a : ℕ) :
    tubeHandle D b a =
      D.unit ◁ ((λ_ (tower D a)).inv ≫ (D.epsilonDagger ≫ reopenTube D) ▷ tower D a) ▷
        D.counit := by
  rw [← epsilonDagger_rightTube_dehnTwistA D h, ← hb]
  show genus D a ≫ D.unit ◁ (((rightTube D).hom ≫ b.hom) ▷ tower D a) ▷ D.counit = _
  dsimp only [genus, surface, tower]
  simp

/-- Next to a handle with the tube as belt, the twist of the tube joining it to the next torus is
the twist of a tube of that torus. -/
theorem reopen_joinTube (h : D.IsRibbon) :
    (λ_ (torus D)).inv ≫ (D.epsilonDagger ≫ reopenTube D) ▷ torus D ≫ (joinTube D h).hom =
      (rightTube D).hom ≫ (λ_ (torus D)).inv ≫ (D.epsilonDagger ≫ reopenTube D) ▷ torus D := by
  obtain ⟨hR, hL, hB⟩ : D.RigidityLaw ∧ D.RibbonLaw ∧ D.BiadjointLaw :=
    ⟨(rigidityLaw_of_isRibbon h), (ribbonLaw_of_isRibbon h), (biadjointLaw_of_isRibbon h)⟩
  let e := pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) (D.muDagger ≫ D.mu)
  let t := pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) D.twist.hom
  calc _ = 𝟙 _ ⊗≫ D.epsilonDagger ▷ torus D ⊗≫
        D.comul ◁ (inLoop e (D.mul ≫ D.comul) ≫ D.dehnTwistII) ▷ D.mul ⊗≫ 𝟙 _ := by
        rw [inLoop_comp₁, joinTube, joinHom, betweenHom_hom, segmentTwist_hom]
        dsimp only [e, reopenTube, bicategoricalComp]
        bicategory
    _ = 𝟙 _ ⊗≫ D.epsilonDagger ▷ torus D ⊗≫
        (D.comul ◁ inLoop e D.mul) ▷ torus D ⊗≫
          (D.comul ≫ D.mul) ◁ (D.comul ◁ inLoop t D.mul) ⊗≫ 𝟙 _ := by
        rw [inLoop_reopen_segment D hR hL hB, inLoop_comp₁, outLoop_comp₂, comp_whiskerRight,
          whisker_assoc D.mul, outLoop_whiskerRight]
        dsimp only [e, t]
        bicategory
    _ = 𝟙 _ ⊗≫ ((D.epsilonDagger ≫ D.comul ◁ inLoop e D.mul) ▷ torus D ≫
          (D.comul ≫ D.mul) ◁ (D.comul ◁ inLoop t D.mul)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
        rw [← whisker_exchange]
        show _ = (D.comul ◁ inLoop t D.mul) ≫ _
        dsimp only [e, reopenTube]
        bicategory

/-- The twist of the tube joining the handle with the tube as belt to the next torus passes
it, as the twist of a tube of that torus. -/
theorem tubeHandle_joinTube (h : D.IsModular) (hb : b.hom = D.dehnTwistA) (a : ℕ) :
    tubeHandle D b (a + 1) ≫ (surfaceHom D (a + 2) (joinAt D (a + 2) 1 (joinTube D h.1))).hom =
      (surfaceHom D (a + 1) (torusAt D (a + 1) 1 (rightTube D))).hom ≫ tubeHandle D b (a + 1) := by
  rw [tubeHandle_eq D b h hb]
  show D.unit ◁ _ ▷ D.counit ≫ D.unit ◁ ((α_ (torus D) (torus D) (tower D a)).inv ≫
      (joinTube D h.1).hom ▷ tower D a ≫ (α_ (torus D) (torus D) (tower D a)).hom) ▷ D.counit =
    D.unit ◁ ((rightTube D).hom ▷ tower D a) ▷ D.counit ≫ _
  erw [← whiskerLeft_comp, ← comp_whiskerRight, ← whiskerLeft_comp, ← comp_whiskerRight]
  refine congrArg (fun x => D.unit ◁ (x ▷ D.counit)) ?_
  have e := reopen_joinTube D h.1
  generalize (joinTube D h.1).hom = J, (rightTube D).hom = R at e ⊢
  dsimp only [tower]
  calc _ = 𝟙 _ ⊗≫ ((λ_ (torus D)).inv ≫ (D.epsilonDagger ≫ reopenTube D) ▷ torus D ≫ J) ▷
        tower D a ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
        rw [e]
        bicategory

/-- Automorphisms of the following tori pass the handle with the tube as belt. -/
theorem tubeHandle_beforeHom (a : ℕ) (z : Aut (tower D a)) :
    (surfaceHom D a z).hom ≫ tubeHandle D b a =
      tubeHandle D b a ≫ (surfaceHom D (a + 1) (beforeHom (torus D) (tower D a) z)).hom := by
  rw [tubeHandle, ← Category.assoc, genus_beforeHom D a z, Category.assoc, Category.assoc,
    ← aut_mul_hom, ← aut_mul_hom]
  erw [← map_mul, ← map_mul]
  exact congrArg (fun x => genus D a ≫ (surfaceHom D (a + 1) x).hom)
    (commute_afterHom_beforeHom (torus D) (tower D a) _ z).eq

/-- The twist of the tube passes the handle with the tube as belt. -/
theorem rightTube_mem_passing (h : D.IsModular) (hb : b.hom = D.dehnTwistA) (a : ℕ)
    (R : Subgroup (Aut (surface D a))) :
    surfaceHom D (a + 1) (torusAt D (a + 1) 1 (rightTube D)) ∈ passing (tubeHandle D b a) R :=
  ⟨1, R.one_mem, (Category.id_comp _).trans (tubeHandle_rightTube D b h hb a).symm⟩

/-- The half twist passes the handle with the tube as belt. -/
theorem flip_mem_passing (h : D.IsModular) (hb : b.hom = D.dehnTwistA)
    (hb' : b.inv = dehnTwistAInv D) (a : ℕ) (R : Subgroup (Aut (surface D a))) :
    surfaceHom D (a + 1) (torusAt D (a + 1) 1 (b * rightTube D * rightTube D * b)) ∈
      passing (tubeHandle D b a) R :=
  ⟨1, R.one_mem, (Category.id_comp _).trans (tubeHandle_flip D b h hb hb' a).symm⟩

/-- The twist of the tube to the next torus passes the handle with the tube as belt. -/
theorem joinTube_mem_passing (h : D.IsModular) (hb : b.hom = D.dehnTwistA) (a : ℕ)
    {R : Subgroup (Aut (surface D (a + 1)))}
    (hR : surfaceHom D (a + 1) (torusAt D (a + 1) 1 (rightTube D)) ∈ R) :
    surfaceHom D (a + 2) (joinAt D (a + 2) 1 (joinTube D h.1)) ∈
      passing (tubeHandle D b (a + 1)) R :=
  ⟨_, hR, (tubeHandle_joinTube D b h hb a).symm⟩

/-- Automorphisms of the following tori pass the handle with the tube as belt. -/
theorem beforeHom_mem_passing (a : ℕ) {R : Subgroup (Aut (surface D a))} (z : Aut (tower D a))
    (hz : surfaceHom D a z ∈ R) :
    surfaceHom D (a + 1) (beforeHom (torus D) (tower D a) z) ∈ passing (tubeHandle D b a) R :=
  ⟨_, hz, tubeHandle_beforeHom D b a z⟩

end StandardHandle

end BordismPresentation
