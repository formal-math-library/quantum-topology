/-
The twists which fix the circle of a handle about to be removed pass the handle.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardLower
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardStabiliser
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The stabiliser of a handle about to be removed

An automorphism of the source of a cell passes it into a group of automorphisms of the target
when it followed by the cell is the cell followed by one of that group; these form a subgroup.
A handle removed with its second tube as circle is passed by the twist of the tube, the half
twist, the twist of the tube joining it to the next torus and the automorphisms of the other
tori.

## Main definitions

* `BordismPresentation.StandardHandle.passingBack`: the automorphisms which pass a cell.
* `BordismPresentation.StandardHandle.lowerTube`: a handle removed with the tube as circle.

## Main results

* `BordismPresentation.StandardHandle.rightTube_mem_passingBack`, `flip_mem_passingBack`,
  `joinTube_mem_passingBack`, `beforeHom_mem_passingBack`: what passes it.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.StandardHandle

open Planar MappingClass

/-- The automorphisms of the source which pass a cell, each coming out as an automorphism of the
target in the subgroup `R`. -/
def passingBack {C : Type*} [Category C] {X Y : C} (c : X ⟶ Y) (R : Subgroup (Aut Y)) :
    Subgroup (Aut X) where
  carrier := {f | ∃ g ∈ R, f.hom ≫ c = c ≫ g.hom}
  one_mem' := ⟨1, R.one_mem, (Category.id_comp c).trans (Category.comp_id c).symm⟩
  mul_mem' := by
    rintro f f' ⟨g, hR, hg⟩ ⟨g', hR', hg'⟩
    refine ⟨g * g', R.mul_mem hR hR', ?_⟩
    rw [aut_mul_hom, aut_mul_hom, Category.assoc, hg, ← Category.assoc, hg', Category.assoc]
  inv_mem' := by
    rintro f ⟨g, hR, hg⟩
    refine ⟨g⁻¹, R.inv_mem hR, ?_⟩
    rw [aut_inv_hom, aut_inv_hom]
    exact (Iso.inv_comp_eq f).2 (((Iso.eq_comp_inv g).2 hg.symm).trans (Category.assoc _ _ _))

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (b : Aut (torus D))

/-- Automorphisms of a torus which agree before `ε` agree before a handle is removed. -/
theorem torusAt_lower_congr {x y : Aut (torus D)}
    (h : x.hom ≫ D.epsilon = y.hom ≫ D.epsilon) (a : ℕ) :
    (surfaceHom D (a + 1) (torusAt D (a + 1) 1 x)).hom ≫ lower D a =
      (surfaceHom D (a + 1) (torusAt D (a + 1) 1 y)).hom ≫ lower D a := by
  have e : ∀ z : Aut (torus D),
      (surfaceHom D (a + 1) (torusAt D (a + 1) 1 z)).hom ≫ lower D a =
        D.unit ◁ ((z.hom ≫ D.epsilon) ▷ tower D a ≫ (λ_ (tower D a)).hom) ▷ D.counit :=
    fun z => by
      show D.unit ◁ (z.hom ▷ tower D a) ▷ D.counit ≫ lower D a = _
      dsimp only [lower, surface, tower]
      simp
  rw [e, e, h]

/-- A handle removed with the tube as circle: twisted along the loop and at the tube, removed. -/
def lowerTube (a : ℕ) : surface D (a + 1) ⟶ surface D a :=
  (surfaceHom D (a + 1) (torusAt D (a + 1) 1 (rightTube D * b))).hom ≫ lower D a

/-- The twist of the tube passes the handle removed with the tube as circle. -/
theorem rightTube_mem_passingBack (h : D.IsModular) (hb : b.hom = D.dehnTwistA) (a : ℕ)
    (R : Subgroup (Aut (surface D a))) :
    surfaceHom D (a + 1) (torusAt D (a + 1) 1 (rightTube D)) ∈
      passingBack (lowerTube D b a) R := by
  have hc : (rightTube D).hom ≫ reopenTube D = reopenTube D ≫ (rightTube D).hom := by
    show D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.hom) D.mul ≫
        D.comul ◁ inLoop _ D.mul = D.comul ◁ inLoop _ D.mul ≫ D.comul ◁ inLoop _ D.mul
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, inLoop_natural]
    rfl
  refine ⟨1, R.one_mem, ?_⟩
  rw [lowerTube, ← Category.assoc, ← aut_mul_hom, ← map_mul, ← map_mul]
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine torusAt_lower_congr D ?_ a
  simp only [aut_mul_hom, Category.assoc]
  rw [hb, dehnTwistA_rightTube_epsilon D h, ← Category.assoc, hc, reopenTube_rightTube D h]

/-- The half twist passes the handle removed with the tube as circle. -/
theorem flip_mem_passingBack (h : D.IsModular) (hb : b.hom = D.dehnTwistA)
    (hb' : b.inv = dehnTwistAInv D) (a : ℕ) (R : Subgroup (Aut (surface D a))) :
    surfaceHom D (a + 1) (torusAt D (a + 1) 1 (b * rightTube D * rightTube D * b)) ∈
      passingBack (lowerTube D b a) R := by
  refine ⟨1, R.one_mem, ?_⟩
  rw [lowerTube, ← Category.assoc, ← aut_mul_hom, ← map_mul, ← map_mul]
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine torusAt_lower_congr D ?_ a
  rw [show rightTube D * b * (b * rightTube D * rightTube D * b) =
      rightTube D * b * b * rightTube D * (rightTube D * b) by group,
    aut_mul_hom, Category.assoc, halfTwist_epsilon D h b hb hb']

/-- The twist of the tube to the next torus passes the handle removed with the tube as circle, as
the twist of a tube of that torus. -/
theorem joinTube_mem_passingBack (h : D.IsModular) (hb : b.hom = D.dehnTwistA) (a : ℕ)
    {R : Subgroup (Aut (surface D (a + 1)))}
    (hR : surfaceHom D (a + 1) (torusAt D (a + 1) 1 (rightTube D)) ∈ R) :
    surfaceHom D (a + 2) (joinAt D (a + 2) 1 (joinTube D h.1)) ∈
      passingBack (lowerTube D b (a + 1)) R := by
  refine ⟨surfaceHom D (a + 1) (torusAt D (a + 1) 1 (rightTube D)), hR, ?_⟩
  have hl : lowerTube D b (a + 1) = D.unit ◁ ((reopenTube D ≫ D.epsilon) ▷ tower D (a + 1) ≫
      (λ_ (tower D (a + 1))).hom) ▷ D.counit := by
    rw [← dehnTwistA_rightTube_epsilon D h, ← hb]
    show D.unit ◁ ((b.hom ≫ (rightTube D).hom) ▷ tower D (a + 1)) ▷ D.counit ≫
      lower D (a + 1) = _
    dsimp only [lower, surface, tower]
    simp
  obtain ⟨hR, hL, hB⟩ : D.RigidityLaw ∧ D.RibbonLaw ∧ D.BiadjointLaw :=
    ⟨(rigidityLaw_of_isRibbon h.1), (ribbonLaw_of_isRibbon h.1), (biadjointLaw_of_isRibbon h.1)⟩
  let e := pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) (D.muDagger ≫ D.mu)
  let t := pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) D.twist.hom
  have key : (joinTube D h.1).hom ≫ (reopenTube D ≫ D.epsilon) ▷ torus D ≫ (λ_ (torus D)).hom =
      (reopenTube D ≫ D.epsilon) ▷ torus D ≫ (λ_ (torus D)).hom ≫ (rightTube D).hom := by
    calc _ = 𝟙 _ ⊗≫ D.comul ◁ (D.dehnTwistII ≫ inLoop e (D.mul ≫ D.comul)) ▷ D.mul ⊗≫
          D.epsilon ▷ torus D ⊗≫ 𝟙 _ := by
          rw [inLoop_comp₁, joinTube, joinHom, betweenHom_hom, segmentTwist_hom]
          dsimp only [e, reopenTube]
          generalize D.dehnTwistII = Z
          calc _ = 𝟙 _ ⊗≫ (D.comul ◁ Z ▷ D.mul ⊗≫
                (D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _)
                  (D.muDagger ≫ D.mu)) D.mul) ▷ torus D) ⊗≫
                D.epsilon ▷ torus D ⊗≫ 𝟙 _ := by bicategory
            _ = _ := by bicategory
      _ = 𝟙 _ ⊗≫ (D.comul ◁ inLoop e D.mul) ▷ torus D ⊗≫
          ((D.comul ≫ D.mul) ◁ (D.comul ◁ inLoop t D.mul) ≫ D.epsilon ▷ torus D) ⊗≫ 𝟙 _ := by
          rw [← inLoop_natural, inLoop_reopen_segment D hR hL hB, inLoop_comp₁, outLoop_comp₂,
            comp_whiskerRight, whisker_assoc D.mul, outLoop_whiskerRight]
          dsimp only [e, t]
          bicategory
      _ = _ := by
          rw [whisker_exchange]
          show _ = _ ≫ _ ≫ D.comul ◁ inLoop t D.mul
          dsimp only [e, reopenTube]
          bicategory
  rw [hl]
  show D.unit ◁ ((α_ (torus D) (torus D) (tower D a)).inv ≫
      (joinTube D h.1).hom ▷ tower D a ≫ (α_ (torus D) (torus D) (tower D a)).hom) ▷ D.counit ≫ _ =
    _ ≫ D.unit ◁ ((rightTube D).hom ▷ tower D a) ▷ D.counit
  erw [← whiskerLeft_comp, ← comp_whiskerRight, ← whiskerLeft_comp, ← comp_whiskerRight]
  refine congrArg (fun x => D.unit ◁ (x ▷ D.counit)) ?_
  generalize (joinTube D h.1).hom = J, (rightTube D).hom = R at key ⊢
  dsimp only [tower]
  calc _ = 𝟙 _ ⊗≫ (J ≫ (reopenTube D ≫ D.epsilon) ▷ torus D ≫ (λ_ (torus D)).hom) ▷
        tower D a ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
        rw [key]
        bicategory

/-- Automorphisms of the following tori pass the handle removed with the tube as circle. -/
theorem beforeHom_mem_passingBack (a : ℕ) {R : Subgroup (Aut (surface D a))}
    (z : Aut (tower D a)) (hz : surfaceHom D a z ∈ R) :
    surfaceHom D (a + 1) (beforeHom (torus D) (tower D a) z) ∈
      passingBack (lowerTube D b a) R := by
  refine ⟨surfaceHom D a z, hz, ?_⟩
  rw [lowerTube, Category.assoc, ← lower_beforeHom D a z, ← Category.assoc, ← Category.assoc,
    ← aut_mul_hom, ← aut_mul_hom]
  erw [← map_mul, ← map_mul]
  exact congrArg (fun x => (surfaceHom D (a + 1) x).hom ≫ lower D a)
    (commute_afterHom_beforeHom (torus D) (tower D a) _ z).eq

end BordismPresentation.StandardHandle
