/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.WindowAbsorbs
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.CloseLinear

/-!
# A letter with the left slit above on a closed row

The operator of such a letter with the coupons of the book carries the row at rest closed onto the
product of the pipes to the crossing of its two slots in `C_A`: in the order of the sweep it is a
programme at a window, whose two segments close to the crossing of their pipes.

## Main results

* `FieldTheoryResults.Orbifold.letterOp_rowClose`: the letter on the closed row.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Autonomous
open Braid.BraidGroup (adjSwap)
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (pairProj pairProj_whiskerLeft)
open DefectTQFT.BookCells (couponFront)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The programme of the window of a letter between the gaps and segments of the sweep. -/
def gapsLetter {n : ℕ} (i : Fin (n - 1)) {sl' sl : Fin n → C}
    (h : ∀ s, sl' s = sl (adjSwap n i s)) :
    listObj sweepObj (gapsWord D.T sl') ⟶ listObj sweepObj (gapsWord D.T sl) :=
  (castIso sweepObj ((congrArg (gapsWord D.T) (funext h)).trans
      (gapsWord_windowStart D.T i sl))).hom ≫
    listWhiskerLeft sweepObj (windowFront D.T i sl)
      (windowProgrammeOf θ D.T i sl (windowCoupons D true) (windowBack D.T i sl)) ≫
    (castIso sweepObj (gapsWord_windowEnd D.T i sl).symm).hom

/-- The programme of a window in the sweep is behind the left corner. -/
theorem letterSweep_eq {n : ℕ} (i : Fin (n - 1)) (sl : Fin n → C) :
    letterSweep θ D.T i sl (windowCoupons D true) =
      (D.Tᘁ : C) ◁ gapsLetter D i (sl' := sl ∘ adjSwap n i) (sl := sl) fun _ => rfl := by
  simp only [gapsLetter, MonoidalCategory.whiskerLeft_comp, letterSweep]
  exact congrArg₂ (· ≫ ·) (castIso_cons' sweepObj _ _)
    (congrArg (_ ≫ ·) (castIso_cons' sweepObj _ _))

variable [IsIdempotentComplete C]

/-- A morphism of what the others map to passes the gluing of a segment. -/
theorem glueStrands_whiskerLeft {S R W : C} {P Z Z' : D.CrossingObject}
    (π : pipeStrands D S ⟶ P.X) (q : R ⟶ Z'.X ⊗ W) (c : Z' ⟶ Z) :
    glueStrands D π (q ≫ c.1 ▷ W) = glueStrands D π q ≫ (P ◁ c).1 ▷ W := by
  have e : (π ⊗ₘ (q ≫ c.1 ▷ W)) = (π ⊗ₘ q) ≫ P.X ◁ c.1 ▷ W := by
    rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  simp only [glueStrands, e, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight]
  rw [pairProj_whiskerLeft]

/-- A map behind a segment passes its closing. -/
theorem whisker_segmentClose (S : C) {R R' W : C} {Z Z' : D.CrossingObject} {F : R' ⟶ R}
    {g : R ⟶ (D.Tᘁ : C) ⊗ (Z.X ⊗ W)} {g' : R' ⟶ (D.Tᘁ : C) ⊗ (Z'.X ⊗ W)} {c : Z' ⟶ Z}
    (hF : F ≫ g = g' ≫ (D.Tᘁ : C) ◁ c.1 ▷ W) (l : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T) :
    D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ F ≫ couponFront l _ ≫
        (D.Tᘁ : C) ◁ (D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ g ≫
          glueStrands D (segmentMap D S) (𝟙 (Z.X ⊗ W))) =
      (couponFront l _ ≫ (D.Tᘁ : C) ◁ (D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ g' ≫
          glueStrands D (segmentMap D S) (𝟙 (Z'.X ⊗ W)))) ≫
        (D.Tᘁ : C) ◁ (pipeObject D S ◁ c).1 ▷ W := by
  have e := glueStrands_whiskerLeft D (segmentMap D S) (𝟙 (Z'.X ⊗ W)) c
  rw [Category.id_comp] at e
  rw [whisker_couponFront_assoc]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  refine congrArg (fun t => _ ≫ (D.Tᘁ : C) ◁ t) ?_
  rw [← e, ← Category.comp_id (c.1 ▷ W), ← whisker_glueStrands]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, hF]

/-- The gaps and segments closed, one segment at a time. -/
theorem gapsClose_succ {n : ℕ} (sl : Fin (n + 1) → C) :
    gapsClose D sl =
      (by exact couponFront (leftTurn θ D.T (sideVertex D)) _ ≫ (D.Tᘁ : C) ◁
        (D.T ◁ D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁ gapsClose D (fun s => sl s.succ) ≫
          glueStrands D (segmentMap D ((sl 0)ᘁ : C)) (𝟙 _)) :
        listObj sweepObj (gapsWord D.T sl) ⟶ _) := by
  refine congrArg (fun t => _ ≫ (D.Tᘁ : C) ◁ t) ?_
  have e : ∀ {Q R' : C} (lT : D.T ⊗ ((D.Tᘁ : C) ⊗ Q) ⟶ (D.Tᘁ : C) ⊗ (D.T ⊗ Q))
      (q : D.T ⊗ Q ⟶ (slotsObj fun s : Fin n => pipeObject D ((sl s.succ)ᘁ : C)).X ⊗ R') (S : C),
      D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ lT ≫ glueStrands D (segmentMap D S) q =
        D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (lT ≫ (D.Tᘁ : C) ◁ q) ≫
          glueStrands D (segmentMap D S) (𝟙 _) := fun lT q S => by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_glueStrands,
      Category.comp_id]
  exact e _ _ _

/-- **A letter carries the closed gaps and segments to the crossing of its slots.** -/
theorem gapsLetter_gapsClose : ∀ {n : ℕ} (i : Fin (n - 1)) (sl' sl : Fin n → C)
    (h : ∀ s, sl' s = sl (adjSwap n i s)),
    gapsLetter D i h ≫ gapsClose D sl = gapsClose D sl' ≫ (D.Tᘁ : C) ◁
      (slotCross i true (a := fun s => pipeObject D ((sl s)ᘁ : C))
        (b := fun s => pipeObject D ((sl' s)ᘁ : C))
        fun s => congrArg (fun x => pipeObject D (xᘁ : C)) (h s)).1 ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C))
  | 0, i, _, _, _ => i.elim0
  | 1, i, _, _, _ => i.elim0
  | n + 2, ⟨0, hi⟩, sl', sl, h => by
    obtain ⟨s₀, s₁, t, rfl⟩ : ∃ s₀ s₁ t, sl' = Fin.cons s₀ (Fin.cons s₁ t) :=
      ⟨sl' 0, sl' (Fin.succ 0), fun s => sl' s.succ.succ, by
        funext s; exact Fin.cases rfl (fun s => Fin.cases rfl (fun _ => rfl) s) s⟩
    obtain rfl : s₀ = sl (Fin.succ 0) := (h 0).trans (congrArg sl (Equiv.swap_apply_left _ _))
    obtain rfl : s₁ = sl 0 := (h (Fin.succ 0)).trans (congrArg sl (Equiv.swap_apply_right _ _))
    obtain rfl : t = fun s => sl s.succ.succ := funext fun s => (h s.succ.succ).trans
      (congrArg sl (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
    have key := turnedProgramme_windowClosed D (windowAbsorbs D ((sl (Fin.succ 0))ᘁ : C)
      ((sl 0)ᘁ : C) _) (segmentsClose_left D fun s : Fin n => sl s.succ.succ)
    refine Eq.trans ?_ (key.trans ?_)
    · exact congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))
    · refine congrArg (fun t => _ ≫ (D.Tᘁ : C) ◁ t ▷ _) (congrArg Subtype.val ?_)
      simp only [slotCross]
      refine (Category.id_comp _).symm.trans (congrArg (· ≫ _) ?_)
      change 𝟙 _ = (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ slotsMap fun s : Fin n => 𝟙 _))
      simp only [slotsMap_id, id_tensorHom_id]
  | n + 2, ⟨i + 1, hi⟩, sl', sl, h => by
    obtain ⟨s, t, rfl⟩ : ∃ s t, sl' = Fin.cons s t :=
      ⟨sl' 0, fun s => sl' s.succ, (Fin.cons_self_tail sl').symm⟩
    obtain rfl : s = sl 0 := (h 0).trans
      (congrArg sl (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
    have h' : ∀ s, t s = sl (adjSwap (n + 1) ⟨i, by omega⟩ s).succ := fun s =>
      (h s.succ).trans (congrArg sl (adjSwap_succ_apply i (by omega) s))
    have ih := gapsLetter_gapsClose (n := n + 1) ⟨i, by omega⟩ t (fun s => sl s.succ) h'
    have e : gapsLetter D (n := n + 2) ⟨i + 1, hi⟩ h =
        (by exact D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁
          gapsLetter D (n := n + 1) ⟨i, by omega⟩ h') := by
      have key : ∀ (pre : List (SweepLetter C)) {u v v' w : List (SweepLetter C)} (a : u = v)
          (G : listObj sweepObj v ⟶ listObj sweepObj v') (b : v' = w) (a' : pre ++ u = pre ++ v)
          (b' : pre ++ v' = pre ++ w),
          (castIso sweepObj a').hom ≫ listWhiskerLeft sweepObj pre G ≫
              (castIso sweepObj b').hom =
            listWhiskerLeft sweepObj pre
              ((castIso sweepObj a).hom ≫ G ≫ (castIso sweepObj b).hom) := by
        intro pre u v v' w a G b a' b'
        subst a b
        simp
      exact key (gapWord D.T ++ slotWord D.T (sl 0)) _ _ _ _ _
    rw [e, gapsClose_succ]
    refine (whisker_segmentClose D ((sl 0)ᘁ : C) ih _).trans ?_
    refine congrArg₂ (fun a b => a ≫ (D.Tᘁ : C) ◁ b ▷ _)
      (gapsClose_succ D (Fin.cons (sl 0) t)).symm (congrArg Subtype.val ?_)
    simp only [slotCross]
    exact (MonoidalCategory.id_tensorHom _ _).symm

/-- **The operator of a letter with the left slit above carries the closed row to the crossing of
its two slots.** -/
theorem letterOp_rowClose {n : ℕ} (i : Fin (n - 1)) (sl : Fin n → C) :
    letterOp θ D.T (i, true) sl (windowCoupons D true) ≫ rowClose D sl =
      rowClose D (sl ∘ adjSwap n i) ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
        (slotCross i true (a := fun s => pipeObject D ((sl s)ᘁ : C))
          (b := fun s => pipeObject D (((sl ∘ adjSwap n i) s)ᘁ : C))
          fun _ => rfl).1 ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)) := by
  have chain : ∀ {U V U' V' Z Z' : C} {L : U' ⟶ U} {a : U ⟶ V} {a' : U' ⟶ V'} {m : V' ⟶ V}
      {g : V ⟶ Z} {g' : V' ⟶ Z'} {c : Z' ⟶ Z}, L ≫ a = a' ≫ m → m ≫ g = g' ≫ c →
      L ≫ a ≫ g = (a' ≫ g') ≫ c := fun h₁ h₂ => by rw [reassoc_of% h₁, h₂, Category.assoc]
  refine chain ((letterOp_sweepMap θ D.T i sl _).trans
    (congrArg (_ ≫ ·) (letterSweep_eq D i sl))) ?_
  exact (MonoidalCategory.whiskerLeft_comp ..).symm.trans ((congrArg _
    (gapsLetter_gapsClose D i _ sl fun _ => rfl)).trans (MonoidalCategory.whiskerLeft_comp ..))

end FieldTheoryResults.Orbifold

end
