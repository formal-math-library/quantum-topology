/-
The intervals of a letter and a pair, read with the pair on either side of the letter.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.PairLetter
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.RowPairs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.SkipFormula

/-!
# The intervals of a letter next to a pair

Of three letters the first two or the last two are the ends of a pair, and a pair in front of a
letter is the pair behind it after the letter passes both ends.  The exchange of the first two
letters carries the interval which skips the first letter to the skipped pair, by the lantern and
by merging the letters behind.  So the intervals in front of the pair in front are written by
intervals in front of the pair behind.

## Main results

* `Push.exchange_intervalTwist`: the exchange of the first two letters on intervals.
* `Push.pull_pairFront`: a pair in front of a letter by the pair behind it.
* `Push.pairFront_first`, `Push.pairFront_second`, `Push.pairFront_third`,
  `Push.pairFront_intervalTwist`, `Push.pairFront_skipTwist`: the images of intervals.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

/-- A group identity: a skipped pair carried by a letter which passes a pair. -/
theorem skipImage_eq {G : Type*} [Group G] {A B C S W X a m n p : G} (hB : Commute (m * n) B)
    (ha : Commute a (m * n)) (hp : Commute (A * C⁻¹ * A * X) p)
    (hA : Commute (C⁻¹ * A * X * m * W⁻¹) A) (hS : Commute S W) :
    p⁻¹ * (A * (C⁻¹ * (A * X * p * a * B⁻¹)) * m * n * (S⁻¹ * (A * W * n * a * B⁻¹))⁻¹) =
      C⁻¹ * (A * X * m * S * W⁻¹) :=
  calc
    _ = p⁻¹ * (A * C⁻¹ * A * X) * p * a * (B⁻¹ * (m * n) * B) * a⁻¹ * n⁻¹ * W⁻¹ * A⁻¹ * S := by
      group
    _ = A * C⁻¹ * A * X * (a * (m * n) * a⁻¹) * n⁻¹ * W⁻¹ * A⁻¹ * S := by
      rw [mul_assoc B⁻¹, hB.eq, inv_mul_cancel_left, mul_assoc p⁻¹, hp.eq, inv_mul_cancel_left]
      group
    _ = A * (C⁻¹ * A * X * m * W⁻¹) * A⁻¹ * S := by
      rw [ha.eq, mul_inv_cancel_right]
      group
    _ = C⁻¹ * A * X * m * (W⁻¹ * S) := by
      rw [← hA.eq, mul_inv_cancel_right, mul_assoc]
    _ = _ := by
      rw [← hS.inv_right.eq]
      group

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- A pair in front of a letter is the pair behind it after the letter passes both ends. -/
theorem pull_pairFront (L : List PUnit.{u + 1})
    (y : Aut (row D.mul D.unit (0 : Fin (q + 1)) (letter :: letter :: letter :: L))) :
    (pairFront D q (letter :: L)).pull y =
      (pairPast D q (pairFront D q L)).pull
        ((Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L))
            (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).pull
          (((Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) L)
            (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).lift
              (p := Forest.act D.mul (q + 1) 0)).pull y)) := by
  have h := agrees_pairPast (i := D.unit) (D.unit ≫ D.comul) (x := (0 : Fin (q + 1))) (c := 0)
    (d := 0) (constNest 0 L) (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)
    (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)
  have e := (congrFun (congrArg DFunLike.coe h.pull_eq) y).symm
  rw [Move.pull_comp, Move.pull_comp] at e
  exact e

variable (hr : D.IsRibbon)
  (hh : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
  (hl : HasPlanarColourLaws D (q + 1))
  (ha : ∀ L : List PUnit.{u + 1}, IsMergeAssociative D (Forest.merge D.mul D.assoc (q + 1) 0)
    (row D.mul D.unit (0 : Fin (q + 1)) L))
  (hb : ∀ L : List PUnit.{u + 1}, IsExchangeAbsorbed D (Forest.merge D.mul D.assoc (q + 1) 0)
    (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)
    (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L)))

include hr hh hl ha hb in
/-- **The exchange of the first two letters carries the interval skipping the first to the
skipped pair.** -/
theorem exchange_intervalTwist (L : List PUnit.{u + 1}) {t : ℕ} (ht : 3 ≤ t)
    (ht' : t ≤ L.length + 3) :
    (Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L))
        (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).pull
        (newestInterval D (letter :: letter :: letter :: L) 1 t) =
      skipTwist D q (letter :: letter :: letter :: L) 0 t := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 3 := ⟨t - 3, by omega⟩
  replace ht' : k ≤ L.length := by omega
  clear ht
  induction k generalizing L with
  | zero =>
    have e := letters_lantern (f := row D.mul D.unit (0 : Fin (q + 1)) L) hr hh (ha L) (hb L)
    simp only [skipTwist, newestInterval, intervalTwist, constNest, headSegment, ↓reduceDIte]
    erw [headSegment_zero L (constNest 0 L)]
    exact eq_inv_mul_iff_mul_eq.2 (eq_mul_inv_iff_mul_eq.2 e)
  | succ k ih =>
    obtain ⟨x, L', rfl⟩ : ∃ x L', L = x :: L' := by
      cases L with
      | nil => simp at ht'
      | cons x L' => exact ⟨x, L', rfl⟩
    have h := fun s (hs : s ≤ 2) => rowLift_intervalTwist hl 1
      (carriesFirst_merge (hl.self 0) L' k) hs
    have h₀ := fun s t (hs : s ≤ t) (ht : t ≤ 2) =>
      rowLift_intervalTwist_ends hl 1 (mergeMove D L') hs ht
    have e := congrArg (rowLift D 1 (mergeMove D L')).pull (ih L' (by simpa using ht'))
    have n := (hl.self 0).exchange_natural (mergeMove D L')
      (newestInterval D (letter :: letter :: letter :: L') 1 (k + 3))
    replace e := n.symm.trans e
    simp only [skipTwist, map_mul, map_inv] at e
    rw [show 2 * 1 + (k + 1) = k + 3 by omega, show 2 * 1 + (k + 2) = k + 4 by omega] at h
    erw [h 1 (by omega), h 0 (by omega), h 2 (by omega), h₀ 0 2 (by omega) le_rfl,
      h₀ 1 2 (by omega) le_rfl, h₀ 0 1 (by omega) (by omega)] at e
    exact e

variable (hx : ∀ (L : List PUnit.{u + 1}) x,
    (Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L))
          (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).pull
        (((Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) L)
            (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).lift
              (p := Forest.act D.mul (q + 1) 0)).pull
          ((mergeMove D (letter :: L)).pull x)) =
      ((mergeMove D (q := q) L).lift (p := Forest.act D.mul (q + 1) 0)).pull
        ((Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) L)
          (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).pull x))

include hr hh hl ha hb hx in
/-- The skipped pair in front of a pair is the first pair in front of the pair behind. -/
theorem pairFront_first (L : List PUnit.{u + 1}) :
    (pairFront D q (letter :: L)).pull (skipTwist D q (letter :: letter :: letter :: L) 0 3) =
      (pairPast D q (pairFront D q L)).pull
        (newestInterval D (letter :: letter :: letter :: L) 0 2) := by
  have hs := pull_flip_skip hr hh hl L (ha L) (hb L) (hx L)
  have e : (((Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) L)
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).lift
        (p := Forest.act D.mul (q + 1) 0)).pull
      (skipTwist D q (letter :: letter :: letter :: L) 0 3)) =
      newestInterval D (letter :: letter :: letter :: L) 0 2 := by
    refine Move.pull_injective ((flipMove D q L).lift (p := Forest.act D.mul (q + 1) 0))
      (g := tensorHom (𝟙 D.obj) (swapHead D.obj D.obj (nest (letterValue D) L)))
      (compTensorLeft D.obj _ _ ≪≫
        tensorIso (Iso.refl _) (swapHeadInvolution D.obj D.obj (nest (letterValue D) L)) ≪≫
          tensorId D.obj _) ?_
    rw [Move.pull_lift_cancel (Move.agrees_exchange_flip _)]
    exact hs.symm.trans (congrArg _ (intervalTwist_merge (letter :: L) 0).symm)
  rw [pull_pairFront, e]
  exact congrArg _ ((carriesFirst_exchange (hl.self 0)
    ((hl.self 0).exchange_merge (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L))) 0).pull)

/-- The third letter of a pair in front is the first of the pair behind. -/
theorem pairFront_third (L : List PUnit.{u + 1}) :
    (pairFront D q (letter :: L)).pull
        (newestInterval D (letter :: letter :: letter :: L) 2 3) =
      (pairPast D q (pairFront D q L)).pull
        (newestInterval D (letter :: letter :: letter :: L) 0 1) := by
  rw [pull_pairFront]
  refine congrArg _ ((congrArg _ ((Move.pull_lift _ _).trans
    (congrArg _ ?_))).trans (Move.pull_exchange_second _ D.twist))
  refine (congrArg _ (congrArg (behindLetter _ _) (headSegment_zero L (constNest 0 L)))).trans ?_
  exact Move.pull_exchange_second _ _

/-- The second letter of a pair in front is the third of the pair behind. -/
theorem pairFront_second (L : List PUnit.{u + 1}) :
    (pairFront D q (letter :: L)).pull
        (newestInterval D (letter :: letter :: letter :: L) 1 2) =
      (pairPast D q (pairFront D q L)).pull
        (newestInterval D (letter :: letter :: letter :: L) 2 3) := by
  rw [pull_pairFront]
  refine congrArg _ ((congrArg _ ((Move.pull_lift _ _).trans
    (congrArg _ (Move.pull_exchange_first _ D.twist)))).trans ?_)
  refine (Move.pull_exchange_behind _ _).trans ?_
  exact congrArg (fun y => behindLetter _ _ (behindLetter _ _ y))
    (headSegment_zero L (constNest 0 L)).symm

include hl in
/-- The intervals over the pair and the letter are kept. -/
theorem pairFront_intervalTwist (L : List PUnit.{u + 1}) {t : ℕ} (ht : 3 ≤ t) :
    (pairFront D q (letter :: L)).pull
        (newestInterval D (letter :: letter :: letter :: L) 0 t) =
      (pairPast D q (pairFront D q L)).pull
        (newestInterval D (letter :: letter :: letter :: L) 0 t) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 3 := ⟨t - 3, by omega⟩
  rw [pull_pairFront]
  refine congrArg _ ((congrArg _ (((carriesFirst_exchange (hl.self 0)
    ((hl.self 0).exchange_merge (row D.mul D.unit (0 : Fin (q + 1)) L)) k).behind
      (hl.self 0)).pull)).trans ?_)
  exact (carriesFirst_exchange (hl.self 0)
    ((hl.self 0).exchange_merge (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L))) (k + 1)).pull

include hr hh hl ha hb hx in
/-- **The skipped pair of a pair in front, by intervals in front of the pair behind.** -/
theorem pairFront_skipTwist (L : List PUnit.{u + 1}) {t : ℕ} (ht : 4 ≤ t)
    (ht' : t ≤ L.length + 3) :
    (pairFront D q (letter :: L)).pull (skipTwist D q (letter :: letter :: letter :: L) 0 t) =
      (pairPast D q (pairFront D q L)).pull
        ((newestInterval D (letter :: letter :: letter :: L) 0 3)⁻¹ *
          (newestInterval D (letter :: letter :: letter :: L) 0 t *
            newestInterval D (letter :: letter :: letter :: L) 3 t *
            newestInterval D (letter :: letter :: letter :: L) 2 3 *
            newestInterval D (letter :: letter :: letter :: L) 0 2 *
            (newestInterval D (letter :: letter :: letter :: L) 2 t)⁻¹)) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 4 := ⟨t - 4, by omega⟩
  obtain ⟨x, L', rfl⟩ : ∃ x L', L = x :: L' := by
    cases L with
    | nil => simp at ht'
    | cons x L' => exact ⟨x, L', rfl⟩
  let I := newestInterval D (q := q) (letter :: letter :: letter :: letter :: L')
  let σ := Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) (letter :: letter :: L'))
    (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)
  let σ' := (Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L'))
    (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).lift (p := Forest.act D.mul (q + 1) 0)
  let ν := (mergeMove D (q := q) (letter :: L')).lift (p := Forest.act D.mul (q + 1) 0)
  rw [pull_pairFront]
  refine congrArg _ ?_
  change σ.pull (σ'.pull (skipTwist D q (letter :: letter :: letter :: letter :: L') 0 (k + 4))) =
    (I 0 3)⁻¹ * (I 0 (k + 4) * I 3 (k + 4) * I 2 3 * I 0 2 * (I 2 (k + 4))⁻¹)
  have hs := (carriesFirst_exchange (hl.self 0)
    ((hl.self 0).exchange_merge (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L'))) (k + 1))
  have eA : σ.pull (σ'.pull (I 0 (k + 4))) = I 0 (k + 4) :=
    (congrArg _ (hs.behind (hl.self 0)).pull).trans (carriesFirst_exchange (hl.self 0)
      ((hl.self 0).exchange_merge _) (k + 2)).pull
  have e₀₁ : σ.pull (σ'.pull (I 0 1)) = I 1 2 :=
    (congrArg _ (Move.pull_lift_letterLoop _ D.twist)).trans
      (Move.pull_exchange_first _ D.twist)
  have e₁₂ : σ.pull (σ'.pull (I 1 2)) = I 2 3 :=
    (congrArg _ ((Move.pull_lift _ _).trans
      (congrArg _ (Move.pull_exchange_first _ D.twist)))).trans
        ((Move.pull_exchange_behind _ _).trans
          (congrArg (fun y => behindLetter _ _ (behindLetter _ _ y))
            (headSegment_zero (letter :: L') (constNest 0 (letter :: L'))).symm))
  have eB : σ.pull (σ'.pull (I 1 (k + 4))) =
      skipTwist D q (letter :: letter :: letter :: letter :: L') 0 (k + 4) :=
    (congrArg _ ((Move.pull_lift _ _).trans (congrArg _ hs.pull))).trans
      (exchange_intervalTwist hr hh hl ha hb (letter :: L') (by omega) ht')
  have e₀₂ : σ.pull (σ'.pull (I 0 2)) = I 1 3 := by
    refine ((congrArg (fun y => σ.pull (σ'.pull y))
      (intervalTwist_merge (letter :: letter :: L') 0)).trans (hx _ _)).trans ?_
    exact (congrArg _ (Move.pull_exchange_first _ D.twist)).trans ((Move.pull_lift _ _).trans
      (congrArg _ (intervalTwist_merge (letter :: L') 0).symm))
  have eW : σ.pull (σ'.pull (I 2 (k + 4))) =
      (I 0 3)⁻¹ * (I 0 (k + 4) * I 3 (k + 4) * I 1 3 * I 0 1 * (I 1 (k + 4))⁻¹) := by
    refine ((congrArg (fun y => σ.pull (σ'.pull y))
      (Move.pull_merge_behind (Forest.merge D.mul D.assoc (q + 1) 0) _).symm).trans
        (hx _ (newestInterval D (letter :: letter :: letter :: L') 1 (k + 3)))).trans ?_
    rw [exchange_intervalTwist hr hh hl ha hb L' (by omega) (by simpa using ht')]
    have m₀ : ∀ j, ν.pull (newestInterval D (letter :: letter :: letter :: L') 0 (j + 2)) =
        I 0 (j + 3) := fun j =>
      ((carriesFirst_merge (hl.self 0) (letter :: L') j).behind (hl.self 0)).pull
    have m₁ : ∀ j, ν.pull (newestInterval D (letter :: letter :: letter :: L') 1 (j + 2)) =
        I 1 (j + 3) := fun j => (Move.pull_lift _ _).trans
      (congrArg _ (carriesFirst_merge (hl.self 0) (letter :: L') j).pull)
    have m₂ : ν.pull (newestInterval D (letter :: letter :: letter :: L') 2 (k + 3)) =
        I 3 (k + 4) := (Move.pull_lift _ _).trans (congrArg _ (Move.pull_merge_behind _ _))
    have m₀₁ : ν.pull (newestInterval D (letter :: letter :: letter :: L') 0 1) = I 0 1 :=
      Move.pull_lift_letterLoop _ D.twist
    simp only [skipTwist, map_mul, map_inv]
    erw [m₀ 0, m₀ (k + 1), m₁ (k + 1), m₂, m₁ 0, m₀₁]
  simp only [skipTwist, map_mul, map_inv]
  erw [e₀₂, eA, eW, e₁₂, e₀₁, eB]
  have K := fun s t s' t' h => (hl.self 0).commute_intervalTwist (i := D.unit)
    (letter :: letter :: letter :: letter :: L') s t s' t' h
  exact skipImage_eq
    ((K 2 3 1 (k + 4) (Or.inl (by omega))).mul_left (K 1 2 1 (k + 4) (Or.inl (by omega))))
    ((K 0 1 2 3 (Or.inr (by omega))).mul_right (K 0 1 1 2 (Or.inr le_rfl)))
    (((((K 1 3 0 (k + 4) (Or.inl (by omega))).symm).mul_left
      (K 1 3 0 3 (Or.inl (by omega))).symm.inv_left).mul_left
      (K 1 3 0 (k + 4) (Or.inl (by omega))).symm).mul_left
        (K 1 3 3 (k + 4) (Or.inr le_rfl)).symm)
    (((((K 0 3 0 (k + 4) (Or.inl (by omega))).inv_left.mul_left (Commute.refl _)).mul_left
      (K 3 (k + 4) 0 (k + 4) (Or.inl (by omega)))).mul_left
        (K 2 3 0 (k + 4) (Or.inl (by omega)))).mul_left
          (K 2 (k + 4) 0 (k + 4) (Or.inl (by omega))).inv_left)
    (K 0 2 2 (k + 4) (Or.inr le_rfl))

end BordismPresentation.Push
