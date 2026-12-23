/-
A pair of middle letters carried past a new pair, as intervals.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.HandleRow
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.RowAlgebra
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.SkipFormula

/-!
# The pair joining two handles, in four letters

In the segment `m ≫ Δ` of two tori the middle circle is the pair of the second letter and the first
end of the new pair, which is moved in front of both letters.  The flips carry that pair to the
word joining two handles: each of them is read by a lantern of three letters, the last pair
passed over the first letter or the first pair over the last one.

## Main definitions

* `Push.pairPastTwoMove`: a new pair moved in front of two letters.

## Main results

* `Push.pull_flip_last`: the last pair of three letters flipped past the first, as intervals.
* `Push.pull_pairPastTwo`: the middle pair is `Push.joinElement`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

attribute [local instance] Canon.Bridge.symMon

/-- A group identity: the initial segment of four letters, skipping the second. -/
theorem joined_segment_eq {G : Type*} [Group G] (I : ℕ → ℕ → G)
    (K : ∀ s t s' t', (s' ≤ s ∧ t ≤ t') ∨ t ≤ s' → Commute (I s t) (I s' t')) :
    (I 0 3)⁻¹ * (I 0 4 * I 3 4 * I 1 2 * skipElement I 0 3 *
        ((I 2 4)⁻¹ * ((I 1 3)⁻¹ * (I 1 4 * I 3 4 * I 1 2 * I 2 3)))⁻¹) = skipElement I 0 4 := by
  have hs : ∀ j, j < 4 → ∀ s t, (s ≤ j ∧ j + 1 ≤ t) ∨ t ≤ j ∨ j + 1 ≤ s →
      Commute (I j (j + 1)) (I s t) := fun j _ s t h => by
    rcases h with h | h | h
    · exact K _ _ _ _ (Or.inl h)
    · exact (K _ _ _ _ (Or.inr h)).symm
    · exact K _ _ _ _ (Or.inr h)
  have b0 := (hs 3 (by omega) 0 2 (by omega)).inv_right
  have b1 := hs 3 (by omega) 0 3 (by omega)
  have b3 := hs 3 (by omega) 1 2 (by omega)
  have b4 := hs 3 (by omega) 0 1 (by omega)
  have b5 := (hs 3 (by omega) 1 3 (by omega)).inv_right
  have d0 := (hs 1 (by omega) 0 2 (by omega)).inv_right
  have d1 := hs 1 (by omega) 0 3 (by omega)
  have d4 := hs 1 (by omega) 0 1 (by omega)
  have d5 := (hs 1 (by omega) 1 3 (by omega)).inv_right
  have a4 := hs 2 (by omega) 0 1 (by omega)
  have a5 := (hs 2 (by omega) 1 3 (by omega)).inv_right
  have a6 := hs 2 (by omega) 1 2 (by omega)
  have k₁ : Commute (I 1 4)⁻¹ (I 1 3) :=
    (K 1 3 1 4 (Or.inl ⟨le_rfl, by omega⟩)).symm.inv_left
  have k₂ : Commute (I 0 4) (I 0 3) := (K 0 3 0 4 (Or.inl ⟨le_rfl, by omega⟩)).symm
  have k₃ : Commute (I 0 2)⁻¹ (I 0 3) := (K 0 2 0 3 (Or.inl ⟨le_rfl, by omega⟩)).inv_left
  have k₄ : Commute (I 1 4)⁻¹ (I 2 4) :=
    (K 2 4 1 4 (Or.inl ⟨by omega, le_rfl⟩)).symm.inv_left
  have k₅ : Commute (I 0 1) (I 2 4) := K _ _ _ _ (Or.inr (by omega))
  have k₆ : Commute (I 1 2) (I 2 4) := K _ _ _ _ (Or.inr le_rfl)
  have k₇ : Commute (I 0 4) (I 0 2)⁻¹ :=
    (K 0 2 0 4 (Or.inl ⟨le_rfl, by omega⟩)).symm.inv_right
  simp only [skipElement, Nat.mul_zero, Nat.zero_add, Nat.reduceAdd] at *
  generalize I 3 4 = b, I 1 2 = d, I 2 3 = a, I 0 1 = c at *
  generalize I 0 2 = p, I 0 3 = u, I 0 4 = T, I 1 3 = v, I 1 4 = w, I 2 4 = P at *
  have hm : Commute (b * d) (p⁻¹ * u) := (b0.mul_left d0).mul_right (b1.mul_left d1)
  have h : Commute (b * d * a) (d * c * v⁻¹) :=
    (((b3.mul_right b4).mul_right b5).mul_left
      (((Commute.refl d).mul_right d4).mul_right d5)).mul_left ((a6.mul_right a4).mul_right a5)
  calc u⁻¹ * (T * b * d * (p⁻¹ * (u * a * d * c * v⁻¹)) * (P⁻¹ * (v⁻¹ * (w * b * d * a)))⁻¹)
      = u⁻¹ * T * (b * d * (p⁻¹ * u)) * (a * d * c * v⁻¹ * a⁻¹ * d⁻¹ * b⁻¹) * (w⁻¹ * v * P) := by
        group
    _ = u⁻¹ * T * p⁻¹ * u * (b * d * a * (d * c * v⁻¹) * (b * d * a)⁻¹) * (w⁻¹ * v * P) := by
        rw [hm.eq]; group
    _ = u⁻¹ * T * p⁻¹ * u * (d * c) * (w⁻¹ * P) := by
        rw [h.eq, mul_inv_cancel_right, k₁.eq]; group
    _ = u⁻¹ * (T * p⁻¹) * u * (d * c * P) * w⁻¹ := by rw [k₄.eq]; group
    _ = u⁻¹ * p⁻¹ * (T * u) * (P * (d * c)) * w⁻¹ := by
        rw [k₇.eq, (k₆.mul_left k₅).eq]; group
    _ = u⁻¹ * (p⁻¹ * u) * T * P * (d * c) * w⁻¹ := by rw [k₂.eq]; group
    _ = p⁻¹ * (T * P * d * c * w⁻¹) := by rw [k₃.eq]; group

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (q : ℕ)

/-- A new pair moved in front of two letters. -/
def pairPastTwoMove :
    Move (row D.mul D.unit (0 : Fin (q + 1)) [letter.{u}, letter, letter, letter])
      (row D.mul D.unit (0 : Fin (q + 1)) [letter.{u}, letter, letter, letter]) :=
  (pairPastMove D q).lift.comp ((flipMove D q [letter, letter]).comp (flipMove D q [letter]).lift)

variable {D q}

/-- Flips commute with what follows them. -/
theorem pull_flip_natural (hl : HasPlanarColourLaws D (q + 1)) {L L' : List PUnit.{u + 1}}
    (ν : Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L))
    (x : Aut (row D.mul D.unit (0 : Fin (q + 1)) (letter :: letter :: L'))) :
    (ν.lift.lift).pull ((flipMove D q L').pull x) =
      (flipMove D q L).pull (((ν.lift (p := Forest.act D.mul (q + 1) 0)).lift).pull x) := by
  let σ := fun L : List PUnit.{u + 1} => Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) L)
    (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)
  have c : ∀ (L : List PUnit.{u + 1}) y, (flipMove D q L).pull ((σ L).pull y) = y := fun L y => by
    rw [← Move.pull_comp, (Move.agrees_exchange_flip _).pull_eq, Move.pull_refl]
  obtain ⟨y, rfl⟩ : ∃ y, (σ L').pull y = x := by
    exact ⟨(flipMove D q L').pull x,
      Move.pull_injective (flipMove D q L') (swapHeadInvolution D.obj D.obj _) (c L' _)⟩
  rw [c, (hl.self 0).exchange_natural ν y, c]

variable (hr : D.IsRibbon)
  (hh : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
  (hl : HasPlanarColourLaws D (q + 1))
  (ha : ∀ L : List PUnit.{u + 1}, IsMergeAssociative D (Forest.merge D.mul D.assoc (q + 1) 0)
    (row D.mul D.unit (0 : Fin (q + 1)) L))
  (hb : ∀ L : List PUnit.{u + 1}, IsExchangeAbsorbed D (Forest.merge D.mul D.assoc (q + 1) 0)
    (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0) (row D.mul D.unit (0 : Fin (q + 1)) L))

include hr hh hl ha hb in
/-- **The last pair of three letters flipped past the first, as intervals.** -/
theorem pull_flip_last (hf : HasFlipAbsorbed.{w, v, u₁, u} D q) (L : List PUnit.{u + 1}) :
    let I := newestInterval D (q := q) (letter :: letter :: letter :: L)
    (flipMove D q (letter :: L)).pull (I 1 3) =
      (I 1 3)⁻¹ * ((I 0 2)⁻¹ * (I 0 3 * I 2 3 * I 0 1 * I 1 2)) := by
  intro I
  let μ := Forest.merge D.mul D.assoc (q + 1) 0
  let σ := Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L))
    (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)
  let F := (flipMove D q (letter :: L)).pull
  have e : I 0 2 * σ.pull (I 1 3) * I 1 3 = I 0 3 * I 2 3 * I 1 2 * I 0 1 :=
    lantern_first_three hr hh L (ha L) (hb _)
  have hF : F (σ.pull (I 1 3)) = I 1 3 := by
    rw [← Move.pull_comp, (Move.agrees_exchange_flip _).pull_eq, Move.pull_refl]
  have h₀₂ : F (I 0 2) = I 0 2 := (carriesFirst_exchange (hl.self 0) (hf (letter :: L)) 0).pull
  have h₀₃ : F (I 0 3) = I 0 3 := (carriesFirst_exchange (hl.self 0) (hf (letter :: L)) 1).pull
  obtain ⟨i₀₁, i₁₂, i₂₃, -, -, -⟩ := intervals_triple (D := D) (q := q) L
  have g₀ : F (I 0 1) = I 1 2 := by
    simp only [I, i₀₁, i₁₂]; exact Move.pull_exchange_first _ _
  have g₁ : F (I 1 2) = I 0 1 := by
    simp only [I, i₀₁, i₁₂]; exact Move.pull_exchange_second _ _
  have g₂ : F (I 2 3) = I 2 3 := by
    simp only [I, i₂₃]; exact Move.pull_exchange_behind _ _
  have h := congrArg F e
  simp only [map_mul, hF, h₀₂, h₀₃, g₀, g₁, g₂] at h
  show F (I 1 3) = _
  rw [← h]
  group

include hr hh hl ha hb in
/-- **The middle pair carried past a new pair joins the two handles.** -/
theorem pull_pairPastTwo (hf : HasFlipAbsorbed.{w, v, u₁, u} D q)
    (hs : ∀ L : List PUnit.{u + 1},
      ((flipMove D q L).lift (p := Forest.act D.mul (q + 1) 0)).pull
          ((mergeMove D (letter :: L)).pull (newestInterval D (letter :: letter :: L) 0 1)) =
        skipTwist D q (letter :: letter :: letter :: L) 0 3) :
    let I := newestInterval D (q := q) [letter.{u}, letter, letter, letter]
    (pairPastTwoMove D q).pull (I 1 3) = joinElement I 0 := by
  intro I
  let I₃ := newestInterval D (q := q) [letter.{u}, letter, letter]
  let E : List PUnit.{u + 1} := []
  let A := (flipMove D q [letter.{u}, letter]).pull
  let B := ((flipMove D q [letter.{u}]).lift (p := Forest.act D.mul (q + 1) 0)).pull
  let ν := flipMove.{w, v, u₁, u} D q E
  let P := Forest.act D.mul (q + 1) 0
  let C := ((ν.lift (p := P)).lift (p := P)).pull
  have hm : ∀ L : List PUnit.{u + 1}, newestInterval D (q := q) (letter :: letter :: L) 0 2 =
      (mergeMove D L).pull (newestInterval D (letter :: L) 0 1) := fun L => intervalTwist_merge L 0
  -- a flip behind a letter, on intervals behind that letter
  have hB : ∀ s t, B (I (s + 1) (t + 1)) =
      behindLetter _ _ ((flipMove D q [letter.{u}]).pull (I₃ s t)) := fun s t => Move.pull_lift _ _
  have hC : ∀ s t, C (I (s + 1) (t + 1)) =
      behindLetter _ _ ((ν.lift (p := Forest.act D.mul (q + 1) 0)).pull (I₃ s t)) :=
    fun s t => Move.pull_lift _ _
  have h3 : (ν.lift (p := Forest.act D.mul (q + 1) 0)).pull (I₃ 0 2) =
      skipTwist D q [letter.{u}, letter, letter] 0 3 :=
    (congrArg _ ((hm [letter]).trans (congrArg _
      (show newestInterval D (q := q) [letter.{u}, letter] 0 1 = _ from rfl)))).trans (hs E)
  -- the reordered flips
  have e : (pairPastTwoMove D q).pull (I 1 3) = B (C (A (I 1 3))) := by
    rw [pairPastTwoMove, Move.pull_comp, Move.pull_comp]
    refine congrArg B ?_
    show A _ = C (A _)
    rw [show (pairPastMove D q).lift.pull (I 1 3) = C (I 1 3) from
      (Move.pull_lift _ _).trans ((congrArg _ ?_).trans (Move.pull_lift _ _).symm)]
    · exact (pull_flip_natural hl ν _).symm
    · rw [pairPastMove, Move.pull_comp, Move.pull_comp, (Move.agrees_lift_refl _).pull_eq,
        Move.pull_refl]
      exact congrArg _ (carriesFirst_exchange (hl.self 0) (hf [letter]) 0).pull
  -- the first flip
  have hA : A (I 1 3) = (I 1 3)⁻¹ * ((I 0 2)⁻¹ * (I 0 3 * I 2 3 * I 0 1 * I 1 2)) :=
    pull_flip_last hr hh hl ha hb hf [letter]
  -- the other two flips
  have h₃ : (flipMove D q [letter.{u}]).pull (I₃ 1 3) =
      (I₃ 1 3)⁻¹ * ((I₃ 0 2)⁻¹ * (I₃ 0 3 * I₃ 2 3 * I₃ 0 1 * I₃ 1 2)) :=
    pull_flip_last hr hh hl ha hb hf E
  have f₀₁ : (flipMove D q [letter.{u}]).pull (I₃ 0 1) = I₃ 1 2 :=
    Move.pull_exchange_first _ _
  have f₁₂ : (flipMove D q [letter.{u}]).pull (I₃ 1 2) = I₃ 0 1 :=
    Move.pull_exchange_second _ _
  have f₂₃ : (flipMove D q [letter.{u}]).pull (I₃ 2 3) = I₃ 2 3 := Move.pull_exchange_behind _ _
  have f₀₂ : (flipMove D q [letter.{u}]).pull (I₃ 0 2) = I₃ 0 2 :=
    (carriesFirst_exchange (hl.self 0) (hf [letter]) 0).pull
  have f₀₃ : (flipMove D q [letter.{u}]).pull (I₃ 0 3) = I₃ 0 3 :=
    (carriesFirst_exchange (hl.self 0) (hf [letter]) 1).pull
  have b : ∀ s t, I (s + 1) (t + 1) = behindLetter _ _ (I₃ s t) := fun _ _ => rfl
  have b₂₃ : B (I 2 3) = I 1 2 := by rw [hB 1 2, f₁₂, ← b]
  have b₃₄ : B (I 3 4) = I 3 4 := by rw [hB 2 3, f₂₃, ← b]
  have b₁₂ : B (I 1 2) = I 2 3 := by rw [hB 0 1, f₀₁, ← b]
  have b₀₁ : B (I 0 1) = I 0 1 := Move.pull_lift_letterLoop _ _
  have b₁₃ : B (I 1 3) = I 1 3 := by rw [hB 0 2, f₀₂, ← b]
  have b₂₄ : B (I 2 4) = (I 2 4)⁻¹ * ((I 1 3)⁻¹ * (I 1 4 * I 3 4 * I 1 2 * I 2 3)) := by
    rw [hB 1 3, h₃]; simp only [map_mul, map_inv]; rfl
  have b₁₄ : B (I 1 4) = I 1 4 := by rw [hB 0 3, f₀₃, ← b]
  have b₀₃ : B (I 0 3) = I 0 3 :=
    ((carriesFirst_exchange (hl.self 0) (hf [letter]) 0).behind (hl.self 0)).pull
  have b₀₄ : B (I 0 4) = I 0 4 :=
    ((carriesFirst_exchange (hl.self 0) (hf [letter]) 1).behind (hl.self 0)).pull
  have b₀₂ : B (I 0 2) = skipElement I 0 3 :=
    (congrArg B (hm [letter, letter])).trans (hs [letter])
  have c₀₂ : C (I 0 2) = I 0 2 :=
    (((CarriesFirst.zero (L := [letter.{u}, letter]) (L' := [letter.{u}, letter]) ν).behind
      (hl.self 0)).behind (hl.self 0)).pull
  have c₀₁ : C (I 0 1) = I 0 1 := Move.pull_lift_letterLoop _ _
  have c₁₂ : C (I 1 2) = I 1 2 := by
    rw [hC 0 1, b]; exact congrArg _ (Move.pull_lift_letterLoop _ _)
  have c₂₃ : C (I 2 3) = I 3 4 := by
    rw [hC 1 2]
    exact congrArg _ ((Move.pull_lift _ _).trans (congrArg _ (Move.pull_exchange_first _ _)))
  have c₁₃ : C (I 1 3) = behindLetter _ _ (skipTwist D q [letter.{u}, letter, letter] 0 3) := by
    rw [hC 0 2, h3]
  have c₁₃' : C (I 1 3) = (I 1 3)⁻¹ * (I 1 4 * I 3 4 * I 2 3 * I 1 2 * (I 2 4)⁻¹) := by
    rw [c₁₃, skipTwist]; simp only [map_mul, map_inv]; rfl
  have c₀₃ : C (I 0 3) = (I 0 3)⁻¹ * (I 0 4 * I 3 4 * I 2 3 * I 0 2 * (I 2 4)⁻¹) := by
    let M := (mergeMove D (q := q) [letter.{u}, letter]).pull
    have m : ∀ t, M (I₃ 0 (t + 1)) = I 0 (t + 2) := fun t => (intervalTwist_merge _ t).symm
    have m' : ∀ s t, M (I₃ (s + 1) (t + 1)) = I (s + 2) (t + 2) := fun s t =>
      Move.pull_merge_behind _ _
    rw [← m 1]
    refine ((hl.self 0).merge_natural ν _).trans ?_
    show M ((ν.lift (p := Forest.act D.mul (q + 1) 0)).pull (I₃ 0 2)) = _
    rw [h3, skipTwist]
    simp only [map_mul, map_inv]
    exact congrArg₂ (fun x y => x⁻¹ * y) (m 1) (congrArg₂ (fun x y => x * y⁻¹)
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (m 2) (m' 1 2)) (m' 0 1)) (m 0))
      (m' 0 2))
  have K := (hl.self 0).commute_intervalTwist (i := D.unit) [letter.{u}, letter, letter, letter]
  have p₁₃ : B (C (I 1 3)) = I 2 4 := by
    rw [c₁₃']
    simp only [map_mul, map_inv, b₁₃, b₁₄, b₃₄, b₂₃, b₁₂, b₂₄]
    have k₁ : Commute (I 1 4) (I 1 3) := (K 1 3 1 4 (Or.inl ⟨le_rfl, by omega⟩)).symm
    calc _ = (I 1 3)⁻¹ * (I 1 4 * I 3 4 * I 1 2 * I 2 3 * (I 2 3)⁻¹ * (I 1 2)⁻¹ * (I 3 4)⁻¹ *
          (I 1 4)⁻¹ * I 1 3) * I 2 4 := by group
      _ = _ := by group
  have p₀₃ : B (C (I 0 3)) = skipElement I 0 4 := by
    rw [c₀₃]
    simp only [map_mul, map_inv, b₀₃, b₀₄, b₃₄, b₂₃, b₀₂, b₂₄]
    exact joined_segment_eq I K
  rw [e, hA]
  simp only [map_mul, map_inv, p₁₃, p₀₃, c₀₂, b₀₂, c₂₃, b₃₄, c₀₁, b₀₁, c₁₂, b₁₂]
  simp only [joinElement, Nat.mul_zero, Nat.zero_add]
  rw [mul_assoc _ (I 0 1) (I 2 3), mul_assoc _ (I 2 3) (I 0 1),
    (K 0 1 2 3 (Or.inr (by omega))).eq]

end BordismPresentation.Push
