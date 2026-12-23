/-
The joining word of four letters carried along the last two layers of a torus behind it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.JoinPull
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.PairImages

/-!
# The joining word behind a torus

The word joining a pair to two letters is the middle pair of the letters with the two outer pairs
exchanged.  The exchange of the first two letters commutes with what happens behind them, so the
last two layers of a torus at the two letters have to be followed only on three letters.  There
they carry the pair of the first and last letters to the same pair, as two skipped pairs on either
side commute.  So the word does not change when the second letter becomes the end of a further
pair.

## Main results

* `Push.map_joinElement`: images of the joining word.
* `Push.pull_openTorus_lastFlipped`: the pair of three letters behind a torus.
* `Push.pull_openTorus_join`: the joining word behind a torus.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

attribute [local instance] Canon.Bridge.symMon

/-- A homomorphism keeping the intervals of two pairs, moved along the row, keeps their word. -/
theorem map_joinElement {G G' : Type*} [Group G] [Group G'] (φ : G →* G') {I : ℕ → ℕ → G}
    {I' : ℕ → ℕ → G'} {i j : ℕ} (e : ∀ s t, 2 * j ≤ s → s ≤ t → t ≤ 2 * j + 4 →
      φ (I s t) = I' (2 * i + s) (2 * i + t)) :
    φ (joinElement I j) = joinElement I' (i + j) := by
  simp only [joinElement, skipElement, map_mul, map_inv, Nat.mul_add, Nat.add_assoc]
  repeat' rw [e _ _ (by omega) (by omega) (by omega)]

/-- A group identity: the pair of the first and last of three letters behind a torus. -/
theorem flipped_openTorus_eq {G : Type*} [Group G] (I : ℕ → ℕ → G)
    (K : ∀ s t s' t', (s' ≤ s ∧ t ≤ t') ∨ t ≤ s' → Commute (I s t) (I s' t'))
    (hW : Commute (skipElement I 0 3)
      ((I 2 4)⁻¹ * ((I 1 3)⁻¹ * (I 1 4 * I 3 4 * I 1 2 * I 2 3)))) :
    (I 1 4)⁻¹ * (((I 0 3)⁻¹ * (I 0 4 * I 3 4 * I 2 3 * I 0 2 * (I 2 4)⁻¹))⁻¹ *
        (I 0 4 * I 2 3 * I 0 1 * ((I 1 3)⁻¹ * (I 1 4 * I 3 4 * I 2 3 * I 1 2 * (I 2 4)⁻¹)))) =
      (I 1 3)⁻¹ * ((I 0 2)⁻¹ * (I 0 3 * I 2 3 * I 0 1 * I 1 2)) := by
  have hs : ∀ j, j < 4 → ∀ s t, (s ≤ j ∧ j + 1 ≤ t) ∨ t ≤ j ∨ j + 1 ≤ s →
      Commute (I j (j + 1)) (I s t) := fun j _ s t h => by
    rcases h with h | h | h
    · exact K _ _ _ _ (Or.inl h)
    · exact (K _ _ _ _ (Or.inr h)).symm
    · exact K _ _ _ _ (Or.inr h)
  simp only [skipElement, Nat.mul_zero, Nat.zero_add] at hW
  have k₁ : Commute (I 0 3) (I 0 4) := K 0 3 0 4 (Or.inl ⟨le_rfl, by omega⟩)
  have k₂ : Commute (I 1 3) (I 1 4) := K 1 3 1 4 (Or.inl ⟨le_rfl, by omega⟩)
  have k₃ : Commute (I 2 4) (I 1 4) := K 2 4 1 4 (Or.inl ⟨by omega, le_rfl⟩)
  have a₀ := hs 2 (by omega) 0 2 (by omega)
  have a₁ := hs 2 (by omega) 0 3 (by omega)
  have a₂ := (hs 2 (by omega) 1 3 (by omega)).inv_right
  have a₃ := hs 2 (by omega) 0 1 (by omega)
  have a₄ := hs 2 (by omega) 1 2 (by omega)
  have a₅ := hs 2 (by omega) 1 4 (by omega)
  have b₀ := hs 3 (by omega) 0 2 (by omega)
  have b₁ := hs 3 (by omega) 0 3 (by omega)
  have b₂ := (hs 3 (by omega) 1 3 (by omega)).inv_right
  have b₃ := hs 3 (by omega) 0 1 (by omega)
  have b₄ := hs 3 (by omega) 1 2 (by omega)
  have b₅ := hs 3 (by omega) 1 4 (by omega)
  have b₆ := hs 3 (by omega) 2 3 (by omega)
  have d₀ := hs 1 (by omega) 0 2 (by omega)
  have d₁ := hs 1 (by omega) 0 3 (by omega)
  have d₂ := (hs 1 (by omega) 1 3 (by omega)).inv_right
  have d₃ := hs 1 (by omega) 0 1 (by omega)
  have d₅ := hs 1 (by omega) 1 4 (by omega)
  simp only [Nat.reduceAdd] at *
  generalize I 2 3 = a, I 3 4 = b, I 0 1 = c, I 1 2 = d at *
  generalize I 0 2 = p, I 0 3 = u, I 0 4 = T, I 1 3 = z, I 1 4 = n, I 2 4 = P at *
  generalize hS : p⁻¹ * (u * a * d * c * z⁻¹) = W at hW
  generalize hT' : P⁻¹ * (z⁻¹ * (n * b * d * a)) = S at hW
  have hcz : Commute (a * d) (c * z⁻¹) := (a₃.mul_right a₂).mul_left (d₃.mul_right d₂)
  have hWc : Commute (b * d * a) W := by
    rw [← hS]
    exact (((b₀.mul_left d₀).mul_left a₀).inv_right).mul_right
      ((((((b₁.mul_left d₁).mul_left a₁).mul_right
        ((b₆.mul_left a₄.symm).mul_left (Commute.refl a))).mul_right
        ((b₄.mul_left (Commute.refl d)).mul_left a₄)).mul_right
          ((b₃.mul_left d₃).mul_left a₃)).mul_right ((b₂.mul_left d₂).mul_left a₂))
  have hn : n⁻¹ * P = z⁻¹ * (b * d * a) * S⁻¹ := by
    rw [← hT']
    calc n⁻¹ * P = z⁻¹ * (z * n⁻¹) * P := by group
      _ = z⁻¹ * (n⁻¹ * z) * P := by rw [k₂.inv_right.eq]
      _ = _ := by group
  calc _ = n⁻¹ * P * p⁻¹ * a⁻¹ * b⁻¹ * (T⁻¹ * u * T) * a * c * z⁻¹ * n * b * a * d * P⁻¹ := by
        group
    _ = n⁻¹ * P * p⁻¹ * a⁻¹ * b⁻¹ * (u * a) * (c * z⁻¹ * n * b) * a * d * P⁻¹ := by
        rw [show T⁻¹ * u * T = u by rw [mul_assoc, k₁.eq, inv_mul_cancel_left]]; group
    _ = n⁻¹ * P * p⁻¹ * a⁻¹ * (b⁻¹ * a) * u * (c * z⁻¹ * n * b) * a * d * P⁻¹ := by
        rw [← a₁.eq]; group
    _ = n⁻¹ * P * p⁻¹ * b⁻¹ * (u * c * z⁻¹ * n * b) * a * d * P⁻¹ := by
        rw [b₆.inv_left.eq]; group
    _ = n⁻¹ * P * p⁻¹ * u * c * z⁻¹ * (n * (a * d)) * P⁻¹ := by
        rw [← (((b₁.mul_right b₃).mul_right b₂).mul_right b₅).eq]; group
    _ = n⁻¹ * P * (p⁻¹ * (u * ((c * z⁻¹) * (a * d)))) * (n * P⁻¹) := by
        rw [← (a₅.mul_left d₅).eq]; group
    _ = n⁻¹ * P * W * (P⁻¹ * n) := by
        rw [← hcz.eq, ← k₃.inv_left.eq, ← hS]; group
    _ = z⁻¹ * ((b * d * a) * (S⁻¹ * W * S) * (b * d * a)⁻¹) * z := by
        rw [show P⁻¹ * n = (n⁻¹ * P)⁻¹ by group, hn]; group
    _ = z⁻¹ * W * z := by
        rw [mul_assoc S⁻¹, hW.eq, inv_mul_cancel_left, hWc.eq, mul_inv_cancel_right]
    _ = z⁻¹ * (p⁻¹ * (u * a * (c * d))) := by
        rw [← hS, ← d₃.eq]; group
    _ = _ := by group

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

variable (hr : D.IsRibbon)
  (hh : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
  (hl : HasPlanarColourLaws D (q + 1))
  (ha : ∀ L : List PUnit.{u + 1}, IsMergeAssociative D (Forest.merge D.mul D.assoc (q + 1) 0)
    (row D.mul D.unit (0 : Fin (q + 1)) L))
  (hb : ∀ L : List PUnit.{u + 1}, IsExchangeAbsorbed D (Forest.merge D.mul D.assoc (q + 1) 0)
    (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0) (row D.mul D.unit (0 : Fin (q + 1)) L))
  (hf : HasFlipAbsorbed.{w, v, u₁, u} D q)
  (hs : ∀ L : List PUnit.{u + 1},
    ((flipMove D q L).lift (p := Forest.act D.mul (q + 1) 0)).pull
        ((mergeMove D (letter :: L)).pull (newestInterval D (letter :: letter :: L) 0 1)) =
      skipTwist D q (letter :: letter :: letter :: L) 0 3)

include hr hh hl ha hb hf hs

/-- **The pair of the first and last of three letters, behind a torus at the last two.** -/
theorem pull_openTorus_lastFlipped :
    let I₃ := newestInterval D (q := q) [letter.{u}, letter, letter]
    let I := newestInterval D (q := q) [letter.{u}, letter, letter, letter]
    ((pairPastMove D q).lift (p := Forest.act D.mul (q + 1) 0)).pull
        (((mergeMove D [letter.{u}]).lift (p := Forest.act D.mul (q + 1) 0)).pull
          ((I₃ 1 3)⁻¹ * ((I₃ 0 2)⁻¹ * (I₃ 0 3 * I₃ 2 3 * I₃ 0 1 * I₃ 1 2)))) =
      (I 1 3)⁻¹ * ((I 0 2)⁻¹ * (I 0 3 * I 2 3 * I 0 1 * I 1 2)) := by
  intro I₃ I
  let P := Forest.act D.mul (q + 1) 0
  let ν := flipMove.{w, v, u₁, u} D q []
  let φ := ((pairPastMove.{w, v, u₁, u} D q).lift (p := P)).pull.comp
    ((mergeMove D (q := q) [letter.{u}]).lift (p := P)).pull
  let ψ := (pairPastMove.{w, v, u₁, u} D q).pull.comp (mergeMove D (q := q) [letter.{u}]).pull
  have hφ : ∀ x : Aut (row D.mul D.unit (0 : Fin (q + 1)) [letter.{u}, letter]),
      φ (behindLetter P _ x) = behindLetter P _ (ψ x) := fun x => by
    show ((pairPastMove.{w, v, u₁, u} D q).lift (p := P)).pull
      (((mergeMove D (q := q) [letter.{u}]).lift (p := P)).pull (behindLetter P _ x)) = _
    rw [Move.pull_lift (mergeMove D (q := q) [letter.{u}]), Move.pull_lift (pairPastMove D q)]
    rfl
  have c := (carriesFirst_merge (hl.self 0) [letter.{u}] 1).comp
    (carriesNewest_pairPastMove hl hf)
  have φ₁₃ : φ (I₃ 1 3) = I 1 4 :=
    (hφ _).trans (congrArg _ ((Move.pull_comp _ _ _).symm.trans c.pull))
  have φ₀₃ : φ (I₃ 0 3) = I 0 4 := by
    have h₁ := (carriesFirst_merge (μ := Forest.merge D.mul D.assoc (q + 1))
      (i := D.unit) (hl.self 0) [letter.{u}] 1).lift
    have h₂ := (carriesNewest_pairPastMove.{w, v, u₁, u} hl hf).lift
    exact (congrArg ((pairPastMove.{w, v, u₁, u} D q).lift (p := P)).pull h₁).trans h₂
  have φ₀₁ : φ (I₃ 0 1) = I 0 1 := by
    have h₁ : ((mergeMove D (q := q) [letter.{u}]).lift (p := P)).pull (I₃ 0 1) =
        newestInterval D (q := q) [letter.{u}, letter, letter, letter] 0 1 :=
      Move.pull_lift_letterLoop (mergeMove D (q := q) [letter.{u}]) _
    exact (congrArg ((pairPastMove.{w, v, u₁, u} D q).lift (p := P)).pull h₁).trans
      (Move.pull_lift_letterLoop (pairPastMove.{w, v, u₁, u} D q) _)
  let I₂ := newestInterval D (q := q) [letter.{u}, letter]
  have hm : ∀ L : List PUnit.{u + 1}, newestInterval D (q := q) (letter :: letter :: L) 0 2 =
      (mergeMove D L).pull (newestInterval D (letter :: L) 0 1) := fun L => intervalTwist_merge L 0
  -- the moved pair at the pair of a letter and the first of the two
  have π : ∀ x, (pairPastMove.{w, v, u₁, u} D q).pull x =
      (ν.lift (p := P)).pull ((flipMove D q [letter.{u}]).pull x) := fun x => by
    rw [pairPastMove, Move.pull_comp, (Move.agrees_lift_refl _).pull_eq, Move.pull_refl,
      Move.pull_comp]
  have φ₂₃ : φ (I₃ 2 3) = I 2 3 := by
    refine (hφ (I₂ 1 2)).trans (congrArg (behindLetter P _) (show ψ (I₂ 1 2) = I₃ 1 2 from ?_))
    let x := newestInterval D (q := q) [letter.{u}] 0 1
    have h₁ : (mergeMove D (q := q) [letter.{u}]).pull (I₂ 1 2) =
        behindLetter P _ (behindLetter P _ x) := Move.pull_merge_behind _ _
    have h₂ : (flipMove D q [letter.{u}]).pull (behindLetter P _ (behindLetter P _ x)) =
        behindLetter P _ (I₂ 1 2) := Move.pull_exchange_behind _ _
    have h₃ : ν.pull (I₂ 1 2) = I₂ 0 1 := Move.pull_exchange_second _ _
    show (pairPastMove.{w, v, u₁, u} D q).pull ((mergeMove D (q := q) [letter.{u}]).pull _) = _
    rw [h₁, π, h₂, Move.pull_lift, h₃]
    rfl
  have φ₁₂ : φ (I₃ 1 2) = (I 1 3)⁻¹ * (I 1 4 * I 3 4 * I 2 3 * I 1 2 * (I 2 4)⁻¹) := by
    have h₁ : ψ (I₂ 0 1) = skipTwist D q [letter.{u}, letter, letter] 0 3 := by
      show (pairPastMove.{w, v, u₁, u} D q).pull ((mergeMove D (q := q) [letter.{u}]).pull _) = _
      have h₂ : (flipMove D q [letter.{u}]).pull
          ((mergeMove D (q := q) [letter.{u}]).pull (I₂ 0 1)) =
            (mergeMove D (q := q) [letter.{u}]).pull (I₂ 0 1) := by
        rw [← Move.pull_comp, (hf [letter]).pull_eq]
      rw [π, h₂]
      exact hs []
    refine (hφ (I₂ 0 1)).trans ((congrArg (behindLetter P _) h₁).trans ?_)
    rw [skipTwist]; simp only [map_mul, map_inv]; rfl
  have φ₀₂ : φ (I₃ 0 2) = (I 0 3)⁻¹ * (I 0 4 * I 3 4 * I 2 3 * I 0 2 * (I 2 4)⁻¹) := by
    let M := (mergeMove D (q := q) [letter.{u}, letter]).pull
    let J := newestInterval D (q := q) [letter.{u}, letter, letter]
    have m : ∀ t, M (J 0 (t + 1)) = I 0 (t + 2) := fun t => (intervalTwist_merge _ t).symm
    have m' : ∀ s t, M (J (s + 1) (t + 1)) = I (s + 2) (t + 2) := fun s t =>
      Move.pull_merge_behind _ _
    have h₁ : ((mergeMove D (q := q) [letter.{u}]).lift (p := P)).pull (I₃ 0 2) = I 0 3 :=
      (carriesFirst_merge (μ := Forest.merge D.mul D.assoc (q + 1)) (i := D.unit) (hl.self 0)
        [letter.{u}] 0).lift
    have h₂ : ((flipMove D q [letter.{u}]).lift (p := P)).pull (I 0 3) = I 0 3 :=
      (carriesFirst_exchange (i := D.unit) (hl.self 0) (hf [letter]) 0).lift
    have h₃ : ((pairPastMove.{w, v, u₁, u} D q).lift (p := P)).pull (I 0 3) =
        ((ν.lift (p := P)).lift (p := P)).pull (I 0 3) := by
      rw [pairPastMove, Move.pull_lift_comp, (Move.agrees_lift_refl _).lift.pull_eq,
        (Move.agrees_lift_refl _).pull_eq, Move.pull_refl, Move.pull_lift_comp, h₂]
    refine (congrArg ((pairPastMove.{w, v, u₁, u} D q).lift (p := P)).pull h₁).trans (h₃.trans ?_)
    rw [← m 1]
    refine ((hl.self 0).merge_natural ν _).trans ?_
    show M ((ν.lift (p := P)).pull (J 0 2)) = _
    rw [show (ν.lift (p := P)).pull (J 0 2) = skipTwist D q [letter.{u}, letter, letter] 0 3 from
      (congrArg (ν.lift (p := P)).pull (hm [letter])).trans (hs []), skipTwist]
    simp only [map_mul, map_inv]
    exact congrArg₂ (fun x y => x⁻¹ * y) (m 1) (congrArg₂ (fun x y => x * y⁻¹)
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (m 2) (m' 1 2)) (m' 0 1)) (m 0))
      (m' 0 2))
  show φ _ = _
  simp only [map_mul, map_inv, φ₁₃, φ₀₃, φ₀₁, φ₂₃, φ₁₂, φ₀₂]
  have K := (hl.self 0).commute_intervalTwist (i := D.unit) [letter.{u}, letter, letter, letter]
  refine flipped_openTorus_eq I K ?_
  let B := ((flipMove D q [letter.{u}]).lift (p := P)).pull
  have b₀₂ : B (I 0 2) = skipElement I 0 3 :=
    (congrArg B (hm [letter, letter])).trans (hs [letter])
  have b₂₄ : B (I 2 4) = (I 2 4)⁻¹ * ((I 1 3)⁻¹ * (I 1 4 * I 3 4 * I 1 2 * I 2 3)) := by
    refine (Move.pull_lift _ _).trans ?_
    show behindLetter _ _ ((flipMove D q [letter.{u}]).pull (I₃ 1 3)) = _
    rw [pull_flip_last hr hh hl ha hb hf []]
    simp only [map_mul, map_inv]; rfl
  rw [← b₀₂, ← b₂₄]
  exact (K 0 2 2 4 (Or.inr le_rfl)).map B

/-- **The word joining a pair to two letters, behind a torus at the letters.** -/
theorem pull_openTorus_join :
    let P := Forest.act D.mul (q + 1) 0
    (((pairPastMove D q).lift (p := P)).lift (p := P)).pull
        ((((mergeMove D [letter.{u}]).lift (p := P)).lift (p := P)).pull
          (joinElement (newestInterval D (q := q) [letter.{u}, letter, letter, letter]) 0)) =
      joinElement (newestInterval D (q := q) [letter.{u}, letter, letter, letter, letter]) 0 := by
  intro P
  -- the joining word is the middle pair with the outer pairs exchanged
  have hj : ∀ L : List PUnit.{u + 1},
      joinElement (newestInterval D (q := q) (letter :: letter :: letter :: letter :: L)) 0 =
        (Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) (letter :: letter :: L))
          (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).pull (behindLetter P _
            (let J := newestInterval D (q := q) (letter :: letter :: letter :: L);
              (J 1 3)⁻¹ * ((J 0 2)⁻¹ * (J 0 3 * J 2 3 * J 0 1 * J 1 2)))) := fun L => by
    let I := newestInterval D (q := q) (letter :: letter :: letter :: letter :: L)
    let σ := (Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) (letter :: letter :: L))
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).pull
    have b : ∀ s t, behindLetter P _ (newestInterval D (q := q) (letter :: letter :: letter :: L)
      s t) = I (s + 1) (t + 1) := fun _ _ => rfl
    have e₂ : ∀ s t, σ (I (s + 2) (t + 2)) = I (s + 2) (t + 2) := fun s t =>
      Move.pull_exchange_behind _ _
    have e₁₂ : σ (I 1 2) = I 0 1 := Move.pull_exchange_second _ _
    have hb' := fun L => hb (letter :: L)
    have e₃ : σ (I 1 3) = skipElement I 0 3 :=
      exchange_intervalTwist hr hh hl ha hb' (letter :: L) le_rfl (by simp)
    have e₄ : σ (I 1 4) = skipElement I 0 4 :=
      exchange_intervalTwist hr hh hl ha hb' (letter :: L) (by omega) (by simp)
    simp only [map_mul, map_inv, b]
    show _ = (σ (I 2 4))⁻¹ * ((σ (I 1 3))⁻¹ * (σ (I 1 4) * σ (I 3 4) * σ (I 1 2) * σ (I 2 3)))
    rw [e₂ 0 2, e₂ 1 2, e₂ 0 1, e₁₂, e₃, e₄]
    simp only [joinElement, Nat.mul_zero, Nat.zero_add]
    have k : Commute (I 2 3) (I 0 1) :=
      ((hl.self 0).commute_intervalTwist (i := D.unit) _ 0 1 2 3 (Or.inr (by omega))).symm
    rw [mul_assoc _ (I 2 3) (I 0 1), k.eq, ← mul_assoc _ (I 0 1) (I 2 3)]
  rw [hj [], hj [letter]]
  refine (congrArg _ ((hl.self 0).exchange_natural _ _)).trans
    (((hl.self 0).exchange_natural _ _).trans (congrArg _ ?_))
  refine (congrArg _ (Move.pull_lift _ _)).trans ((Move.pull_lift _ _).trans (congrArg _ ?_))
  exact pull_openTorus_lastFlipped hr hh hl ha hb hf hs

end BordismPresentation.Push
