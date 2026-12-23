/-
The pair of the first and third of three letters skipping the second, as intervals.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.FlipAbsorbed
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.SegmentCommute
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.TripleLantern

/-!
# The skipped pair as intervals

By the lantern of three letters the twist of the last pair carried past the first letter is a word
in intervals.  As the intervals inside one another commute, that twist carried back by the exchange
of the last two letters is the twist of the first pair.  So the twist of the first pair carried by
the flip of that exchange is the same word.

## Main results

* `Push.pull_flip_skip`: the word, in front of any letters.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- A group identity: a lantern moved by a map which keeps all but the middle pair. -/
theorem skipped_eq_of_lantern {G : Type*} [Group G] (φ : G →* G) {u₀ u₁ B C C' : G}
    (e : u₀ * B * u₁ = C') (h₁ : φ u₁ = u₁) (hC : φ C' = C)
    (hA : φ u₀ = u₁⁻¹ * (u₀⁻¹ * C)) (k₀ : Commute C u₀) (k₁ : Commute C u₁) : φ B = u₀ := by
  have hB : B = u₀⁻¹ * C' * u₁⁻¹ := by rw [← e]; group
  have k₁' : u₁ * C = C * u₁ := k₁.eq.symm
  rw [hB]
  simp only [map_mul, map_inv, h₁, hC, hA, mul_inv_rev, inv_inv]
  rw [show C⁻¹ * u₀ * u₁ * C * u₁⁻¹ = C⁻¹ * u₀ * (u₁ * C) * u₁⁻¹ by group, k₁',
    show C⁻¹ * u₀ * (C * u₁) * u₁⁻¹ = C⁻¹ * (u₀ * C) by group, ← k₀.eq, inv_mul_cancel_left]

/-- The intervals of the first three letters as loops and merges. -/
theorem intervals_triple (L : List PUnit.{u + 1}) :
    let f := row D.mul D.unit (0 : Fin (q + 1)) L
    let P := Forest.act D.mul (q + 1) 0
    let θ : Aut (𝟙 D.obj) := D.twist
    let μ := Forest.merge D.mul D.assoc (q + 1) 0
    let L₃ : List PUnit.{u + 1} := letter :: letter :: letter :: L
    let I := newestInterval D (q := q) L₃
    I 0 1 = letterLoop P (cons P (cons P f)) θ ∧
      I 1 2 = behindLetter P (cons P (cons P f)) (letterLoop P (cons P f) θ) ∧
      I 2 3 = behindLetter P (cons P (cons P f)) (behindLetter P (cons P f) (letterLoop P f θ)) ∧
      I 0 2 = (Move.merge (cons P f) μ).pull (letterLoop P (cons P f) θ) ∧
      I 1 3 = behindLetter P (cons P (cons P f)) ((Move.merge f μ).pull (letterLoop P f θ)) ∧
      I 0 3 = (Move.merge (cons P f) μ).pull ((Move.merge f μ).pull (letterLoop P f θ)) :=
  ⟨rfl, rfl,
    congrArg (fun y => behindLetter _ _ (behindLetter _ _ y)) (headSegment_zero L (constNest 0 L)),
    (intervalTwist_merge (letter :: L) 0).trans
      (congrArg _ (headSegment_zero (letter :: L) (constNest 0 (letter :: L)))),
    congrArg (behindLetter _ _)
      ((intervalTwist_merge L 0).trans (congrArg _ (headSegment_zero L (constNest 0 L)))),
    (intervalTwist_merge (letter :: L) 1).trans
      (congrArg _ ((intervalTwist_merge L 0).trans
        (congrArg _ (headSegment_zero L (constNest 0 L)))))⟩

variable (hr : D.IsRibbon)
  (hh : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
  (hl : HasPlanarColourLaws D (q + 1))

include hr hh in
/-- The lantern of the first three letters, the last pair passed over the first by the exchange. -/
theorem lantern_first_three (L : List PUnit.{u + 1})
    (ha : IsMergeAssociative D (Forest.merge D.mul D.assoc (q + 1) 0)
      (row D.mul D.unit (0 : Fin (q + 1)) L))
    (hb : IsExchangeAbsorbed D (Forest.merge D.mul D.assoc (q + 1) 0)
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)
      (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L))) :
    let I := newestInterval D (q := q) (letter :: letter :: letter :: L)
    I 0 2 * (Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L))
        (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).pull (I 1 3) * I 1 3 =
      I 0 3 * I 2 3 * I 1 2 * I 0 1 := by
  obtain ⟨i₀₁, i₁₂, i₂₃, i₀₂, i₁₃, i₀₃⟩ := intervals_triple (D := D) (q := q) L
  intro I
  simp only [I, i₀₁, i₁₂, i₂₃, i₀₂, i₁₃, i₀₃]
  exact letters_lantern hr hh ha hb

include hr hh hl in
/-- **The pair of the first and third letters skipping the second, as intervals.**  The last law
says that a letter passing the merged pair passes each of its two letters. -/
theorem pull_flip_skip (L : List PUnit.{u + 1})
    (ha : IsMergeAssociative D (Forest.merge D.mul D.assoc (q + 1) 0)
      (row D.mul D.unit (0 : Fin (q + 1)) L))
    (hb : IsExchangeAbsorbed D (Forest.merge D.mul D.assoc (q + 1) 0)
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)
      (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L)))
    (hx : ∀ x, (Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L))
          (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).pull
        (((Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) L)
            (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).lift
              (p := Forest.act D.mul (q + 1) 0)).pull
          ((mergeMove D (letter :: L)).pull x)) =
      ((mergeMove D (q := q) L).lift
          (p := Forest.act D.mul (q + 1) 0)).pull
        ((Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) L)
          (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).pull x)) :
    ((flipMove D q L).lift (p := Forest.act D.mul (q + 1) 0)).pull
        ((mergeMove D (letter :: L)).pull (newestInterval D (letter :: letter :: L) 0 1)) =
      skipTwist D q (letter :: letter :: letter :: L) 0 3 := by
  let f := row D.mul D.unit (0 : Fin (q + 1)) L
  let P := Forest.act D.mul (q + 1) 0
  let θ : Aut (𝟙 D.obj) := D.twist
  let σ := Move.exchange (cons P f) (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)
  let σ' := (Move.exchange f (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).lift (p := P)
  let μ := Forest.merge D.mul D.assoc (q + 1) 0
  let l₀ := letterLoop P (cons P (cons P f)) θ
  let l₁ := behindLetter P (cons P (cons P f)) (letterLoop P (cons P f) θ)
  let l₂ := behindLetter P (cons P (cons P f)) (behindLetter P (cons P f) (letterLoop P f θ))
  let u₀ := (Move.merge (cons P f) μ).pull (letterLoop P (cons P f) θ)
  let u₁ := behindLetter P (cons P (cons P f)) ((Move.merge f μ).pull (letterLoop P f θ))
  let T := (Move.merge (cons P f) μ).pull ((Move.merge f μ).pull (letterLoop P f θ))
  let L₃ : List PUnit.{u + 1} := letter :: letter :: letter :: L
  obtain ⟨i₀₁, i₁₂, i₂₃, i₀₂, i₁₃, i₀₃⟩ :
      newestInterval D (q := q) L₃ 0 1 = l₀ ∧ newestInterval D (q := q) L₃ 1 2 = l₁ ∧
      newestInterval D (q := q) L₃ 2 3 = l₂ ∧ newestInterval D (q := q) L₃ 0 2 = u₀ ∧
      newestInterval D (q := q) L₃ 1 3 = u₁ ∧ newestInterval D (q := q) L₃ 0 3 = T :=
    intervals_triple L
  have K := fun s t s' t' h => (hl.self 0).commute_intervalTwist (i := D.unit) L₃ s t s' t' h
  have e : u₀ * σ.pull u₁ * u₁ = T * l₂ * l₁ * l₀ := letters_lantern hr hh ha hb
  have hσ : ∀ y, σ.pull ((Move.merge (cons P f) μ).pull y) =
      (Move.merge (cons P f) μ).pull y := fun y => by
    have k : Move.Agrees ((Move.merge (cons P f) μ).comp σ) (Move.merge (cons P f) μ) := ⟨_, hb⟩
    rw [← Move.pull_comp, k.pull_eq]
  have hσ' : ∀ y, σ'.pull (((Move.merge f μ).lift (p := P)).pull y) =
      ((Move.merge f μ).lift (p := P)).pull y := fun y => by
    rw [← Move.pull_lift_comp, ((hl.self 0).exchange_merge f).lift.pull_eq]
  have e₁ : σ'.pull u₁ = u₁ := by
    rw [show u₁ = ((Move.merge f μ).lift (p := P)).pull (behindLetter P _ (letterLoop P f θ)) from
      (Move.pull_lift _ _).symm, hσ']
  have eT : σ'.pull T = T := by
    rw [show T = ((Move.merge f μ).lift (p := P)).pull ((Move.merge f μ).pull (letterLoop P f θ))
      from ((hl.self 0).merge_assoc f _).symm, hσ']
  have eA : σ'.pull u₀ = u₁⁻¹ * (u₀⁻¹ * (T * l₂ * l₀ * l₁)) := by
    refine Move.pull_injective σ (swapHeadInvolution D.obj D.obj _) ?_
    have g₀ : σ.pull u₀ = u₀ := hσ _
    have gT : σ.pull T = T := hσ _
    have g₁ : σ.pull l₀ = l₁ := Move.pull_exchange_first _ θ
    have g₂ : σ.pull l₁ = l₀ := Move.pull_exchange_second _ θ
    have g₃ : σ.pull l₂ = l₂ := Move.pull_exchange_behind _ _
    refine (hx _).trans ?_
    rw [Move.pull_exchange_first, Move.pull_lift]
    show u₁ = σ.pull _
    simp only [map_mul, map_inv, g₀, gT, g₁, g₂, g₃]
    rw [← e]
    group
  have eC : σ'.pull (T * l₂ * l₁ * l₀) = T * l₂ * l₀ * l₁ := by
    have g₀ : σ'.pull l₀ = l₀ := Move.pull_lift_letterLoop _ θ
    have g₁ : σ'.pull l₁ = l₂ :=
      (Move.pull_lift _ _).trans (congrArg _ (Move.pull_exchange_first _ θ))
    have g₂ : σ'.pull l₂ = l₁ :=
      (Move.pull_lift _ _).trans (congrArg _ (Move.pull_exchange_second _ θ))
    have k₁ : Commute l₁ (l₂ * l₀) := by
      rw [← i₀₁, ← i₁₂, ← i₂₃]
      exact (K 1 2 2 3 (Or.inr le_rfl)).mul_right (K 0 1 1 2 (Or.inr le_rfl)).symm
    simp only [map_mul, eT, g₀, g₁, g₂]
    rw [mul_assoc T l₁, mul_assoc T, mul_assoc T l₂, mul_assoc T]
    refine congrArg (T * ·) ?_
    rw [mul_assoc, k₁.eq]
  have kC₀ : Commute (T * l₂ * l₀ * l₁) u₀ := by
    rw [← i₀₁, ← i₁₂, ← i₂₃, ← i₀₂, ← i₀₃]
    exact (((K 0 2 0 3 (Or.inl ⟨le_rfl, by omega⟩)).symm.mul_left
      (K 0 2 2 3 (Or.inr le_rfl)).symm).mul_left (K 0 1 0 2 (Or.inl ⟨le_rfl, by omega⟩))).mul_left
        (K 1 2 0 2 (Or.inl ⟨by omega, le_rfl⟩))
  have kC₁ : Commute (T * l₂ * l₀ * l₁) u₁ := by
    rw [← i₀₁, ← i₁₂, ← i₂₃, ← i₁₃, ← i₀₃]
    exact (((K 1 3 0 3 (Or.inl ⟨by omega, le_rfl⟩)).symm.mul_left
      (K 2 3 1 3 (Or.inl ⟨by omega, le_rfl⟩))).mul_left (K 0 1 1 3 (Or.inr le_rfl))).mul_left
        (K 1 2 1 3 (Or.inl ⟨le_rfl, by omega⟩))
  have hB : σ'.pull (σ.pull u₁) = u₀ := skipped_eq_of_lantern σ'.pull e e₁ eC eA kC₀ kC₁
  show ((flipMove D q L).lift (p := P)).pull u₀ = _
  rw [← hB, Move.pull_lift_cancel (Move.agrees_exchange_flip _), skipTwist, i₀₁, i₁₂, i₂₃, i₀₂,
    i₁₃, i₀₃, ← e]
  group

end BordismPresentation.Push
