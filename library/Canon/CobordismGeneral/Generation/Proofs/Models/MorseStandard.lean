import Canon.CobordismGeneral.Generation.Proofs.Models.MorseModel

/-!
# The standard models of Morse points

For slots in each direction the standard model over a family of framings has the intervals
`[-4, -2]` and `[2, 4]`, centre zero, the rows of the framing, its form with all vectors negative
and the framing followed by zeros as labels.

## Main definitions

* `CobordismGeneral.Generation.standardRows`: the rows of a family of framings at a Morse step.
* `CobordismGeneral.Generation.standardMorse θ B`: the standard model.

## Main results

* `CobordismGeneral.Generation.isMorseData_standardMorse`.
-/

open Set Matrix Canon Canon.Bordism CobordismLow

noncomputable section

namespace CobordismGeneral.Generation

variable {n c : ℕ} {P : Type} [TopologicalSpace P]

/-- The rows of a family of framings at a Morse step: none at the top index. -/
def standardRows (B : C(P, FramingSpace c (n + 1))) : Rows P n :=
  if c ≤ n then timedRows B else 0

/-- The rows at a parameter. -/
theorem standardRows_apply (B : C(P, FramingSpace c (n + 1))) (p : P) :
    standardRows B p = morseRow (B p) := by
  unfold standardRows morseRow
  split_ifs <;> rfl

/-- The form of a family of framings at a Morse step is that of the framing. -/
theorem modelForm_self_apply (B : C(P, FramingSpace c (n + 1))) (p : P) :
    modelForm B c p = framingForm (B p).1 :=
  modelBilin_eq_framingForm le_rfl _

/-- On the span a row of the framing squares to at most the standard form. -/
theorem morseRow_sq_le {B : FramingSpace c (n + 1)} {a : Coord (n + 1)}
    (ha : frameProjection B.1 a = a) (j : Fin n) :
    morseRow B a j ^ 2 ≤ -framingForm B.1 a a := by
  rw [framingForm_self_of_mem ha, neg_neg]
  have hn : 0 ≤ framingRows B.1 a ⬝ᵥ framingRows B.1 a :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  by_cases hc : c ≤ n
  · rw [morseRow, if_pos hc, timedRow_apply]
    split_ifs
    · rw [sq]
      exact Finset.single_le_sum (f := fun i ↦ framingRows B.1 a i * framingRows B.1 a i)
        (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ _)
    · simpa using hn
  · simpa [morseRow, hc] using hn

variable {k : Fin (n + 1) → ℕ} (θ : ∀ r, Fin (k r + 1) →o Fin 2)

/-- The standard left end of an interval of a slot. -/
def slotLo (r : Fin (n + 1)) (j : Fin (k r + 1)) : ℝ := if θ r j = 0 then -4 else 2

/-- The standard right end of an interval of a slot. -/
def slotHi (r : Fin (n + 1)) (j : Fin (k r + 1)) : ℝ := if θ r j = 0 then -2 else 4

/-- The standard ends are monotone. -/
theorem monotone_slot_ite {u v : ℝ} (huv : u ≤ v) (r : Fin (n + 1)) :
    Monotone fun j ↦ if θ r j = 0 then u else v := fun i j hij ↦ by
  have := (θ r).monotone hij
  dsimp only
  split_ifs with h h' h' <;> first | exact le_rfl | exact huv | skip
  exact absurd (le_bot_iff.1 (h' ▸ this : θ r i ≤ 0)) h

/-- A standard interval has positive length. -/
theorem slotLo_lt_slotHi (r : Fin (n + 1)) (j : Fin (k r + 1)) : slotLo θ r j < slotHi θ r j := by
  unfold slotLo slotHi
  split_ifs <;> norm_num

variable (P) in
/-- The standard intervals of given slots. -/
def slotGrid : MovingGrid P k where
  lo r j := ContinuousMap.const P (slotLo θ r j)
  hi r j := ContinuousMap.const P (slotHi θ r j)
  lo_lt_hi r j _ := slotLo_lt_slotHi θ r j
  monotone_lo r _ := monotone_slot_ite θ (by norm_num) r
  monotone_hi r _ := monotone_slot_ite θ (by norm_num) r

/-- The standard model over a family of framings. -/
def standardMorse (B : C(P, FramingSpace c (n + 1))) : QuadraticData n P k where
  grid := slotGrid P θ
  centre := 0
  rows := standardRows B
  form := modelForm B c
  label := (framingLabel B).comp ((ContinuousMap.const P 0).prodMk (ContinuousMap.id P))

/-- The labels of the standard model begin with the framing. -/
theorem standardMorse_label (B : C(P, FramingSpace c (n + 1))) (p : P) (i : Fin c) :
    (standardMorse θ B).label p (i.castLE (B p).le) = (B p).1 i := by
  simp [standardMorse, framingLabel]

variable {θ}

/-- **The standard models have Morse data.** -/
theorem isMorseData_standardMorse (hθ : ∀ r, θ r 0 = 0 ∧ θ r (Fin.last _) = 1)
    (B : C(P, FramingSpace c (n + 1))) : (standardMorse θ B).IsMorseData B θ := by
  refine QuadraticData.Separates.isMorseData (fun p a ha i j _ ↦ ?_) ⟨hθ, fun _ r j e ↦ ?_,
    fun _ r j e ↦ ?_⟩ (fun p ↦ ?_) fun p i ↦ ?_
  · have hrow := morseRow_sq_le ha i
    have hgap : (4 : ℝ) ≤ (standardMorse θ B).gap p i.castSucc j := by
      simp only [QuadraticData.gap, standardMorse, slotGrid, slotLo, slotHi]
      split_ifs <;> norm_num
    have hsq : 0 ≤ morseRow (B p) a i ^ 2 := sq_nonneg _
    calc _ = 4 * morseRow (B p) a i ^ 2 := by
          simp [standardMorse, slotGrid, slotLo, (hθ (Fin.last n)).1, standardRows_apply]
      _ ≤ -framingForm (B p).1 a a * (standardMorse θ B).gap p i.castSucc j := by
          rw [mul_comm]
          exact mul_le_mul hrow hgap (by norm_num) (hsq.trans hrow)
      _ = _ := by rw [← modelForm_self_apply]; rfl
  · simp [standardMorse, slotGrid, slotHi, e]
  · simp [standardMorse, slotGrid, slotLo, e]
  · change IsMorseShape (B p) (standardRows B p) (modelForm B c p)
    rw [standardRows_apply, modelForm_self_apply]
    exact isMorseShape_standard (B p)
  · rw [standardMorse_label, frameProjection_framing (B p).2]

end CobordismGeneral.Generation
