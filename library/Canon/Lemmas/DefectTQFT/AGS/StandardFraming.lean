import Canon.DefectTQFT.AGS.CurveMonodromy
import Canon.Lemmas.AGS.CiliumOrder
import Canon.Lemmas.DefectTQFT.AGS.HandleBoundary
import Canon.Lemmas.DefectTQFT.AGS.TurnFraming

/-!
# The framing exponent of the standard graph

On the standard graph of genus `g` the framing exponent of a curve is the turn framing of the
handle positions, and the word around the cilium is the boundary word.  Hence an automorphism
that fixes this word changes the exponent by a homomorphism.

## Main results

* `DefectTQFT.framingExponent_standard`: the comparison.
* `DefectTQFT.framingExponent_map_mul`: functoriality.
-/

open FreeGroup

namespace DefectTQFT

variable {g : ℕ}

/-- The positions are the feet of the standard graph, counted from `1`. -/
theorem handlePosition_eq_letterSource (x : Fin (2 * g) × Bool) :
    handlePosition g x =
      ((AGS.letterSource (GluingPattern.puncturedTorus.rep g) x : ℕ) : ℤ) + 1 := by
  obtain ⟨i, s⟩ := x
  obtain ⟨h₁, h₂⟩ := _root_.AGS.foot_rep_puncturedTorus g i
  cases s <;> simp [handlePosition, AGS.letterSource, h₁, h₂]

/-- The turn sums agree. -/
theorem turnSum_standard : ∀ l : List (Fin (2 * g) × Bool), IsReduced l →
    AGS.turnSum (GluingPattern.puncturedTorus.rep g) l = turnSum (handlePosition g) l
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: l, hr => by
    have ih := turnSum_standard (y :: l) (hr.infix (List.suffix_cons x _).isInfix)
    have hne : y ≠ letterInv x := (isReduced_pair_iff x y).1 (List.isChain_cons_cons.1 hr).1
    have hpos := handlePosition_injective.ne hne
    simp only [AGS.turnSum, List.tail_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih, turnSum]
    congr 1
    simp only [turn, AGS.turnWeight, AGS.letterTarget, letterInv,
      handlePosition_eq_letterSource, Fin.lt_def] at hpos ⊢
    split_ifs with h
    · exact (Int.sign_eq_one_iff_pos.2 (by omega)).symm
    · exact (Int.sign_eq_neg_one_iff_neg.2 (by omega)).symm

/-- The sum of the exponents along the reduced word. -/
theorem sum_toWord_sign {α : Type*} [DecidableEq α] (w : FreeGroup α) :
    (w.toWord.map fun y => if y.2 then (1 : ℤ) else -1).sum = exponentSum w := by
  conv_rhs => rw [← mk_toWord (x := w)]
  generalize w.toWord = L
  induction L with
  | nil => simp [exponentSum, ← one_eq_mk]
  | cons x L ih =>
    rw [show x :: L = [x] ++ L from rfl, ← mul_mk, exponentSum_mul, List.map_append,
      List.sum_append, ih]
    obtain ⟨a, s⟩ := x
    cases s <;> simp [exponentSum]

/-- The framing exponent is the turn framing. -/
theorem framingExponent_standard (w : FreeGroup (Fin (2 * g))) :
    AGS.framingExponent (GluingPattern.puncturedTorus.rep g) w =
      turnFraming (handlePosition g) w := by
  rw [AGS.framingExponent, AGS.endWeight, turnFraming, sum_toWord_sign,
    turnSum_standard _ isReduced_toWord, turnSum_standard _ isReduced_toWord, rotation, rotation]
  congr 1
  ring

/-- The product of the handles is the boundary word. -/
theorem boundaryWord_eq_handleBoundary (g : ℕ) :
    AGS.boundaryWord g = FreeGroup.mk (handleBoundary g) := by
  have hflat : ∀ (l : List (Fin g)) (f : Fin g → List (Fin (2 * g) × Bool)),
      (l.map fun i => FreeGroup.mk (f i)).prod = FreeGroup.mk (l.flatMap f) := fun l f => by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons, List.prod_cons, ih, mul_mk, List.flatMap_cons]
  have hb : handleBoundary g = (List.finRange g).flatMap fun i : Fin g =>
      [((⟨2 * i, by omega⟩, true) : Fin (2 * g) × Bool), (⟨2 * i + 1, by omega⟩, false),
        (⟨2 * i, by omega⟩, false), (⟨2 * i + 1, by omega⟩, true)] := by
    rw [handleBoundary, List.ofFn_congr (Nat.mul_comm 4 g), List.ofFn_mul, List.flatMap_def,
      ← List.ofFn_eq_map]
    refine congrArg List.flatten (List.ofFn_inj.2 (funext fun i => ?_))
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.cast_mk, handleLetter]
    simp [Nat.add_mod]
    omega
  rw [AGS.boundaryWord, hb, ← hflat]
  rfl

/-- **Functoriality of the framing exponent.** -/
theorem framingExponent_map_mul (hg : 1 ≤ g)
    (ρ : FreeGroup (Fin (2 * g)) ≃* FreeGroup (Fin (2 * g)))
    (hρ : ρ (AGS.boundaryWord g) = AGS.boundaryWord g) (u v : FreeGroup (Fin (2 * g))) :
    let N := AGS.framingExponent (GluingPattern.puncturedTorus.rep g)
    N (ρ (u * v)) - N (u * v) = (N (ρ u) - N u) + (N (ρ v) - N v) := by
  have : Nonempty (Fin (2 * g)) := ⟨⟨0, by omega⟩⟩
  rw [boundaryWord_eq_handleBoundary] at hρ
  simp only [framingExponent_standard]
  exact (isBoundaryWord_handleBoundary hg).turnFraming_map_mul handlePosition_injective ρ hρ u v

/-- A generator has exponent `0`. -/
theorem framingExponent_of (i : Fin (2 * g)) :
    AGS.framingExponent (GluingPattern.puncturedTorus.rep g) (.of i) = 0 := by
  rw [framingExponent_standard]
  exact turnFraming_of (by simp [handlePosition])

/-- Conjugation by the word around the cilium does not change the exponent. -/
theorem framingExponent_conj_boundaryWord (hg : 1 ≤ g) (w : FreeGroup (Fin (2 * g))) :
    AGS.framingExponent (GluingPattern.puncturedTorus.rep g)
        ((AGS.boundaryWord g)⁻¹ * w * AGS.boundaryWord g) =
      AGS.framingExponent (GluingPattern.puncturedTorus.rep g) w := by
  simp only [framingExponent_standard, boundaryWord_eq_handleBoundary]
  exact (isBoundaryWord_handleBoundary hg).turnFraming_conj w

end DefectTQFT
