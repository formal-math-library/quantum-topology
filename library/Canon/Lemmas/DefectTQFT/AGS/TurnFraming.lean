import Canon.Lemmas.DefectTQFT.AGS.BoundaryInvariance
import Mathlib.Algebra.Ring.Parity
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# The framing of a loop in a ribbon rose

The framing of an element `w` is half of `3 T(w) - T(w²) - e(w)`, where `T` is the sum of the
turns and `e` the sum of the exponents: `2 T(w) - T(w²)` is the orientation with which the loop
leaves and reaches the base point.  Automorphisms that fix the boundary word change it by a
homomorphism.

## Main definitions

* `DefectTQFT.turnFraming pos w`: the framing.

## Main results

* `DefectTQFT.IsBoundaryWord.turnFraming_map_mul`: the change is additive.
* `DefectTQFT.IsBoundaryWord.turnFraming_conj`: conjugation by the boundary word changes nothing.
-/

open FreeGroup

namespace DefectTQFT

variable {α : Type*} [DecidableEq α] (pos : α × Bool → ℤ)

omit [DecidableEq α] in
/-- The sum of the exponents of a word. -/
def exponentSum (w : FreeGroup α) : ℤ :=
  Multiplicative.toAdd (FreeGroup.lift (fun _ : α => Multiplicative.ofAdd (1 : ℤ)) w)

omit [DecidableEq α] in
/-- The sum of the exponents is additive. -/
theorem exponentSum_mul (u v : FreeGroup α) :
    exponentSum (u * v) = exponentSum u + exponentSum v := by
  simp [exponentSum]

/-- The framing of an element. -/
def turnFraming (w : FreeGroup α) : ℤ :=
  (3 * rotation pos w - rotation pos (w * w) - exponentSum w) / 2

variable {pos}

omit [DecidableEq α] in
/-- The parity of the sum of the turns of a reduced word. -/
theorem even_turnSum_add (hpos : Function.Injective pos) : ∀ L : List (α × Bool), IsReduced L →
    L ≠ [] → Even (turnSum pos L + L.length + 1)
  | [], _, h => absurd rfl h
  | [a], _, _ => by simp [turnSum]
  | a :: b :: L, hr, _ => by
    have hne : pos b - pos (letterInv a) ≠ 0 := sub_ne_zero.2 fun e =>
      (isReduced_pair_iff a b).1 (List.isChain_cons_cons.1 hr).1 (hpos e)
    have ih := even_turnSum_add hpos (b :: L) (hr.infix (List.suffix_cons a _).isInfix) (by simp)
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [turnSum, turn, Int.sign_eq_neg_one_iff_neg.2 h, List.length_cons] at ih ⊢
      rw [Int.even_iff] at ih ⊢
      push_cast at ih ⊢
      omega
    · simp only [turnSum, turn, Int.sign_eq_one_iff_pos.2 h, List.length_cons] at ih ⊢
      rw [Int.even_iff] at ih ⊢
      push_cast at ih ⊢
      omega

/-- The parity of the sum of the exponents. -/
theorem even_exponentSum_add (w : FreeGroup α) : Even (exponentSum w + w.toWord.length) := by
  have h : ∀ L : List (α × Bool), Even (exponentSum (FreeGroup.mk L) + L.length) := fun L => by
    induction L with
    | nil => simp [exponentSum, ← one_eq_mk]
    | cons x L ih =>
      rw [show x :: L = [x] ++ L from rfl, ← mul_mk, exponentSum_mul, List.length_append]
      rcases x with ⟨a, s⟩
      rw [Int.even_iff] at ih ⊢
      cases s <;> simp [exponentSum] at ih ⊢ <;> omega
  simpa [mk_toWord] using h w.toWord

/-- The doubled framing is even. -/
theorem two_mul_turnFraming (hpos : Function.Injective pos) (w : FreeGroup α) :
    2 * turnFraming pos w = 3 * rotation pos w - rotation pos (w * w) - exponentSum w := by
  refine Int.mul_ediv_cancel' (even_iff_two_dvd.1 ?_)
  by_cases hw : w = 1
  · subst hw; simp [rotation_one, exponentSum]
  have hw2 : w * w ≠ 1 := fun h => hw <| pow_left_injective (show 2 ≠ 0 by norm_num)
    (show w ^ 2 = 1 ^ 2 by simp [pow_two, h])
  obtain ⟨A, B, C, h₁, h₂, h₃⟩ := exists_cancel_toWord w w
  have hl : ((w * w).toWord.length : ℤ) + 2 * C.length = 2 * w.toWord.length := by
    have e₁ := congrArg List.length h₁
    have e₂ := congrArg List.length h₂
    simp only [List.length_append, invRev_length] at e₁ e₂
    rw [h₃, List.length_append]
    push_cast
    omega
  have p₁ := even_turnSum_add hpos w.toWord isReduced_toWord
    (fun h => hw (toWord_eq_nil_iff.1 h))
  have p₂ := even_turnSum_add hpos (w * w).toWord isReduced_toWord
    (fun h => hw2 (toWord_eq_nil_iff.1 h))
  have p₃ := even_exponentSum_add w
  rw [Int.even_iff] at p₁ p₂ p₃ ⊢
  simp only [rotation]
  omega

/-- A generator whose first end comes first has framing `0`. -/
theorem turnFraming_of {a : α} (h : pos (a, true) < pos (a, false)) :
    turnFraming pos (FreeGroup.of a) = 0 := by
  have h2 : (FreeGroup.of a * FreeGroup.of a).toWord = [(a, true), (a, true)] := by
    rw [toWord_mul, toWord_of, IsReduced.reduce_eq (by simp)]
    rfl
  simp [turnFraming, rotation, h2, exponentSum, turnSum, turn, letterInv,
    Int.sign_eq_neg_one_iff_neg.2 (sub_neg.2 h)]

variable {R : List (α × Bool)} {σ : ℤ} (hR : IsBoundaryWord pos R σ)

include hR

/-- **Functoriality of the framing.** -/
theorem IsBoundaryWord.turnFraming_map_mul [Fintype α] [Nonempty α]
    (hpos : Function.Injective pos) (ρ : FreeGroup α ≃* FreeGroup α)
    (hρ : ρ (FreeGroup.mk R) = FreeGroup.mk R) (u v : FreeGroup α) :
    turnFraming pos (ρ (u * v)) - turnFraming pos (u * v) =
      (turnFraming pos (ρ u) - turnFraming pos u) +
        (turnFraming pos (ρ v) - turnFraming pos v) := by
  have h : ∀ w, 2 * (turnFraming pos (ρ w) - turnFraming pos w) =
      (rotation pos (ρ w) - rotation pos w) - (exponentSum (ρ w) - exponentSum w) := fun w => by
    have h₁ := two_mul_turnFraming hpos w
    have h₂ := two_mul_turnFraming hpos (ρ w)
    have h₃ := hR.rotation_map_mul ρ hρ w w
    simp only [_root_.map_mul] at h₃
    linarith
  have h₁ := h (u * v)
  have h₂ := hR.rotation_map_mul ρ hρ u v
  have h₃ := h u
  have h₄ := h v
  simp only [_root_.map_mul, exponentSum_mul] at h₁ h₂ ⊢
  linarith

/-- Conjugation by the boundary word does not change the turns. -/
theorem IsBoundaryWord.rotation_conj (w : FreeGroup α) :
    rotation pos ((FreeGroup.mk R)⁻¹ * w * FreeGroup.mk R) = rotation pos w := by
  by_cases h1 : w = 1
  · rw [h1, mul_one, inv_mul_cancel]
  by_cases hR' : w = FreeGroup.mk R
  · rw [hR', inv_mul_cancel, one_mul]
  have a := hR.rotationDefect_eq (z := (FreeGroup.mk R)⁻¹ * w)
    (fun h => hR' (inv_mul_eq_one.1 h).symm) (fun h => h1 (by simpa using h))
  have b := hR.rotationDefect_eq (z := w⁻¹) (by simpa using h1) (fun h => hR' (inv_injective h))
  have c : rotation pos (w⁻¹ * FreeGroup.mk R) = -rotation pos ((FreeGroup.mk R)⁻¹ * w) := by
    rw [← rotation_inv, mul_inv_rev, inv_inv]
  have d := rotation_inv pos w
  simp only [rotationDefect] at a b
  linarith

/-- Conjugation by the boundary word does not change the framing. -/
theorem IsBoundaryWord.turnFraming_conj (w : FreeGroup α) :
    turnFraming pos ((FreeGroup.mk R)⁻¹ * w * FreeGroup.mk R) = turnFraming pos w := by
  have he : exponentSum ((FreeGroup.mk R)⁻¹ * w * FreeGroup.mk R) = exponentSum w := by
    simp only [exponentSum, _root_.map_mul, _root_.map_inv, toAdd_mul, toAdd_inv]
    ring
  rw [turnFraming, turnFraming, he, hR.rotation_conj w,
    show (FreeGroup.mk R)⁻¹ * w * FreeGroup.mk R * ((FreeGroup.mk R)⁻¹ * w * FreeGroup.mk R) =
      (FreeGroup.mk R)⁻¹ * (w * w) * FreeGroup.mk R by
        simp only [mul_assoc, mul_inv_cancel_left],
    hR.rotation_conj]

end DefectTQFT
