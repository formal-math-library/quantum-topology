/-
The signs with which a path across an annular diagram meets a circle of a state.
-/
import Canon.Lemmas.Diagram.AnnularWeight

/-!
# The signs of the meetings with a circle

Every circle of a state of a planar code has two sides, and the path of an annular diagram passes
from one to the other at every meeting.  So the meetings, counted with the signs of the passages,
add up to zero if the circle is trivial and to `1` or `-1` if it is essential.

## Main definitions and results

* `Checks.AnnularDiagrams.sum_sign_eq_zero_iff`: the sum of the signs vanishes exactly for trivial
  circles.
* `Checks.AnnularDiagrams.dartSign`, `Checks.AnnularDiagrams.loopSign`: the signs for a circle
  through crossings and for one without.
-/

open Diagram

namespace Checks.AnnularDiagrams

variable (A : AnnularPD)

/-- The passages of the path through the sides of one piece, measured by a function `G` with values
between zero and one on the faces of the piece, add up to the difference of two values of `G`. -/
theorem abs_sum_sub_le_one {G : A.toPD.Side → ℚ} (hface : ∀ a b, A.toPD.SameFace a b → G a = G b)
    (h01 : ∀ a, 0 ≤ G a ∧ G a ≤ 1) (q : Finset A.toPD.Crossing ⊕ Fin A.toPD.loops) :
    |∑ m : Fin A.gamma.length, if A.sidePiece (A.gamma.get m) = q then
      G (A.gamma.get m) - G (A.toPD.otherSide (A.gamma.get m)) else 0| ≤ 1 := by
  classical
  set F : Fin A.gamma.length → ℚ := fun m => if A.sidePiece (A.gamma.get m) = q then
    G (A.gamma.get m) - G (A.toPD.otherSide (A.gamma.get m)) else 0 with hF
  set S : ℕ → ℚ := fun t =>
    ∑ m ∈ Finset.univ.filter fun m : Fin A.gamma.length => (m : ℕ) < t, F m with hS
  have key : ∀ t ≤ A.gamma.length,
      ((∀ m : Fin A.gamma.length, (m : ℕ) < t → A.sidePiece (A.gamma.get m) ≠ q) ∧
        S t = 0) ∨
      ∃ f l : Fin A.gamma.length, (l : ℕ) < t ∧ A.sidePiece (A.gamma.get l) = q ∧
        (∀ m, l < m → (m : ℕ) < t → A.sidePiece (A.gamma.get m) ≠ q) ∧
        S t =
          G (A.gamma.get f) - G (A.toPD.otherSide (A.gamma.get l)) := by
    intro t ht
    induction t with
    | zero => exact .inl ⟨fun m hm => absurd hm (Nat.not_lt_zero _), by simp [hS]⟩
    | succ t ih =>
      set i : Fin A.gamma.length := ⟨t, ht⟩ with hi
      have hsum : S (t + 1) = S t + F i := by
        have hset : (Finset.univ.filter fun m : Fin A.gamma.length => (m : ℕ) < t + 1) =
            insert i (Finset.univ.filter fun m : Fin A.gamma.length => (m : ℕ) < t) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hi,
            Fin.ext_iff]
          omega
        simp only [hS]
        rw [hset, Finset.sum_insert (by simp [hi]), add_comm]
      have hlt : ∀ m : Fin A.gamma.length, (m : ℕ) < t + 1 → (m : ℕ) < t ∨ m = i := fun m hm => by
        rw [Fin.ext_iff]
        simp only [hi]
        omega
      by_cases hq : A.sidePiece (A.gamma.get i) = q
      · have hFi : F i = G (A.gamma.get i) - G (A.toPD.otherSide (A.gamma.get i)) := if_pos hq
        right
        rcases ih (by omega) with ⟨h1, h2⟩ | ⟨f, l, hl, hlq, hbet, hs⟩
        · exact ⟨i, i, by simp [hi], hq, fun m hm hm' => by
            have := Fin.lt_def.1 hm
            simp only [hi] at this
            omega, by rw [hsum, h2, zero_add, hFi]⟩
        · have hli : l < i := hl
          have hsame := (A.isPuncturePath l i hli ((A.samePiece_iff _ _).2 (hlq.trans hq.symm))
            fun m h1 h2 h3 => hbet m h1 h2 (((A.samePiece_iff _ _).1 h3).symm.trans hlq)).1
          refine ⟨f, i, by simp [hi], hq, fun m hm hm' => by
            have := Fin.lt_def.1 hm
            simp only [hi] at this
            omega, ?_⟩
          rw [hsum, hs, hFi, hface _ _ hsame]
          ring
      · have hFi : F i = 0 := if_neg hq
        rcases ih (by omega) with ⟨h1, h2⟩ | ⟨f, l, hl, hlq, hbet, hs⟩
        · refine .inl ⟨fun m hm => ?_, by rw [hsum, h2, hFi, add_zero]⟩
          rcases hlt m hm with h | rfl
          exacts [h1 m h, hq]
        · refine .inr ⟨f, l, by omega, hlq, fun m hm hm' => ?_, by rw [hsum, hs, hFi, add_zero]⟩
          rcases hlt m hm' with h | rfl
          exacts [hbet m hm h, hq]
  have hall : ∑ m, F m = S A.gamma.length := by
    simp only [hS]
    rw [Finset.filter_true_of_mem fun m _ => m.isLt]
  rw [hall]
  rcases key _ le_rfl with ⟨-, h⟩ | ⟨f, l, -, -, -, h⟩ <;> rw [h]
  · simp
  · rw [abs_le]
    constructor <;>
      linarith [(h01 (A.gamma.get f)).1, (h01 (A.gamma.get f)).2,
        (h01 (A.toPD.otherSide (A.gamma.get l))).1, (h01 (A.toPD.otherSide (A.gamma.get l))).2]

/-- **The signs of the meetings with a circle** add up to zero exactly if the circle is trivial.
The sign `sgn` of a side is `1` or `-1` if its arc is on the circle `C` and zero otherwise, and it
is the change of a function `G` on the faces with values between zero and one. -/
theorem sum_sign_eq_zero_iff (s : A.toPD.State) (C : A.toPD.Circle s) {G : A.toPD.Side → ℚ}
    (hface : ∀ a b, A.toPD.SameFace a b → G a = G b) (h01 : ∀ a, 0 ≤ G a ∧ G a ≤ 1)
    {sgn : A.toPD.Side → ℤ} (hG : ∀ a, G a - G (A.toPD.otherSide a) = sgn a)
    (hon : ∀ a, A.toPD.circleOf s (A.toPD.sideEdge a) = C → sgn a = 1 ∨ sgn a = -1)
    (hoff : ∀ a, A.toPD.circleOf s (A.toPD.sideEdge a) ≠ C → sgn a = 0) :
    ∑ m : Fin A.gamma.length, sgn (A.gamma.get m) = 0 ↔ ¬ A.IsEssential s C := by
  classical
  have hpar : ((∑ m : Fin A.gamma.length, sgn (A.gamma.get m) : ℤ) : ZMod 2) =
      ((Finset.univ.filter fun i => A.meetingCircle s i = C).card : ZMod 2) := by
    rw [Finset.natCast_card_filter, Int.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : A.meetingCircle s m = C
    · rw [if_pos h]
      rcases hon _ h with h' | h' <;> rw [h'] <;> decide
    · rw [if_neg h, hoff _ h, Int.cast_zero]
  have hle : |∑ m : Fin A.gamma.length, sgn (A.gamma.get m)| ≤ 1 := by
    by_cases hex : ∃ i, A.meetingCircle s i = C
    · obtain ⟨i, hi⟩ := hex
      have h := abs_sum_sub_le_one A hface h01 (A.sidePiece (A.gamma.get i))
      have e : (∑ m : Fin A.gamma.length, if A.sidePiece (A.gamma.get m) =
          A.sidePiece (A.gamma.get i) then G (A.gamma.get m) -
            G (A.toPD.otherSide (A.gamma.get m)) else 0) =
          ((∑ m : Fin A.gamma.length, sgn (A.gamma.get m) : ℤ) : ℚ) := by
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with hm
        · exact hG _
        · rw [hoff _ fun hC => hm ((A.faceWalk s (A.gamma.get i)).piece_of_circ _ _
            (hC.trans hi.symm)), Int.cast_zero]
      rw [e] at h
      exact_mod_cast h
    · rw [Finset.sum_eq_zero fun m _ => hoff _ fun h => hex ⟨m, h⟩]
      simp
  unfold AnnularPD.IsEssential
  rw [Nat.not_odd_iff_even]
  constructor
  · intro h
    rw [h, Int.cast_zero] at hpar
    exact ZMod.natCast_eq_zero_iff_even.1 hpar.symm
  · intro h
    rw [ZMod.natCast_eq_zero_iff_even.2 h, ZMod.intCast_eq_zero_iff_even] at hpar
    obtain ⟨n, hn⟩ := hpar
    rw [hn, abs_le] at hle
    omega

open Classical in
/-- The sign of a side with respect to the circle through the dart `d₀`, run in the direction in
which it leaves along `d₀`: `1` if the circle leaves along the dart of the side, `-1` if it arrives
there, and zero on the other circles. -/
noncomputable def dartSign (s : A.toPD.State) (d₀ : A.toPD.Dart) : A.toPD.Side → ℤ :=
  Sum.elim (fun d => (if (A.toPD.smoothPerm s * A.toPD.edgePerm).SameCycle d₀ d then 1 else 0) -
    if (A.toPD.smoothPerm s * A.toPD.edgePerm).SameCycle d₀ (A.toPD.edge d) then 1 else 0) 0

/-- The signs of the meetings with a circle through crossings add up to zero exactly if the circle
is trivial. -/
theorem sum_dartSign_eq_zero_iff (s : A.toPD.State) (d₀ : A.toPD.Dart) :
    ∑ m : Fin A.gamma.length, dartSign A s d₀ (A.gamma.get m) = 0 ↔
      ¬ A.IsEssential s (A.toPD.dartCircle s d₀) := by
  classical
  obtain ⟨χ, h1, h2, h0⟩ : ∃ χ : A.toPD.Dart → Bool,
      (∀ d, χ (A.toPD.rot (A.toPD.edge d)) = χ d) ∧ (∀ d, χ (A.toPD.edge d) = !χ d) ∧
        χ d₀ = true := by
    obtain ⟨χ, h1, h2⟩ := A.toPD.isPlanar.exists_checkerboard
    cases h : χ d₀
    · exact ⟨fun d => !χ d, fun d => by simp only [h1], fun d => by simp only [h2], by simp [h]⟩
    · exact ⟨χ, h1, h2, h⟩
  obtain ⟨g, hg, hbd, hjump⟩ := A.toPD.isPlanar.exists_circle_side h1 h2 s
    (A.toPD.dartCircle s d₀)
  set τ := A.toPD.smoothPerm s * A.toPD.edgePerm with hτ
  have hχτ : ∀ d, χ (τ d) = χ d := fun d => by
    change χ (A.toPD.smooth s (A.toPD.edge d)) = χ d
    rw [A.toPD.checkerboard_smooth h1 h2 s, h2, Bool.not_not]
  have hcyc : ∀ d, τ.SameCycle d₀ d → χ d = true := by
    rintro d ⟨i, rfl⟩
    rw [← h0]
    induction i using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hχτ, ih]
    | pred i ih =>
      rw [← ih, ← hχτ ((τ ^ (-(i : ℤ) - 1)) d₀), ← Equiv.Perm.mul_apply, ← zpow_one_add]
      congr 3
      ring
  have hon : ∀ d, A.toPD.dartCircle s d = A.toPD.dartCircle s d₀ ↔
      τ.SameCycle d₀ d ∨ τ.SameCycle d₀ (A.toPD.edge d) := fun d => by
    rw [eq_comm, A.toPD.dartCircle_eq_iff]
    rfl
  have hval : ∀ d, dartSign A s d₀ (.inl d) = if A.toPD.dartCircle s d = A.toPD.dartCircle s d₀ then
      (if χ d = true then 1 else -1) else 0 := by
    intro d
    change (if τ.SameCycle d₀ d then (1 : ℤ) else 0) -
      (if τ.SameCycle d₀ (A.toPD.edge d) then 1 else 0) = _
    by_cases ha : τ.SameCycle d₀ d
    · have hb : ¬ τ.SameCycle d₀ (A.toPD.edge d) := fun hb => by
        have := hcyc _ hb
        rw [h2, hcyc d ha] at this
        exact Bool.false_ne_true this
      rw [if_pos ha, if_neg hb, if_pos ((hon d).2 (.inl ha)), if_pos (hcyc d ha), sub_zero]
    · by_cases hb : τ.SameCycle d₀ (A.toPD.edge d)
      · have hχ := hcyc _ hb
        rw [h2] at hχ
        rw [if_neg ha, if_pos hb, if_pos ((hon d).2 (.inr hb)),
          if_neg (by simpa using hχ), zero_sub]
      · rw [if_neg ha, if_neg hb, if_neg fun h => ((hon d).1 h).elim ha hb, sub_zero]
  refine sum_sign_eq_zero_iff A s _ (G := Sum.elim g 0) ?_ ?_ ?_ ?_ ?_
  · rintro (d | p) (d' | q) h
    · obtain ⟨i, rfl⟩ : A.toPD.nextCorner.SameCycle d d' := h
      change g d = g ((A.toPD.nextCorner ^ i) d)
      induction i using Int.induction_on with
      | zero => rfl
      | succ i ih =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
        exact (hg _).symm
      | pred i ih =>
        rw [ih]
        have h := hg ((A.toPD.nextCorner ^ (-(i : ℤ) - 1)) d)
        rw [← h]
        change g ((A.toPD.nextCorner ^ (-(i : ℤ))) d) =
          g (A.toPD.nextCorner ((A.toPD.nextCorner ^ (-(i : ℤ) - 1)) d))
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
        congr 3
        ring
    · exact h.elim
    · exact h.elim
    · rfl
  · rintro (d | p)
    exacts [hbd d, ⟨le_rfl, zero_le_one⟩]
  · rintro (d | p)
    · refine (hjump d).trans ?_
      rw [hval]
      split_ifs <;> simp
    · simp [dartSign, PD.otherSide]
  · rintro (d | p) h
    · rw [hval, if_pos (show A.toPD.dartCircle s d = _ from h)]
      split_ifs <;> simp
    · exact absurd h.symm (A.toPD.dartCircle_ne_loopCircle s d₀ p.1)
  · rintro (d | p) h
    · rw [hval, if_neg (show A.toPD.dartCircle s d ≠ _ from h)]
    · rfl

/-- The sign of a side with respect to the curve `l` without crossings. -/
def loopSign (l : Fin A.toPD.loops) : A.toPD.Side → ℤ :=
  Sum.elim 0 fun p => if p.1 = l then (if p.2 = true then 1 else -1) else 0

/-- The signs of the meetings with a curve without crossings add up to zero exactly if the curve is
trivial. -/
theorem sum_loopSign_eq_zero_iff (s : A.toPD.State) (l : Fin A.toPD.loops) :
    ∑ m : Fin A.gamma.length, loopSign A l (A.gamma.get m) = 0 ↔
      ¬ A.IsEssential s (A.toPD.loopCircle s l) := by
  refine sum_sign_eq_zero_iff A s _
    (G := Sum.elim 0 fun p => if p.1 = l ∧ p.2 = true then 1 else 0) ?_ ?_ ?_ ?_ ?_
  · rintro (d | p) (d' | q) h
    · rfl
    · exact h.elim
    · exact h.elim
    · rw [show p = q from h]
  · rintro (d | p)
    · exact ⟨le_rfl, zero_le_one⟩
    · change 0 ≤ (if p.1 = l ∧ p.2 = true then (1 : ℚ) else 0) ∧
        (if p.1 = l ∧ p.2 = true then (1 : ℚ) else 0) ≤ 1
      split_ifs <;> norm_num
  · rintro (d | ⟨i, b⟩)
    · simp [loopSign, PD.otherSide]
    · by_cases hi : i = l <;> cases b <;> simp [loopSign, PD.otherSide, hi]
  · rintro (d | p) h
    · exact absurd h (A.toPD.dartCircle_ne_loopCircle s d l)
    · have hp : p.1 = l := A.toPD.loopCircle_injective s h
      by_cases hb : p.2 = true <;> simp [loopSign, hp, hb]
  · rintro (d | p) h
    · rfl
    · exact if_neg fun hp => h (congrArg (A.toPD.loopCircle s) hp)

end Checks.AnnularDiagrams
