import Canon.CobordismSingularities.Bord
import Canon.CobordismSingularities.Collar.Proofs.ProductAlgebra
import Canon.Lemmas.CobordismSingularities.Coordinates

/-!
# The coordinates of the collar of the deepest stratum

In length `k` the radial coordinate of the deepest stratum and the body coordinates which that
stratum may use are, together, the complement of the coordinates into which the links of this
stratum are put.  So every sequence is, in exactly one way, the sum of a sequence of the bordism
with free boundary of the collar and a sequence of a link.

## Main definitions

* `CobordismSingularities.Excision.collarCoord k`: the coordinates of the collar's bordism, the
  radial one first.

## Main results

* `CobordismSingularities.Excision.range_collarCoord`, `range_linkCoord_top`.
* `CobordismSingularities.Excision.push_collarCoord_add_linkEmb`: the decomposition.
* `CobordismSingularities.Excision.eq_and_eq_of_add_eq`: its uniqueness.
-/

noncomputable section

namespace CobordismSingularities.Excision

open Collar (push push_apply push_apply_of_notMem)

/-- Where a sequence of the bordism with free boundary of the collar of the deepest stratum goes
in length `k`: its first entry is the radial one, the entry `p + 1` is the body coordinate
`2 ^ k * (p + 1) - 1`. -/
def collarCoord (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => k + (2 ^ k * (p + 1) - 1)

/-- The collar coordinates are distinct. -/
theorem injective_collarCoord {k : ℕ} (hk : 0 < k) : (collarCoord k).Injective := by
  intro p q h
  cases p <;> cases q <;> simp only [collarCoord] at h
  · rfl
  · omega
  · omega
  · rename_i p q
    have hp : 1 ≤ 2 ^ k * (p + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hq : 1 ≤ 2 ^ k * (q + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have e : 2 ^ k * (p + 1) = 2 ^ k * (q + 1) := by omega
    exact congrArg (· + 1) (Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) e))

/-- The collar coordinates are the radial one and the body coordinates of the deepest stratum. -/
theorem range_collarCoord (k : ℕ) :
    Set.range (collarCoord k) = {p | p = 0 ∨ (k ≤ p ∧ 2 ^ k ∣ p - k + 1)} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    cases q with
    | zero => exact Or.inl rfl
    | succ q =>
      have hq : 1 ≤ 2 ^ k * (q + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      refine Or.inr ⟨Nat.le_add_right _ _, q + 1, ?_⟩
      simp only [collarCoord]
      omega
  · rintro (rfl | ⟨hp, c, hc⟩)
    · exact ⟨0, rfl⟩
    · cases c with
      | zero => simp at hc
      | succ c =>
        refine ⟨c + 1, ?_⟩
        simp only [collarCoord]
        omega

/-- The body coordinates of a link miss exactly those of the deeper stratum. -/
theorem mem_range_linkBody {i q : ℕ} :
    q ∈ Set.range (linkBody i) ↔ ¬ 2 ^ (i + 1) ∣ q + 1 := by
  constructor
  · rintro ⟨q', rfl⟩
    exact not_dvd_linkBody i q'
  · intro hq
    by_cases h : 2 ^ i ∣ q + 1
    · obtain ⟨a, ha⟩ := h
      rcases Nat.even_or_odd' a with ⟨c, rfl | rfl⟩
      · exact absurd ⟨c, by rw [ha, pow_succ, Nat.mul_assoc]⟩ hq
      · have hc : 0 < 2 ^ i * (c + 1) := by positivity
        refine ⟨2 ^ i * (c + 1) - 1, Nat.succ_injective ?_⟩
        show linkBody i (2 ^ i * (c + 1) - 1) + 1 = q + 1
        rw [linkBody_of_eq (a := c + 1) (by omega), ha,
          show 2 * (c + 1) - 1 = 2 * c + 1 by omega]
    · exact ⟨q, linkBody_of_not_dvd h⟩

/-- The coordinates of the links of the deepest stratum are those off its collar. -/
theorem range_linkCoord_top (K : ℕ) :
    Set.range (linkCoord (K + 1) K) = (Set.range (collarCoord (K + 1)))ᶜ := by
  ext p
  rw [range_collarCoord]
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_and]
  constructor
  · rintro ⟨q, rfl⟩
    unfold linkCoord
    split <;> rename_i hq
    · exact ⟨by omega, fun h ↦ by omega⟩
    · refine ⟨by omega, fun _ ↦ ?_⟩
      rw [Nat.add_sub_cancel_left]
      exact mem_range_linkBody.1 ⟨_, rfl⟩
  · rintro ⟨h0, h⟩
    rcases Nat.lt_or_ge p (K + 1) with hp | hp
    · refine ⟨p - 1, ?_⟩
      unfold linkCoord
      rw [if_pos (by omega)]
      omega
    · obtain ⟨q, hq⟩ := mem_range_linkBody.2 (h hp)
      refine ⟨K + q, ?_⟩
      unfold linkCoord
      rw [if_neg (by omega), Nat.add_sub_cancel_left, hq]
      omega

/-- The collar and the links of the deepest stratum use disjoint coordinates. -/
theorem disjoint_collarCoord_linkCoord (K : ℕ) :
    Disjoint (Set.range (collarCoord (K + 1))) (Set.range (linkCoord (K + 1) K)) := by
  rw [range_linkCoord_top]
  exact disjoint_compl_right

/-- Putting a sequence in the coordinates of the links is placing it in selected coordinates. -/
theorem linkEmb_eq_push (k i : ℕ) (v : ℕ → ℝ) : linkEmb k i v = push (linkCoord k i) v :=
  rfl

/-- Every sequence is the sum of its part in the collar and its part in the link. -/
theorem push_collarCoord_add_linkEmb (K : ℕ) (v : ℕ → ℝ) :
    push (collarCoord (K + 1)) (v ∘ collarCoord (K + 1)) +
      linkEmb (K + 1) K (v ∘ linkCoord (K + 1) K) = v := by
  funext p
  rw [linkEmb_eq_push]
  by_cases h : p ∈ Set.range (collarCoord (K + 1))
  · obtain ⟨q, rfl⟩ := h
    rw [Pi.add_apply, push_apply (injective_collarCoord K.succ_pos),
      push_apply_of_notMem (Set.disjoint_left.1 (disjoint_collarCoord_linkCoord K) ⟨q, rfl⟩)]
    exact add_zero _
  · have h' : p ∈ Set.range (linkCoord (K + 1) K) := by rw [range_linkCoord_top]; exact h
    obtain ⟨q, rfl⟩ := h'
    rw [Pi.add_apply, push_apply_of_notMem h, push_apply (linkCoord_injective K.le_succ)]
    exact zero_add _

/-- The two parts of a sequence are those of any such sum. -/
theorem eq_and_eq_of_add_eq (K : ℕ) {w u v : ℕ → ℝ}
    (h : push (collarCoord (K + 1)) w + linkEmb (K + 1) K u = v) :
    v ∘ collarCoord (K + 1) = w ∧ v ∘ linkCoord (K + 1) K = u := by
  subst h
  rw [linkEmb_eq_push]
  constructor <;> funext q
  · rw [Function.comp_apply, Pi.add_apply, push_apply (injective_collarCoord K.succ_pos),
      push_apply_of_notMem (Set.disjoint_left.1 (disjoint_collarCoord_linkCoord K) ⟨q, rfl⟩),
      add_zero]
  · rw [Function.comp_apply, Pi.add_apply, push_apply (linkCoord_injective K.le_succ),
      push_apply_of_notMem (Set.disjoint_right.1 (disjoint_collarCoord_linkCoord K) ⟨q, rfl⟩),
      zero_add]

end CobordismSingularities.Excision
