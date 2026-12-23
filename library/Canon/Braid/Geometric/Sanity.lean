import Canon.Braid.Geometric
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Braid.GeometricSymmetry
import Canon.Lemmas.Braid.GeometricBraidSet
import Canon.Lemmas.Braid.GeometricIsotopy
import Canon.Lemmas.Braid.Perm

/-!
# Tests for the geometric braid of a word

The strands of the braid of a generator on two strands and of a word of two letters on three
strands are computed at the middle and at the end of each letter. In general the strands are
smooth, they never meet, they start at the points `0, …, n - 1` and end at the same points in the
order given by the inverse of the permutation of the braid, and they are vertical near both ends.
A generator is a right-handed half twist and its inverse a left-handed one; replacing every letter
by its inverse reflects the braid in the plane of the picture, and passing to the inverse word
reflects it in a horizontal plane. As a subset of space the braid lies in a box, meets the top and
the bottom of the box in the same `n` points for every word, and meets every horizontal plane in
between in exactly `n` points; its curves are determined by the set. Two words that represent the
same element of the braid group have isotopic geometric braids, in particular the two sides of
the far commutation and of the braid relation, and a letter followed by its inverse gives a braid
isotopic to the trivial one; isotopic braids have the same permutation, every permutation is the
permutation of a geometric braid, and the permutation is trivial exactly when every strand ends
under its starting point. On two strands isotopic braids have the same exponent sum, so that a
generator is not isotopic to its inverse and a full twist is not trivial. The braid of one letter
is a crossing next to vertical strands, and the strands of the braid whose closure is the
figure-eight knot are permuted in a cycle. Squeezed into a box of unit width, the braid of every
word is a braid in the sense of `TangleB.IsBraidSet`, the set-theoretic notion of an arbitrary
braid.
-/

namespace Braid.GeometricSanity

open scoped ContDiff

/-! ### The strands of a generator and of its inverse on two strands -/

/-- Half way through the generator on two strands the strand that started on the left is at the
point `1 / 2 + i / 2`: it passes behind. -/
theorem strand_gen_left_half :
    strand ([(0, true)] : List (Fin (2 - 1) × Bool)) (0 : Fin 2) (1 / 2) =
      1 / 2 + 1 / 2 * Complex.I := by
  rw [strand_singleton, halfTurn_true_left_half (n := 2) 0 rfl]
  simp

/-- Half way through the generator on two strands the strand that started on the right is at the
point `1 / 2 - i / 2`: it passes in front, on the viewer's side. -/
theorem strand_gen_right_half :
    strand ([(0, true)] : List (Fin (2 - 1) × Bool)) (1 : Fin 2) (1 / 2) =
      1 / 2 - 1 / 2 * Complex.I := by
  rw [strand_singleton, halfTurn_true_right_half (n := 2) 0 rfl]
  simp

/-- At the end of the generator on two strands the strand that started on the left is on the
right. -/
theorem strand_gen_left_one :
    strand ([(0, true)] : List (Fin (2 - 1) × Bool)) (0 : Fin 2) 1 = 1 := by
  rw [strand_singleton, halfTurn_of_one_le _ _ le_rfl, adjSwap_val_left (n := 2) 0 rfl]
  simp

/-- At the end of the generator on two strands the strand that started on the right is on the
left. -/
theorem strand_gen_right_one :
    strand ([(0, true)] : List (Fin (2 - 1) × Bool)) (1 : Fin 2) 1 = 0 := by
  rw [strand_singleton, halfTurn_of_one_le _ _ le_rfl, adjSwap_val_right (n := 2) 0 rfl]
  simp

/-- Half way through the inverse of the generator on two strands the strand that started on the
left passes in front. -/
theorem strand_inv_left_half :
    strand ([(0, false)] : List (Fin (2 - 1) × Bool)) (0 : Fin 2) (1 / 2) =
      1 / 2 - 1 / 2 * Complex.I := by
  rw [strand_singleton, halfTurn_false_left_half (n := 2) 0 rfl]
  simp

/-- Half way through the inverse of the generator on two strands the strand that started on the
right passes behind. -/
theorem strand_inv_right_half :
    strand ([(0, false)] : List (Fin (2 - 1) × Bool)) (1 : Fin 2) (1 / 2) =
      1 / 2 + 1 / 2 * Complex.I := by
  rw [strand_singleton, halfTurn_false_right_half (n := 2) 0 rfl]
  simp

/-- The strands of a generator and of its inverse are different: half way through, the strand
from the left is behind for the one and in front for the other. -/
theorem strand_gen_ne_inv :
    strand ([(0, true)] : List (Fin (2 - 1) × Bool)) (0 : Fin 2) (1 / 2) ≠
      strand ([(0, false)] : List (Fin (2 - 1) × Bool)) (0 : Fin 2) (1 / 2) := by
  rw [strand_gen_left_half, strand_inv_left_half]
  intro h
  have h' := congrArg Complex.im h
  norm_num at h'

/-! ### A word of two letters on three strands -/

/-- In the braid of the word `σ₀ σ₁` on three strands the first letter is on top: half way through
it the strand from `0` is behind the axis between `0` and `1`. -/
theorem strand_two_letters_first :
    strand ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) (0 : Fin 3) (1 / 2) =
      1 / 2 + 1 / 2 * Complex.I := by
  rw [strand_cons_of_le _ _ _ (by norm_num), halfTurn_true_left_half (n := 3) 0 rfl]
  simp

/-- The first letter `σ₀` does not move the strand from `2`. -/
theorem strand_two_letters_third :
    strand ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) (2 : Fin 3) (1 / 2) = 2 := by
  rw [strand_cons_of_le _ _ _ (by norm_num),
    halfTurn_other (n := 3) _ (by decide) (by decide)]
  simp

/-- The second letter acts on the points that are then at `1` and `2`: the strand from `0`, which
the first letter has brought to `1`, is half way through the second letter behind the axis between
`1` and `2`. -/
theorem strand_two_letters_first_second :
    strand ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) (0 : Fin 3) (3 / 2) =
      3 / 2 + 1 / 2 * Complex.I := by
  have h : ((3 : ℝ) / 2 - 1) = 1 / 2 := by norm_num
  rw [strand_cons_of_one_le _ _ _ (by norm_num), h, strand_singleton,
    halfTurn_true_left_half (n := 3) 1 (adjSwap_val_left (n := 3) 0 rfl)]
  norm_num

/-- Half way through the second letter the strand from `2` is in front of the axis between `1`
and `2`. -/
theorem strand_two_letters_third_second :
    strand ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) (2 : Fin 3) (3 / 2) =
      3 / 2 - 1 / 2 * Complex.I := by
  have h : ((3 : ℝ) / 2 - 1) = 1 / 2 := by norm_num
  have h2 : (BraidGroup.adjSwap 3 (0 : Fin (3 - 1)) (2 : Fin 3)).val = (1 : Fin (3 - 1)).val + 1 :=
    adjSwap_val_other (n := 3) 0 (by decide) (by decide)
  rw [strand_cons_of_one_le _ _ _ (by norm_num), h, strand_singleton,
    halfTurn_true_right_half (n := 3) 1 h2]
  norm_num

/-- The second letter does not move the strand from `1`, which the first letter has brought
to `0`. -/
theorem strand_two_letters_second_second :
    strand ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) (1 : Fin 3) (3 / 2) = 0 := by
  have h : ((3 : ℝ) / 2 - 1) = 1 / 2 := by norm_num
  have h2 : (BraidGroup.adjSwap 3 (0 : Fin (3 - 1)) (1 : Fin 3)).val = 0 :=
    adjSwap_val_right (n := 3) 0 rfl
  rw [strand_cons_of_one_le _ _ _ (by norm_num), h, strand_singleton,
    halfTurn_other (n := 3) _ (by rw [h2]; decide) (by rw [h2]; decide), h2]
  simp

/-- The strand from `0` of the braid of `σ₀ σ₁` ends at `2`. -/
theorem strand_two_letters_first_end :
    strand ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) (0 : Fin 3) 2 = 2 := by
  have h := strand_length ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) (0 : Fin 3)
  have h2 : strandPerm ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) (0 : Fin 3) = 2 := by
    decide
  rw [h2] at h
  simpa using h

/-! ### General properties of the strands -/

/-- The strands of the empty word are straight. -/
theorem strand_nil (n : ℕ) (k : Fin n) (t : ℝ) :
    strand ([] : List (Fin (n - 1) × Bool)) k t = (k.val : ℂ) :=
  Braid.strand_nil k t

/-- The strands are smooth curves. -/
theorem strand_smooth (n : ℕ) (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    ContDiff ℝ ∞ (strand w k) :=
  contDiff_strand w k

/-- At and above the top the strand `k` is at the point `k`. -/
theorem strand_top (n : ℕ) (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) (ht : t ≤ 0) :
    strand w k t = (k.val : ℂ) :=
  strand_of_nonpos w k ht

/-- At and below the bottom the strand `k` is at the image of `k` under the inverse of the
permutation of the braid that the word represents. -/
theorem strand_bottom (n : ℕ) (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ)
    (ht : (w.length : ℝ) ≤ t) :
    strand w k t =
      ((((BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)))⁻¹ : Equiv.Perm (Fin n)) k).val :
        ℂ) := by
  rw [strand_of_length_le w k ht, strandPerm_eq_toPerm_inv]

/-- The strands never meet: at every depth distinct strands are at distinct points. -/
theorem strand_disjoint (n : ℕ) (w : List (Fin (n - 1) × Bool)) (t : ℝ) (k k' : Fin n)
    (h : k ≠ k') : strand w k t ≠ strand w k' t :=
  fun he => h (strand_injective w t he)

/-- The strands stay in a box: the first coordinate lies between `0` and `n - 1`, and the second
between `-1 / 2` and `1 / 2`. -/
theorem strand_box (n : ℕ) (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    (0 ≤ (strand w k t).re ∧ (strand w k t).re ≤ (n : ℝ) - 1) ∧ |(strand w k t).im| ≤ 1 / 2 :=
  ⟨strand_re_mem w k t, strand_abs_im_le w k t⟩

/-- The strands are vertical at the top. -/
theorem strand_vertical_top (n : ℕ) (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    deriv (strand w k) 0 = 0 :=
  deriv_strand_of_nonpos w k le_rfl

/-- The strands are vertical at the bottom. -/
theorem strand_vertical_bottom (n : ℕ) (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    deriv (strand w k) w.length = 0 :=
  deriv_strand_of_length_le w k le_rfl

/-- The braid of a product of two words is the braid of the first word on top of the braid of the
second: down to the depth `w.length` the strands are those of `w`. -/
theorem strand_append_top (n : ℕ) (w w' : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ)
    (ht : t ≤ w.length) : strand (w ++ w') k t = strand w k t :=
  strand_append_of_le w w' k ht

/-- Below the depth `w.length` the strands of `w ++ w'` are strands of `w'` that start where the
strands of `w` end. -/
theorem strand_append_bottom (n : ℕ) (w w' : List (Fin (n - 1) × Bool)) (k j : Fin n) (t : ℝ)
    (hj : strand w k w.length = (j.val : ℂ)) (ht : (w.length : ℝ) ≤ t) :
    strand (w ++ w') k t = strand w' j (t - w.length) := by
  have h : strandPerm w k = j := by
    rw [strand_length] at hj
    exact Fin.ext (by exact_mod_cast hj)
  rw [strand_append_of_ge w w' k ht, h]

/-- A letter `(i, b)` does not move the strands that start away from `i` and `i + 1`. -/
theorem strand_letter_other (n : ℕ) (i : Fin (n - 1)) (b : Bool) (k : Fin n) (t : ℝ)
    (hk : k.val ≠ i.val) (hk' : k.val ≠ i.val + 1) : strand [(i, b)] k t = (k.val : ℂ) := by
  rw [strand_singleton, halfTurn_other (i, b) hk hk']

/-- During a letter `(i, b)` the strands from `i` and from `i + 1` are opposite to each other with
respect to the point `i + 1 / 2`. -/
theorem strand_letter_opposite (n : ℕ) (i : Fin (n - 1)) (b : Bool) (k k' : Fin n) (t : ℝ)
    (hk : k.val = i.val) (hk' : k'.val = i.val + 1) :
    strand [(i, b)] k t + strand [(i, b)] k' t = 2 * (i.val : ℂ) + 1 := by
  rw [strand_singleton, strand_singleton, halfTurn_left_add_right (i, b) hk hk']

/-- During a letter `(i, b)` the strand from `i` stays at distance `1 / 2` from the point
`i + 1 / 2`. -/
theorem strand_letter_radius (n : ℕ) (i : Fin (n - 1)) (b : Bool) (k : Fin n) (t : ℝ)
    (hk : k.val = i.val) : ‖strand [(i, b)] k t - ((i.val : ℂ) + 1 / 2)‖ = 1 / 2 := by
  rw [strand_singleton, norm_halfTurn_left_sub (i, b) hk]

/-- During a generator the strand from the left is never in front. -/
theorem strand_gen_left_behind (n : ℕ) (i : Fin (n - 1)) (k : Fin n) (t : ℝ)
    (hk : k.val = i.val) : 0 ≤ (strand [(i, true)] k t).im := by
  rw [strand_singleton]
  exact halfTurn_true_left_im_nonneg i hk t

/-- During a generator the strand from the right is never behind. -/
theorem strand_gen_right_in_front (n : ℕ) (i : Fin (n - 1)) (k : Fin n) (t : ℝ)
    (hk : k.val = i.val + 1) : (strand [(i, true)] k t).im ≤ 0 := by
  rw [strand_singleton]
  exact halfTurn_true_right_im_nonpos i hk t

/-- Replacing every letter of a word by its inverse reflects the strands in the plane of the
picture. -/
theorem strand_mirror (n : ℕ) (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    strand (w.map fun a => (a.1, !a.2)) k t = (starRingEnd ℂ) (strand w k t) :=
  strand_map_not w k t

/-- The strands of the inverse word are the strands of the word run from the bottom to the top:
the strand of the inverse word that starts where the strand `k` of `w` ends is, at depth `t`, where
the strand `k` of `w` is at depth `w.length - t`. -/
theorem strand_inverse (n : ℕ) (w : List (Fin (n - 1) × Bool)) (k j : Fin n) (t : ℝ)
    (hj : strand w k w.length = (j.val : ℂ)) :
    strand (FreeGroup.invRev w) j t = strand w k (w.length - t) := by
  have h : strandPerm w k = j := by
    rw [strand_length] at hj
    exact Fin.ext (by exact_mod_cast hj)
  rw [← h, strand_invRev]

/-! ### The braid as a subset of space -/

/-- The braid of the empty word consists of the `n` vertical segments of height `1` over the
points `0, …, n - 1`. -/
theorem braid_nil (n : ℕ) :
    geometricBraid ([] : List (Fin (n - 1) × Bool)) =
      {p | (∃ k : Fin n, p 0 = (k.val : ℝ)) ∧ p 1 = 0 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} := by
  rw [geometricBraid_nil]
  ext p
  constructor
  · rintro ⟨k, s, h0, h1, rfl⟩
    refine ⟨⟨k, by simp⟩, by simp, by simpa using h1, by simpa using h0⟩
  · rintro ⟨⟨k, hk⟩, h1, h2, h3⟩
    refine ⟨k, 1 - p 2, by linarith, by linarith, ?_⟩
    ext j
    fin_cases j
    · simpa using hk
    · simpa using h1
    · simp

/-- The top end points are the same for every word: the points `(k, 0, 1)`. -/
theorem braid_top (n : ℕ) (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    !₂[(k.val : ℝ), 0, 1] ∈ geometricBraid w :=
  top_mem_geometricBraid w k

/-- The bottom end points are the same for every word: the points `(k, 0, 0)`. -/
theorem braid_bottom (n : ℕ) (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    !₂[(k.val : ℝ), 0, 0] ∈ geometricBraid w :=
  (mem_geometricBraid_bottom_iff.2 ⟨k, rfl⟩).1

/-- The braid meets the top plane in the top end points only. -/
theorem braid_top_only (n : ℕ) (w : List (Fin (n - 1) × Bool)) (p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ geometricBraid w) (h : p 2 = 1) : ∃ k : Fin n, p = !₂[(k.val : ℝ), 0, 1] :=
  mem_geometricBraid_top_iff.1 ⟨hp, h⟩

/-- The braid meets the bottom plane in the bottom end points only. -/
theorem braid_bottom_only (n : ℕ) (w : List (Fin (n - 1) × Bool)) (p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ geometricBraid w) (h : p 2 = 0) : ∃ k : Fin n, p = !₂[(k.val : ℝ), 0, 0] :=
  mem_geometricBraid_bottom_iff.1 ⟨hp, h⟩

/-- The braid lies in the box `[0, n - 1] × [-1 / 2, 1 / 2] × [0, 1]`. -/
theorem braid_box (n : ℕ) (w : List (Fin (n - 1) × Bool)) (p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ geometricBraid w) :
    (0 ≤ p 0 ∧ p 0 ≤ (n : ℝ) - 1) ∧ |p 1| ≤ 1 / 2 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1 :=
  geometricBraid_subset_box hp

/-- A point above the box is not on the braid. -/
theorem braid_not_mem_above (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    !₂[(0 : ℝ), 0, 2] ∉ geometricBraid w := by
  intro h
  have h2 : (2 : ℝ) ≤ 1 := by simpa using (geometricBraid_subset_box h).2.2.2
  norm_num at h2

/-- Every horizontal plane between the bottom and the top meets the braid of a word on `n`
strands in exactly `n` points: the strands run monotonically from the top to the bottom. -/
theorem braid_level_card (n : ℕ) (w : List (Fin (n - 1) × Bool)) (h : ℝ) (h0 : 0 ≤ h)
    (h1 : h ≤ 1) :
    Nat.card {p : EuclideanSpace ℝ (Fin 3) // p ∈ geometricBraid w ∧ p 2 = h} = n := by
  rw [← Nat.card_eq_of_bijective _ (geometricBraid_level_bijective w h0 h1), Nat.card_fin]

/-- The braid is the disjoint union of `n` smooth arcs that descend monotonically: there are
smooth curves `γ k`, `k = 0, …, n - 1`, with the point `γ k s` at the height `1 - s` and with
velocity of vertical component `-1`, so that the tangent is never horizontal, such that distinct
curves, or distinct parameters, give distinct points, and the braid is the set of the points
`γ k s` with `0 ≤ s ≤ 1`. -/
theorem braid_arcs (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    ∃ γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3), (∀ k, ContDiff ℝ ∞ (γ k)) ∧
      (∀ k s, γ k s 2 = 1 - s) ∧ (∀ k s, deriv (γ k) s 2 = -1) ∧
      (∀ k k' s s', γ k s = γ k' s' → k = k' ∧ s = s') ∧
      geometricBraid w = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ p = γ k s} := by
  refine ⟨fun k s => !₂[(strand w k (w.length * s)).re, (strand w k (w.length * s)).im, 1 - s],
    fun k => contDiff_geometricBraid_param w k, fun k s => by simp, fun k s => ?_,
    fun k k' s s' h => ?_, rfl⟩
  · have hd := ((contDiff_geometricBraid_param w k).differentiable (by simp) s).hasDerivAt
    have h2 := ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      (x := (!₂[(strand w k (w.length * s)).re, (strand w k (w.length * s)).im, 1 - s] :
        EuclideanSpace ℝ (Fin 3)))).comp_hasDerivAt s hd
    have h3 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have e : ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘ fun s : ℝ =>
        (!₂[(strand w k (w.length * s)).re, (strand w k (w.length * s)).im, 1 - s] :
          EuclideanSpace ℝ (Fin 3))) = fun s : ℝ => 1 - s := by
      funext s
      simp
    rw [e] at h2
    exact h2.unique h3
  · have h' := geometricBraid_param_injective w (a₁ := (k, s)) (a₂ := (k', s')) h
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

/-- A continuous curve that descends inside the braid from the point `k` of the top, at the
height `1 - s` for the parameter `s`, is the strand `k`: the braid determines its strands. -/
theorem braid_strand_unique (n : ℕ) (w : List (Fin (n - 1) × Bool)) (k : Fin n) (γ : ℝ → ℂ)
    (hγ : Continuous γ) (h0 : γ 0 = (k.val : ℂ))
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → !₂[(γ s).re, (γ s).im, 1 - s] ∈ geometricBraid w)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : γ s = strand w k (w.length * s) :=
  eq_strand_of_mem_geometricBraid hγ h0 h hs0 hs1

/-- A continuous curve that descends inside the braid from the point `k` of the top ends at the
point of the bottom given by the inverse of the permutation of the braid that the word
represents. -/
theorem braid_strand_end (n : ℕ) (w : List (Fin (n - 1) × Bool)) (k : Fin n) (γ : ℝ → ℂ)
    (hγ : Continuous γ) (h0 : γ 0 = (k.val : ℂ))
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → !₂[(γ s).re, (γ s).im, 1 - s] ∈ geometricBraid w) :
    γ 1 =
      ((((BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)))⁻¹ : Equiv.Perm (Fin n)) k).val :
        ℂ) := by
  rw [eq_strand_of_mem_geometricBraid hγ h0 h zero_le_one le_rfl, mul_one, strand_length,
    strandPerm_eq_toPerm_inv]

/-- The braid of a product of two words is the braid of the first word put on top of the braid
of the second, the two sharing the height in proportion to their numbers of letters: a point at
a height `h` between `0` and `1` belongs to the braid of `w ++ w'` exactly when it comes from a
point at a height `h'` of the braid of `w`, with `(|w| + |w'|) h = |w'| + |w| h'`, or from a
point at a height `h'` of the braid of `w'`, with `(|w| + |w'|) h = |w'| h'`. -/
theorem braid_append (n : ℕ) (w w' : List (Fin (n - 1) × Bool)) (x y h : ℝ) (h0 : 0 ≤ h)
    (h1 : h ≤ 1) :
    !₂[x, y, h] ∈ geometricBraid (w ++ w') ↔
      (∃ h' : ℝ, !₂[x, y, h'] ∈ geometricBraid w ∧
        ((w.length : ℝ) + w'.length) * h = w'.length + w.length * h') ∨
      (∃ h' : ℝ, !₂[x, y, h'] ∈ geometricBraid w' ∧
        ((w.length : ℝ) + w'.length) * h = w'.length * h') := by
  have hw : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hw' : (0 : ℝ) ≤ w'.length := Nat.cast_nonneg _
  have hlen : (((w ++ w').length : ℕ) : ℝ) = (w.length : ℝ) + w'.length := by
    rw [List.length_append, Nat.cast_add]
  simp only [mk_mem_geometricBraid_iff, hlen]
  constructor
  · rintro ⟨-, -, k, hk⟩
    rcases le_total (((w.length : ℝ) + w'.length) * (1 - h)) w.length with ht | ht
    · left
      rw [strand_append_of_le w w' k ht] at hk
      rcases Nat.eq_zero_or_pos w.length with hz | hz
      · have hz' : (w.length : ℝ) = 0 := by rw [hz, Nat.cast_zero]
        have ht' : ((w.length : ℝ) + w'.length) * (1 - h) ≤ 0 := ht.trans hz'.le
        have e : (w'.length : ℝ) * (1 - h) = 0 :=
          le_antisymm (by rw [hz', zero_add] at ht'; exact ht')
            (mul_nonneg hw' (sub_nonneg.2 h1))
        refine ⟨1, ⟨zero_le_one, le_rfl, k, ?_⟩, by rw [hz']; linarith⟩
        rw [strand_of_nonpos w k ht'] at hk
        rw [sub_self, mul_zero, strand_zero]
        exact hk
      · have hz' : (0 : ℝ) < w.length := by exact_mod_cast hz
        have e : (w.length : ℝ) * (1 - (1 - ((w.length : ℝ) + w'.length) * (1 - h) / w.length)) =
            ((w.length : ℝ) + w'.length) * (1 - h) := by
          field_simp
          ring
        have hnn : 0 ≤ ((w.length : ℝ) + w'.length) * (1 - h) :=
          mul_nonneg (add_nonneg hw hw') (sub_nonneg.2 h1)
        refine ⟨1 - ((w.length : ℝ) + w'.length) * (1 - h) / w.length,
          ⟨sub_nonneg.2 ((div_le_one hz').2 ht), by linarith [div_nonneg hnn hw], k, ?_⟩, ?_⟩
        · rw [e]
          exact hk
        · linarith
    · right
      rw [strand_append_of_ge w w' k ht] at hk
      rcases Nat.eq_zero_or_pos w'.length with hz | hz
      · have hz' : (w'.length : ℝ) = 0 := by rw [hz, Nat.cast_zero]
        have e : (w.length : ℝ) * h = 0 :=
          le_antisymm (by rw [hz'] at ht; linarith) (mul_nonneg hw h0)
        refine ⟨1, ⟨zero_le_one, le_rfl, strandPerm w k, ?_⟩, by rw [hz']; linarith⟩
        rw [strand_of_nonpos w' _ (by rw [hz']; linarith)] at hk
        rw [sub_self, mul_zero, strand_zero]
        exact hk
      · have hz' : (0 : ℝ) < w'.length := by exact_mod_cast hz
        have e : (w'.length : ℝ) *
            (1 - (1 - (((w.length : ℝ) + w'.length) * (1 - h) - w.length) / w'.length)) =
            ((w.length : ℝ) + w'.length) * (1 - h) - w.length := by
          field_simp
          ring
        have hle : ((w.length : ℝ) + w'.length) * (1 - h) - w.length ≤ w'.length := by
          have := mul_nonneg (add_nonneg hw hw') h0
          linarith
        refine ⟨1 - (((w.length : ℝ) + w'.length) * (1 - h) - w.length) / w'.length,
          ⟨sub_nonneg.2 ((div_le_one hz').2 hle),
            by linarith [div_nonneg (sub_nonneg.2 ht) hw'], strandPerm w k, ?_⟩, ?_⟩
        · rw [e]
          exact hk
        · linarith
  · rintro (⟨h', ⟨hh0, hh1, k, hk⟩, he⟩ | ⟨h', ⟨hh0, hh1, j, hj⟩, he⟩)
    · refine ⟨h0, h1, k, ?_⟩
      have ht : ((w.length : ℝ) + w'.length) * (1 - h) = w.length * (1 - h') := by linarith
      rw [ht, strand_append_of_le w w' k (by nlinarith)]
      exact hk
    · refine ⟨h0, h1, (strandPerm w).symm j, ?_⟩
      have ht : ((w.length : ℝ) + w'.length) * (1 - h) = w.length + w'.length * (1 - h') := by
        linarith
      rw [ht, strand_append_of_ge w w' _ (by nlinarith), Equiv.apply_symm_apply,
        add_sub_cancel_left]
      exact hj

/-! ### The crossing of a generator -/

/-- The braid of the generator on two strands passes, at the middle height, through the point
`(1 / 2, -1 / 2, 1 / 2)` in front of the axis. -/
theorem braid_gen_front :
    !₂[(1 / 2 : ℝ), -1 / 2, 1 / 2] ∈ geometricBraid ([(0, true)] : List (Fin (2 - 1) × Bool)) := by
  refine mk_mem_geometricBraid_iff.2 ⟨by norm_num, by norm_num, 1, ?_⟩
  have h : ((([(0, true)] : List (Fin (2 - 1) × Bool)).length : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    norm_num
  rw [h, strand_gen_right_half]
  push_cast
  ring

/-- The braid of the generator on two strands passes, at the middle height, through the point
`(1 / 2, 1 / 2, 1 / 2)` behind the axis. -/
theorem braid_gen_back :
    !₂[(1 / 2 : ℝ), 1 / 2, 1 / 2] ∈ geometricBraid ([(0, true)] : List (Fin (2 - 1) × Bool)) := by
  refine mk_mem_geometricBraid_iff.2 ⟨by norm_num, by norm_num, 0, ?_⟩
  have h : ((([(0, true)] : List (Fin (2 - 1) × Bool)).length : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    norm_num
  rw [h, strand_gen_left_half]
  push_cast
  ring

/-- The two strands of a crossing do not meet: the point of the axis at the middle height is not
on the braid of the generator. -/
theorem braid_gen_axis_not_mem :
    !₂[(1 / 2 : ℝ), 0, 1 / 2] ∉ geometricBraid ([(0, true)] : List (Fin (2 - 1) × Bool)) := by
  intro hp
  obtain ⟨-, -, k, hk⟩ := mk_mem_geometricBraid_iff.1 hp
  have h : ((([(0, true)] : List (Fin (2 - 1) × Bool)).length : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    norm_num
  rw [h] at hk
  have him := congrArg Complex.im hk
  fin_cases k
  · have e := strand_gen_left_half
    simp only [Fin.zero_eta] at him
    rw [e] at him
    norm_num at him
  · have e := strand_gen_right_half
    simp only [Fin.mk_one] at him
    rw [e] at him
    norm_num at him

/-- The braid of a generator is a right-handed half twist: a point of it above the middle height
is to the left of the axis and behind it, or to the right of the axis and in front of it, and the
other way round below the middle height. -/
theorem braid_gen_handed (n : ℕ) (i : Fin (n - 1)) (p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ geometricBraid [(i, true)]) :
    (p 0 - ((i.val : ℝ) + 1 / 2)) * p 1 * (p 2 - 1 / 2) ≤ 0 :=
  geometricBraid_singleton_true_handed i hp

/-- The braid of the inverse of a generator is a left-handed half twist. -/
theorem braid_inv_handed (n : ℕ) (i : Fin (n - 1)) (p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ geometricBraid [(i, false)]) :
    0 ≤ (p 0 - ((i.val : ℝ) + 1 / 2)) * p 1 * (p 2 - 1 / 2) :=
  geometricBraid_singleton_false_handed i hp

/-- The braids of a generator and of its inverse are different subsets of space. -/
theorem braid_gen_ne_inv (n : ℕ) (i : Fin (n - 1)) :
    geometricBraid [(i, true)] ≠ geometricBraid [(i, false)] :=
  geometricBraid_singleton_true_ne_false i

/-- In the braid of the generator on two strands the strand from the right passes in front: a
continuous curve that descends inside the braid from the point `1` of the top is at the point
`1 / 2 - i / 2`, on the viewer's side, at the middle height. -/
theorem braid_gen_right_strand_front (γ : ℝ → ℂ) (hγ : Continuous γ) (h0 : γ 0 = 1)
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → !₂[(γ s).re, (γ s).im, 1 - s] ∈
      geometricBraid ([(0, true)] : List (Fin (2 - 1) × Bool))) :
    γ (1 / 2) = 1 / 2 - 1 / 2 * Complex.I := by
  have h0' : γ 0 = (((1 : Fin 2).val : ℕ) : ℂ) := by
    rw [h0]
    simp
  rw [eq_strand_of_mem_geometricBraid hγ h0' h (by norm_num) (by norm_num)]
  simp only [List.length_singleton, Nat.cast_one, one_mul]
  exact strand_gen_right_half

/-- In the braid of the inverse of the generator on two strands the strand from the left passes
in front: a continuous curve that descends inside the braid from the point `0` of the top is at
the point `1 / 2 - i / 2` at the middle height. -/
theorem braid_inv_left_strand_front (γ : ℝ → ℂ) (hγ : Continuous γ) (h0 : γ 0 = 0)
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → !₂[(γ s).re, (γ s).im, 1 - s] ∈
      geometricBraid ([(0, false)] : List (Fin (2 - 1) × Bool))) :
    γ (1 / 2) = 1 / 2 - 1 / 2 * Complex.I := by
  have h0' : γ 0 = (((0 : Fin 2).val : ℕ) : ℂ) := by
    rw [h0]
    simp
  rw [eq_strand_of_mem_geometricBraid hγ h0' h (by norm_num) (by norm_num)]
  simp only [List.length_singleton, Nat.cast_one, one_mul]
  exact strand_inv_left_half

/-- The braid of one letter `(i, b)` on `n` strands is a crossing of two strands next to vertical
strands: each of its points lies on a vertical segment over an integer point other than `i` and
`i + 1`, or on the cylinder of radius `1 / 2` about the vertical axis over `i + 1 / 2`. -/
theorem braid_letter (n : ℕ) (i : Fin (n - 1)) (b : Bool) (p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ geometricBraid [(i, b)]) :
    (∃ k : Fin n, k.val ≠ i.val ∧ k.val ≠ i.val + 1 ∧ p 0 = k.val ∧ p 1 = 0) ∨
      (p 0 - ((i.val : ℝ) + 1 / 2)) ^ 2 + p 1 ^ 2 = 1 / 4 := by
  obtain ⟨k, s, -, -, rfl⟩ := hp
  simp only [List.length_singleton, Nat.cast_one, one_mul, strand_singleton]
  have key : ∀ z : ℂ, ‖z - ((i.val : ℂ) + 1 / 2)‖ = 1 / 2 →
      (z.re - ((i.val : ℝ) + 1 / 2)) ^ 2 + z.im ^ 2 = 1 / 4 := by
    intro z hz
    have h1 : ‖z - ((i.val : ℂ) + 1 / 2)‖ ^ 2 = (z.re - ((i.val : ℝ) + 1 / 2)) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [← h1, hz]
    norm_num
  by_cases hk : k.val = i.val
  · right
    simpa using key _ (norm_halfTurn_left_sub (i, b) hk s)
  · by_cases hk' : k.val = i.val + 1
    · right
      simpa using key _ (norm_halfTurn_right_sub (i, b) hk' s)
    · left
      refine ⟨k, hk, hk', ?_, ?_⟩
      · simp [halfTurn_other (i, b) hk hk']
      · simp [halfTurn_other (i, b) hk hk']

/-- In the braid of one letter `(i, b)` the strands over the points other than `i` and `i + 1`
are vertical segments. -/
theorem braid_letter_vertical (n : ℕ) (i : Fin (n - 1)) (b : Bool) (k : Fin n)
    (hk : k.val ≠ i.val) (hk' : k.val ≠ i.val + 1) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    !₂[(k.val : ℝ), 0, h] ∈ geometricBraid [(i, b)] := by
  refine mk_mem_geometricBraid_iff.2 ⟨h0, h1, k, ?_⟩
  rw [strand_singleton, halfTurn_other (i, b) hk hk']
  simp

/-- In the braid of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands, whose closure is the figure-eight
knot, the strands from the points `0`, `1`, `2` of the top end at the points `1`, `2`, `0` of the
bottom: the strands are permuted in a cycle of length three, so that the closure is connected. -/
theorem braid_figure_eight_strands (γ : ℝ → ℂ) (hγ : Continuous γ)
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → !₂[(γ s).re, (γ s).im, 1 - s] ∈
      geometricBraid
        ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))) :
    (γ 0 = 0 → γ 1 = 1) ∧ (γ 0 = 1 → γ 1 = 2) ∧ (γ 0 = 2 → γ 1 = 0) := by
  have key : ∀ k j : Fin 3,
      strandPerm ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool)) k =
        j → γ 0 = (k.val : ℂ) → γ 1 = (j.val : ℂ) := by
    intro k j hkj h0
    rw [eq_strand_of_mem_geometricBraid hγ h0 h zero_le_one le_rfl, mul_one, strand_length, hkj]
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · simpa using key 0 1 (by decide) (by simpa using h0)
  · simpa using key 1 2 (by decide) (by simpa using h0)
  · simpa using key 2 0 (by decide) (by simpa using h0)

/-- The braid of the generator on two strands is not the braid of the empty word: it leaves the
plane of the picture. -/
theorem braid_gen_ne_nil :
    geometricBraid ([(0, true)] : List (Fin (2 - 1) × Bool)) ≠
      geometricBraid ([] : List (Fin (2 - 1) × Bool)) := by
  intro h
  have hp := braid_gen_front
  rw [h, braid_nil] at hp
  have h1 := hp.2.1
  norm_num at h1

/-- Replacing every letter of a word by its inverse reflects the braid in the plane of the
picture. -/
theorem braid_mirror (n : ℕ) (w : List (Fin (n - 1) × Bool)) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ geometricBraid (w.map fun a => (a.1, !a.2)) ↔ !₂[p 0, -p 1, p 2] ∈ geometricBraid w :=
  mem_geometricBraid_map_not

/-- The braid of the inverse word is the mirror image of the braid of the word in the horizontal
plane at the middle height. -/
theorem braid_inverse (n : ℕ) (w : List (Fin (n - 1) × Bool)) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ geometricBraid (FreeGroup.invRev w) ↔ !₂[p 0, p 1, 1 - p 2] ∈ geometricBraid w :=
  mem_geometricBraid_invRev

/-! ### The letters take equal shares of the height -/

/-- In the braid of `σ₀ σ₁` on three strands the first letter occupies the upper half of the box:
its crossing is at the height `3 / 4`. -/
theorem braid_two_letters_upper :
    !₂[(1 / 2 : ℝ), -1 / 2, 3 / 4] ∈
      geometricBraid ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) := by
  refine mk_mem_geometricBraid_iff.2 ⟨by norm_num, by norm_num, 1, ?_⟩
  have h : ((([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)).length : ℝ) * (1 - 3 / 4)) =
      1 / 2 := by
    norm_num
  rw [h, strand_cons_of_le _ _ _ (by norm_num), halfTurn_true_right_half (n := 3) 0 rfl]
  simp
  ring

/-- At the middle height of the braid of `σ₀ σ₁` the first letter is over and the second has not
begun: the braid passes through the point `(1, 0, 1 / 2)`. -/
theorem braid_two_letters_middle :
    !₂[(1 : ℝ), 0, 1 / 2] ∈
      geometricBraid ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) := by
  refine mk_mem_geometricBraid_iff.2 ⟨by norm_num, by norm_num, 0, ?_⟩
  have h : ((([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)).length : ℝ) * (1 - 1 / 2)) =
      1 := by
    norm_num
  rw [h, strand_cons_of_le _ _ _ le_rfl, halfTurn_of_one_le _ _ le_rfl,
    adjSwap_val_left (n := 3) 0 rfl]
  simp

/-- The second letter of `σ₀ σ₁` occupies the lower half of the box: its crossing is at the
height `1 / 4`, between the points `1` and `2`. -/
theorem braid_two_letters_lower :
    !₂[(3 / 2 : ℝ), -1 / 2, 1 / 4] ∈
      geometricBraid ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) := by
  refine mk_mem_geometricBraid_iff.2 ⟨by norm_num, by norm_num, 2, ?_⟩
  have h : ((([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)).length : ℝ) * (1 - 1 / 4)) =
      3 / 2 := by
    norm_num
  rw [h, strand_two_letters_third_second]
  push_cast
  ring

/-! ### Words of the same braid -/

/-- Two words that represent the same element of the braid group have isotopic geometric braids:
there is a continuous family `Γ v`, `0 ≤ v ≤ 1`, of `n` curves `s ↦ (Γ v k s, 1 - s)` that are at
distinct points at every height, start at the points `0, …, n - 1` of the top and end at fixed
points of the bottom, which for `v = 0` make up the geometric braid of the first word and for
`v = 1` that of the second. -/
theorem braid_isotopic_of_mk_eq (n : ℕ) (w w' : List (Fin (n - 1) × Bool))
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    ∃ Γ : ℝ → Fin n → ℝ → ℂ, (∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ s, Function.Injective fun k => Γ v k s) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1) ∧
      geometricBraid w = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]} ∧
      geometricBraid w' = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]} :=
  exists_isotopy_geometricBraid_of_mk_eq h

/-- Far commutation: for `i + 2 ≤ j` the geometric braids of the words `σ i σ j` and `σ j σ i`
are isotopic. -/
theorem braid_far_comm_isotopic (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    ∃ Γ : ℝ → Fin n → ℝ → ℂ, (∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ s, Function.Injective fun k => Γ v k s) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1) ∧
      geometricBraid [(i, true), (j, true)] = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]} ∧
      geometricBraid [(j, true), (i, true)] = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]} :=
  (motionIsotopic_strand_far [] [] h).exists_isotopy_geometricBraid

/-- The braid relation: for `j = i + 1` the geometric braids of the words `σ i σ j σ i` and
`σ j σ i σ j` are isotopic. -/
theorem braid_relation_isotopic (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    ∃ Γ : ℝ → Fin n → ℝ → ℂ, (∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ s, Function.Injective fun k => Γ v k s) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1) ∧
      geometricBraid [(i, true), (j, true), (i, true)] = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]} ∧
      geometricBraid [(j, true), (i, true), (j, true)] = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]} :=
  (motionIsotopic_strand_braid [] [] h).exists_isotopy_geometricBraid

/-- The geometric braid of a letter followed by its inverse is isotopic to the trivial braid:
the inverse of a generator undoes its half twist. -/
theorem braid_cancel_isotopic (n : ℕ) (i : Fin (n - 1)) (b : Bool) :
    ∃ Γ : ℝ → Fin n → ℝ → ℂ, (∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ s, Function.Injective fun k => Γ v k s) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1) ∧
      geometricBraid [(i, b), (i, !b)] = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]} ∧
      geometricBraid ([] : List (Fin (n - 1) × Bool)) = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]} :=
  (motionIsotopic_strand_cancel [] [] i b).exists_isotopy_geometricBraid

/-- The curves of a geometric braid are determined by the braid as a set: `n` continuous curves
`s ↦ (γ k s, 1 - s)`, `0 ≤ s ≤ 1`, that start at the points `0, …, n - 1` of the top and make up
the geometric braid of a word are its strands. -/
theorem braid_arcs_unique (n : ℕ) (w : List (Fin (n - 1) × Bool)) (γ : Fin n → ℝ → ℂ)
    (hγ : ∀ k, Continuous (γ k)) (h0 : ∀ k, γ k 0 = (k.val : ℂ))
    (h : geometricBraid w = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(γ k s).re, (γ k s).im, 1 - s]})
    (k : Fin n) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : γ k s = strand w k (w.length * s) :=
  eq_strand_of_geometricBraid_eq hγ h0 h k hs0 hs1

/-- Two words whose geometric braids are joined by a continuous family of curves with fixed ends
represent braids with the same permutation. -/
theorem braid_perm_eq_of_isotopic (n : ℕ) (w w' : List (Fin (n - 1) × Bool))
    (Γ : ℝ → Fin n → ℝ → ℂ) (hc : ∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2)
    (hends : ∀ v, 0 ≤ v → v ≤ 1 → ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1)
    (h0 : geometricBraid w = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]})
    (h1 : geometricBraid w' = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]}) :
    BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) =
      BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w')) := by
  have h := strandPerm_eq_of_isotopy_geometricBraid hc hends h0 h1
  rw [strandPerm_eq_toPerm_inv, strandPerm_eq_toPerm_inv] at h
  exact inv_injective h

/-- The geometric braid of the generator on two strands is not isotopic to the trivial braid: no
continuous family of curves with fixed ends joins them. -/
theorem braid_gen_not_isotopic_nil :
    ¬ ∃ Γ : ℝ → Fin 2 → ℝ → ℂ, (∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1) ∧
      geometricBraid ([(0, true)] : List (Fin (2 - 1) × Bool)) =
        {p | ∃ (k : Fin 2) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
          p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]} ∧
      geometricBraid ([] : List (Fin (2 - 1) × Bool)) =
        {p | ∃ (k : Fin 2) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
          p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]} := by
  rintro ⟨Γ, hc, hends, h0, h1⟩
  have h := strandPerm_eq_of_isotopy_geometricBraid hc hends h0 h1
  have h2 : (strandPerm ([(0, true)] : List (Fin (2 - 1) × Bool)) (0 : Fin 2)).val = 1 := by
    rw [strandPerm_cons, strandPerm_nil, one_mul]
    exact adjSwap_val_left (n := 2) 0 rfl
  rw [h, strandPerm_nil] at h2
  simp at h2

/-- On two strands, two words whose geometric braids are isotopic have the same exponent sum,
the number of generators minus the number of inverses of the generator: the angle by which the
two strands turn about each other does not change in an isotopy. -/
theorem braid_two_strands_isotopic_exponent (w w' : List (Fin (2 - 1) × Bool))
    (Γ : ℝ → Fin 2 → ℝ → ℂ) (hc : ∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2)
    (hinj : ∀ v, 0 ≤ v → v ≤ 1 → ∀ s, Function.Injective fun k => Γ v k s)
    (hends : ∀ v, 0 ≤ v → v ≤ 1 → ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1)
    (h0 : geometricBraid w = {p | ∃ (k : Fin 2) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]})
    (h1 : geometricBraid w' = {p | ∃ (k : Fin 2) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]}) :
    ((w.countP fun a => a.2 : ℕ) : ℤ) - ((w.countP fun a => !a.2 : ℕ) : ℤ) =
      ((w'.countP fun a => a.2 : ℕ) : ℤ) - ((w'.countP fun a => !a.2 : ℕ) : ℤ) := by
  have hcv : ∀ (v : ℝ) (k : Fin 2), Continuous (Γ v k) := fun v k =>
    (hc k).comp (continuous_const.prodMk continuous_id)
  have e0 : ∀ k s, 0 ≤ s → s ≤ 1 → Γ 0 k s = strand w k (w.length * s) :=
    fun k s hs0 hs1 => eq_strand_of_geometricBraid_eq (hcv 0)
      (fun j => (hends 0 le_rfl zero_le_one j).1) h0 k hs0 hs1
  have e1 : ∀ k s, 0 ≤ s → s ≤ 1 → Γ 1 k s = strand w' k (w'.length * s) :=
    fun k s hs0 hs1 => eq_strand_of_geometricBraid_eq (hcv 1)
      (fun j => (hends 1 zero_le_one le_rfl j).1) h1 k hs0 hs1
  have h := twistAngle_eq_of_isotopy hc hinj hends e0 e1
  rw [twistAngle_of_length_le w le_rfl, twistAngle_of_length_le w' le_rfl] at h
  have h' := mul_left_cancel₀ Real.pi_ne_zero (neg_inj.1 h)
  exact_mod_cast h'

/-- The geometric braids of the generator on two strands and of its inverse are not isotopic: a
right-handed half twist cannot be deformed into a left-handed one. -/
theorem braid_gen_not_isotopic_inv :
    ¬ ∃ Γ : ℝ → Fin 2 → ℝ → ℂ, (∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ s, Function.Injective fun k => Γ v k s) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1) ∧
      geometricBraid ([(0, true)] : List (Fin (2 - 1) × Bool)) =
        {p | ∃ (k : Fin 2) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
          p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]} ∧
      geometricBraid ([(0, false)] : List (Fin (2 - 1) × Bool)) =
        {p | ∃ (k : Fin 2) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
          p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]} := by
  rintro ⟨Γ, hc, hinj, hends, h0, h1⟩
  have h := braid_two_strands_isotopic_exponent _ _ Γ hc hinj hends h0 h1
  simp at h

/-- The geometric braid of the square of the generator on two strands, a full twist, is not
isotopic to the trivial braid, although its strands end under their starting points. -/
theorem braid_full_twist_not_isotopic_nil :
    ¬ ∃ Γ : ℝ → Fin 2 → ℝ → ℂ, (∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ s, Function.Injective fun k => Γ v k s) ∧
      (∀ v, 0 ≤ v → v ≤ 1 → ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1) ∧
      geometricBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) =
        {p | ∃ (k : Fin 2) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
          p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]} ∧
      geometricBraid ([] : List (Fin (2 - 1) × Bool)) =
        {p | ∃ (k : Fin 2) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
          p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]} := by
  rintro ⟨Γ, hc, hinj, hends, h0, h1⟩
  have h := braid_two_strands_isotopic_exponent _ _ Γ hc hinj hends h0 h1
  simp at h

/-- Every permutation of the `n` end points is realised by a geometric braid: there is a word in
whose braid, for every `k`, a continuous curve descends from the point `k` of the top to the point
`π k` of the bottom. -/
theorem braid_perm_surjective (n : ℕ) (π : Equiv.Perm (Fin n)) :
    ∃ w : List (Fin (n - 1) × Bool), ∀ k : Fin n, ∃ γ : ℝ → ℂ, Continuous γ ∧
      γ 0 = (k.val : ℂ) ∧ γ 1 = ((π k).val : ℂ) ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → !₂[(γ s).re, (γ s).im, 1 - s] ∈ geometricBraid w := by
  obtain ⟨β, hβ⟩ := BraidGroup.toPerm_surjective n π⁻¹
  obtain ⟨g, rfl⟩ := BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = g := Quot.exists_rep g
  refine ⟨w, fun k => ⟨fun s => strand w k (w.length * s),
    (contDiff_strand w k).continuous.comp (continuous_const.mul continuous_id), ?_, ?_,
    fun s hs0 hs1 => strand_mem_geometricBraid w k hs0 hs1⟩⟩
  · show strand w k (w.length * 0) = (k.val : ℂ)
    rw [mul_zero, strand_zero]
  · show strand w k (w.length * 1) = ((π k).val : ℂ)
    rw [mul_one, strand_length, strandPerm_eq_toPerm_inv, hβ, inv_inv]

/-- The permutation of the braid of a word is trivial exactly when, in its geometric braid, a
continuous curve descends from every point of the top to the point of the bottom under it: the
pure braids are those whose strands end under their starting points. -/
theorem braid_perm_eq_one_iff (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) = 1 ↔
      ∀ k : Fin n, ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = (k.val : ℂ) ∧ γ 1 = (k.val : ℂ) ∧
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 → !₂[(γ s).re, (γ s).im, 1 - s] ∈ geometricBraid w := by
  constructor
  · intro h k
    refine ⟨fun s => strand w k (w.length * s),
      (contDiff_strand w k).continuous.comp (continuous_const.mul continuous_id), ?_, ?_,
      fun s hs0 hs1 => strand_mem_geometricBraid w k hs0 hs1⟩
    · show strand w k (w.length * 0) = (k.val : ℂ)
      rw [mul_zero, strand_zero]
    · show strand w k (w.length * 1) = (k.val : ℂ)
      rw [mul_one, strand_length, strandPerm_eq_toPerm_inv, h, inv_one, Equiv.Perm.one_apply]
  · intro h
    have h1 : strandPerm w = 1 := by
      ext k
      obtain ⟨γ, hγ, h0, h1, hmem⟩ := h k
      have h2 := eq_strand_of_mem_geometricBraid hγ h0 hmem zero_le_one le_rfl
      rw [h1, mul_one, strand_length] at h2
      rw [Equiv.Perm.one_apply]
      exact_mod_cast h2.symm
    rw [strandPerm_eq_toPerm_inv] at h1
    exact inv_eq_one.1 h1

/-! ### The braid among all braids -/

/-- The geometric braid of a word is a braid in the general sense: after the change of coordinate
`x ↦ (x + 1/2) / n` it is an unoriented tangle of `n` intervals without horizontal tangent in a
box of unit width, the interval from the `k`-th point of the top ending under the point given by
the inverse of the permutation of the word. -/
theorem braid_isBraidSet (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    TangleB.IsBraidSet 0 1 0 1 (fun k : Fin n => ((k.val : ℝ) + 1 / 2) / n)
      (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)))⁻¹
      ((fun p : EuclideanSpace ℝ (Fin 3) => (((p 0 + 1 / 2) / n, p 1, p 2) : ℝ × ℝ × ℝ)) ''
        geometricBraid w) :=
  isBraidSet_squeeze_geometricBraid w

/-- The geometric braid of a word, moved by one half to the right, is a tangle in the box
`[0, n] × [-1, 1] × [0, 1]`: an interval descends from each point `k + 1/2` of the open top face
to the open bottom face through the open box, and there is nothing else. -/
theorem braid_isTangle_moved (n : ℕ) (hn : 0 < n) (w : List (Fin (n - 1) × Bool)) :
    ∃ T : TangleB n 0, T.width = n ∧ T.height = 1 ∧
      T.carrier = (fun p : EuclideanSpace ℝ (Fin 3) =>
        ((p 0 + 1 / 2, p 1, p 2) : ℝ × ℝ × ℝ)) '' geometricBraid w ∧
      ∀ k : Fin n, T.arc k 0 = ((k.val : ℝ) + 1 / 2, 0, 1) := by
  let f : Fin n → ℝ → ℝ × ℝ × ℝ := fun k t =>
    ((strand w k (w.length * t)).re + 1 / 2, (strand w k (w.length * t)).im, 1 - t)
  have hs : ∀ k, ContDiff ℝ ∞ (f k) := fun k => by
    have h : ContDiff ℝ ∞ fun t : ℝ => strand w k (w.length * t) :=
      (contDiff_strand w k).comp (contDiff_const.mul contDiff_id)
    exact ((Complex.reCLM.contDiff.comp h).add contDiff_const).prodMk
      ((Complex.imCLM.contDiff.comp h).prodMk (contDiff_const.sub contDiff_id))
  have hd : ∀ k t, (deriv (f k) t).2.2 = -1 := fun k t => by
    have h := (((hs k).differentiable (by simp)) t).hasDerivAt
    have h3 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt (fun s => (f k s).2.2) (deriv (f k) t).2.2 t := h.snd.snd
    exact h2.unique h3
  have hx : ∀ k t, 0 < (f k t).1 ∧ (f k t).1 < (n : ℝ) ∧ -1 < (f k t).2.1 ∧ (f k t).2.1 < 1 := by
    intro k t
    obtain ⟨h0, h1⟩ := strand_re_mem w k (w.length * t)
    obtain ⟨h2, h3⟩ := abs_le.1 (strand_abs_im_le w k (w.length * t))
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [f] <;> linarith
  have h0 : ∀ k, f k 0 = ((k.val : ℝ) + 1 / 2, 0, 1) := fun k => by simp [f, strand_zero]
  let T : TangleB n 0 :=
    { width := n
      height := 1
      width_pos := Nat.cast_pos.2 hn
      height_pos := one_pos
      arc := f
      circle := fun j => j.elim0
      arc_contDiff := hs
      circle_contDiff := fun j => j.elim0
      circle_periodic := fun j => j.elim0
      arc_deriv_ne_zero := fun k t _ h => by
        have h1 := hd k t
        rw [h] at h1
        norm_num at h1
      circle_deriv_ne_zero := fun j => j.elim0
      arc_injective := fun k k' t _ t' _ h => by
        obtain ⟨h1, h2, h3⟩ : (strand w k (w.length * t)).re = (strand w k' (w.length * t')).re ∧
            (strand w k (w.length * t)).im = (strand w k' (w.length * t')).im ∧ t = t' := by
          simpa [f] using h
        subst h3
        exact ⟨strand_injective w (w.length * t) (Complex.ext h1 h2), rfl⟩
      circle_injective := fun j => j.elim0
      arc_ne_circle := fun _ j => j.elim0
      arc_mem_openBox := fun k t ht => by
        obtain ⟨h1, h2, h3, h4⟩ := hx k t
        exact ⟨h1, h2, h3, h4, sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
      circle_mem_openBox := fun j => j.elim0
      arc_zero_mem := fun k => by
        obtain ⟨h1, h2, -⟩ := hx k 0
        exact ⟨h1, h2, by simp [f, strand_zero], Or.inr (by simp [f])⟩
      arc_one_mem := fun k => by
        obtain ⟨h1, h2, -⟩ := hx k 1
        exact ⟨h1, h2, by simp [f, strand_length], Or.inl (by simp [f])⟩ }
  refine ⟨T, rfl, rfl, ?_, h0⟩
  ext q
  simp only [TangleB.carrier, Set.mem_union, Set.mem_iUnion, Set.mem_image, Set.mem_range,
    IsEmpty.exists_iff, or_false]
  constructor
  · rintro ⟨k, t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨_, strand_mem_geometricBraid w k ht0 ht1, by simp [T, f]⟩
  · rintro ⟨p, ⟨k, s, hs0, hs1, rfl⟩, rfl⟩
    exact ⟨k, s, ⟨hs0, hs1⟩, by simp [T, f]⟩

end Braid.GeometricSanity
