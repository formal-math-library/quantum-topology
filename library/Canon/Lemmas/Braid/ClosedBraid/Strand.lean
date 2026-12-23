import Canon.Braid.Closure
import Canon.Lemmas.Braid.GeometricSymmetry
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The strands of a closed braid

Lemmas on the positions of the strands of the closed braid of a word
(`Braid.ClosedBraid.strandPos`): the rule for a full turn around the axis, the first turn is the
geometric braid of the word, distinct strands never meet, all strands stay at distance at least
`1` from the axis, and the positions depend smoothly on the angle.
-/

open scoped ContDiff

namespace Braid

namespace ClosedBraid

variable {n : ℕ}

/-- Distinct points of the picture plane of a braid have distinct places in the half-plane of
radius and height. -/
theorem pagePos_injective (n : ℕ) : Function.Injective (pagePos n) := by
  intro p q h
  simp only [pagePos, Prod.mk.injEq] at h
  apply Complex.ext <;> linarith [h.1, h.2]

/-- The place in the half-plane of radius and height depends smoothly on the point of the
picture plane. -/
theorem contDiff_pagePos (n : ℕ) : ContDiff ℝ ∞ (pagePos n) :=
  (contDiff_const.sub Complex.reCLM.contDiff).prodMk Complex.imCLM.contDiff.neg

/-- The slot `k` of a braid on `n` strands lies at distance `n - k` from the axis, at height
`0`. -/
theorem pagePos_natCast (n k : ℕ) : pagePos n (k : ℂ) = ((n : ℝ) - k, 0) := by
  simp [pagePos]

/-- After a full turn a strand goes on as the strand of the slot in which it has arrived. -/
theorem strandPos_add_two_pi (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) :
    strandPos w k (θ + 2 * Real.pi) = strandPos w (strandPerm w k) θ := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
    field_simp
  unfold strandPos
  rw [h, Int.floor_add_one, Int.fract_add_one, zpow_add_one, Equiv.Perm.mul_apply]

/-- During the first turn the strands are those of the geometric braid of the word, run through
at the angular speed that fits the braid into one turn. -/
theorem strandPos_of_mem_Ico (w : List (Fin (n - 1) × Bool)) (k : Fin n) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi) :
    strandPos w k θ = pagePos n (strand w k (w.length * (θ / (2 * Real.pi)))) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfl : ⌊θ / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_iff]
    constructor
    · simpa using div_nonneg h0 hpi.le
    · simpa using (div_lt_one hpi).2 h1
  have hfr : Int.fract (θ / (2 * Real.pi)) = θ / (2 * Real.pi) := by
    rw [Int.fract, hfl]; simp
  unfold strandPos
  rw [hfl, hfr, zpow_zero, Equiv.Perm.one_apply]

/-- At the angle `0` the strand of the slot `k` is in its slot, at distance `n - k` from the
axis and at height `0`. -/
theorem strandPos_zero (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    strandPos w k 0 = ((n : ℝ) - (k : ℕ), 0) := by
  rw [strandPos_of_mem_Ico w k le_rfl (by positivity), zero_div, mul_zero, strand_zero,
    pagePos_natCast]

/-- At every angle distinct strands of a closed braid are at distinct places. -/
theorem strandPos_injective (w : List (Fin (n - 1) × Bool)) (θ : ℝ) :
    Function.Injective fun k => strandPos w k θ := by
  intro k k' h
  exact (strandPerm w ^ ⌊θ / (2 * Real.pi)⌋).injective
    (strand_injective w _ (pagePos_injective n h))

/-- The strands of a closed braid stay at distance at least `1` from the axis. -/
theorem one_le_strandPos_fst (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) :
    1 ≤ (strandPos w k θ).1 := by
  have h := (strand_re_mem w ((strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) k)
    (w.length * Int.fract (θ / (2 * Real.pi)))).2
  simp only [strandPos, pagePos]
  linarith

/-- Around a multiple `2πq` of the full turn, a strand of the closed braid is given by one
formula on the two turns that meet there: it follows the geometric braid of the word twice. -/
theorem strandPos_eq_two_laps (w : List (Fin (n - 1) × Bool)) (k : Fin n) (q : ℤ) {θ : ℝ}
    (h1 : 2 * Real.pi * (q - 1) < θ) (h2 : θ < 2 * Real.pi * (q + 1)) :
    strandPos w k θ = pagePos n (strand (w ++ w) ((strandPerm w ^ (q - 1)) k)
      (w.length * (θ / (2 * Real.pi) - (q - 1)))) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hy1 : ((q : ℝ) - 1) < θ / (2 * Real.pi) := by
    rw [lt_div_iff₀ hpi]; linarith
  have hy2 : θ / (2 * Real.pi) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hpi]; linarith
  have hl : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
  unfold strandPos
  rcases lt_or_ge (θ / (2 * Real.pi)) (q : ℝ) with hq | hq
  · have hfl : ⌊θ / (2 * Real.pi)⌋ = q - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hfr : Int.fract (θ / (2 * Real.pi)) = θ / (2 * Real.pi) - (q - 1) := by
      rw [Int.fract, hfl]; push_cast; ring
    rw [hfl, hfr, strand_append_of_le]
    have : θ / (2 * Real.pi) - (q - 1) ≤ 1 := by linarith
    nlinarith
  · have hfl : ⌊θ / (2 * Real.pi)⌋ = q := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    have hfr : Int.fract (θ / (2 * Real.pi)) = θ / (2 * Real.pi) - q := by
      rw [Int.fract, hfl]
    rw [hfl, hfr, strand_append_of_ge]
    · have hz : strandPerm w ((strandPerm w ^ (q - 1)) k) = (strandPerm w ^ q) k := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
        congr 2
        ring
      rw [hz]
      congr 2
      ring
    · have : 1 ≤ θ / (2 * Real.pi) - (q - 1) := by linarith
      nlinarith

/-- The position of a strand of a closed braid is a smooth function of the angle. -/
theorem contDiff_strandPos (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    ContDiff ℝ ∞ (strandPos w k) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [contDiff_iff_contDiffAt]
  intro θ₀
  set q : ℤ := ⌊θ₀ / (2 * Real.pi)⌋ with hq
  have hq1 : (q : ℝ) ≤ θ₀ / (2 * Real.pi) := Int.floor_le _
  have hq2 : θ₀ / (2 * Real.pi) < (q : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : 2 * Real.pi * (q - 1) < θ₀ := by
    rw [le_div_iff₀ hpi] at hq1
    nlinarith
  have h2 : θ₀ < 2 * Real.pi * (q + 1) := by
    rw [div_lt_iff₀ hpi] at hq2
    linarith
  have hsm : ContDiff ℝ ∞ fun θ : ℝ => pagePos n (strand (w ++ w) ((strandPerm w ^ (q - 1)) k)
      (w.length * (θ / (2 * Real.pi) - (q - 1)))) :=
    (contDiff_pagePos n).comp ((contDiff_strand _ _).comp
      (contDiff_const.mul ((contDiff_id.div_const _).sub contDiff_const)))
  refine hsm.contDiffAt.congr_of_eventuallyEq ?_
  have hmem : Set.Ioo (2 * Real.pi * (q - 1)) (2 * Real.pi * (q + 1)) ∈ nhds θ₀ :=
    Ioo_mem_nhds h1 h2
  filter_upwards [hmem] with θ hθ
  exact strandPos_eq_two_laps w k q hθ.1 hθ.2

/-! ### The mirror image -/

/-- Replacing every letter of a word by its inverse does not change the permutation of the
strands. -/
theorem strandPerm_map_not (w : List (Fin (n - 1) × Bool)) :
    strandPerm (w.map fun a => (a.1, !a.2)) = strandPerm w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons, strandPerm_cons, strandPerm_cons, ih]

/-- The strands of the closed braid of the word in which every letter is replaced by its inverse
are the mirror images of the strands of the word: the same distance from the axis, the opposite
height. -/
theorem strandPos_map_not (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) :
    strandPos (w.map fun a => (a.1, !a.2)) k θ = ((strandPos w k θ).1, -(strandPos w k θ).2) := by
  simp only [strandPos, strandPerm_map_not, strand_map_not, List.length_map, pagePos,
    Complex.conj_re, Complex.conj_im, neg_neg]

end ClosedBraid

end Braid
