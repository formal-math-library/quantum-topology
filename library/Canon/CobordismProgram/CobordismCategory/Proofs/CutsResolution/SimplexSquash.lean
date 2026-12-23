import Canon.Lemmas.Bordism.Higher.Reparametrize
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Squashing extended simplices

In the cumulative coordinates `c ↦ ∑_{i < c} s i` of the extended simplex a monotone map of vertex
sets only selects coordinates, the first being `0` and the last `1`.  So applying to each of them a
smooth function with compact support that is the identity on `[0, 1]` is a smooth map natural in
monotone maps with relatively compact image.  It is joined to the identity by maps `squashMap τ`,
one for each family `τ` of values at the vertices, natural as well, and all of these maps fix the
points of the topological simplex.

## Main definitions

* `CobordismProgram.CutsResolution.cutOff`: the function of the cumulative coordinates.
* `CobordismProgram.CutsResolution.squashMap τ`: the map, on the coordinate spaces.

## Main results

* `CobordismProgram.CutsResolution.squashMap_map`: naturality in monotone maps.
* `CobordismProgram.CutsResolution.squashMap_zero`: no squash at the vertex values `0`.
* `CobordismProgram.CutsResolution.abs_squashMap_one_le`: the full squash has bounded image.
* `CobordismProgram.CutsResolution.squash_eq_self`: the points of the topological simplex stay.
-/

open HigherBord Set

open scoped ContDiff

noncomputable section

namespace CobordismProgram.CutsResolution

variable {l m : ℕ}

/-- A smooth function that is the identity on `[0, 1]` and vanishes outside of `[-1, 2]`. -/
def cutOff (t : ℝ) : ℝ :=
  t * (Real.smoothTransition (t + 1) * Real.smoothTransition (2 - t))

/-- The function is smooth. -/
theorem contDiff_cutOff : ContDiff ℝ ∞ cutOff :=
  contDiff_id.mul ((Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))

/-- The function is the identity on `[0, 1]`. -/
theorem cutOff_eq_self {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : cutOff t = t := by
  rw [cutOff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one, mul_one]

/-- The function is bounded. -/
theorem abs_cutOff_le (t : ℝ) : |cutOff t| ≤ 2 := by
  by_cases h : |t| ≤ 2
  · rw [cutOff, abs_mul, abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _))]
    exact (mul_le_of_le_one_right (abs_nonneg t) (mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))).trans h
  · have h₀ : cutOff t = 0 := by
      rcases lt_abs.1 (not_le.1 h) with h | h
      · rw [cutOff, Real.smoothTransition.zero_of_nonpos (x := 2 - t) (by linarith), mul_zero,
          mul_zero]
      · rw [cutOff, Real.smoothTransition.zero_of_nonpos (x := t + 1) (by linarith), zero_mul,
          mul_zero]
    rw [h₀, abs_zero]
    exact zero_le_two

/-- The sum of the coordinates of index below `n`. -/
def cumCoord (x : Fin (l + 1) → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (l + 1) => (i : ℕ) < n), x i

/-- The displacement of the `n`-th cumulative coordinate, `0` for `n > l` so that the sum of all
coordinates stays. -/
def cumShift (x : Fin (l + 1) → ℝ) (n : ℕ) : ℝ :=
  if n ≤ l then cutOff (cumCoord x n) - cumCoord x n else 0

/-- The weight of the squash with the values `τ` at the vertices. -/
def squashWeight (τ : Fin (l + 1) → ℝ) (x : Fin (l + 1) → ℝ) : ℝ :=
  Real.smoothTransition (∑ i, τ i * x i)

/-- The squash with the values `τ` at the vertices. -/
def squashMap (τ : Fin (l + 1) → ℝ) (x : Fin (l + 1) → ℝ) : Fin (l + 1) → ℝ :=
  fun i => x i + squashWeight τ x * (cumShift x (i + 1) - cumShift x i)

/-- The squash is smooth. -/
theorem contDiff_squashMap (τ : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (squashMap τ) := by
  have hw : ContDiff ℝ ∞ (squashWeight τ) :=
    Real.smoothTransition.contDiff.comp
      (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i))
  have hc : ∀ n, ContDiff ℝ ∞ fun x : Fin (l + 1) → ℝ => cumCoord x n := fun n =>
    ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i
  have hs : ∀ n, ContDiff ℝ ∞ fun x : Fin (l + 1) → ℝ => cumShift x n := fun n => by
    by_cases hn : n ≤ l
    · simp only [cumShift, hn, if_true]
      exact (contDiff_cutOff.comp (hc n)).sub (hc n)
    · simp only [cumShift, hn, if_false]
      exact contDiff_const
  exact contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ i).add (hw.mul ((hs _).sub (hs _)))

/-- The displacement vanishes at the index `0`. -/
theorem cumShift_zero (x : Fin (l + 1) → ℝ) : cumShift x 0 = 0 := by
  simp [cumShift, cumCoord, cutOff]

/-- The squash keeps the sum of the coordinates. -/
theorem sum_squashMap (τ x : Fin (l + 1) → ℝ) : ∑ i, squashMap τ x i = ∑ i, x i := by
  have h : ∑ i : Fin (l + 1), (cumShift x (i + 1) - cumShift x i) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => cumShift x (n + 1) - cumShift x n),
      Finset.sum_range_sub (cumShift x), cumShift_zero, sub_zero]
    simp [cumShift]
  simp only [squashMap, Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, add_zero]

/-- On the extended simplex the displacement is that of the cumulative coordinates. -/
theorem cumShift_eq (s : ExtSimplex l) (n : ℕ) :
    cumShift s.1 n = cutOff (cumCoord s.1 n) - cumCoord s.1 n := by
  unfold cumShift
  split_ifs with h
  · rfl
  · have h1 : cumCoord s.1 n = 1 := by
      rw [cumCoord, Finset.filter_true_of_mem fun i _ => ?_]
      · exact s.2
      · have := i.isLt
        omega
    rw [h1, cutOff_eq_self zero_le_one le_rfl, sub_self]

/-- The differences of the displacements over an initial segment add up to the displacement at
its sum. -/
theorem sum_cumShift_of_isLowerSet (s : ExtSimplex m) (S : Finset (Fin (m + 1)))
    (hS : IsLowerSet (S : Set (Fin (m + 1)))) :
    ∑ i ∈ S, (cumShift s.1 (i + 1) - cumShift s.1 i) =
      cutOff (∑ i ∈ S, s.1 i) - ∑ i ∈ S, s.1 i := by
  have hSn : S = Finset.univ.filter (fun i : Fin (m + 1) => (i : ℕ) < S.card) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      have hsub : Finset.Iic i ⊆ S := fun j hj => hS (Finset.mem_Iic.1 hj) hi
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
    · intro hi
      by_contra hni
      have hsub : S ⊆ Finset.Iio i := fun j hj =>
        Finset.mem_Iio.2 (lt_of_not_ge fun hij => hni (hS hij hj))
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
  have key : ∀ n, n ≤ m + 1 →
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => (i : ℕ) < n),
        (cumShift s.1 (i + 1) - cumShift s.1 i) = cumShift s.1 n := by
    intro n hn
    induction n with
    | zero => simp [cumShift_zero]
    | succ n ih =>
      have hsplit : Finset.univ.filter (fun i : Fin (m + 1) => (i : ℕ) < n + 1) =
          insert ⟨n, hn⟩ (Finset.univ.filter fun i : Fin (m + 1) => (i : ℕ) < n) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
      simp only
      ring
  have hcard : S.card ≤ m + 1 := by simpa using S.card_le_univ
  rw [hSn, key _ hcard, cumShift_eq, cumCoord]

/-- The coordinate of an image point is the sum over the fibre. -/
theorem map_coord (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) (j : Fin (l + 1)) :
    (ExtSimplex.map f s).1 j = ∑ i ∈ Finset.univ.filter (fun i => f i = j), s.1 i := by
  simp [ExtSimplex.map, ExtSimplex.pushforward]

/-- The cumulative coordinates of the image of a point under the map of a map of vertex sets. -/
theorem sum_filter_lt_map (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) (n : ℕ) :
    cumCoord (ExtSimplex.map f s).1 n =
      ∑ i ∈ Finset.univ.filter (fun i => (f i : ℕ) < n), s.1 i := by
  rw [cumCoord]
  simp only [map_coord]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun i => (f i : ℕ) < n)
    (t := Finset.univ.filter fun j : Fin (l + 1) => (j : ℕ) < n) (g := f) fun i hi => by
      simpa using hi]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr ?_ fun i _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨fun h => ⟨h ▸ hj, h⟩, fun h => h.2⟩

/-- The squash commutes with the maps of monotone maps of vertex sets. -/
theorem squashMap_map {f : Fin (m + 1) → Fin (l + 1)} (hf : Monotone f) (τ : Fin (l + 1) → ℝ)
    (s : ExtSimplex m) (j : Fin (l + 1)) :
    ∑ i ∈ Finset.univ.filter (fun i => f i = j), squashMap (τ ∘ f) s.1 i =
      squashMap τ (ExtSimplex.map f s).1 j := by
  have hw : squashWeight τ (ExtSimplex.map f s).1 = squashWeight (τ ∘ f) s.1 := by
    refine congrArg Real.smoothTransition ?_
    simp only [map_coord, Finset.mul_sum, Function.comp_apply]
    rw [← Finset.sum_fiberwise Finset.univ f fun i => τ (f i) * s.1 i]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  have hlow : ∀ n, IsLowerSet
      ((Finset.univ.filter fun i => (f i : ℕ) < n : Finset (Fin (m + 1))) : Set (Fin (m + 1))) :=
    fun n i k hki hi => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hi ⊢
      exact lt_of_le_of_lt (Fin.le_def.1 (hf hki)) hi
  have hsplit : Finset.univ.filter (fun i => (f i : ℕ) < j + 1) =
      Finset.univ.filter (fun i => f i = j) ∪ Finset.univ.filter (fun i => (f i : ℕ) < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.ext_iff]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun i => f i = j)
      (Finset.univ.filter fun i => (f i : ℕ) < j) :=
    Finset.disjoint_left.2 fun i hi hi' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      rw [hi] at hi'
      exact lt_irrefl _ hi'
  have h1 := sum_cumShift_of_isLowerSet s _ (hlow (j + 1))
  rw [hsplit, Finset.sum_union hdisj, sum_cumShift_of_isLowerSet s _ (hlow j), ← hsplit,
    ← sum_filter_lt_map f s, ← sum_filter_lt_map f s, ← cumShift_eq, ← cumShift_eq] at h1
  simp only [squashMap, Finset.sum_add_distrib, ← Finset.mul_sum, hw]
  rw [map_coord, eq_sub_of_add_eq h1]

/-- Without weight at the vertices the squash is the identity. -/
theorem squashMap_zero (x : Fin (l + 1) → ℝ) : squashMap (fun _ => 0) x = x := by
  funext i
  simp [squashMap, squashWeight]

/-- The full squash has its image in the points with coordinates in `[-4, 4]`. -/
theorem abs_squashMap_one_le (s : ExtSimplex l) (i : Fin (l + 1)) :
    |squashMap (fun _ => 1) s.1 i| ≤ 4 := by
  have hstep : cumCoord s.1 (i + 1) = cumCoord s.1 i + s.1 i := by
    have hsplit : Finset.univ.filter (fun k : Fin (l + 1) => (k : ℕ) < i + 1) =
        insert i (Finset.univ.filter fun k : Fin (l + 1) => (k : ℕ) < i) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [cumCoord, cumCoord, hsplit, Finset.sum_insert (by simp), add_comm]
  have hw : squashWeight (fun _ => (1 : ℝ)) s.1 = 1 := by
    simp [squashWeight, s.2]
  have h : squashMap (fun _ => 1) s.1 i =
      cutOff (cumCoord s.1 (i + 1)) - cutOff (cumCoord s.1 i) := by
    rw [squashMap, hw, cumShift_eq, cumShift_eq, hstep]
    ring
  rw [h]
  linarith [abs_sub (cutOff (cumCoord s.1 (i + 1))) (cutOff (cumCoord s.1 i)),
    abs_cutOff_le (cumCoord s.1 (i + 1)), abs_cutOff_le (cumCoord s.1 i)]

/-- The squash as a map of extended simplices. -/
def squash (τ : Fin (l + 1) → ℝ) : ExtSimplex l → ExtSimplex l :=
  ExtSimplex.reparam (squashMap τ) (sum_squashMap τ)

/-- The squash fixes the points of the topological simplex. -/
theorem squash_eq_self (τ : Fin (l + 1) → ℝ) {s : ExtSimplex l} (hs : ∀ i, 0 ≤ s.1 i) :
    squash τ s = s := by
  have h : ∀ n, cumShift s.1 n = 0 := fun n => (cumShift_eq s n).trans <| sub_eq_zero.2 <|
    cutOff_eq_self (Finset.sum_nonneg fun i _ => hs i)
      ((Finset.sum_le_univ_sum_of_nonneg hs).trans_eq s.2)
  exact ExtSimplex.ext (funext fun i => by
    show s.1 i + _ * (cumShift s.1 (i + 1) - cumShift s.1 i) = s.1 i
    rw [h, h, sub_zero, mul_zero, add_zero])

/-- The squash of extended simplices commutes with maps of monotone maps of vertex sets. -/
theorem map_squash {f : Fin (m + 1) → Fin (l + 1)} (hf : Monotone f) (τ : Fin (l + 1) → ℝ)
    (s : ExtSimplex m) :
    ExtSimplex.map f (squash (τ ∘ f) s) = squash τ (ExtSimplex.map f s) :=
  ExtSimplex.ext (funext fun j => by
    rw [map_coord]
    exact squashMap_map hf τ s j)

/-- The image of the full squash lies in a compact set. -/
theorem exists_isCompact_range_squash_one (l : ℕ) :
    ∃ K : Set (ExtSimplex l), IsCompact K ∧ ∀ s, squash (fun _ => 1) s ∈ K := by
  refine ⟨Subtype.val ⁻¹' Set.pi univ (fun _ => Icc (-4 : ℝ) 4), ?_, fun s i _ =>
    abs_le.1 (abs_squashMap_one_le s i)⟩
  exact (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
    continuous_const).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_univ_pi fun _ => isCompact_Icc)

end CobordismProgram.CutsResolution
