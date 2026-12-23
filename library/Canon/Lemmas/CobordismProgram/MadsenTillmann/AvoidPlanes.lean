import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Small perturbations off a family of planes of high codimension

A continuous family of vectors over a compact subset of `ℝ^m`, and a continuous family of
`d`-planes in a space of dimension more than `m + d`: a small perturbation moves every vector off
its plane.  Near a point the planes are close to a fixed one, and in a complement of that one a
smooth map from `ℝ^m` misses a value as near to `0` as wished.

## Main results

* `CobordismProgram.exists_small_avoiding`
-/

open Set Metric Module
open scoped Topology

noncomputable section

namespace CobordismProgram

variable {K : Type} [TopologicalSpace K] {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- A continuous map of a compact subset of `ℝ^m` into a space of bigger dimension is moved off
`0` by as little as wished: a smooth approximation misses values as near to `0` as wished. -/
theorem exists_near_ne_zero [CompactSpace K] {m : ℕ} {e : K → (Fin m → ℝ)}
    (he : Continuous e) (hei : Function.Injective e) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hF : m < finrank ℝ F) (h : C(K, F)) {ε : ℝ}
    (hε : 0 < ε) : ∃ h' : C(K, F), (∀ y, ‖h' y - h y‖ ≤ ε) ∧ ∀ y, h' y ≠ 0 := by
  obtain ⟨g, hg⟩ := h.exists_extension (he.isClosedEmbedding hei)
  obtain ⟨s, hs, hsg, -⟩ := g.continuous.exists_contDiff_approx 1 (continuous_const (y := ε / 2))
    fun _ => half_pos hε
  obtain ⟨a, ha, ha'⟩ := (hs.dense_compl_range_of_finrank_lt_finrank
    (by simpa using hF)).exists_dist_lt 0 (half_pos hε)
  refine ⟨⟨fun y => s (e y) - a, (hs.continuous.comp he).sub continuous_const⟩, fun y => ?_,
    fun y h0 => ha ⟨e y, sub_eq_zero.1 h0⟩⟩
  have h1 : ‖s (e y) - h y‖ < ε / 2 := by
    rw [← dist_eq_norm, ← hg]
    exact hsg (e y)
  have h2 : ‖a‖ < ε / 2 := by rwa [dist_zero_left] at ha'
  calc ‖s (e y) - a - h y‖ = ‖(s (e y) - h y) - a‖ := by abel_nf
    _ ≤ ‖s (e y) - h y‖ + ‖a‖ := norm_sub_le _ _
    _ ≤ ε := by linarith

variable [FiniteDimensional ℝ E]

/-- An orthogonal projection is a contraction. -/
theorem norm_apply_le_of_isStarProjection {p : E →L[ℝ] E} (hp : IsStarProjection p) (v : E) :
    ‖p v‖ ≤ ‖v‖ := by
  obtain ⟨_, hU⟩ := isStarProjection_iff_eq_starProjection_range.1 hp
  rw [hU]
  exact Submodule.norm_starProjection_apply_le _ _

/-- On a piece where the planes are near a fixed one the vectors are moved off their planes by
little. -/
theorem exists_small_avoiding_piece [CompactSpace K] {m d : ℕ}
    {e : K → (Fin m → ℝ)} (he : Continuous e) (hei : Function.Injective e)
    (hd : m + d < finrank ℝ E) (P : C(K, E →L[ℝ] E)) (P₀ : E →L[ℝ] E) (hP₀ : IsStarProjection P₀)
    (hr : finrank ℝ P₀.range = d)
    (hnear : ∀ y, ‖P y - P₀‖ ≤ 1 / 2) (G : C(K, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : C(K, E), (∀ y, ‖u y‖ ≤ ε) ∧ ∀ y, P y (G y + u y) ≠ G y + u y := by
  let Q : E →L[ℝ] E := 1 - P₀
  have hQ : IsStarProjection Q := hP₀.one_sub
  let F := Q.range
  have hF : m < finrank ℝ F := by
    have h := P₀.toLinearMap.finrank_range_add_finrank_ker
    have hker : P₀.ker ≤ F := fun v hv => ⟨v, by
      show v - P₀ v = v
      rw [show P₀ v = 0 from hv, sub_zero]⟩
    have := Submodule.finrank_mono hker
    have hr' : finrank ℝ P₀.toLinearMap.range = d := hr
    omega
  let h : C(K, F) := ⟨fun y => ⟨Q (G y - P y (G y)), ⟨_, rfl⟩⟩,
    (Q.continuous.comp (G.continuous.sub (P.continuous.clm_apply G.continuous))).subtype_mk _⟩
  obtain ⟨h', hh, hne⟩ := exists_near_ne_zero he hei hF h (half_pos hε)
  let A : K → (E →L[ℝ] E) := fun y => Q * P y * Q
  have hA : ∀ y v, ‖A y v‖ ≤ ‖v‖ / 2 := by
    intro y v
    have e₁ : Q * P₀ = 0 := by
      simp only [Q, sub_mul, one_mul, hP₀.1.eq, sub_self]
    have e₂ : A y = Q * (P y - P₀) * Q := by
      simp only [A, mul_sub, e₁, sub_zero]
    rw [e₂]
    refine (norm_apply_le_of_isStarProjection hQ _).trans ?_
    refine ((P y - P₀).le_opNorm _).trans ?_
    rw [div_eq_inv_mul, inv_eq_one_div]
    exact mul_le_mul (hnear y) (norm_apply_le_of_isStarProjection hQ v) (norm_nonneg _)
      (by norm_num)
  have hAn : ∀ y, ‖A y‖ < 1 := fun y =>
    lt_of_le_of_lt ((A y).opNorm_le_bound (by norm_num : (0 : ℝ) ≤ 1 / 2) fun v => by
      rw [one_div_mul_eq_div]; exact hA y v) (by norm_num)
  let M : K → (E →L[ℝ] E) := fun y => 1 - A y
  have hMc : Continuous M :=
    continuous_const.sub ((continuous_const.mul P.continuous).mul continuous_const)
  have hMu : ∀ y, IsUnit (M y) := fun y => ⟨Units.oneSub _ (hAn y), rfl⟩
  let u : C(K, E) := ⟨fun y => Ring.inverse (M y) ((h' y).1 - (h y).1), by
    refine Continuous.clm_apply (continuous_iff_continuousAt.2 fun y => ?_)
      ((continuous_subtype_val.comp h'.continuous).sub (continuous_subtype_val.comp h.continuous))
    obtain ⟨v, hv⟩ := hMu y
    exact ContinuousAt.comp (hv ▸ NormedRing.inverse_continuousAt v) hMc.continuousAt⟩
  have hMapply : ∀ y, M y (u y) = (h' y).1 - (h y).1 := fun y => by
    show (M y * Ring.inverse (M y)) _ = _
    rw [Ring.mul_inverse_cancel _ (hMu y)]
    rfl
  refine ⟨u, fun y => ?_, fun y heq => hne y ?_⟩
  · have h1 : M y (u y) = u y - A y (u y) := rfl
    have h2 : ‖u y‖ ≤ ‖M y (u y)‖ + ‖A y (u y)‖ := by
      calc ‖u y‖ = ‖M y (u y) + A y (u y)‖ := by rw [h1, sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have h3 : ‖M y (u y)‖ ≤ ε / 2 := by
      rw [hMapply]
      exact hh y
    linarith [hA y (u y)]
  · have huQ : Q (u y) = u y := by
      have hh1 : Q ((h' y).1 - (h y).1) = (h' y).1 - (h y).1 := by
        obtain ⟨a, ha⟩ : (h' y).1 - (h y).1 ∈ F := sub_mem (h' y).2 (h y).2
        rw [← ha]
        exact DFunLike.congr_fun hQ.1.eq a
      have h1 := congrArg (fun L => Q L) (hMapply y)
      simp only [M, sub_apply, one_apply_eq_self, map_sub] at h1
      rw [show Q (A y (u y)) = A y (u y) from DFunLike.congr_fun
        (show Q * (Q * P y * Q) = Q * P y * Q by rw [← mul_assoc, ← mul_assoc, hQ.1.eq]) (u y)]
        at h1
      have h2 := hMapply y
      simp only [M, sub_apply, one_apply_eq_self] at h2
      have : Q (u y) - A y (u y) = u y - A y (u y) := by
        rw [h2]
        exact h1.trans (by simpa only [map_sub] using hh1)
      exact sub_left_injective this
    refine Subtype.ext ?_
    show (h' y).1 = 0
    have h1 : M y (u y) = Q (u y - P y (u y)) := by
      show u y - Q (P y (Q (u y))) = _
      rw [huQ, map_sub, huQ]
    have h2 : (h' y).1 = M y (u y) + (h y).1 := by rw [hMapply, sub_add_cancel]
    rw [h2, h1]
    show Q (u y - P y (u y)) + Q (G y - P y (G y)) = 0
    rw [← map_add, sub_add_sub_comm, ← map_add, add_comm (u y), sub_eq_zero.2 heq.symm, map_zero]

open Classical in
/-- **Perturbing off planes.** Over a compact subset of `ℝ^m` a small perturbation moves a
continuous family of vectors off a continuous family of `d`-planes when the dimension exceeds
`m + d`. -/
theorem exists_small_avoiding [CompactSpace K] [T2Space K] {m d : ℕ} {e : K → (Fin m → ℝ)}
    (he : Continuous e) (hei : Function.Injective e) (hd : m + d < finrank ℝ E)
    (P : C(K, E →L[ℝ] E)) (hP : ∀ y, IsStarProjection (P y))
    (hr : ∀ y, finrank ℝ (P y).range = d) (G : C(K, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : C(K, E), (∀ y, ‖w y‖ ≤ ε) ∧ ∀ y, P y (G y + w y) ≠ G y + w y := by
  obtain ⟨t, ht⟩ := (isCompact_univ (X := K)).elim_finite_subcover
    (fun y₀ => {y | ‖P y - P y₀‖ < 1 / 2})
    (fun y₀ => isOpen_lt (P.continuous.sub continuous_const).norm continuous_const)
    fun y _ => mem_iUnion.2 ⟨y, by simp⟩
  let piece : K → Set K := fun y₀ => {y | ‖P y - P y₀‖ ≤ 1 / 2}
  have hclosed : ∀ y₀, IsClosed (piece y₀) := fun y₀ =>
    isClosed_le (P.continuous.sub continuous_const).norm continuous_const
  suffices h : ∀ s : Finset K, ∀ ε : ℝ, 0 < ε → ∃ w : C(K, E), (∀ y, ‖w y‖ ≤ ε) ∧
      ∀ y₀ ∈ s, ∀ y ∈ piece y₀, P y (G y + w y) ≠ G y + w y by
    obtain ⟨w, hw, hne⟩ := h t ε hε
    refine ⟨w, hw, fun y => ?_⟩
    obtain ⟨y₀, hy₀, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    exact hne y₀ hy₀ y (show ‖P y - P y₀‖ ≤ 1 / 2 from le_of_lt hy)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun ε hε => ⟨0, fun y => by simpa using hε.le, by simp⟩
  | insert a s _ ih =>
    intro ε hε
    obtain ⟨w, hw, hne⟩ := ih (ε / 2) (half_pos hε)
    let C := ⋃ y₀ ∈ s, piece y₀
    have hC : IsCompact C := (s.finite_toSet.isClosed_biUnion fun y₀ _ => hclosed y₀).isCompact
    obtain ⟨μ, hμ, hmin⟩ : ∃ μ > 0, ∀ y ∈ C, μ ≤ ‖G y + w y - P y (G y + w y)‖ := by
      rcases C.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun y hy => absurd (h ▸ hy) (notMem_empty y)⟩
      · obtain ⟨y, hy, hle⟩ := hC.exists_isMinOn h (Continuous.continuousOn
          (((G.continuous.add w.continuous).sub
            (P.continuous.clm_apply (G.continuous.add w.continuous))).norm))
        obtain ⟨y₀, hy₀, hy'⟩ := mem_iUnion₂.1 hy
        exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm (hne y₀ hy₀ y hy'))), fun z hz => hle hz⟩
    have : CompactSpace (piece a) := isCompact_iff_compactSpace.1 (hclosed a).isCompact
    obtain ⟨u₀, hu₀, hne₀⟩ := exists_small_avoiding_piece (K := piece a)
      (he.comp continuous_subtype_val) (hei.comp Subtype.val_injective) hd
      (P.comp ⟨Subtype.val, continuous_subtype_val⟩) (P a) (hP a) (hr a)
      (fun y => y.2) ((G + w).comp ⟨Subtype.val, continuous_subtype_val⟩)
      (lt_min (half_pos hε) (by positivity : 0 < μ / 3))
    obtain ⟨v, hv⟩ := u₀.exists_extension (hclosed a).isClosedEmbedding_subtypeVal
    let b := min (ε / 2) (μ / 3)
    have hb : 0 < b := lt_min (half_pos hε) (by positivity)
    let u : C(K, E) := ⟨fun y => (b / max b ‖v y‖) • v y,
      (continuous_const.div (continuous_const.max v.continuous.norm)
        fun y => (hb.trans_le (le_max_left _ _)).ne').smul v.continuous⟩
    have hu : ∀ y, ‖u y‖ ≤ b := fun y => by
      have h0 : 0 < max b ‖v y‖ := hb.trans_le (le_max_left _ _)
      show ‖(b / max b ‖v y‖) • v y‖ ≤ b
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hb h0), div_mul_eq_mul_div,
        div_le_iff₀ h0]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le
    refine ⟨w + u, fun y => (norm_add_le _ _).trans ?_, fun y₀ hy₀ y hy => ?_⟩
    · linarith [hw y, hu y, min_le_left (ε / 2) (μ / 3)]
    · show P y (G y + (w y + u y)) ≠ G y + (w y + u y)
      rw [← add_assoc]
      rcases Finset.mem_insert.1 hy₀ with rfl | hy₀'
      · have e : u y = u₀ ⟨y, hy⟩ := by
          have h' : v y = u₀ ⟨y, hy⟩ := DFunLike.congr_fun hv ⟨y, hy⟩
          show (b / max b ‖v y‖) • v y = _
          rw [h', max_eq_left (hu₀ _), div_self hb.ne', one_smul]
        rw [e]
        exact hne₀ ⟨y, hy⟩
      · intro heq
        have h1 := hmin y (mem_iUnion₂.2 ⟨y₀, hy₀', hy⟩)
        have h2 : G y + w y - P y (G y + w y) = P y (u y) - u y := by
          rw [map_add] at heq
          rw [sub_eq_sub_iff_add_eq_add, ← heq]
          abel
        rw [h2] at h1
        linarith [norm_sub_le (P y (u y)) (u y), norm_apply_le_of_isStarProjection (hP y) (u y),
          hu y, min_le_right (ε / 2) (μ / 3)]

end CobordismProgram
