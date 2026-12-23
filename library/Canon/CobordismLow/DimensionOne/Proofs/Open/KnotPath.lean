import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.Basic

/-!
# Paths through knots

A smooth function with positive derivative takes the integers to given increasing knots and
depends continuously on them.  A smooth function squashes the line into a segment and is the
identity away from its ends.

## Main definitions

* `CobordismLow.DimensionOne.knotPath`: the path through knots.
* `CobordismLow.DimensionOne.squash`: the line squashed into a segment.

## Main results

* `CobordismLow.DimensionOne.exists_continuous_mem_slice`: a continuous choice in slices which
  are intervals.
* `CobordismLow.DimensionOne.mul_pos_of_forall_ne_zero`: two functions with one sign near a point
  keep one sign until a zero.
-/

open Set Filter Topology Canon.Bordism Real
open scoped ContDiff

namespace CobordismLow.DimensionOne

/-- An open set of pairs whose slices are nonempty intervals contains the graph of a continuous
function. -/
theorem exists_continuous_mem_slice {P : Type*} [MetricSpace P] {V : Set (ℝ × P)} (hV : IsOpen V)
    (hne : ∀ s, ∃ x, (x, s) ∈ V) (hconn : ∀ s, OrdConnected {x | (x, s) ∈ V}) :
    ∃ a : C(P, ℝ), ∀ s, (a s, s) ∈ V :=
  exists_continuous_forall_mem_convex_of_local_const
    (fun s ↦ (hconn s).convex) fun s ↦ by
      obtain ⟨x, hx⟩ := hne s
      exact ⟨x, (hV.preimage (Continuous.prodMk_right x)).mem_nhds hx⟩

variable {n : ℕ}

/-- Half the least gap between consecutive knots. -/
noncomputable def halfGap (c : Fin (n + 2) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (n + 1) ↦ c j.succ - c j.castSucc) / 2

/-- A smooth path through knots at the integers. -/
noncomputable def knotPath (c : Fin (n + 2) → ℝ) (v : ℝ) : ℝ :=
  c 0 + halfGap c * v +
    ∑ j : Fin (n + 1), (c j.succ - c j.castSucc - halfGap c) * smoothTransition (v - j)

variable {c : Fin (n + 2) → ℝ}

/-- The half gap is positive. -/
theorem halfGap_pos (hc : StrictMono c) : 0 < halfGap c :=
  half_pos ((Finset.lt_inf'_iff _).2 fun _ _ ↦ sub_pos.2 (hc Fin.castSucc_lt_succ))

/-- The half gap is less than each gap. -/
theorem halfGap_lt (hc : StrictMono c) (j : Fin (n + 1)) :
    halfGap c < c j.succ - c j.castSucc := by
  have h := Finset.inf'_le (fun j : Fin (n + 1) ↦ c j.succ - c j.castSucc) (Finset.mem_univ j)
  have h' := halfGap_pos hc
  simp only [halfGap] at h' ⊢
  linarith

/-- The path takes an integer to its knot. -/
theorem knotPath_knot (c : Fin (n + 2) → ℝ) (i : Fin (n + 2)) : knotPath c i = c i := by
  have hj : ∀ j : Fin (n + 1), (c j.succ - c j.castSucc - halfGap c) *
      smoothTransition ((i : ℝ) - j) =
      if (j : ℕ) < i then c j.succ - c j.castSucc - halfGap c else 0 := fun j ↦ by
    split_ifs with h
    · rw [smoothTransition.one_of_one_le, mul_one]
      rw [le_sub_iff_add_le']
      exact_mod_cast h
    · rw [smoothTransition.zero_of_nonpos, mul_zero]
      rw [sub_nonpos]
      exact_mod_cast not_lt.1 h
  simp only [knotPath, hj]
  clear hj
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hsplit : ∀ j : Fin (n + 1), (if (j : ℕ) < (i.succ : ℕ) then
        c j.succ - c j.castSucc - halfGap c else 0) =
        (if (j : ℕ) < (i.castSucc : ℕ) then c j.succ - c j.castSucc - halfGap c else 0) +
        if j = i then c j.succ - c j.castSucc - halfGap c else 0 := fun j ↦ by
      simp only [Fin.val_succ, Fin.val_castSucc]
      rcases lt_trichotomy (j : ℕ) i with h | h | h
      · simp [h, h.trans i.1.lt_succ_self, Fin.ne_of_lt h]
      · simp [Fin.ext h]
      · simp [not_lt.2 h.le, not_lt.2 (Nat.succ_le_of_lt h), Fin.ne_of_gt h]
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ i)]
    simp only [Fin.val_castSucc] at ih
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    linarith

/-- The path is smooth. -/
theorem contDiff_knotPath (c : Fin (n + 2) → ℝ) : ContDiff ℝ ∞ (knotPath c) := by
  unfold knotPath
  exact (contDiff_const.add (contDiff_const.mul contDiff_id)).add <| ContDiff.sum fun j _ ↦
    contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

/-- The path has positive derivative. -/
theorem deriv_knotPath_pos (hc : StrictMono c) (v : ℝ) : 0 < deriv (knotPath c) v := by
  let g : ℝ → ℝ := fun v ↦ ∑ j : Fin (n + 1),
    (c j.succ - c j.castSucc - halfGap c) * smoothTransition (v - j)
  have hg : Monotone g := fun a b hab ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (smoothTransition.monotone (by linarith))
      (sub_nonneg.2 (halfGap_lt hc j).le)
  have hd : Differentiable ℝ g :=
    (ContDiff.sum fun j _ ↦ contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const)) : ContDiff ℝ ∞ g).differentiable (by simp)
  have h : HasDerivAt (knotPath c) (halfGap c * 1 + deriv g v) v :=
    (((hasDerivAt_id v).const_mul (halfGap c)).const_add (c 0)).add (hd v).hasDerivAt
  rw [h.deriv, mul_one]
  exact add_pos_of_pos_of_nonneg (halfGap_pos hc) hg.deriv_nonneg

/-- The path increases. -/
theorem strictMono_knotPath (hc : StrictMono c) : StrictMono (knotPath c) :=
  strictMono_of_deriv_pos (deriv_knotPath_pos hc)

/-- The path is smooth along the line, continuously in the knots. -/
theorem isSmoothAlongFibres_knotPath {P : Type*} [TopologicalSpace P] {c : P → Fin (n + 2) → ℝ}
    (hc : Continuous c) : IsSmoothAlongFibres (fun q : ℝ × P ↦ knotPath (c q.2) q.1) univ := by
  have hgap : Continuous fun s ↦ halfGap (c s) :=
    (Continuous.finset_inf'_apply _ fun j _ ↦
      ((continuous_apply j.succ).comp hc).sub ((continuous_apply j.castSucc).comp hc)).div_const 2
  exact IsSmoothAlongFibres.of_contDiff_param
    (g := fun x : ℝ × ℝ × (Fin (n + 2) → ℝ) ↦ x.2.2 0 + x.2.1 * x.1 +
      ∑ j : Fin (n + 1), (x.2.2 j.succ - x.2.2 j.castSucc - x.2.1) * smoothTransition (x.1 - j))
    (((((contDiff_apply ℝ ℝ 0).comp (contDiff_snd.comp contDiff_snd))).add
      ((contDiff_fst.comp contDiff_snd).mul contDiff_fst)).add <| ContDiff.sum fun j _ ↦
        ((((contDiff_apply ℝ ℝ j.succ).comp (contDiff_snd.comp contDiff_snd)).sub
          ((contDiff_apply ℝ ℝ j.castSucc).comp (contDiff_snd.comp contDiff_snd))).sub
            (contDiff_fst.comp contDiff_snd)).mul
          (smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)))
    (φ := fun s ↦ (halfGap (c s), c s)) (hgap.prodMk hc) _

/-- The line squashed into `[0, M]`, unchanged on `[1/2, M - 1/2]`. -/
noncomputable def squash (M x : ℝ) : ℝ :=
  M / 2 + (x - M / 2) * (smoothTransition (2 * x) * smoothTransition (2 * (M - x)))

/-- The squashing is smooth. -/
theorem contDiff_squash (M : ℝ) : ContDiff ℝ ∞ (squash M) := by
  unfold squash
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))))

/-- The squashing lands in the segment. -/
theorem squash_mem {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : squash M x ∈ Icc 0 M := by
  unfold squash
  rcases le_or_gt x 0 with hx | hx
  · rw [smoothTransition.zero_of_nonpos (by linarith)]
    constructor <;> simp <;> linarith
  rcases le_or_gt M x with hx' | hx'
  · rw [smoothTransition.zero_of_nonpos (x := 2 * (M - x)) (by linarith)]
    constructor <;> simp <;> linarith
  have h₀ := mul_nonneg (smoothTransition.nonneg (2 * x)) (smoothTransition.nonneg (2 * (M - x)))
  have h₁ := mul_le_one₀ (smoothTransition.le_one (2 * x)) (smoothTransition.nonneg (2 * (M - x)))
    (smoothTransition.le_one (2 * (M - x)))
  constructor <;> nlinarith

/-- The squashing is the identity away from the ends. -/
theorem squash_eq {M x : ℝ} (h : x ∈ Icc (1 / 2) (M - 1 / 2)) : squash M x = x := by
  unfold squash
  rw [smoothTransition.one_of_one_le (by linarith [h.1]),
    smoothTransition.one_of_one_le (by linarith [h.2])]
  ring

/-- Two functions which are of one sign, or vanish with derivatives of one sign, at a point have
one sign up to a zero of either. -/
theorem mul_pos_of_forall_ne_zero {f g : ℝ → ℝ} {f' g' v w : ℝ} (hf : Continuous f)
    (hg : Continuous g) (hne : ∀ z ∈ uIcc v w, z ≠ w → f z ≠ 0 ∧ g z ≠ 0) (hvw : v ≠ w)
    (hdf : HasDerivAt f f' w) (hdg : HasDerivAt g g' w)
    (hw : 0 < f w * g w ∨ f w = 0 ∧ g w = 0 ∧ 0 < f' * g') : 0 < f v * g v := by
  have hnear : ∀ᶠ z in 𝓝[≠] w, 0 < f z * g z := by
    rcases hw with h | ⟨hf0, hg0, h⟩
    · exact nhdsWithin_le_nhds ((hf.mul hg).continuousAt.eventually (lt_mem_nhds h))
    · have ht := ((hasDerivAt_iff_tendsto_slope.1 hdf).mul
        (hasDerivAt_iff_tendsto_slope.1 hdg)).eventually (lt_mem_nhds h)
      filter_upwards [ht, self_mem_nhdsWithin] with z hz hzw
      rw [slope_def_field, slope_def_field, hf0, hg0, sub_zero, sub_zero, div_mul_div_comm] at hz
      exact (div_pos_iff_of_pos_right (mul_self_pos.2 (sub_ne_zero.2 hzw))).1 hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  -- a point of the segment near the end
  set r := min (ε / 2) |v - w| / |v - w|
  have habs : 0 < |v - w| := abs_pos.2 (sub_ne_zero.2 hvw)
  have hr : 0 < r := div_pos (lt_min (by linarith) habs) habs
  have hr' : r ≤ 1 := (div_le_one habs).2 (min_le_right _ _)
  set z := w + r * (v - w)
  have hzv : z ∈ uIcc v w := by
    rw [← segment_eq_uIcc]
    exact ⟨r, 1 - r, hr.le, sub_nonneg.2 hr', add_sub_cancel _ _, by
      change r * v + (1 - r) * w = w + r * (v - w); ring⟩
  have hzw : z ≠ w := fun h ↦ mul_ne_zero hr.ne' (sub_ne_zero.2 hvw) (by linarith)
  have hzε : z ∈ Metric.ball w ε := by
    rw [Metric.mem_ball, Real.dist_eq, show z - w = r * (v - w) by ring, abs_mul, abs_of_pos hr,
      div_mul_cancel₀ _ habs.ne']
    exact (min_le_left _ _).trans_lt (by linarith)
  have hz : 0 < f z * g z := hball ⟨hzε, hzw⟩
  by_contra hv
  obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc (hf.mul hg).continuousOn
    (show (0 : ℝ) ∈ uIcc (f v * g v) (f z * g z) from
      mem_uIcc.2 (Or.inl ⟨not_lt.1 hv, hz.le⟩))
  have hyw : y ≠ w := by
    rintro rfl
    rcases mem_uIcc.1 hy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rcases lt_or_gt_of_ne hvw with h | h <;> nlinarith
  obtain ⟨h₁, h₂⟩ := hne y (uIcc_subset_uIcc left_mem_uIcc hzv hy) hyw
  exact mul_ne_zero h₁ h₂ hy0

end CobordismLow.DimensionOne
