import Canon.Other.Proofs.HigherCategory.Bordism.Interval
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A bump on the gaps between intervals

For a family of intervals there is a function of the time and the parameter, smooth in the time
and continuous in the parameter, which is positive in the gaps between the first and the last
interval and vanishes to first order on all intervals and outside.

## Main definitions

* `CobordismLow.DimensionOne.gapBump`: the function.

## Main results

* `CobordismLow.DimensionOne.gapBump_pos`, `gapBump_eq_zero`, `deriv_gapBump_eq_zero`.
* `CobordismLow.DimensionOne.exists_isCompact_band`: the gaps lie in a compact part of the box.
* `CobordismLow.DimensionOne.exists_gapBump_bound`: it has bounded values and derivatives.
-/

open Set Filter Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionOne

/-- The bump as a smooth function of the time and the end points. -/
def gapProfile (k : ℕ) (q : ℝ × ((Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ))) : ℝ :=
  expNegInvGlue (q.1 - q.2.2 0) * expNegInvGlue (q.2.1 (Fin.last k) - q.1) *
    ∏ j, (expNegInvGlue (q.2.1 j - q.1) + expNegInvGlue (q.1 - q.2.2 j))

/-- The bump depends smoothly on the time and the end points. -/
theorem contDiff_gapProfile (k : ℕ) : ContDiff ℝ ∞ (gapProfile k) := by
  unfold gapProfile
  have h : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  refine ((h.comp (by fun_prop)).mul (h.comp (by fun_prop))).mul
    (contDiff_prod fun j _ => (h.comp (by fun_prop)).add (h.comp (by fun_prop)))

variable {k l : ℕ} (I : IntervalFamily k l)

/-- The bump of a family of intervals at a time and a parameter. -/
def gapBump (q : ℝ × Canon.TopologicalSimplex l) : ℝ :=
  gapProfile k (q.1, (fun j => I.lo j q.2, fun j => I.hi j q.2))

/-- The end points depend continuously on the parameter. -/
theorem continuous_ends : Continuous fun s : Canon.TopologicalSimplex l =>
    ((fun j => I.lo j s, fun j => I.hi j s) : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) :=
  (continuous_pi fun j => I.continuous_lo j).prodMk (continuous_pi fun j => I.continuous_hi j)

/-- The bump is smooth along the times. -/
theorem isSmoothAlongFibres_gapBump : IsSmoothAlongFibres (gapBump I) univ :=
  IsSmoothAlongFibres.of_contDiff_param (contDiff_gapProfile k) (continuous_ends I) univ

/-- The bump is continuous. -/
theorem continuous_gapBump : Continuous (gapBump I) :=
  (contDiff_gapProfile k).continuous.comp
    (continuous_fst.prodMk ((continuous_ends I).comp continuous_snd))

/-- The bump is not negative. -/
theorem gapBump_nonneg (q : ℝ × Canon.TopologicalSimplex l) : 0 ≤ gapBump I q :=
  mul_nonneg (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
    (Finset.prod_nonneg fun _ _ => add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))

/-- The bump is positive in the gaps between the first and the last interval. -/
theorem gapBump_pos {t : ℝ} {s : Canon.TopologicalSimplex l}
    (ht : t ∈ Ioo (I.hi 0 s) (I.lo (Fin.last k) s))
    (h : ∀ j, t ∉ Icc (I.lo j s) (I.hi j s)) : 0 < gapBump I (t, s) := by
  refine mul_pos (mul_pos (expNegInvGlue.pos_of_pos (sub_pos.2 ht.1))
    (expNegInvGlue.pos_of_pos (sub_pos.2 ht.2))) (Finset.prod_pos fun j _ => ?_)
  by_cases hj : t < I.lo j s
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (sub_pos.2 hj))
      (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos
      (sub_pos.2 (not_le.1 fun hh => h j ⟨not_lt.1 hj, hh⟩)))

/-- The bump vanishes on the intervals and outside the span of the inner end points. -/
theorem gapBump_eq_zero {t : ℝ} {s : Canon.TopologicalSimplex l}
    (h : t ∉ Ioo (I.hi 0 s) (I.lo (Fin.last k) s) ∨ ∃ j, t ∈ Icc (I.lo j s) (I.hi j s)) :
    gapBump I (t, s) = 0 := by
  rcases h with h | ⟨j, h₁, h₂⟩
  · rcases not_and_or.1 h with h | h
    · simp [gapBump, gapProfile,
        expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (not_lt.1 h))]
    · simp [gapBump, gapProfile,
        expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (not_lt.1 h))]
  · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by
      simp [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h₁),
        expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h₂)]))

/-- Where the bump vanishes so does its derivative. -/
theorem deriv_gapBump_eq_zero {t : ℝ} {s : Canon.TopologicalSimplex l}
    (h : gapBump I (t, s) = 0) : deriv (fun r => gapBump I (r, s)) t = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun r => h.trans_le (gapBump_nonneg I (r, s)))

/-- The derivative of the bump in the time is continuous. -/
theorem continuous_deriv_gapBump :
    Continuous fun q : ℝ × Canon.TopologicalSimplex l =>
      deriv (fun r => gapBump I (r, q.2)) q.1 :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp
    (continuousOn_univ.1 ((isSmoothAlongFibres_gapBump I).fibreDeriv isOpen_univ).continuousOn)

/-- A compact part of the box contains all times between the first and the last interval: the
segments between the centres of these two. -/
theorem exists_isCompact_band : ∃ K : Set (ℝ × Canon.TopologicalSimplex l), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ Ioo (I.lo 0 q.2) (I.hi (Fin.last k) q.2)) ∧
      ∀ t s, t ∈ Ioo (I.hi 0 s) (I.lo (Fin.last k) s) → (t, s) ∈ K := by
  have : CompactSpace (Canon.TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  let c : Fin (k + 1) → Canon.TopologicalSimplex l → ℝ := fun j s => (I.lo j s + I.hi j s) / 2
  have hc : ∀ j s, c j s ∈ Ioo (I.lo 0 s) (I.hi (Fin.last k) s) := fun j s => by
    have h₀ : I.lo 0 s ≤ I.lo j s := I.monotone_lo s (Fin.zero_le j)
    have h₁ : I.hi j s ≤ I.hi (Fin.last k) s := I.monotone_hi s (Fin.le_last j)
    have h₂ := I.lo_lt_hi j s
    change (I.lo j s + I.hi j s) / 2 ∈ _
    constructor <;> linarith
  refine ⟨(fun x : unitInterval × _ =>
    ((1 - (x.1 : ℝ)) * c 0 x.2 + x.1 * c (Fin.last k) x.2, x.2)) '' univ,
    isCompact_univ.image ?_, ?_, fun t s ht => ?_⟩
  · have := I.continuous_lo 0
    have := I.continuous_hi 0
    have := I.continuous_lo (Fin.last k)
    have := I.continuous_hi (Fin.last k)
    fun_prop
  · rintro _ ⟨⟨u, s⟩, -, rfl⟩
    exact (convex_Ioo (𝕜 := ℝ) _ _) (hc 0 s) (hc _ s) (sub_nonneg.2 u.2.2) u.2.1
      (sub_add_cancel 1 _)
  · have h₁ := I.lo_lt_hi 0 s
    have h₂ := I.lo_lt_hi (Fin.last k) s
    have hA : c 0 s < t := by change (I.lo 0 s + I.hi 0 s) / 2 < t; linarith [ht.1]
    have hB : t < c (Fin.last k) s := by
      change t < (I.lo (Fin.last k) s + I.hi (Fin.last k) s) / 2
      linarith [ht.2]
    have hpos : 0 < c (Fin.last k) s - c 0 s := by linarith
    refine ⟨(⟨(t - c 0 s) / (c (Fin.last k) s - c 0 s), div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).2 (by linarith)⟩, s), trivial, Prod.ext ?_ rfl⟩
    change (1 - (t - c 0 s) / (c (Fin.last k) s - c 0 s)) * c 0 s +
      (t - c 0 s) / (c (Fin.last k) s - c 0 s) * c (Fin.last k) s = t
    field_simp
    ring

/-- The bump and its derivative in the time are bounded. -/
theorem exists_gapBump_bound : ∃ C, 0 < C ∧ ∀ t s,
    gapBump I (t, s) ≤ C ∧ |deriv (fun r => gapBump I (r, s)) t| ≤ C := by
  obtain ⟨K, hK, -, hband⟩ := exists_isCompact_band I
  obtain ⟨C, hC⟩ := (hK.image ((continuous_gapBump I).add
    (continuous_deriv_gapBump I).abs)).bddAbove
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun t s => ?_⟩
  by_cases ht : t ∈ Ioo (I.hi 0 s) (I.lo (Fin.last k) s)
  · have := hC (mem_image_of_mem _ (hband t s ht))
    simp only [Pi.add_apply] at this
    have h₁ := gapBump_nonneg I (t, s)
    have h₂ := abs_nonneg (deriv (fun r => gapBump I (r, s)) t)
    exact ⟨le_max_of_le_left (by linarith), le_max_of_le_left (by linarith)⟩
  · have h0 := gapBump_eq_zero I (Or.inl ht)
    rw [deriv_gapBump_eq_zero I h0, h0, abs_zero]
    exact ⟨le_max_of_le_right zero_le_one, le_max_of_le_right zero_le_one⟩

end CobordismLow.DimensionOne
