/-
Smooth increasing functions with values in an interval that are the identity on a smaller one.
-/
import Canon.Lemmas.Analysis.BoundedIdentity

/-!
# Squeezing the line into an interval without moving a smaller interval

## Main result

* `MonotoneInterpolation.exists_contDiff_deriv_pos_eq_self`: a smooth function with positive
  derivative and values in `(lo, hi)` that is the identity on `[a, b]`.
-/

open Set
open scoped ContDiff Topology

namespace MonotoneInterpolation

/-- For `lo < a ≤ b < hi` there is a smooth function with positive derivative that is the identity
on `[a, b]` and has its values in `(lo, hi)`. -/
theorem exists_contDiff_deriv_pos_eq_self {lo a b hi : ℝ} (h₁ : lo < a) (h₂ : a ≤ b) (h₃ : b < hi) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ (∀ t ∈ Icc a b, θ t = t) ∧
      ∀ t, θ t ∈ Ioo lo hi := by
  obtain ⟨f, hf, hf', hfid, hfb⟩ := exists_contDiff_deriv_pos_eq_id
  -- the bounded identity about the point `c`, of size `r`
  set g : ℝ → ℝ → ℝ → ℝ := fun c r t => c + r * f ((t - c) / r) with hg
  have hgs : ∀ c r, ContDiff ℝ ∞ (g c r) := fun c r =>
    contDiff_const.add (contDiff_const.mul (hf.comp ((contDiff_id.sub contDiff_const).div_const r)))
  have hgd : ∀ c r, 0 < r → ∀ t, 0 < deriv (g c r) t := fun c r hr t => by
    have h := (((((hf.differentiable (by simp) ((t - c) / r)).hasDerivAt).comp t
      (((hasDerivAt_id t).sub_const c).div_const r)).const_mul r).const_add c).deriv
    have e : deriv (g c r) t = r * (deriv f ((t - c) / r) * (1 / r)) := h
    rw [e]
    have := hf' ((t - c) / r)
    positivity
  have hgid : ∀ c r, 0 < r → ∀ t, |t - c| ≤ r → g c r t = t := fun c r hr t ht => by
    have h1 : f ((t - c) / r) = (t - c) / r :=
      hfid _ (by rw [abs_div, abs_of_pos hr]; exact div_le_one_of_le₀ ht hr.le)
    simp only [hg, h1]
    field_simp
    ring
  have hgb : ∀ c r, 0 < r → ∀ t, |g c r t - c| < 3 / 2 * r := fun c r hr t => by
    have h1 := hfb ((t - c) / r)
    have e : g c r t - c = r * f ((t - c) / r) := by simp [hg]
    rw [e, abs_mul, abs_of_pos hr]
    nlinarith
  set r := (a - lo) / 2 with hr
  set s := (hi - b) / 2 with hs
  have hr0 : 0 < r := by rw [hr]; linarith
  have hs0 : 0 < s := by rw [hs]; linarith
  set θ : ℝ → ℝ := fun t => if t < a then g a r t else if t ≤ b then t else g b s t with hθ
  have hmid : ∀ t, a - r < t → t < b + s → θ t = t := fun t h1 h2 => by
    simp only [hθ]
    split_ifs with h3 h4
    · exact hgid a r hr0 t (by rw [abs_le]; constructor <;> linarith)
    · rfl
    · exact hgid b s hs0 t (by rw [abs_le]; constructor <;> linarith [not_le.1 h4])
  have hev : ∀ t, (∃ c r, 0 < r ∧ θ =ᶠ[𝓝 t] g c r) ∨ θ =ᶠ[𝓝 t] id := fun t => by
    rcases lt_or_ge t a with h | h
    · refine Or.inl ⟨a, r, hr0, ?_⟩
      filter_upwards [gt_mem_nhds h] with u hu using if_pos hu
    rcases lt_or_ge b t with h' | h'
    · refine Or.inl ⟨b, s, hs0, ?_⟩
      filter_upwards [lt_mem_nhds h'] with u hu
      simp only [hθ]
      rw [if_neg (by linarith), if_neg (by linarith)]
    · refine Or.inr ?_
      filter_upwards [Ioo_mem_nhds (show a - r < t by linarith) (show t < b + s by linarith)]
        with u hu using hmid u hu.1 hu.2
  refine ⟨θ, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, fun t ht =>
    hmid t (by linarith [ht.1]) (by linarith [ht.2]), fun t => ?_⟩
  · rcases hev t with ⟨c, r, -, h⟩ | h
    · exact (hgs c r).contDiffAt.congr_of_eventuallyEq h
    · exact contDiffAt_id.congr_of_eventuallyEq h
  · rcases hev t with ⟨c, r, hr, h⟩ | h
    · rw [h.deriv_eq]
      exact hgd c r hr t
    · rw [h.deriv_eq, deriv_id]
      exact one_pos
  · simp only [hθ]
    split_ifs with h3 h4
    · have h5 := abs_lt.1 (hgb a r hr0 t)
      have h6 : g a r t < g a r a := (strictMono_of_deriv_pos (hgd a r hr0)) h3
      rw [hgid a r hr0 a (by simp [hr0.le])] at h6
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · have h5 := abs_lt.1 (hgb b s hs0 t)
      have h6 : g b s b < g b s t := (strictMono_of_deriv_pos (hgd b s hs0)) (not_le.1 h4)
      rw [hgid b s hs0 b (by simp [hs0.le])] at h6
      exact ⟨by linarith, by linarith⟩

end MonotoneInterpolation
