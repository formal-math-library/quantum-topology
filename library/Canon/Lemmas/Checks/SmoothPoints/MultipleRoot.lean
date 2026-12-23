/-
Multiple roots of a family of polynomials split into different roots nearby.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.ZariskiDensity

/-!
# Multiple roots of a family of polynomials

Let `m` be a monic polynomial in one variable with coefficients in `ℂ[y₁, …, y_d]` that has no
multiple roots for the values of the parameter outside of a hypersurface.  If `t₀` is a multiple
root for the value `y₀`, then near `y₀` there is a value for which the polynomial has two different
roots near `t₀`.

## Main results

* `Checks.SmoothPoints.exists_two_roots`.
-/

open MvPolynomial Topology Filter FurtherTheory

namespace Checks.SmoothPoints

variable {d : ℕ} {m : Polynomial (MvPolynomial (Fin d) ℂ)}

/-- **A multiple root splits**: near the parameter of a multiple root there is one with two
different roots near it. -/
theorem exists_two_roots (hm : m.Monic) {c : MvPolynomial (Fin d) ℂ} (hc : c ≠ 0)
    (hsep : ∀ y, eval y c ≠ 0 → (m.map (eval y)).Separable) {y₀ : Fin d → ℂ} {t₀ : ℂ}
    (h₀ : (m.map (eval y₀)).IsRoot t₀) (h₀' : (m.map (eval y₀)).derivative.IsRoot t₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ y t₁ t₂, dist y y₀ < ε ∧ dist t₀ t₁ < ε ∧ dist t₀ t₂ < ε ∧ t₁ ≠ t₂ ∧
      (m.map (eval y)).IsRoot t₁ ∧ (m.map (eval y)).IsRoot t₂ := by
  -- the polynomial without the factor of a given root
  let S := {s : (Fin d → ℂ) × ℂ // (m.map (eval s.1)).IsRoot s.2}
  let F : S → Polynomial ℂ := fun s =>
    (m.map (eval s.1.1)) /ₘ (Polynomial.X - Polynomial.C s.1.2)
  have hF : ∀ s : S, (Polynomial.X - Polynomial.C s.1.2) * F s = m.map (eval s.1.1) := fun s =>
    Polynomial.mul_divByMonic_eq_iff_isRoot.2 s.2
  have hFm : ∀ s, (F s).Monic := fun s =>
    (Polynomial.monic_X_sub_C _).of_mul_monic_left ((hF s).symm ▸ hm.map _)
  have hFd : ∀ s, (F s).natDegree = m.natDegree - 1 := fun s => by
    rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C _), hm.natDegree_map,
      Polynomial.natDegree_X_sub_C]
  have hFc : ∀ k, Continuous fun s => (F s).coeff k := fun k => by
    simp only [F, Polynomial.coeff_divByMonic_X_sub_C, hm.natDegree_map, Polynomial.coeff_map]
    exact continuous_finsetSum _ fun i _ => ((continuous_snd.comp continuous_subtype_val).pow _).mul
      ((MvPolynomial.continuous_eval _).comp (continuous_fst.comp continuous_subtype_val))
  have hF₀ : (F ⟨(y₀, t₀), h₀⟩).IsRoot t₀ := by
    have h := congrArg Polynomial.derivative (hF ⟨(y₀, t₀), h₀⟩)
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul] at h
    have h' := congrArg (Polynomial.eval t₀) h
    rw [h₀'.eq_zero] at h'
    simpa using h'
  have h₂ := RealAlgebraic.exists_root_near hFm hFd hFc hF₀ hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h₂
  have hδε : 0 < min δ ε := lt_min hδ hε
  have h₁ := RealAlgebraic.exists_root_near (F := fun y => m.map (eval y)) (fun y => hm.map _)
    (fun y => hm.natDegree_map _) (fun k => by
      simpa only [Polynomial.coeff_map] using MvPolynomial.continuous_eval _) h₀ hδε
  obtain ⟨y, hyc, ⟨t₁, ht₁, hd₁⟩, hy⟩ := ((mem_closure_iff_frequently.1
    (dense_eval_ne_zero hc y₀)).and_eventually (h₁.and (Metric.ball_mem_nhds y₀ hδε))).exists
  obtain ⟨t₂, ht₂, hd₂⟩ := hball (y := ⟨(y, t₁), ht₁⟩) (by
    rw [Subtype.dist_eq, Prod.dist_eq, dist_comm t₁]
    exact max_lt (lt_of_lt_of_le hy (min_le_left _ _)) (lt_of_lt_of_le hd₁ (min_le_left _ _)))
  refine ⟨y, t₁, t₂, lt_of_lt_of_le hy (min_le_right _ _), lt_of_lt_of_le hd₁ (min_le_right _ _),
    hd₂, ?_, ht₁, ?_⟩
  · rintro rfl
    have hs := hsep y hyc
    rw [← hF ⟨(y, t₁), ht₁⟩] at hs
    obtain ⟨a, b, hab⟩ := hs.isCoprime
    have h := congrArg (Polynomial.eval t₁) hab
    simp [ht₂.eq_zero] at h
  · rw [← hF ⟨(y, t₁), ht₁⟩, Polynomial.IsRoot.def, Polynomial.eval_mul, ht₂.eq_zero, mul_zero]

end Checks.SmoothPoints
