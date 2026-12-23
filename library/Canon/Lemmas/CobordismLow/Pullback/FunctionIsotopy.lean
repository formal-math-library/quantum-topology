import Canon.Lemmas.CobordismLow.Plateau
import Canon.Lemmas.HandleCalculus.Gamma4.SignFlow

/-!
# Isotopies along a family of functions

If the members of a smooth family of functions on a space of finite dimension have no critical
points with value in a band, and if the family does not move there outside a compact set of times
and points, then an isotopy with compact support keeps the levels of the band.

## Main result

* `CobordismLow.exists_isotopy_keeping_levels`
-/

open Set Filter Topology
open scoped ContDiff

namespace CobordismLow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Isotopies along a family of functions.** Let `g` be a smooth family of functions, and `n` a
field along which each of them grows with slope one where its values lie in `(a', b')`. If the
family does not move there outside a compact set `K`, then an isotopy that fixes the points never
in `K` keeps the levels of the values in `[a, b]`. -/
theorem exists_isotopy_keeping_levels {g : ℝ × E → ℝ} {n : ℝ × E → E} (hg : ContDiff ℝ ∞ g)
    (hn : ContDiff ℝ ∞ n) {a' a b b' : ℝ} (ha : a' < a) (hb : b < b')
    (hgn : ∀ q, g q ∈ Ioo a' b' → fderiv ℝ g q (0, n q) = 1) {K : Set (ℝ × E)} (hK : IsCompact K)
    (hgK : ∀ q ∉ K, g q ∈ Ioo a' b' → fderiv ℝ g q (1, 0) = 0) :
    ∃ ψ θ : ℝ → E → E, ContDiff ℝ ∞ (fun q : ℝ × E ↦ ψ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × E ↦ θ q.1 q.2) ∧ (∀ t x, θ t (ψ t x) = x) ∧
      (∀ t x, ψ t (θ t x) = x) ∧ (∀ x, ψ 0 x = x) ∧
      (∀ x, (∀ t, (t, x) ∉ K) → ∀ t, ψ t x = x) ∧
      ∀ c ∈ Icc a b, ∀ t x,
        (g (t, ψ t x) = c ↔ g (0, x) = c) ∧ (g (t, ψ t x) < c ↔ g (0, x) < c) := by
  set χ : ℝ → ℝ := plateau a' ((a' + a) / 2) ((b + b') / 2) b'
  set w : ℝ × E → E := fun q ↦ -(χ (g q) * fderiv ℝ g q (1, 0)) • n q with hw
  have hw0 : ∀ q ∉ K, w q = 0 := fun q hq ↦ by
    by_cases h : g q ∈ Ioo a' b'
    · simp [hw, hgK q hq h]
    · simp [hw, χ, plateau_eq_zero (by linarith : a' ≤ (a' + a) / 2)
        (by linarith : (b + b') / 2 ≤ b') h]
  have hws : ContDiff ℝ ∞ w := ((contDiff_plateau.comp hg).mul
    ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).neg.smul hn
  obtain ⟨ψ, θ, hψ, hθ, h₁, h₂, h0, -, -, hfix, hsign⟩ :=
    HandleCalculus.Gamma4.exists_isotopy_keeping_sign hws
      (.intro' hK hK.isClosed fun q hq ↦ hw0 q hq)
  refine ⟨ψ, θ, hψ, hθ, h₁, h₂, h0, fun x hx ↦ hfix x fun s ↦ hw0 _ (hx s),
    fun c hc t x ↦ ?_⟩
  have key := hsign (fun q ↦ g q - c) ((hg.differentiable (by simp)).sub_const c) univ
    (fun _ _ _ ↦ trivial) (min 0 t) (max 0 t) (fun s hs p _ hp ↦ ?_) t
    ⟨min_le_right _ _, le_max_right _ _⟩ 0 ⟨min_le_left _ _, le_max_left _ _⟩ x trivial
  · simpa [h0, sub_eq_zero] using key
  · have h : ∀ᶠ q : ℝ × E in 𝓝 (s, p), g q ∈ Ioo ((a' + a) / 2) ((b + b') / 2) := by
      refine hg.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds ?_)
      rw [sub_eq_zero.1 hp]
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    filter_upwards [h] with q hq
    have e1 : χ (g q) = 1 :=
      plateau_eq_one (by linarith) (by linarith) (Ioo_subset_Icc_self hq)
    have e2 := hgn q ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have e3 : ((1 : ℝ), w q) = (1, 0) + (-(fderiv ℝ g q (1, 0))) • ((0 : ℝ), n q) := by
      simp [hw, e1]
    rw [fderiv_sub_const, e3, map_add, map_smul, e2]
    simp

end CobordismLow
