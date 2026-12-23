/-
The inverse of a family of functions on a moving interval without critical points.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Canon.Lemmas.Analysis.ImplicitSmooth

/-!
# The inverse of a family of functions on a moving interval

Let `H u` be a jointly smooth family of real functions and `(a u, b u)` an interval that moves
continuously with `u` and contains no critical point of `H u`.  Then `H u` is injective on the
interval, its image is the open interval between the values at the two ends, and the inverse
function there is jointly smooth in `u` and in the value (`ParametricMorse.exists_arcInverse`).

The inverse is chosen by `Function.invFunOn`.  Injectivity is Rolle's theorem, the image is found
by the intermediate value theorem, and near every point the inverse agrees with the solution of
`H u x = t` given by the implicit function theorem.
-/

open scoped ContDiff Topology
open Set Filter

namespace ParametricMorse

/-- A continuous function whose derivative does not vanish on an open interval is injective
there, by Rolle's theorem. -/
theorem injOn_Ioo_of_deriv_ne_zero {h : ℝ → ℝ} (hh : Continuous h) {a b : ℝ}
    (hne : ∀ x ∈ Ioo a b, deriv h x ≠ 0) : InjOn h (Ioo a b) := by
  have key : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y → h x ≠ h y := by
    intro x hx y hy hlt hxy
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt hh.continuousOn hxy
    exact hne c ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩ hc0
  intro x hx y hy hxy
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd hxy (key x hx y hy hlt)
  · exact heq
  · exact absurd hxy.symm (key y hy x hx hgt)

/-- The inverse of a family of functions on a moving interval without critical points is jointly
smooth. -/
theorem exists_arcInverse {H : ℝ → ℝ → ℝ} (hH : ContDiff ℝ ∞ (Function.uncurry H))
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) {Λ : Set ℝ} (hΛ : IsOpen Λ)
    (hab : ∀ u ∈ Λ, a u < b u)
    (hne : ∀ u ∈ Λ, ∀ x ∈ Ioo (a u) (b u), deriv (H u) x ≠ 0) :
    ∃ ξ : ℝ → ℝ → ℝ,
      (∀ u ∈ Λ, ∀ x ∈ Ioo (a u) (b u), ξ u (H u x) = x) ∧
      (∀ u ∈ Λ, ∀ t, min (H u (a u)) (H u (b u)) < t → t < max (H u (a u)) (H u (b u)) →
        ξ u t ∈ Ioo (a u) (b u) ∧ H u (ξ u t) = t) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ξ p.1 p.2)
        {p | p.1 ∈ Λ ∧ min (H p.1 (a p.1)) (H p.1 (b p.1)) < p.2 ∧
          p.2 < max (H p.1 (a p.1)) (H p.1 (b p.1))} := by
  have hHu : ∀ u, ContDiff ℝ ∞ (H u) := fun u => hH.comp (contDiff_prodMk_right u)
  have h1 : ∀ u ∈ Λ, ∀ x ∈ Ioo (a u) (b u),
      Function.invFunOn (H u) (Ioo (a u) (b u)) (H u x) = x := fun u hu x hx =>
    (injOn_Ioo_of_deriv_ne_zero (hHu u).continuous (hne u hu)).leftInvOn_invFunOn hx
  have h2 : ∀ u ∈ Λ, ∀ t, min (H u (a u)) (H u (b u)) < t → t < max (H u (a u)) (H u (b u)) →
      Function.invFunOn (H u) (Ioo (a u) (b u)) t ∈ Ioo (a u) (b u) ∧
        H u (Function.invFunOn (H u) (Ioo (a u) (b u)) t) = t := by
    intro u hu t ht₁ ht₂
    have hc : ContinuousOn (H u) (Icc (a u) (b u)) := (hHu u).continuous.continuousOn
    have hex : ∃ x ∈ Ioo (a u) (b u), H u x = t := by
      rcases le_total (H u (a u)) (H u (b u)) with hle | hle
      · rw [min_eq_left hle] at ht₁
        rw [max_eq_right hle] at ht₂
        exact intermediate_value_Ioo (hab u hu).le hc ⟨ht₁, ht₂⟩
      · rw [min_eq_right hle] at ht₁
        rw [max_eq_left hle] at ht₂
        exact intermediate_value_Ioo' (hab u hu).le hc ⟨ht₁, ht₂⟩
    exact Function.invFunOn_pos hex
  refine ⟨fun u t => Function.invFunOn (H u) (Ioo (a u) (b u)) t, h1, h2, ?_⟩
  rintro ⟨u₁, t₁⟩ ⟨hu₁, ht₁, ht₂⟩
  obtain ⟨hx₁, hHx₁⟩ := h2 u₁ hu₁ t₁ ht₁ ht₂
  have hΦ : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => H q.1.1 q.2 - q.1.2 := by
    have hc : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => Function.uncurry H (q.1.1, q.2) :=
      hH.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact hc.sub (contDiff_snd.comp contDiff_fst)
  have hd : deriv (fun y => H u₁ y - t₁)
      (Function.invFunOn (H u₁) (Ioo (a u₁) (b u₁)) t₁) ≠ 0 := by
    rw [deriv_sub_const]
    exact hne u₁ hu₁ _ hx₁
  obtain ⟨ψ, ε, δ, hε, -, -, hψ, hψ₀, hψ'⟩ :=
    exists_contDiff_implicit (P := ℝ × ℝ) (Φ := fun q => H q.1.1 q.2 - q.1.2) hΦ
      (p₀ := (u₁, t₁)) (sub_eq_zero.mpr hHx₁) hd one_pos
  have hev : (fun p : ℝ × ℝ => Function.invFunOn (H p.1) (Ioo (a p.1) (b p.1)) p.2)
      =ᶠ[𝓝 (u₁, t₁)] ψ := by
    have e1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₁, t₁), p.1 ∈ Λ :=
      (hΛ.preimage continuous_fst).mem_nhds hu₁
    have e2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₁, t₁), a p.1 < ψ p :=
      (ha.comp continuous_fst).continuousAt.eventually_lt hψ.continuous.continuousAt
        (by rw [hψ₀]; exact hx₁.1)
    have e3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₁, t₁), ψ p < b p.1 :=
      hψ.continuous.continuousAt.eventually_lt (hb.comp continuous_fst).continuousAt
        (by rw [hψ₀]; exact hx₁.2)
    have e4 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₁, t₁), dist p (u₁, t₁) < ε := Metric.ball_mem_nhds _ hε
    filter_upwards [e1, e2, e3, e4] with p hp1 hp2 hp3 hp4
    have hHp : H p.1 (ψ p) = p.2 := sub_eq_zero.mp (hψ' p hp4).2.1
    have h := h1 p.1 hp1 (ψ p) ⟨hp2, hp3⟩
    rwa [hHp] at h
  exact (hψ.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

end ParametricMorse
