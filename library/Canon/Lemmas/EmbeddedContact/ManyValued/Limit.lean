/-
Sequences of thick curves over a disc, and their weak limits.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic

/-!
# Weak limits of thick curves

Thick curves over a disc whose width tends to zero have limits that are graphs of functions with
several values. At first such a limit has only square integrable weak derivatives, and a part of the
energy may be lost.

## Main definitions

* `EmbeddedContact.IsThickSequence`: these sequences.
* `EmbeddedContact.IsWeakCurve`: their weak limits.
* `EmbeddedContact.TendstoGraph`: convergence to the graph of a function with several values.
-/

open Complex MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

/-- Thick curves on `ball 0 2 ×ˢ ball 0 R` whose width tends to zero and whose structures tend to
`J`. The planes `{x} × ℂ` are complex for `J`, and the curves meet them in discs of radius one, with
the intersection number `N`. -/
structure IsThickSequence (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (K R : ℝ) (N : ℕ) (ε : ℕ → ℝ)
    (Z : ℕ → Set (ℂ × ℂ)) (τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  one_lt : 1 < R
  contDiffOn : ContDiffOn ℝ ∞ J (ball 0 2 ×ˢ ball 0 R)
  isNearlyStandard : IsNearlyStandard J K (ball 0 2 ×ˢ ball 0 R)
  apply_vertical (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) (z : ℂ) :
    J p (0, z) = (0, I * z)
  exists_isThickCurve : ∃ J' : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
    TendstoUniformlyOn J' J atTop (ball 0 2 ×ˢ ball 0 R) ∧
      ∀ n, IsNearlyStandard (J' n) K (ball 0 2 ×ˢ ball 0 R) ∧
        IsThickCurve (J' n) K (ε n) (ball 0 2 ×ˢ ball 0 R) (Z n) (τ n)
  pos (n : ℕ) : 0 < ε n
  tendsto_zero : Tendsto ε atTop (𝓝 0)
  integral_norm_le (n : ℕ) : ∫ p in ball 0 2 ×ˢ ball 0 R, ‖τ n p‖ ≤ K
  norm_snd_le (n : ℕ) (p : ℂ × ℂ) (hp : p ∈ Z n) (h1 : ‖p.1‖ < 2) (h2 : ‖p.2‖ < R) : ‖p.2‖ ≤ 1
  integral_eq (n : ℕ) : ∫ z in ball 0 R, τ n (0, z) ![(0, 1), (0, I)] = N

/-- `N` numbers without order that have the weak derivatives `y' x i`, with a graph that is complex
for `J`, and for which Stokes' theorem holds as an inequality for forms that are positive on complex
lines. -/
structure IsWeakCurve {N : ℕ} (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (R : ℝ) (y : ℂ → Fin N → ℂ)
    (y' : ℂ → Fin N → ℂ →L[ℝ] ℂ) : Prop where
  measurable (h : ℂ → (ℂ →L[ℝ] ℂ) → ℂ) (hh : Continuous fun p : ℂ × (ℂ →L[ℝ] ℂ) => h p.1 p.2) :
    AEStronglyMeasurable (fun x => ∑ i, h (y x i) (y' x i)) (volume.restrict (ball 0 2))
  norm_le_one (x : ℂ) (i : Fin N) : ‖y x i‖ ≤ 1
  integrableOn : IntegrableOn (fun x => ∑ i, ‖y' x i‖ ^ 2) (ball 0 2)
  integral_eq_zero (f : ℂ × ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h2 : tsupport f ⊆ ball 0 2 ×ˢ univ) (v : ℂ) :
    ∫ x in ball 0 2, ∑ i, fderiv ℝ f (x, y x i) (v, y' x i v) = 0
  apply_eq : ∀ᵐ x, x ∈ ball 0 2 → ∀ i v, (J (x, y x i) (v, y' x i v)).2 =
    y' x i (J (x, y x i) (v, y' x i v)).1
  integral_le (Θ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (hΘ : ContDiffOn ℝ ∞ Θ (ball 0 2 ×ˢ ball 0 R))
    (ζ : ℂ → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) (h2 : tsupport ζ ⊆ ball 0 2)
    (h0 : ∀ x, 0 ≤ ζ x) (hp : ∀ p ∈ tsupport ζ ×ˢ ball 0 R, ∀ u,
      0 ≤ fderiv ℝ Θ p u (J p u) - fderiv ℝ Θ p (J p u) u) :
    ∫ x in ball 0 2, ζ x * ∑ i, (fderiv ℝ Θ (x, y x i) (1, y' x i 1) (I, y' x i I) -
        fderiv ℝ Θ (x, y x i) (I, y' x i I) (1, y' x i 1)) ≤
      ∫ x in ball 0 2, ∑ i, (fderiv ℝ ζ x I * Θ (x, y x i) (1, y' x i 1) -
        fderiv ℝ ζ x 1 * Θ (x, y x i) (I, y' x i I))

/-- The sets `Z n` and the forms `τ n` converge over the unit disc to the graph of the values
`y x i` with the derivatives `y' x i`. -/
structure TendstoGraph {N : ℕ} (R : ℝ) (Z : ℕ → Set (ℂ × ℂ))
    (τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (y : ℂ → Fin N → ℂ)
    (y' : ℂ → Fin N → ℂ →L[ℝ] ℂ) : Prop where
  norm_le_one (x : ℂ) (i : Fin N) : ‖y x i‖ ≤ 1
  deriv_eq : ∀ᵐ x, x ∈ ball 0 1 → ∀ i j, y x i = y x j → y' x i = y' x j
  exists_norm_sub_lt (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ p ∈ Z n, ‖p.1‖ < 1 → ‖p.2‖ < R →
    ∃ i, ‖p.2 - y p.1 i‖ < δ
  exists_mem (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ x i, ‖x‖ < 1 → ∃ p ∈ Z n,
    ‖p - (x, y x i)‖ < δ
  integral_eq (x w : ℂ) (s : ℝ) (hx : ‖x‖ < 1) (hs : 0 < s) (hR : ‖w‖ + s < R)
    (hy : ∀ i, ‖y x i - w‖ ≠ s) : ∀ᶠ n in atTop,
      ∫ z in ball w s, τ n (x, z) ![(0, 1), (0, I)] = Nat.card {i // ‖y x i - w‖ < s}
  tendsto_vertical (f : ℂ × ℂ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (h1 : tsupport f ⊆ ball 0 1 ×ˢ ball 0 R) :
    Tendsto (fun n => ∫ p, f p * τ n p ![(0, 1), (0, I)]) atTop
      (𝓝 (∫ x in ball 0 1, ∑ i, f (x, y x i)))
  tendsto_mixed (f : ℂ × ℂ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (h1 : tsupport f ⊆ ball 0 1 ×ˢ ball 0 R) (v w : ℂ) :
    Tendsto (fun n => ∫ p, f p * τ n p ![(v, 0), (0, w)]) atTop
      (𝓝 (∫ x in ball 0 1, ∑ i, f (x, y x i) * (conj w * y' x i v).im))

end EmbeddedContact
