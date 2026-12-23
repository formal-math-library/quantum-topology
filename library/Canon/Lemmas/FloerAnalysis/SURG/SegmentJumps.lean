/-
The jump of a function across a graph in a positive band.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation

/-!
# Jumps across graphs

A segment of a fibre of a positive band that meets the curves only where it crosses a graph sees
the jump across that graph: the value above less the value below.

## Main results

* `FloerAnalysis.Isotopy.IsBand.sub_eq_of_segment`: the jump.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff ComplexConjugate Real

namespace FloerAnalysis

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- **The jump across a graph in a positive band**, read at the ends of a segment that meets the
curves only there: above less below. -/
theorem Isotopy.IsBand.sub_eq_of_segment {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G)
    (hpos : Isotopy.IsPositiveAt G 0) {C : Set S} (hC : IsClosed C) {f : S → ℤ}
    (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) {c : Fin d → Circle → S}
    (hc : IsCurveFamily c) {k : Fin d} {φ : ℝ} {w : ℝ → ℝ} (hw : DifferentiableAt ℝ w φ)
    (hparam : ∀ᶠ s in 𝓝 φ, c k (Circle.exp s) = G (s, w s)) {n : ℤ} (hn : HasJump f (c k) φ n)
    {C' : Set S} (hC' : IsClosed C') (hCC' : C ⊆ range (c k) ∪ C') (hnot : G (φ, w φ) ∉ C')
    {r₁ r₂ : ℝ} (h₁ : -1 < r₁) (h₁' : r₁ < w φ) (h₂' : w φ < r₂) (h₂ : r₂ < 1)
    (hoff : ∀ r ∈ Icc r₁ r₂, r ≠ w φ → G (φ, r) ∉ C) :
    f (G (φ, r₂)) - f (G (φ, r₁)) = n := by
  have hwφ : |w φ| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  set x₀ := G (φ, w φ) with hx₀
  have hsrc : G (φ, w φ) ∈ (chartAt ℂ x₀).source := mem_chart_source ℂ x₀
  set Γ : ℝ × ℝ → ℂ := fun p => chartAt ℂ x₀ (G p)
  set D := fderiv ℝ Γ (φ, w φ)
  have hD : HasFDerivAt Γ D (φ, w φ) :=
    ((HS.contDiffAt_chart_band hG hsrc).differentiableAt one_ne_zero).hasFDerivAt
  have hφ : c k (Circle.exp φ) = G (φ, w φ) := hparam.self_of_nhds
  have hvel : coordVelocity (c k) x₀ (Circle.exp φ) = D (1, deriv w φ) := by
    refine (hasDerivAt_coordVelocity (hc.contMDiff k) (by rw [hφ]; exact hsrc)).unique ?_
    refine (hD.comp_hasDerivAt φ ((hasDerivAt_id φ).prodMk hw.hasDerivAt)).congr_of_eventuallyEq ?_
    filter_upwards [hparam] with s hs
    simp [hs, Γ]
  have hσ : HasDerivAt (fun t : ℝ => chartAt ℂ x₀ (G (φ, w φ + t))) (D (0, 1)) 0 :=
    hD.comp_hasDerivAt_of_eq (f := fun t : ℝ => (φ, w φ + t)) 0
      ((hasDerivAt_const (0 : ℝ) φ).prodMk ((hasDerivAt_id (0 : ℝ)).const_add (w φ))) (by simp)
  have him : 0 < (conj (coordVelocity (c k) x₀ (Circle.exp φ)) * D (0, 1)).im := by
    have hp := hG.bandArea_pos hpos (p := (φ, w φ)) hwφ
    have := Isotopy.signedArea_map D (1, deriv w φ) (0, 1)
    rw [mul_zero, sub_zero, mul_one, one_mul] at this
    change 0 < signedArea (D (1, 0)) (D (0, 1)) at hp
    rw [hvel]
    rw [← this] at hp
    simpa [signedArea, Complex.mul_im, neg_mul, ← sub_eq_add_neg] using hp
  set τ := min (r₂ - w φ) (w φ - r₁)
  have hτ : 0 < τ := lt_min (by linarith) (by linarith)
  have hτ₁ : τ ≤ r₂ - w φ := min_le_left _ _
  have hτ₂ : τ ≤ w φ - r₁ := min_le_right _ _
  have hloc : ∀ᶠ y in 𝓝 (c k (Circle.exp φ)), y ∈ C → y ∈ range (c k) := by
    filter_upwards [hC'.isOpen_compl.mem_nhds (show c k (Circle.exp φ) ∉ C' by rwa [hφ])]
      with y hy hyC
    exact (hCC' hyC).resolve_right hy
  have key := (HS.sub_eq_of_crossing_path hC hf (hc.injective k) (hc.contMDiff k)
    (hc.velocity_ne_zero k) hn hloc (by rw [hφ]; exact hsrc) hτ
    (σ := fun t => G (φ, w φ + t))
    (hG.contMDiff.continuous.comp (by fun_prop)).continuousOn
    (by simp [hφ])
    (fun t ht ht0 => hoff _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by simpa using ht0)) hσ).1 him
  have hconst : ∀ {a b : ℝ}, r₁ ≤ a → a ≤ b → b ≤ r₂ → w φ ∉ Icc a b →
      f (G (φ, b)) = f (G (φ, a)) := fun {a b} ha hab hb hwI => by
    have hsub : (fun r => G (φ, r)) '' Icc a b ⊆ Cᶜ := by
      rintro _ ⟨r, hr, rfl⟩
      exact hoff r ⟨ha.trans hr.1, hr.2.trans hb⟩ fun h => hwI (h ▸ hr)
    exact hf _ (hsub (mem_image_of_mem _ (left_mem_Icc.2 hab))) _
      ((isPreconnected_Icc.image _ (hG.contMDiff.continuous.comp
        (by fun_prop)).continuousOn).subset_connectedComponentIn
          (mem_image_of_mem _ (left_mem_Icc.2 hab)) hsub (mem_image_of_mem _ (right_mem_Icc.2 hab)))
  rw [hconst (a := w φ + τ) (by linarith) (by linarith) le_rfl (fun h => by linarith [h.1]),
    ← hconst (a := r₁) (b := w φ + -τ) le_rfl (by linarith) (by linarith) fun h => by linarith [h.2]]
  exact key

end FloerAnalysis

end
