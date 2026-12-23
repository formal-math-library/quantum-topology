/-
Lemmas only: the power series of curves near a curve with a node.
-/
import Canon.Lemmas.BareCurves.Node.RealSeries
import Canon.Lemmas.BareCurves.Node.TailPlanes

/-!
# The power series of curves near a node

The sheets of a curve with a node are made of real functions.  If the curves nearby are discs or
necks, then their power series are near those of the node.

## Main results

* `BareCurves.HasSheets.exists_isRealOn`: the real functions.
* `BareCurves.HasSheets.exists_forall_series`: the power series of the curves nearby.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves.HasSheets

open Series

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {u : S → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S} {ε : Fin n → ℂ}

/-- The sheets of a holomorphic curve are holomorphic. -/
theorem differentiableOn_sheet (h : HasSheets J' i t₀ u φ U Ω κ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hu' : ∀ p, HasComplexPlaneAt (J' t₀) u p) (k : Fin n) :
    DifferentiableOn ℂ (fun a => φ t₀ (u (κ k a))) Ω := fun a ha => by
  have h1 := (h.forall_mem_range_iff hu k ha (hu.mdifferentiable (by simp) _) (h.mem k a ha).1
    (eventually_mem_nhdsWithin.mono fun b hb => h.apply_zero k b hb) (τ := fun _ => 0)
    (differentiableAt_const 0) (by simp) fun v => ?_).1 (hu' (κ k a)).mem_range
  · simpa using h1
  · simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, smul_zero, add_zero, sub_zero]
    exact h.isFlatChart.mfderiv_structure _ (h.mem k a ha).1 v

/-- The sheets of a curve with a node are made of **real functions**. -/
theorem exists_isRealOn (h : HasSheets J' i t₀ u φ U Ω κ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hu' : ∀ p, HasComplexPlaneAt (J' t₀) u p) (hub : MapsTo u ((𝓡∂ 2).boundary S) (range i))
    (hε : IsNodeKind Ω ε) {x₀ y₀ : Series × Series} (hxy : HasSheetSeries φ Ω κ ε t₀ u x₀ y₀) :
    ∃ X Y : Fin 3 → ℂ → ℂ, (∀ j, IsRealOn 2 (X j) ∧ IsRealOn 2 (Y j)) ∧
      (∀ k, ∀ a ∈ Ω, ∀ j, φ t₀ (u (κ k a)) j = X j a + ε k * Y j a) ∧ ∀ s, ‖s‖ ≤ 1 →
        (x₀.1.inner s = X 1 s ∧ y₀.1.inner s = Y 1 s) ∧ x₀.2.inner s = X 2 s ∧
          y₀.2.inner s = Y 2 s := by
  have h1 (j : Fin 3) : ∃ A B, IsRealOn 2 A ∧ IsRealOn 2 B ∧
      ∀ k, ∀ a ∈ Ω, φ t₀ (u (κ k a)) j = A a + ε k * B a := by
    refine hε.exists_isRealOn (fun k => ?_) (fun k => ?_) fun k a ha ha' => ?_
    · exact (continuous_apply j).comp_continuousOn (h.differentiableOn_sheet hu hu' k).continuousOn
    · exact (differentiableOn_pi.1 (h.differentiableOn_sheet hu hu' k) j).mono interior_subset
    · exact (h.isFlatChart.mem_range_iff _ (h.mem k a ha).1).1
        (hub ((h.mem_boundary_iff k a ha).2 ha')) j
  choose X Y hX hY hXY using h1
  refine ⟨X, Y, fun j => ⟨hX j, hY j⟩, fun k a ha j => hXY j k a ha, fun s hs => ?_⟩
  have h2 {a b : Series} {j : Fin 3} (hj : ∀ k, ∀ s ∈ Ω, ‖s‖ ≤ 1 →
      φ t₀ (u (κ k s)) j = a.inner s + ε k * b.inner s) :
      a.inner s = X j s ∧ b.inner s = Y j s := by
    have h3 (c : ℂ) (hc : ‖c‖ = ‖s‖) : c ∈ ball (0 : ℂ) 2 :=
      mem_ball_zero_iff.2 (by linarith)
    have h4 := hε.norm_le (A := fun s => a.inner s - X j s) (B := fun s => b.inner s - Y j s)
      (c := ‖s‖) (δ := 0) (by linarith)
      (fun c hc => by rw [inner_conj, (hX j).2 c (h3 c hc), map_sub])
      (fun c hc => by rw [inner_conj, (hY j).2 c (h3 c hc), map_sub]) (fun k c hc hcs => ?_) rfl
    · exact ⟨sub_eq_zero.1 (norm_le_zero_iff.1 h4.1), sub_eq_zero.1 (norm_le_zero_iff.1 h4.2)⟩
    · rw [norm_le_zero_iff, ← sub_eq_zero.2 ((hj k c hc (by linarith)).symm.trans (hXY j k c hc))]
      ring
  exact ⟨h2 fun k a ha ha1 => by rw [hxy k a ha ha1]; rfl,
    h2 fun k a ha ha1 => by rw [hxy k a ha ha1]; rfl⟩

/-- **The power series of discs and necks** near the sheets of a node are near those of the node. -/
theorem exists_forall_series (h : HasSheets J' i t₀ u φ U Ω κ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hu' : ∀ p, HasComplexPlaneAt (J' t₀) u p) (hub : MapsTo u ((𝓡∂ 2).boundary S) (range i))
    (hε : IsNodeKind Ω ε) {x₀ y₀ : Series × Series} (hxy : HasSheetSeries φ Ω κ ε t₀ u x₀ y₀)
    {η : ℝ} (hη : 0 < η) : ∃ δ > 0,
      (∀ A B : Fin 3 → ℂ → ℂ, (∀ j, IsRealOn (15 / 8) (A j) ∧ IsRealOn (15 / 8) (B j)) →
        (∀ k, ∀ a ∈ Ω, ‖a‖ = 5 / 4 → ∀ j, ‖A j a + ε k * B j a - φ t₀ (u (κ k a)) j‖ ≤ δ) →
          ∃ x y : Series × Series, ‖x - x₀‖ ≤ η ∧ ‖y - y₀‖ ≤ η ∧ ∀ s, ‖s‖ ≤ 1 →
            (x.1.inner s = A 1 s ∧ y.1.inner s = B 1 s) ∧ x.2.inner s = A 2 s ∧
              y.2.inner s = B 2 s) ∧
      ∀ (m ρ : ℝ) (A V : Fin 3 → ℂ → ℂ), |m| ≤ δ → |ρ| ≤ δ →
        (∀ j, IsRealOn (15 / 8) (A j) ∧ IsRealOn (15 / 8) (V j)) →
        (∀ k, ∀ a ∈ Ω, ‖a‖ = 5 / 4 → ∀ j,
          ‖A j a + ε k * V j a * neckRoot m ρ a - φ t₀ (u (κ k a)) j‖ ≤ δ) →
          ∃ x y T v : Series × Series, ‖x - x₀‖ ≤ η ∧ ‖y - y₀‖ ≤ η ∧ ‖T‖ ≤ η ∧
            ‖v.1 - shift y₀.1‖ ≤ η ∧ ∀ s, ‖s‖ ≤ 1 →
              (x.1.inner s = A 1 s ∧ v.1.inner s = V 1 s ∧
                (1 / 2 ≤ ‖s‖ → y.1.inner s + T.1.outer s = V 1 s * neckRoot m ρ s)) ∧
              x.2.inner s = A 2 s ∧ v.2.inner s = V 2 s ∧
                (1 / 2 ≤ ‖s‖ → y.2.inner s + T.2.outer s = V 2 s * neckRoot m ρ s) := by
  obtain ⟨X, Y, hXY, h1, h2⟩ := h.exists_isRealOn hu hu' hub hε hxy
  obtain ⟨δ₁, hδ₁, h3⟩ := exists_forall_discSeries hε (hXY 1).1 (hXY 1).2
    (fun s hs => (h2 s hs).1.1) (fun s hs => (h2 s hs).1.2) hη
  obtain ⟨δ₂, hδ₂, h4⟩ := exists_forall_discSeries hε (hXY 2).1 (hXY 2).2
    (fun s hs => (h2 s hs).2.1) (fun s hs => (h2 s hs).2.2) hη
  obtain ⟨δ₃, hδ₃, h5⟩ := exists_forall_neckSeries hε (hXY 1).1 (hXY 1).2
    (fun s hs => (h2 s hs).1.1) (fun s hs => (h2 s hs).1.2) hη
  obtain ⟨δ₄, hδ₄, h6⟩ := exists_forall_neckSeries hε (hXY 2).1 (hXY 2).2
    (fun s hs => (h2 s hs).2.1) (fun s hs => (h2 s hs).2.2) hη
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), by positivity, fun A B hAB hA => ?_,
    fun m ρ A V hm hρ hAV hA => ?_⟩
  · simp only [le_min_iff] at hA
    obtain ⟨x₁, y₁, hx₁, hy₁, h7⟩ := h3 (A 1) (B 1) (hAB 1).1 (hAB 1).2 fun k a ha ha1 =>
      h1 k a ha 1 ▸ (hA k a ha ha1 1).1.1
    obtain ⟨x₂, y₂, hx₂, hy₂, h8⟩ := h4 (A 2) (B 2) (hAB 2).1 (hAB 2).2 fun k a ha ha1 =>
      h1 k a ha 2 ▸ (hA k a ha ha1 2).1.2
    exact ⟨(x₁, x₂), (y₁, y₂), norm_prod_le_iff.2 ⟨hx₁, hx₂⟩, norm_prod_le_iff.2 ⟨hy₁, hy₂⟩,
      fun s hs => ⟨h7 s hs, h8 s hs⟩⟩
  · simp only [le_min_iff] at hA hm hρ
    obtain ⟨x₁, y₁, T₁, v₁, hx₁, hy₁, hT₁, hv₁, h7⟩ := h5 m ρ (A 1) (V 1) hm.2.1 hρ.2.1 (hAV 1).1
      (hAV 1).2 fun k a ha ha1 => h1 k a ha 1 ▸ (hA k a ha ha1 1).2.1
    obtain ⟨x₂, y₂, T₂, v₂, hx₂, hy₂, hT₂, hv₂, h8⟩ := h6 m ρ (A 2) (V 2) hm.2.2 hρ.2.2 (hAV 2).1
      (hAV 2).2 fun k a ha ha1 => h1 k a ha 2 ▸ (hA k a ha ha1 2).2.2
    exact ⟨(x₁, x₂), (y₁, y₂), (T₁, T₂), (v₁, v₂), norm_prod_le_iff.2 ⟨hx₁, hx₂⟩,
      norm_prod_le_iff.2 ⟨hy₁, hy₂⟩, norm_prod_le_iff.2 ⟨hT₁, hT₂⟩, hv₁,
      fun s hs => ⟨h7 s hs, h8 s hs⟩⟩

end BareCurves.HasSheets
