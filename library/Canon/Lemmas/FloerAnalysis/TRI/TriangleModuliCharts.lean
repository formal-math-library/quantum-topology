/-
Charts of moduli spaces of regular triangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness
import Canon.Lemmas.FloerAnalysis.TRI.RegularIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSections

/-!
# Charts of regular triangles

Let a space of pairs of a parameter `c` and a triangle for the member at `c` of a family be read
in a chart family along one of them as zeros of the equation on the punctured strip.  Where the
derivative of the equation in parameters and sections together is onto with part in the sections
Fredholm of index `μ`, the pairs have a chart in `ℝ ^ (μ + dim P)`; in particular that number is
not negative, and without parameters there is no regular triangle of negative index.

## Main results

* `FloerAnalysis.exists_chart_of_regular_triangle`: the chart.
* `FloerAnalysis.index_add_finrank_nonneg`: its dimension is not negative.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R R' : ℝ}
  {Tα Tβ Tγ : Set X} {x y v : X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}

variable [FiniteDimensional ℝ P]

/-- A point at which the derivative in parameters and sections is onto with part in the sections
Fredholm has index at least `-dim P`. -/
theorem index_add_finrank_nonneg {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {A : P × E →L[ℝ] L} (hA : Function.Surjective A)
    (hF : (A.comp (ContinuousLinearMap.inr ℝ P E)).IsFredholm) :
    0 ≤ (A.comp (ContinuousLinearMap.inr ℝ P E)).toLinearMap.index + Module.finrank ℝ P := by
  rw [← (finrank_ker_of_surjective A hA hF).2]
  exact Int.natCast_nonneg _

/-- A chart of a space of pairs `(par m, tri m)`, read by a relation `S` as zeros. -/
theorem exists_chart_of_pairs {E L Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [MetricSpace Y]
    {M : Type*} [TopologicalSpace M] {par : M → P} {tri : M → Y}
    (hM : Topology.IsInducing fun m => (par m, tri m))
    (hMinj : Function.Injective fun m => (par m, tri m)) {D : Set (P × E)} (hD : IsOpen D)
    {F : P × E → L} (hF : ContDiffOn ℝ ∞ F D) (S : M → E → Prop) {m₀ : M} {e₀ : E}
    (h₀ : S m₀ e₀) (hzero : ∀ m e, S m e → (par m, e) ∈ D ∧ F (par m, e) = 0)
    (huniq : ∀ m e e', S m e → S m e' → e = e') (huniq' : ∀ m m' e, S m e → S m' e → tri m = tri m')
    (hsol : ∀ᶠ z in 𝓝 (par m₀, e₀), F z = 0 → ∃ m, par m = z.1 ∧ S m z.2)
    (hsec : ∀ m e, S m e → ∀ O ∈ 𝓝 e, ∀ᶠ m' in 𝓝 m, ∃ e' ∈ O, S m' e')
    (hnear : ∀ m e, S m e → ∀ ε > 0, ∀ᶠ e' in 𝓝 e, ∀ m', S m' e' → dist (tri m') (tri m) ≤ ε)
    (hsurj : Function.Surjective (fderiv ℝ F (par m₀, e₀)))
    (hFred : ((fderiv ℝ F (par m₀, e₀)).comp (ContinuousLinearMap.inr ℝ P E)).IsFredholm) {n : ℕ}
    (hn : ((fderiv ℝ F (par m₀, e₀)).comp
      (ContinuousLinearMap.inr ℝ P E)).toLinearMap.index + Module.finrank ℝ P = n) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), m₀ ∈ e.source := by
  obtain ⟨N, hNsub, hN, hz₀⟩ := _root_.mem_nhds_iff.1 hsol
  refine exists_chart_of_regular_sections (r := ∞) (by simp) hD hF
    (fun m z => par m = z.1 ∧ S m z.2) (u := m₀) ⟨rfl, h₀⟩ ?_ ?_ ?_ hN hz₀
    (fun z hz _ hF => hNsub hz hF) ?_ ?_ hsurj hFred hn
  · rintro m ⟨c, e⟩ ⟨hc, he⟩
    obtain rfl : par m = c := hc
    exact hzero m e he
  · rintro m z z' ⟨hc, he⟩ ⟨hc', he'⟩
    exact Prod.ext (hc.symm.trans hc') (huniq m _ _ he he')
  · rintro m m' z ⟨hc, he⟩ ⟨hc', he'⟩
    exact hMinj (Prod.ext (hc.trans hc'.symm) (huniq' m m' _ he he'))
  · rintro m ⟨c, e⟩ ⟨hc, he⟩ - O hO
    obtain rfl : par m = c := hc
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hO
    filter_upwards [hsec m e he B hB, (continuous_fst.comp hM.continuous).continuousAt
      (x := m) hA] with m' ⟨e', he', hm'⟩ hm'A
    exact ⟨(par m', e'), hAB ⟨hm'A, he'⟩, rfl, hm'⟩
  · rintro m ⟨c, e⟩ ⟨hc, he⟩ - O hO
    obtain rfl : par m = c := hc
    rw [hM.nhds_eq_comap, mem_comap] at hO
    obtain ⟨S', hS', hSO⟩ := hO
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hS'
    obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hB
    filter_upwards [(hnear m e he _ (half_pos hε)).prod_inr_nhds (par m),
      continuous_fst.continuousAt hA] with z hz hzA w ⟨hwc, hwS⟩
    refine hSO (hAB ⟨?_, hεB ?_⟩)
    · show par w ∈ A
      rw [hwc]
      exact hzA
    · exact lt_of_le_of_lt (hz w hwS) (half_lt_self hε)

/-- **Charts of regular triangles.**  See the introduction of the file; `M` is a space of pairs
`(par m, tri m)` with the induced topology, `hzero` says that sections of its points are zeros,
`hsol` that zeros near `(c₀, ξ₀)` are read by points, and `hsec` that points near a point with a
section have sections near it. -/
theorem exists_chart_of_regular_triangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    {J : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hab : Punctured.IsPuncturedCoeff ({0} : Finset ℝ) U ρ R' (triangleLead Φ J)
      (triangleZero Φ J))
    {M : Type*} [TopologicalSpace M] {par : M → P} {tri : M → C(closedBall (0 : ℂ) 1, X)}
    (hM : Topology.IsInducing fun m => (par m, tri m))
    (hMinj : Function.Injective fun m => (par m, tri m))
    (hW : ∀ m, IsWhitneyTriangle Tα Tβ Tγ x y v (tri m))
    (hzero : ∀ (m : M) (ξ : Punctured.PuncturedSections d isSpaced_zero p),
      IsTriangleSection Φ ρ (Punctured.rep ξ) (tri m) →
        par m ∈ U ∧ Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J) (par m, ξ) = 0)
    {m₀ : M} {ξ₀ : Punctured.PuncturedSections d isSpaced_zero p}
    (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) (tri m₀))
    (hsol : ∀ᶠ z in 𝓝 (par m₀, ξ₀),
      Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J) z = 0 →
        ∃ m, par m = z.1 ∧ IsTriangleSection Φ ρ (Punctured.rep z.2) (tri m))
    (hsec : ∀ (m : M) (ξ : Punctured.PuncturedSections d isSpaced_zero p),
      IsTriangleSection Φ ρ (Punctured.rep ξ) (tri m) → ∀ O ∈ 𝓝 ξ,
        ∀ᶠ m' in 𝓝 m, ∃ η ∈ O, IsTriangleSection Φ ρ (Punctured.rep η) (tri m'))
    (hsurj : Function.Surjective (fderiv ℝ
      (Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J)) (par m₀, ξ₀)))
    (hFred : ((fderiv ℝ (Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J))
      (par m₀, ξ₀)).comp (ContinuousLinearMap.inr ℝ P
        (Punctured.PuncturedSections d isSpaced_zero p))).IsFredholm)
    {n : ℕ} (hn : ((fderiv ℝ (Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J))
      (par m₀, ξ₀)).comp (ContinuousLinearMap.inr ℝ P
        (Punctured.PuncturedSections d isSpaced_zero p))).toLinearMap.index +
      Module.finrank ℝ P = n) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), m₀ ∈ e.source := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  exact exists_chart_of_pairs hM hMinj (Punctured.isOpen_puncturedDomain hp hp' hab.isOpen ρ)
    (Punctured.contDiffOn_puncturedMap hp hp' hab)
    (fun m ξ => IsTriangleSection Φ ρ (Punctured.rep ξ) (tri m)) hξ₀
    (fun m ξ hξ => ⟨mem_puncturedDomain_of_isTriangleSection h.radius_pos (hzero m ξ hξ).1 hξ,
      (hzero m ξ hξ).2⟩)
    (fun m ξ ξ' => eq_of_isTriangleSection h hp hp')
    (fun m m' ξ hξ hξ' => (eq_of_isTriangleSection_triangle (hW m) (hW m') hξ hξ').symm)
    hsol hsec
    (fun m ξ hξ ε hε => (eventually_forall_triangle_dist_le h hp hp' (hW m) hξ hε).mono
      fun η hη m' hm' => hη (tri m') (hW m') hm')
    hsurj hFred hn

end FloerAnalysis
