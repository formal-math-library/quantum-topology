/-
Regularity of triangles is open.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSections

/-!
# Regularity of triangles is open

In a chart family along the limit the sections of triangles that converge uniformly with the same
vertices converge uniformly.  Being zeros of uniformly close equations they thus converge in the
Sobolev norm, and so near a regular triangle with finite-dimensional kernel of the linearised
equation they are regular.

## Main results

* `FloerAnalysis.eventually_norm_rep_sub_le`: near triangles have uniformly near sections.
* `FloerAnalysis.eventually_isRegularTriangle`: regularity persists.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [MetricSpace X] {Tα Tβ Tγ : Set X} {x y v : X} {ι : Type*} {l : Filter ι}
  {u : ι → C(closedBall (0 : ℂ) 1, X)} {u₀ : C(closedBall (0 : ℂ) 1, X)}

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R R' : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Sections of triangles near one with a section are uniformly near that section. -/
theorem eventually_norm_rep_sub_le (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    {ξ₀ : Punctured.PuncturedSections d isSpaced_zero p}
    (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u₀) (hlim : Tendsto u l (𝓝 u₀)) {m : ℝ}
    (hm : 0 < m) :
    ∀ᶠ i in l, ∀ ξ : Punctured.PuncturedSections d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ξ) (u i) →
        ∀ q, ‖Punctured.rep ξ q - Punctured.rep ξ₀ q‖ ≤ m := by
  obtain ⟨r, hr, hle⟩ := hξ₀.1
  obtain ⟨ε, hε, hinv⟩ := h.exists_dist_inverse_le hr hm
  filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with i hi ξ hξ q
  by_cases hq : q ∈ Punctured.puncturedStrip ({0} : Finset ℝ)
  · rw [puncturedStrip_zero] at hq
    have hd : dist (stripForm (u i) q) (Φ (q, Punctured.rep ξ₀ q)) ≤ ε := by
      rw [← hξ₀.2 q hq]
      have hmem : stripMap (q.1 + q.2 * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
        StripDisc.stripMap_mem_closedBall (by simpa using hq.1.1)
      simp only [stripForm, diskExtension, dif_pos hmem]
      exact (ContinuousMap.dist_apply_le_dist _).trans hi.le
    have h2 := (hinv q hq _ (mem_closedBall_zero_iff.2 (hle q hq)) _ hd).2
    rwa [(h.inverse_stripForm hξ hq).2, dist_eq_norm] at h2
  · rw [Punctured.rep_of_notMem ξ hq, Punctured.rep_of_notMem ξ₀ hq, sub_zero, norm_zero]
    exact hm.le

/-- At a fixed parameter the part in the sections of the derivative is the derivative of the
slice. -/
theorem fderiv_comp_inr_eq_slice {P E L : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {F : P × E → L} {c : P} {e : E} (h : DifferentiableAt ℝ F (c, e)) :
    (fderiv ℝ F (c, e)).comp (ContinuousLinearMap.inr ℝ P E) = fderiv ℝ (fun η => F (c, η)) e :=
  ((h.hasFDerivAt.comp e (hasFDerivAt_prodMk_right c e)).fderiv).symm

/-- **Regularity of triangles persists.**  In a chart family in which the section of the limit is
a regular zero with finite-dimensional kernel, triangles of the vertices that converge to it,
with sections that are zeros of uniformly close equations, are eventually regular. -/
theorem eventually_isRegularTriangle (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    {J₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {J : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hab : Punctured.IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J₀)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J₀))
    (habn : ∀ i, Punctured.IsPuncturedCoeff ({0} : Finset ℝ)
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J i)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J i))
    (hclose : ∀ r < ρ, ∀ ε > 0, ∀ᶠ i in l, ∀ q ∈ Punctured.puncturedStrip ({0} : Finset ℝ),
      ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
        ‖triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J i) q (0, w) -
          triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J₀) q (0, w)‖ ≤ ε ∧
        ‖Punctured.scaledZero {0} (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J i) q
            (0, w) -
          Punctured.scaledZero {0} (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J₀) q
            (0, w)‖ ≤ ε ∧
        ‖fderiv ℝ (fun w => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J i) q (0, w)) w -
          fderiv ℝ (fun w => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J₀) q (0, w)) w‖
            ≤ ε ∧
        ‖Punctured.scale {0} q •
            fderiv ℝ (fun w =>
              triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J i) q (0, w)) w -
          Punctured.scale {0} q •
            fderiv ℝ (fun w => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J₀) q (0, w)) w‖
            ≤ ε)
    {ξ₀ : Punctured.PuncturedSections d isSpaced_zero p}
    (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u₀)
    (hreg : Punctured.IsRegularZero (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J₀)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J₀) (0, ξ₀))
    (hker : FiniteDimensional ℝ
      ((fderiv ℝ (Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J₀)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J₀)) (0, ξ₀)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
          (Punctured.PuncturedSections d isSpaced_zero p))).ker)
    (hlim : Tendsto u l (𝓝 u₀))
    (hsec : ∀ᶠ i in l, ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ξ) (u i) ∧
        Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J i)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J i) (0, ξ) = 0) :
    ∀ᶠ i in l, IsRegularTriangle p (J i) Tα Tβ Tγ x y v (u i) := by
  classical
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  obtain ⟨r₀, hr₀, hle⟩ := hξ₀.1
  set r₁ := max r₀ 0
  have hr₁ : r₁ < ρ := max_lt hr₀ h.radius_pos
  obtain ⟨r, hr, hrρ⟩ := exists_between hr₁
  have hbound : ∀ q, ‖Punctured.rep ξ₀ q‖ + (r - r₁) ≤ r := fun q => by
    have : ‖Punctured.rep ξ₀ q‖ ≤ r₁ := by
      by_cases hq : q ∈ Punctured.puncturedStrip ({0} : Finset ℝ)
      · exact (hle q (puncturedStrip_zero ▸ hq)).trans (le_max_left _ _)
      · rw [Punctured.rep_of_notMem ξ₀ hq, norm_zero]; exact le_max_right _ _
    linarith
  set ξ : ι → Punctured.PuncturedSections d isSpaced_zero p := fun i =>
    if hi : ∃ η : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep η) (u i) ∧
          Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J i)
            (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J i) (0, η) = 0
    then hi.choose else ξ₀
  have hξ : ∀ᶠ i in l, IsTriangleSection Φ ρ (Punctured.rep (ξ i)) (u i) ∧
      Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J i)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J i) (0, ξ i) = 0 :=
    hsec.mono fun i hi => by simp only [ξ, dif_pos hi]; exact hi.choose_spec
  have hd₀ := ((Punctured.contDiffOn_puncturedMap hp hp' hab).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
      (mem_puncturedDomain_of_isTriangleSection h.radius_pos
        (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hξ₀))).differentiableAt (by simp)
  obtain ⟨hz₀, hsurj⟩ := hreg
  rw [fderiv_comp_inr_eq_slice hd₀] at hker hsurj
  have ht : Tendsto ξ l (𝓝 ξ₀) :=
    Punctured.tendsto_section_of_puncturedMap_eq_zero hp hp' hab habn (mem_univ _) hrρ
      (sub_pos.2 hr) hbound hz₀
      (by rw [Set.range_eq_univ.2 hsurj]; exact isClosed_univ)
      (fun ε hε => (hclose r hrρ ε hε).mono fun i hi q hq w hw =>
        ⟨(hi q hq w hw).1, (hi q hq w hw).2.1, (hi q hq w hw).2.2.2⟩)
      (fun m hm => (eventually_norm_rep_sub_le h hξ₀ hlim hm).and hξ |>.mono
        fun i hi q => hi.1 _ hi.2.1 q)
      (hξ.mono fun i hi => hi.2)
  filter_upwards [hξ, Punctured.eventually_surjective_slice hp hp' hab habn (mem_univ _) hrρ
    (sub_pos.2 hr) hbound (fun ε hε => (hclose r hrρ ε hε).mono fun i hi q hq w hw =>
      ⟨(hi q hq w hw).1, (hi q hq w hw).2.2⟩) ht hsurj hker] with i hi hs
  refine ⟨Φ, Ψ, V, W, ρ, R, h, ξ i, hi.1, hi.2, ?_⟩
  rw [fderiv_comp_inr_eq_slice]
  · exact hs
  exact ((Punctured.contDiffOn_puncturedMap hp hp' (habn i)).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
      (mem_puncturedDomain_of_isTriangleSection h.radius_pos
        (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hi.1))).differentiableAt (by simp)

end FloerAnalysis
