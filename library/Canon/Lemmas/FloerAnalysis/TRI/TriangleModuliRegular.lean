/-
The moduli space of a class of triangles at a regular triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PolygonClass
import Canon.Lemmas.FloerAnalysis.TRI.TriangleModuliCharts

/-!
# Regular triangles of a class

A zero of the equation near the section of a triangle `u` is read by a triangle near `u`, which is
of the class of `u` as near triangles are homotopic.  So at a regular triangle with Fredholm
linearisation of index `μ` the moduli space of the class has a chart in `ℝ ^ μ`.

## Main results

* `FloerAnalysis.exists_chart_triangleModuli`: the chart.
* `FloerAnalysis.trianglePuncturedMap`: the equation without parameters.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

open CloseMaps

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R R' : ℝ}
  {Tα Tβ Tγ : Set X} {x y v : X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {k : TriangleClass Tα Tβ Tγ x y v}
  {ξ₀ : Punctured.PuncturedSections d isSpaced_zero p}

/-- The equation in a chart at the one parameter of a fixed family. -/
abbrev trianglePuncturedMap (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (z : EuclideanSpace ℝ (Fin 0) × Punctured.PuncturedSections d isSpaced_zero p) :
    MeasureTheory.Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) :=
  Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
    (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) z

/-- **The chart of a moduli space at a regular triangle.**  `hzero` says that sections of
triangles of the class are zeros, `hsol` that zeros near `ξ₀` are read by holomorphic triangles,
and `hsec` that near triangles of the class have near sections. -/
theorem exists_chart_triangleModuli (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hab : Punctured.IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    {N : Set (X × X)} (hN : JoinsCloseMaps ![Tα, Tβ, Tγ] N) (hNo : IsOpen N)
    (hNd : ∀ q, (q, q) ∈ N) (u : triangleModuli 𝓘(ℝ, Fin d → ℂ) J k)
    (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u.1)
    (hzero : ∀ w ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J k,
      ∀ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) w → trianglePuncturedMap Φ J (0, ξ) = 0)
    (hsol : ∀ᶠ ξ in 𝓝 ξ₀, trianglePuncturedMap Φ J (0, ξ) = 0 →
      ∃ w : C(closedBall (0 : ℂ) 1, X), IsWhitneyTriangle Tα Tβ Tγ x y v w ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension w) (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension w) z Complex.I =
          J z (diskExtension w z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension w) z (1 : ℂ))) ∧
        IsTriangleSection Φ ρ (Punctured.rep ξ) w)
    (hsec : ∀ w ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J k,
      ∀ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) w → ∀ O ∈ 𝓝 ξ,
          ∀ᶠ w' in 𝓝[triangleModuli 𝓘(ℝ, Fin d → ℂ) J k] w,
            ∃ η ∈ O, IsTriangleSection Φ ρ (Punctured.rep η) w')
    (hsurj : Function.Surjective ((fderiv ℝ (trianglePuncturedMap Φ J) (0, ξ₀)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
        (Punctured.PuncturedSections d isSpaced_zero p))))
    (hFred : ((fderiv ℝ (trianglePuncturedMap Φ J) (0, ξ₀)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
        (Punctured.PuncturedSections d isSpaced_zero p))).IsFredholm)
    {n : ℕ} (hn : ((fderiv ℝ (trianglePuncturedMap Φ J) (0, ξ₀)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
        (Punctured.PuncturedSections d isSpaced_zero p))).toLinearMap.index = n) :
    ∃ e : OpenPartialHomeomorph (triangleModuli 𝓘(ℝ, Fin d → ℂ) J k)
      (EuclideanSpace ℝ (Fin n)), u ∈ e.source := by
  obtain ⟨hu, hucls, -⟩ := u.2
  have hclass : ∀ᶠ z in 𝓝 ((0 : EuclideanSpace ℝ (Fin 0)), ξ₀),
      trianglePuncturedMap Φ J z = 0 → ∃ m : triangleModuli 𝓘(ℝ, Fin d → ℂ) J k,
        (0 : EuclideanSpace ℝ (Fin 0)) = z.1 ∧
          IsTriangleSection Φ ρ (Punctured.rep z.2) m.1 := by
    obtain ⟨ε, hε, hεN⟩ := Metric.eventually_nhds_iff.1
      (eventually_triangleClass_eq hN hNo hNd hu)
    have hev := hsol.and
      (eventually_forall_triangle_dist_le h hp hp' hu hξ₀ (half_pos hε))
    filter_upwards [(continuous_snd.tendsto ((0 : EuclideanSpace ℝ (Fin 0)), ξ₀)).eventually hev]
      with z ⟨hz₁, hz₂⟩ hz
    obtain ⟨c, ξ⟩ := z
    obtain rfl : c = 0 := Subsingleton.elim _ _
    obtain ⟨w, hw, hsm, heq, hwξ⟩ := hz₁ hz
    have hnear : dist w u.1 < ε := (hz₂ w hw hwξ).trans_lt (half_lt_self hε)
    exact ⟨⟨w, hw, (hεN hnear hw).symm.trans hucls, hsm, heq⟩, rfl, hwξ⟩
  refine exists_chart_of_regular_triangle (M := triangleModuli 𝓘(ℝ, Fin d → ℂ) J k)
    (par := fun _ => (0 : EuclideanSpace ℝ (Fin 0))) (tri := fun m => m.1) hp hp' h hab ?_ ?_
    (fun m => m.2.choose) (fun m ξ hξ => ⟨mem_univ _, hzero m.1 m.2 ξ hξ⟩) hξ₀ hclass ?_
    (Function.Surjective.of_comp hsurj) hFred
    (hn.symm ▸ by simp)
  · exact Topology.IsInducing.of_comp (by fun_prop) continuous_snd Topology.IsInducing.subtypeVal
  · exact fun m m' hmm => Subtype.ext (Prod.ext_iff.1 hmm).2
  · intro m ξ hξ O hO
    obtain ⟨m, hm⟩ := m
    have := hsec m hm ξ hξ O hO
    rw [nhdsWithin_eq_map_subtype_coe hm, eventually_map] at this
    exact this

end FloerAnalysis
