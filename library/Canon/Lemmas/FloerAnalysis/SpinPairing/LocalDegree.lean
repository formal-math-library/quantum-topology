/-
The degree is computed where a primitive of the area form fails, against the closed two-form left.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.GaugeForm
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.SeibergWitten.TuraevClass

/-!
# The degree from a primitive on the support

Let the one-form of a map `θ` to the circle vanish off a closed set `K` inside an open set `U`,
and on `U` let the pull-back of the area form of the sphere by the direction of a field be an
exterior derivative plus a smooth two-form `κ`.  Then `4 π` times the degree is the integral of
the product of the one-form with `κ` (`HeegaardFloer.degree_eq_integral_of_frameCurl`).
-/

open scoped Manifold ContDiff Topology Real
open Set Manifold Module MeasureTheory SeibergWitten

noncomputable section

namespace HeegaardFloer

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The degree from a primitive on the support.**  If the form of `θ` vanishes off the closed
set `K` inside the open set `U` and on `U` the area component of the direction of `u` is
`frameCurl A + κ`, then the degree is `1 / 4 π` times the integral of the form of `θ` against
`κ`. -/
theorem degree_eq_integral_of_frameCurl (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hoff : ∀ x ∉ K, ∀ l, angularForm I θ x (fun _ => e l x) = 0)
    {A : Fin 3 → M → ℝ} (hA : ∀ l, ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) ∞ (A l) x)
    {κ : Fin 3 → M → ℝ} (hκ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (κ k))
    (hcurl : ∀ k, ∀ x ∈ U, areaComponent e (direction he u) (k + 1) (k + 2) x =
      Manifold.frameCurl he A k x + κ k x) :
    IsTuraevClass.degree o he θ u =
      (4 * π)⁻¹ * ∫ x, ∑ k, angularForm I θ x (fun _ => e k x) * κ k x ∂frameVolume e := by
  set η : Fin 3 → M → ℝ := fun k x => angularForm I θ x (fun _ => e k x) with hη
  have hηs : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (η k) := fun k => contMDiff_angularForm_frame he hθ k
  have hηcl : ∀ k x, Manifold.frameCurl he η k x = 0 := fun k x =>
    frameCurl_angularForm he hθ hθ1 k x
  -- a cut-off which is one near the support and zero near the complement of `U`
  have hdisj : Disjoint Uᶜ K := disjoint_compl_left_iff_subset.2 hKU
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I hU.isClosed_compl hK
    hdisj (n := (⊤ : ℕ∞))
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  set A' : Fin 3 → M → ℝ := fun l y => χ y * A l y with hA'
  have hA's : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (A' l) := by
    intro l y
    by_cases hy : y ∈ U
    · exact (χ.contMDiff y).mul (hA l y hy)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hχ0 y hy] with z hz
      simp only [hA', hz, zero_mul]
  have hnear : ∀ x ∈ K, ∀ k, Manifold.frameCurl he A' k x = Manifold.frameCurl he A k x :=
    fun x hx k => Manifold.frameCurl_congr he (fun l => by
      filter_upwards [hχ1 x hx] with z hz
      simp only [hA', hz, one_mul]) k
  have hpt : ∀ x, ∑ k, η k x * areaComponent e (direction he u) (k + 1) (k + 2) x =
      ∑ k, η k x * Manifold.frameCurl he A' k x + ∑ k, η k x * κ k x := by
    intro x
    by_cases hx : x ∈ K
    · simp only [hcurl _ x (hKU hx), hnear x hx, mul_add, Finset.sum_add_distrib]
    · simp only [hη, hoff x hx, zero_mul, Finset.sum_const_zero, add_zero]
  have hstokes := integral_sum_mul_frameCurl he hηs hA's hηcl
  have hint : Integrable (fun x => ∑ k, η k x * κ k x) (frameVolume e) := by
    have := isLocallyFiniteMeasure_frameVolume he
    exact (continuous_finsetSum _ fun k _ =>
      (hηs k).continuous.mul (hκ k).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold IsTuraevClass.degree
  rw [integral_wedgeOne_angularForm_halfChernForm o he ho hθ he u hu hu0]
  congr 1
  change ∫ x, ∑ k, η k x * areaComponent e (direction he u) (k + 1) (k + 2) x ∂frameVolume e = _
  simp only [hpt]
  rw [integral_add hstokes.1 hint, hstokes.2, zero_add]

end HeegaardFloer
