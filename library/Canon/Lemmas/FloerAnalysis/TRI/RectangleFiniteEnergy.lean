/-
The rectangles of a family have finite energy, bounded when they do not wind about the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAssociativityFamily
import Canon.Lemmas.FloerAnalysis.TRI.RectangleRegularity
import Canon.Lemmas.FloerAnalysis.TRI.VertexChartEnergy

/-!
# The energy of the rectangles of a family

A holomorphic rectangle of a family over rectangles converges exponentially in the strip at `±i`
and in the exact charts at the two middle vertices, so its energy is finite.  When the family is
tamed with one constant the energy bound of an admissible diagram then holds for all rectangles
that connect four given generators without winding about the basepoints, of all heights.

## Main results

* `FloerAnalysis.exists_nhds_vertexChart_energy_ne_top`: finite energy at a middle vertex.
* `FloerAnalysis.MultiAnalyticData.energy_ne_top_of_rectangleModuli`: finite energy.
* `FloerAnalysis.MultiAnalyticData.exists_energy_bound_rectangleModuli`: the bound.
-/

open Complex Metric Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal Real

noncomputable section

namespace FloerAnalysis

section Vertex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : M => TangentSpace 𝓘(ℝ, E) x}
  {f : ℂ → M}

/-- A middle vertex has a neighbourhood meeting the open disc in finite energy when the map
converges exponentially in a chart there. -/
theorem exists_nhds_vertexChart_energy_ne_top (c δ : ℝ)
    (hsm : MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (ball 0 1)) {x : M}
    (h : ConvergesExponentially 𝓘(ℝ, E) (fun p => vertexForm c δ f (p.1, -p.2)) x) :
    ∃ U : Set ℂ, IsOpen U ∧ (heightPoint c : ℂ) ∈ U ∧ energy G (U ∩ ball 0 1) f ≠ ⊤ := by
  obtain ⟨φ, -, -, -, hinj, -, hφ⟩ := exists_discMap_vertexChart c δ
  have hin : ∀ {w : ℂ}, w.re ∈ Ioo (0 : ℝ) 1 → stripMap w ∈ ball (0 : ℂ) 1 := fun hw =>
    mem_ball_zero_iff.2 (norm_stripMap_lt hw.1 hw.2)
  obtain ⟨R, hR⟩ := energy_image_end_ne_top (G := G) (φ := vertexChart c δ)
    (fun w hw => differentiableAt_vertexChart c δ (Ioo_subset_Icc_self hw))
    (fun w hw => mem_ball_zero_iff.2 (norm_vertexChart_lt c δ hw))
    (fun a ha b hb e => by
      rw [← hφ a (Ioo_subset_Icc_self ha), ← hφ b (Ioo_subset_Icc_self hb)] at e
      rw [← stripInv_stripMap (Ioo_subset_Icc_self ha),
        ← stripInv_stripMap (Ioo_subset_Icc_self hb), hinj (hin ha) (hin hb) e])
    (σ := -1) (Or.inr rfl) hsm (x := x) (by simpa [vertexForm] using h)
  obtain ⟨ε, hε, hcover⟩ := exists_eq_vertexChart_of_near (max |c| |δ|) R
  refine exists_nhds_energy_ne_top hR (eventually_nhdsWithin_iff.2 ?_)
  refine mem_of_superset (ball_mem_nhds _ hε) fun z hz hzb => ?_
  have hn : ‖z‖ < 1 := mem_ball_zero_iff.1 hzb
  rcases hcover c δ (le_max_left _ _) (le_max_right _ _) z hn.le hz with e | ⟨w, hw, him, e⟩
  · rw [e, mem_ball_zero_iff, heightPoint_eq_stripShift,
      norm_stripShift_eq c (by simp : ‖(-1 : ℂ)‖ = 1)] at hzb
    exact absurd hzb (lt_irrefl _)
  -- a point of the open disc comes from the open strip
  refine ⟨w, ⟨?_, by linarith⟩, e⟩
  have hy : 0 < (halfPlanePoint (I * stripShift (-c) z)).im := by
    have hlt : ‖I * stripShift (-c) z‖ < 1 := by
      rw [norm_mul, norm_I, one_mul]
      exact norm_stripShift_lt _ hn
    rw [im_halfPlanePoint]
    refine div_pos ?_ (normSq_pos.2 fun h0 => ?_)
    · rw [normSq_eq_norm_sq]
      nlinarith [norm_nonneg (I * stripShift (-c) z)]
    · have h1 : I * (I * stripShift (-c) z) = 1 := (sub_eq_zero.1 h0).symm
      have h2 := congrArg norm h1
      rw [norm_mul, norm_I, one_mul, norm_one] at h2
      exact hlt.ne h2
  rw [← e, halfPlanePoint_vertexChart c δ hw, sub_im, ofReal_im, sub_zero, im_exp_pi_I_mul] at hy
  constructor
  · refine hw.1.lt_of_ne fun h0 => ?_
    simp [← h0] at hy
  · refine hw.2.lt_of_ne fun h1 => ?_
    simp [h1] at hy

end Vertex

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → D.PathOn} {δ : ℝ → ℝ}
  {J : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
  (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P δ J)
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

include hij hjl hlo hio hJ hP

/-- **A rectangle of a family has finite energy.** -/
theorem energy_ne_top_of_rectangleModuli {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} {R : D.RectClass x y z v}
    {a : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (ha : a ∈ rectangleModuli J R) :
    energy G (ball 0 1) (diskExtension a.2) ≠ ⊤ := by
  obtain ⟨h, u⟩ := a
  obtain ⟨hh, hu, hf, -⟩ := ha
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Δ.rectangle_converges hij hjl hlo hio hJ hh hu hP hf
  have hsm : MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension u) (ball 0 1) :=
    (hf.smooth.mono fun w hw => ⟨ball_subset_closedBall hw,
      disjoint_left.1 (disjoint_ball_rectangleCorners h) hw⟩).mdifferentiableOn (by simp)
  refine energy_ball_ne_top_of_finite (V := rectangleCorners h)
    (rectangleCorners_eq h ▸ finite_range _) (disjoint_ball_rectangleCorners h).symm hf.smooth
    fun w hw => ?_
  rw [rectangleCorners_eq] at hw
  obtain ⟨m, rfl⟩ := hw
  fin_cases m
  · obtain ⟨U, hU, hm, he⟩ := exists_nhds_discChart_energy_ne_top (G := G) (r := 1) norm_one
      (Or.inr rfl) hsm (x := x.1) (by simpa using h₁)
    exact ⟨U, hU, by simpa [rectangleCorner] using hm, he⟩
  · simpa [rectangleCorner, coe_heightPoint_zero] using
      exists_nhds_vertexChart_energy_ne_top (G := G) 0 0 hsm h₂
  · simpa [rectangleCorner, heightPoint_eq_stripShift] using
      exists_nhds_vertexChart_energy_ne_top (G := G) h (δ h) hsm h₃
  · obtain ⟨U, hU, hm, he⟩ := exists_nhds_discChart_energy_ne_top (G := G) (r := 1) norm_one
      (Or.inl rfl) hsm (x := v.1) (by simpa using h₄)
    exact ⟨U, hU, by simpa [rectangleCorner] using hm, he⟩

/-- **The rectangles that do not wind about the basepoints have bounded energy,** of all heights,
when the family is tamed with one constant. -/
theorem exists_energy_bound_rectangleModuli (hadm : D.IsAdmissible) {C : ℝ≥0}
    (htame : ∀ q ∈ rectangleDomain, IsTamedField Δ.metric G Δ.nearDiagonal C (J q))
    (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o) :
    ∃ E : ℝ≥0, ∀ R : D.RectClass x y z v, (∀ m, HasRectangleWinding (D.w m) R 0) →
      ∀ a ∈ rectangleModuli J R, energy G (ball 0 1) (diskExtension a.2) ≤ E := by
  obtain ⟨E, hE⟩ := Δ.exists_energy_bound_rectangle G hadm hij hjl hlo hio C x y z v
  refine ⟨E, fun R hR a ha => ?_⟩
  have hfin := Δ.energy_ne_top_of_rectangleModuli hij hjl hlo hio hJ hP G ha
  obtain ⟨h, u⟩ := a
  obtain ⟨hh, hu, hf, rfl⟩ := ha
  have hball : ∀ w ∈ ball (0 : ℂ) 1, (h, w) ∈ rectangleDomain := fun w hw =>
    ⟨hh, ball_subset_closedBall hw, disjoint_left.1 (disjoint_ball_rectangleCorners h) hw⟩
  refine hE 0 (Real.tanh (π * h)) (fun w => J (h, w)) u (tanh_heights hh) hu (fun m => ?_)
    (fun w hw => ⟨htame _ (hball w hw),
      (hJ.nearlySymmetric _ (hball w hw)).2.1 0 (left_mem_Icc.2 zero_le_one)⟩)
    (hf.smooth.mono fun w hw => (hball w hw).2) hf.holomorphic hfin
  exact (hasRectangleWinding_rectangleClassAt_iff (D.w_notMem_circle' m i)
    (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) (D.w_notMem_circle' m o)
    (tanh_heights hh) hu).1 (hR m)

end MultiAnalyticData

end FloerAnalysis
