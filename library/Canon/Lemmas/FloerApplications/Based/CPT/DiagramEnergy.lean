/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CPT.AvoidDivisor
import Canon.Lemmas.FloerApplications.Based.CPT.DiagramPrimitives
import Canon.Lemmas.FloerAnalysis.CPT.DiagramEnergy

/-!
# Small squares of the strips of a based diagram carry little energy

The results of
`Canon.Lemmas.FloerAnalysis.CPT.DiagramEnergy`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Filter MeasureTheory Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

open SymmetricProductSpace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

variable [Nonempty S] {d : ℕ} {v : ℝ × ℝ → SymmetricProductSpace S d}

/-- Small squares of strip maps that meet the diagonal at isolated points carry little energy. -/
theorem AnalyticData.exists_small_energy_of_isolated {D : BasedDiagram} (A : AnalyticData D)
    {N : Set D.Surface} (hNo : IsOpen N)
    (hwN : ∀ i, (connectedComponentIn ((⋃ j, range (D.lower j)) ∪ ⋃ j, range (D.upper j))ᶜ (D.w i) ∩
      N).Nonempty)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) {C₁ δ η : ℝ} (hC₁ : 0 < C₁) (hδ : 0 < δ)
    (hη : 0 < η) :
    ∃ r > 0, ∀ {U : Set (ℝ × ℝ)} {v : ℝ × ℝ → SymmetricProductSpace D.Surface D.d},
      IsOpen U →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) ∞ v (U ∩ Icc (0 : ℝ) 1 ×ˢ univ) →
      (∀ z ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∀ p ∈ points (v z), p ∉ N) →
      (∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ U → v (0, t) ∈ torus (range ∘ D.upper)) →
      (∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ U → v (1, t) ∈ torus (range ∘ D.lower)) →
      (∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, ∀ᶠ w in 𝓝[≠] z, (points (v w)).Nodup) →
      (∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, IsTamedAt A.metric C₁ v z) →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z δ ⊆ U → ∀ s ≤ r,
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (fun w => e (v w)) w‖ ^ 2) ≤ ENNReal.ofReal η := by
  obtain ⟨O, lamA, lamB, C₂, hC₂, hlA, hlB, hbA, hbB, htA, htB, hNO⟩ :=
    A.exists_primitives hNo hwN
  obtain ⟨C₃, hC₃, hC₃e⟩ := CPT.exists_sq_norm_embedDeriv_le (g := A.metric) he
  obtain ⟨r, hr, hmain⟩ := FloerAnalysis.exists_small_energy (d := D.d) (W := W)
    (C₁ := C₁) hC₁ hC₂ hC₃ hδ hη
  exact ⟨r, hr, fun {U v} hU hv hN he₀ he₁ => hmain A.isInvariantI_metric hlB hlA hbB hbA
    (fun i => (D.isClosed_circles i).2) (fun i => (D.isClosed_circles i).1) D.upper_disjoint
    D.lower_disjoint htB htA (he.mdifferentiable (by simp)) (fun p x _ => hC₃e p x) hU hv
    (fun z hz p hp => hNO p (hN z hz p hp)) he₀ he₁⟩

/-- **Small squares of the strips of a diagram carry little energy**, uniformly in the maps
and the structures: the radius depends on the map into the normed space, the set about the
basepoints and the constant of taming. -/
theorem AnalyticData.exists_small_energy {D : BasedDiagram} (A : AnalyticData D)
    {N : Set D.Surface} (hNo : IsOpen N) (hwN : ∀ i, D.w i ∈ N)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) {C₁ δ η : ℝ} (hC₁ : 0 < C₁) (hδ : 0 < δ)
    (hη : 0 < η) :
    ∃ r > 0, ∀ {U : Set (ℝ × ℝ)} {v : ℝ × ℝ → SymmetricProductSpace D.Surface D.d},
      IsOpen U → IsPreconnected (U ∩ Ioo (0 : ℝ) 1 ×ˢ univ) →
      (∃ c ∈ U, c.1 = 0 ∨ c.1 = 1) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) ∞ v (U ∩ Icc (0 : ℝ) 1 ×ˢ univ) →
      (∀ z ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∀ p ∈ points (v z), p ∉ N) →
      (∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ U → v (0, t) ∈ torus (range ∘ D.upper)) →
      (∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ U → v (1, t) ∈ torus (range ∘ D.lower)) →
      (∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, v z ∈ A.nearDiagonal →
        planeVel v z (0, 1) = Complex.I • planeVel v z (1, 0)) →
      (∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, IsTamedAt A.metric C₁ v z) →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z δ ⊆ U → ∀ s ≤ r,
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (fun w => e (v w)) w‖ ^ 2) ≤ ENNReal.ofReal η := by
  obtain ⟨J₀, ⟨-, -, hVo, hdiag, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨r, hr, hmain⟩ := A.exists_small_energy_of_isolated hNo
    (fun i => ⟨D.w i, mem_connectedComponentIn (D.w_notMem i), hwN i⟩) he hC₁ hδ hη
  refine ⟨r, hr, fun {U v} hU hUc hedge hv hN he₀ he₁ hhol htame => ?_⟩
  refine hmain hU hv hN he₀ he₁ (fun z hz => ?_) htame
  obtain ⟨c, hcU, hc | hc⟩ := hedge
  · exact eventually_nodup_strip hVo hdiag D.upper_disjoint hU hUc hv hhol hcU (Or.inl hc)
      (by rw [show c = (0, c.2) from Prod.ext hc rfl] at hcU ⊢; exact he₀ _ hcU) hz
  · exact eventually_nodup_strip hVo hdiag D.lower_disjoint hU hUc hv hhol hcU (Or.inr hc)
      (by rw [show c = (1, c.2) from Prod.ext hc rfl] at hcU ⊢; exact he₁ _ hcU) hz

/-- The strip forms of the discs of the `w`-free classes, holomorphic for paths of nearly
symmetric structures with one constant of taming, have little energy on small squares, with a
radius that depends neither on the class nor on the path nor on the disc. -/
theorem AnalyticData.exists_small_energy_stripForm {D : BasedDiagram} (A : AnalyticData D)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) {C₁ η : ℝ} (hC₁ : 0 < C₁) (hη : 0 < η) :
    ∃ r > 0, ∀ J, A.IsPath J →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin D.d → D.Surface, Function.Injective p →
        ∀ x y : Fin D.d → ℂ, mkDeriv p y = J s (SymmetricProductSpace.mk p) (mkDeriv p x) →
          ∑ k, (A.metric.inner (p k) (x k) (x k) + A.metric.inner (p k) (y k) (y k)) ≤
            C₁ * ∑ k, A.metric.inner (p k) (Complex.I * x k) (y k)) →
      ∀ (x y : SymmetricProductSpace D.Surface D.d)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y),
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x y φ,
          IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u →
          ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
            ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
              ENNReal.ofReal (‖fderiv ℝ (fun w => e (stripForm u w)) w‖ ^ 2) ≤
                ENNReal.ofReal η := by
  obtain ⟨N, hNo, hwN, -, hN⟩ := A.exists_avoid_basepoints
  obtain ⟨r, hr, hmain⟩ := A.exists_small_energy hNo hwN he hC₁ one_pos hη
  refine ⟨r, hr, fun J hJ htame x y φ hφ u hu hsm z hz s hs => ?_⟩
  have hu' := hu
  obtain ⟨-, hwd, -, hhol⟩ := hu
  have hsq := hJ.1.1
  have hsol := isStripSolution_stripForm (T₀ := torus (range ∘ D.upper))
    (T₁ := torus (range ∘ D.lower)) hsq hwd hhol hsm
  have heq : ∀ w ∈ (univ : Set (ℝ × ℝ)) ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      planeVel (stripForm u) w (0, 1) =
        J w.1 (stripForm u w) (planeVel (stripForm u) w (1, 0)) := fun w hw =>
    (eq_apply_of_add_apply_eq_zero (J w.1 (stripForm u w))
      (hsq w.1 (Ioo_subset_Icc_self hw.2.1) _) (hsol.equation w hw))
  refine hmain isOpen_univ ?_ ⟨(0, 0), mem_univ _, Or.inl rfl⟩ hsol.contMDiffOn ?_ hsol.edge_zero
    hsol.edge_one (fun w hw hwV => ?_) (fun w hw => ?_) z hz (subset_univ _) s hs
  · rw [univ_inter]
    exact ((convex_Ioo (0 : ℝ) 1).prod convex_univ).isPreconnected
  · rintro w ⟨-, hw⟩ p hp
    obtain ⟨q, hq⟩ := mk_surjective (stripForm u w)
    obtain ⟨j, rfl⟩ : ∃ j, q j = p := mem_points_mk.1 (hq ▸ hp)
    have hre : ((w.1 : ℂ) + w.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hw.1
    have hball := StripDisc.stripMap_mem_closedBall hre
    rw [stripForm, StripDisc.diskExtension_apply hball] at hq
    exact hN J hJ x y φ hφ u hu' ⟨_, hball⟩ q hq j
  · rw [heq w hw]
    exact hJ.2.1 w.1 (Ioo_subset_Icc_self hw.2.1) _ hwV _
  · exact isTamedAt_of_equation (htame w.1 (Ioo_subset_Icc_self hw.2.1)) (heq w hw)

end FarFloer.Based
