/-
Small energy on small squares for the strips of a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.CPT.AvoidDivisor
import Canon.Lemmas.FloerAnalysis.CPT.DiagramPrimitives
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.Lemmas.FloerAnalysis.EN.DiagonalLifts

/-!
# Small squares of the strips of a pointed diagram carry little energy

Let `e` be a smooth map of the symmetric product of a pointed diagram into a normed space.  For
maps of the strip that miss an open set about the basepoints, are holomorphic for the complex
structure in `V`, are tamed with one constant and have their edges on the two tori, the integral
of `‖d(e ∘ v)‖²` over small squares tends to zero with their size, uniformly in the maps.  The
hypotheses hold for the strip forms of the discs of all `w`-free classes for all paths of nearly
symmetric structures with one constant of taming.

## Main results

* `FloerAnalysis.isTamedAt_of_equation`: solutions of the equation of a tamed field are tamed.
* `FloerAnalysis.eventually_nodup_strip`: the diagonal is met at isolated points.
* `FloerAnalysis.AnalyticData.exists_small_energy_of_isolated`,
  `FloerAnalysis.AnalyticData.exists_small_energy`: the bound for a diagram.
* `FloerAnalysis.AnalyticData.exists_small_energy_stripForm`: the bound for holomorphic discs.
-/

open Set Filter MeasureTheory Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

open SymmetricProductSpace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

variable [Nonempty S] {d : ℕ} {v : ℝ × ℝ → SymmetricProductSpace S d}

/-- At a point where `v_t = F v_s` for a field `F` that satisfies the inequality of taming with
the constant `C`, the map `v` is tamed. -/
theorem isTamedAt_of_equation {C : ℝ}
    {F : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hF : ∀ p : Fin d → S, Function.Injective p → ∀ x y : Fin d → ℂ,
      mkDeriv p y = F (mk p) (mkDeriv p x) →
        ∑ k, (g.inner (p k) (x k) (x k) + g.inner (p k) (y k) (y k)) ≤
          C * ∑ k, g.inner (p k) (Complex.I * x k) (y k))
    {z : ℝ × ℝ} (hv : planeVel v z (0, 1) = F (v z) (planeVel v z (1, 0))) :
    IsTamedAt g C v z := fun p x y hp hinj hx hy =>
  hF p hinj x y (by rw [hy, hx, hp]; exact hv)

/-- A map of a connected part of the open strip, holomorphic for the complex structure where it
enters an open set around the diagonal, whose edge at one point lies in a torus of disjoint sets,
meets the diagonal at isolated points. -/
theorem eventually_nodup_strip {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V) {A : Fin d → Set S}
    (hAd : Pairwise fun i j => Disjoint (A i) (A j)) {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hDc : IsPreconnected (D ∩ Ioo (0 : ℝ) 1 ×ˢ univ))
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (D ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hhol : ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, v z ∈ V →
      planeVel v z (0, 1) = Complex.I • planeVel v z (1, 0))
    {c : ℝ × ℝ} (hcD : c ∈ D) (hc : c.1 = 0 ∨ c.1 = 1) (hedge : v c ∈ torus A)
    {z : ℝ × ℝ} (hz : z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ) :
    ∀ᶠ w in 𝓝[≠] z, (points (v w)).Nodup := by
  set U := D ∩ Ioo (0 : ℝ) 1 ×ˢ univ with hUdef
  have hUo : IsOpen U := hD.inter (isOpen_Ioo.prod isOpen_univ)
  have hUS : U ⊆ D ∩ Icc (0 : ℝ) 1 ×ˢ univ :=
    inter_subset_inter_right _ (prod_mono Ioo_subset_Icc_self Subset.rfl)
  set T := Complex.equivRealProdCLM with hT
  have hTc : Continuous T.symm := T.symm.continuous
  set u : ℂ → SymmetricProductSpace S d := v ∘ T with hu
  have hUT : IsOpen (T ⁻¹' U) := hUo.preimage T.continuous
  have hUTc : IsPreconnected (T ⁻¹' U) := by
    have h : T ⁻¹' U = T.symm '' U := (T.toEquiv.image_symm_eq_preimage U).symm
    exact h ▸ hDc.image _ hTc.continuousOn
  have husm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ u (T ⁻¹' U) :=
    (hv.mono hUS).comp T.contDiff.contMDiff.contMDiffOn fun w hw => hw
  have hder : ∀ w ∈ T ⁻¹' U, ∀ ξ : ℂ, planeDeriv u w ξ = planeVel v (T w) (T ξ) := fun w hw ξ => by
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (T w) :=
      (((hv.mono hUS) _ hw).contMDiffAt (hUo.mem_nhds hw)).mdifferentiableAt (by simp)
    have h := HasMFDerivAt.comp (g := v) (f := T) w hmd.hasMFDerivAt
      T.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
    rw [planeDeriv, h.mfderiv]
    rfl
  have h10 : T 1 = ((1 : ℝ), (0 : ℝ)) := by simp [hT]
  have h01 : T Complex.I = ((0 : ℝ), (1 : ℝ)) := by simp [hT]
  -- a point near the edge is off the diagonal
  have hne : ∃ w ∈ T ⁻¹' U, (points (u w)).Nodup := by
    have hcI : c ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨by rcases hc with h | h <;> simp [h], trivial⟩
    have hnd : (points (v c)).Nodup := by
      obtain ⟨q, hq, hqv⟩ := hedge
      refine hqv ▸ nodup_points_mk.2 fun i j hij => by_contra fun hne => ?_
      exact disjoint_left.1 (hAd hne) (hq i) (hij ▸ hq j)
    have hev : ∀ᶠ w in 𝓝[D ∩ Icc (0 : ℝ) 1 ×ˢ univ] c, (points (v w)).Nodup ∧ w ∈ D :=
      ((hv.continuousOn c ⟨hcD, hcI⟩).eventually (isOpen_setOf_nodup.eventually_mem hnd)).and
        (eventually_nhdsWithin_of_forall fun w hw => hw.1)
    have hcl : c ∈ closure U := by
      have h1 : c ∈ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
        rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
        exact hcI
      exact mem_closure_iff_nhds.2 fun N hN => by
        obtain ⟨w, hw, hwI⟩ := mem_closure_iff_nhds.1 h1 _ (inter_mem hN (hD.mem_nhds hcD))
        exact ⟨w, hw.1, hw.2, hwI⟩
    have : (𝓝[U] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    obtain ⟨w, ⟨hw, -⟩, hwU⟩ :=
      ((hev.filter_mono (nhdsWithin_mono c hUS)).and eventually_mem_nhdsWithin).exists
    exact ⟨T.symm w, by simpa using hwU, by simpa [hu] using hw⟩
  have hmain := eventually_nodup_of_holomorphic hV hdiag hUT hUTc husm
    (fun w hw hwV => by
      rw [hder w hw, hder w hw, h10, h01]
      exact hhol _ hw hwV) hne (z₀ := T.symm z) (by simpa using hz)
  have hne' : Tendsto T.symm (𝓝[≠] z) (𝓝[≠] T.symm z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hTc.tendsto z).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun w hw h => hw (T.symm.injective h))
  filter_upwards [hne'.eventually hmain] with w hw
  simpa [hu] using hw

/-- Small squares of strip maps that meet the diagonal at isolated points carry little energy. -/
theorem AnalyticData.exists_small_energy_of_isolated {D : PointedDiagram} (A : AnalyticData D)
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
theorem AnalyticData.exists_small_energy {D : PointedDiagram} (A : AnalyticData D)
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
theorem AnalyticData.exists_small_energy_stripForm {D : PointedDiagram} (A : AnalyticData D)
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

end FloerAnalysis
