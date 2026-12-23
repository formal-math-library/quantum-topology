/-
Rectangles near a rectangle are near sections.
-/
import Canon.Lemmas.FloerAnalysis.TRI.BandZerosConverge
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandNear
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandSections
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMovedEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleRegularityOpen

/-!
# Rectangles near a rectangle are near sections

For families with moved coordinates whose coefficients converge with the members, a rectangle of
a member near one and of a height near its own is a section of every chart family in which that
one is a section, as it tends exponentially to its vertices and is uniformly close.  It solves
the equation of its height, and where the derivative at the given section is Fredholm zeros with
uniformly converging values converge in the norm: so the section is near, in every set of
rectangles (Ozsváth and Szabó, proof of Theorem 8.16).

## Main results

* `FloerAnalysis.IsRectangleChart.eventually_inverse_band_close`: uniform closeness.
* `FloerAnalysis.IsRectangleChart.tendsto_section_of_rectangleEquation_eq_zero`: the norm.
* `FloerAnalysis.MultiAnalyticData.hasNearbyRectangleSections`: the property, in every piece.
* `FloerAnalysis.MultiAnalyticData.hasNearbyRectangleSections_const`: the same for one family.
-/

open Set Metric Filter MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedDomain IsPuncturedCoeff core rep)

section Time

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {x y z v : X} {h ρ R r : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The terms of order zero of two structures differ by the difference of their coefficients
applied to the time derivative of the chart family read in the fibre. -/
theorem norm_chartB_sub_le
    (J J' : ℝ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : (GLUB.fibreDeriv Φ q).IsInvertible) {ε : ℝ}
    (hε : ‖GLUB.chartA Φ J q - GLUB.chartA Φ J' q‖ ≤ ε) :
    ‖GLUB.chartB Φ J q - GLUB.chartB Φ J' q‖ ≤
      ε * ‖(GLUB.fibreDeriv Φ q).inverse (GLUB.baseDeriv Φ q (0, 1))‖ := by
  have e : GLUB.chartB Φ J q - GLUB.chartB Φ J' q = (GLUB.chartA Φ J q - GLUB.chartA Φ J' q)
      ((GLUB.fibreDeriv Φ q).inverse (GLUB.baseDeriv Φ q (0, 1))) := by
    simp only [GLUB.chartA, GLUB.chartB, sub_apply, ContinuousLinearMap.comp_apply, map_add,
      hq.self_apply_inverse]
    abel
  rw [e]
  exact ContinuousLinearMap.le_of_opNorm_le _ hε _

/-- On a compact part of the strip and a closed ball inside the radius the time derivative of a
chart family read in the fibre is bounded. -/
theorem IsRectangleChart.exists_bound_baseDeriv
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ rectangleStrip h) (hr : r < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
      ‖(GLUB.fibreDeriv Φ (q, w)).inverse (GLUB.baseDeriv Φ (q, w) (0, 1))‖ ≤ C := by
  have hmaps : MapsTo id (K ×ˢ closedBall (0 : Fin d → ℂ) r) V := fun q hq =>
    H.subset_source ⟨hKs hq.1, closedBall_subset_ball hr hq.2⟩
  have hB := fun (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (hL : ∀ (x₀ : X) (w : Fin d → ℂ), w ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target →
        PathCoefficients.coefficients (fun _ _ => L) x₀ (0, w) = L) =>
    (contDiffOn_chartA_chartB_family H.isOpen_source H.contMDiffOn H.isInvertible
      contDiffOn_id hmaps (fun _ _ => L)
      fun x₀ => (contDiffOn_const (c := L)).congr fun b hb => hL x₀ b.2 hb.2).2.continuousOn
  have hone := hB (ContinuousLinearMap.id ℝ _) fun x₀ w hw => ContinuousLinearMap.ext fun a => by
    have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ)) hw
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
    exact ContinuousLinearMap.ext_iff.1 h a
  have hzero := hB 0 fun x₀ w _ => ContinuousLinearMap.ext fun a => by
    change (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀) _) 0 = 0
    exact map_zero _
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall (0 : Fin d → ℂ) r)).exists_bound_of_continuousOn
    (hone.sub hzero)
  refine ⟨max C 0, le_max_right _ _, fun q hq w hw => ?_⟩
  refine (le_of_eq ?_).trans ((hC (q, w) ⟨hq, hw⟩).trans (le_max_left _ _))
  congr 1
  simp only [GLUB.chartB, id_eq, map_add]
  show _ = _ + (GLUB.fibreDeriv Φ (q, w)).inverse (GLUB.baseDeriv Φ (q, w) (0, 1)) -
    (_ + (GLUB.fibreDeriv Φ (q, w)).inverse ((0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) _))
  rw [zero_apply, map_zero]
  abel

end Time

section Close

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] {Ta Tb Tc Td : Set X}
  {x y z v : X} {h ρ R δ₀ : ℝ} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₀ : Set ((ℝ × ℝ) × X)} {ι : Type*} {l : Filter ι}
  {u : ι → C(closedBall (0 : ℂ) 1, X)} {δs : ι → ℝ} {u₀ : C(closedBall (0 : ℂ) 1, X)}

/-- Converging maps at converging translations are eventually read uniformly near the section of
the limit. -/
theorem IsRectangleChart.eventually_inverse_band_close
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W₀ ρ R) (hδ₀ : |δ₀| < bandRadius h)
    {ξ₀ : ℝ × ℝ → Fin d → ℂ} (hξ₀ : IsBandSection h Φ ρ δ₀ ξ₀ u₀) (hlim : Tendsto u l (𝓝 u₀))
    (hδs : Tendsto δs l (𝓝 δ₀)) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ n in l, ∀ a ∈ rectangleStrip h, (a, stripForm (u n) (bandPoint h (δs n) a)) ∈ W₀ ∧
      dist (Ψ (a, stripForm (u n) (bandPoint h (δs n) a))) (ξ₀ a) ≤ m := by
  obtain ⟨r₁, hr₁, hle⟩ := hξ₀.1
  obtain ⟨ε, hε, hinv⟩ := H.exists_dist_inverse_le hr₁ hm
  filter_upwards [Metric.tendsto_nhds.1 hlim (ε / 2) (half_pos hε),
    hδs.eventually (eventually_dist_stripForm_bandPoint_le H.height_pos u₀ hδ₀ (half_pos hε))]
    with n hn hmove a ha
  refine hinv a ha _ (mem_closedBall_zero_iff.2 (hle a ha)) _ ?_
  have hmem : stripMap ((bandPoint h (δs n) a).1 + (bandPoint h (δs n) a).2 * Complex.I) ∈
      closedBall (0 : ℂ) 1 :=
    StripDisc.stripMap_mem_closedBall (by simpa [bandPoint] using ha.1.1)
  have h1 : dist (stripForm (u n) (bandPoint h (δs n) a))
      (stripForm u₀ (bandPoint h (δs n) a)) ≤ ε / 2 := by
    simp only [stripForm, HeegaardFloer.diskExtension, dif_pos hmem]
    exact (ContinuousMap.dist_apply_le_dist _).trans hn.le
  rw [← hξ₀.2 a ha]
  linarith [dist_triangle_right (stripForm (u n) (bandPoint h (δs n) a))
    (stripForm u₀ (bandPoint h δ₀ a)) (stripForm u₀ (bandPoint h (δs n) a)), hmove a ha.1.1]

end Close

section Zeros

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {x y z v : X} {h ρ R δ₀ r r₁ : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₀ : Set ((ℝ × ℝ) × X)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {hC : IsSpaced ({0, h} : Finset ℝ)} {ι : Type*} {l : Filter ι}
  {J₀ : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {Kn : ι → ℝ × ℂ → ∀ q : X,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}

/-- In a chart family zeros of the equations of converging families at converging heights whose
values converge uniformly converge in the norm, where the derivative in the section is
Fredholm. -/
theorem IsRectangleChart.tendsto_section_of_rectangleEquation_eq_zero
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W₀ ρ R) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : ∀ K : Option ι, ∃ R', IsPuncturedCoeff ({0, h} : Finset ℝ)
      ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ R'
      (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => K.elim J₀ Kn)
      (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => K.elim J₀ Kn))
    {Rc : ℝ}
    (hagree : ∀ n, ∀ a ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ),
      a ∉ core ({0, h} : Finset ℝ) Rc →
      ∀ w ∈ ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h)) ×ˢ
          ball (0 : Fin d → ℂ) ρ,
        rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => Kn n) a w =
            rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J₀) a w ∧
          rectangleZero h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => Kn n) a w =
            rectangleZero h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J₀) a w)
    {δs : ι → ℝ} (hδs : Tendsto δs l (𝓝 δ₀)) (hδ₀ : |δ₀| < bandRadius h)
    (hclose : ∀ ε > 0, ∀ᶠ n in l, ∀ a ∈ core ({0, h} : Finset ℝ) Rc ∩ openStrip,
      ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
        ‖rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => Kn n) a ((0, δs n), w) -
          rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J₀) a ((0, δs n), w)‖ ≤ ε)
    (hr₁r : r₁ < r) (hrρ : r < ρ) {ξ₀ : PuncturedSections d hC p}
    (hle : ∀ a, ‖rep ξ₀ a‖ ≤ r₁)
    (hzero : rectangleEquation h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J₀) ((0, δ₀), ξ₀) = 0)
    (hd₀ : DifferentiableAt ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J₀)
      ((0, δ₀), ξ₀))
    (hF : ((fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J₀)
      ((0, δ₀), ξ₀)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ)
        (PuncturedSections d hC p))).IsFredholm)
    {η : ι → PuncturedSections d hC p}
    (hsup : ∀ m > 0, ∀ᶠ n in l, ∀ a, ‖rep (η n) a - rep ξ₀ a‖ ≤ m)
    (hη : ∀ᶠ n in l,
      rectangleEquation h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => Kn n) ((0, δs n), η n) = 0) :
    Tendsto η l (𝓝 ξ₀) := by
  set L := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) ℝ
  have hco : ∀ K : Option ι, ∃ R', IsPuncturedCoeff ({0, h} : Finset ℝ)
      (L ⁻¹' ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h))) ρ R'
      (fun a w => rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K.elim J₀ Kn) a
        (L w.1, w.2))
      (fun a w => rectangleZero h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K.elim J₀ Kn) a
        (L w.1, w.2)) :=
    fun K => (hcoef K).imp fun _ hab => hab.comp_parameter L
  obtain ⟨R₀, hab : IsPuncturedCoeff _ _ _ _
    (fun a w => rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J₀) a (L w.1, w.2))
    (fun a w => rectangleZero h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J₀) a (L w.1, w.2))⟩ :=
      hco none
  obtain ⟨C, hC0, hCb⟩ := H.exists_bound_baseDeriv (Punctured.isCompact_core ({0, h} : Finset ℝ) Rc)
    (rectangleStrip_eq h ▸ Punctured.core_subset) hrρ
  have hslice := (hd₀.hasFDerivAt.comp ξ₀
    (hasFDerivAt_prodMk_right ((0 : EuclideanSpace ℝ (Fin 0)), δ₀) ξ₀)).fderiv
  set a₀ : TR.LeadCoeff d ℝ := fun a w =>
    rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J₀) a (L w.1, w.2)
  set b₀ : TR.ZeroCoeff d ℝ := fun a w =>
    rectangleZero h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J₀) a (L w.1, w.2)
  have hD : fderiv ℝ (fun ζ : PuncturedSections d hC p =>
      Punctured.heightMap a₀ b₀ (deriv (rectangleBandWeight h)) (δ₀, ζ)) ξ₀ =
      (fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J₀)
        ((0, δ₀), ξ₀)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ)
          (PuncturedSections d hC p)) := hslice
  have : FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ (fun ζ : PuncturedSections d hC p =>
      Punctured.heightMap a₀ b₀ (deriv (rectangleBandWeight h)) (δ₀, ζ)) ξ₀ : PuncturedSections d hC p
        →ₗ[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure ({0, h} : Finset ℝ)))) := by
    rw [hD]; exact hF.finite_ker
  refine Punctured.tendsto_section_of_heightMap_eq_zero (w := deriv (rectangleBandWeight h)) (a := a₀)
    (b := b₀) (c := δ₀) (r₀ := r - r₁) (Rc := Rc)
    (an := fun n a w =>
      rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => Kn n) a (L w.1, w.2))
    (bn := fun n a w =>
      rectangleZero h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => Kn n) a (L w.1, w.2))
    hp hp' hab (fun n => hco (some n)) ?_ ⟨mem_univ _, abs_lt.1 hδ₀⟩ hrρ (sub_pos.2 hr₁r)
    (fun a => by linarith [hle a]) ?_ (hD ▸ hF.isClosed_range) hδs ?_ hsup
    hη
  · exact fun n a ha haK w hw => hagree n a ha haK (L w.1, w.2) ⟨hw.1, hw.2⟩
  · exact hzero
  intro ε hε
  filter_upwards [hclose (min ε (ε / (C + 1)))
    (lt_min hε (div_pos hε (by linarith)))] with n hn a ha w hw
  have h1 := hn a ha w hw
  refine ⟨h1.trans (min_le_left _ _), ?_⟩
  have haS : a ∈ rectangleStrip h := openStrip_subset_rectangleStrip h ha.2
  have h2 := norm_chartB_sub_le (Φ := Φ)
    (fun _ => Kn n (rectanglePoint h (δs n) a)) (fun _ => J₀ (rectanglePoint h (δs n) a))
    (H.isInvertible (a, w) (H.subset_source ⟨haS, closedBall_subset_ball hrρ hw⟩))
    (h1.trans (min_le_right _ _))
  show ‖rectangleZero h Φ _ a ((0, δs n), w) - rectangleZero h Φ _ a ((0, δs n), w)‖ ≤ ε
  simp only [rectangleZero, add_sub_add_right_eq_sub]
  refine h2.trans ((mul_le_mul_of_nonneg_left (hCb a ha.1 w hw)
    (div_pos hε (by linarith)).le).trans ?_)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) hε.le

end Zeros

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P k))
  {σ : Fin 4 → ℝ → ℝ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {T₀ T₁ : Set (SymmetricProductSpace D.Surface D.d)}
  {e : SymmetricProductSpace D.Surface D.d → W} (he : IsStripTarget (E := Fin D.d → ℂ) T₀ T₁ e)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)

include hij hjl hlo hio hP he hp hp' in
/-- **Rectangles near a rectangle are near sections.**

Route: they are band sections by exponential convergence, their values converge uniformly, and
zeros of the equation with such values converge in the norm where its derivative is Fredholm. -/
theorem hasNearbyRectangleSections {𝒥 : Type*} [TopologicalSpace 𝒥] [FirstCountableTopology 𝒥]
    {fam : 𝒥 → RectangleFields D.Surface D.d}
    (hfam : ∀ J, IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ (fam J))
    (hcoef : HasRectangleCoefficients (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      Δ.nearDiagonal Δ.metric P σ)
    (hconv : HasConvergingRectangleCoefficients (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      fam)
    (piece : 𝒥 → Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))) :
    HasNearbyRectangleSections (D.curve i) (D.curve j) (D.curve l) (D.curve o) p fam piece := by
  classical
  intro J x y z v h δ₀ hC u hmem hh hδ₀ hu Φ Ψ V₀ W₀ ρ R H ξ₀ hξ₀ hF O hO
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    he.isClosedEmbedding.isEmbedding.comapMetricSpace e
  have h0 := H.height_pos
  by_contra hnot
  obtain ⟨q, hq, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  simp only [Classical.not_imp] at hbad
  have hJ : Tendsto (fun n => (q n).1) atTop (𝓝 J) := (continuous_fst.tendsto _).comp hq
  have hu' : Tendsto (fun n => (q n).2.2) atTop (𝓝 u) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hq
  set δs : ℕ → ℝ := fun n => (q n).2.1 - h
  have hδs : Tendsto δs atTop (𝓝 δ₀) := by
    have := (((continuous_fst.comp continuous_snd).tendsto _).comp hq).sub_const h
    simpa [δs, add_sub_cancel_left] using this
  have hband : ∀ᶠ n in atTop, |δs n| < bandRadius h :=
    hδs.abs.eventually (eventually_lt_nhds hδ₀)
  -- the radii
  obtain ⟨r₁, hr₁, hle⟩ := hξ₀.exists_norm_le
  obtain ⟨r, hr₁r, hrρ⟩ := exists_between hr₁
  -- uniform closeness
  have hnear := fun m (hm : (0 : ℝ) < m) =>
    H.eventually_inverse_band_close (u := fun n => (q n).2.2) hδ₀ hξ₀ hu' hδs hm
  -- the sections
  let IsGood : ℕ → PuncturedSections D.d hC p → Prop := fun n η =>
    IsBandSection h Φ ρ (δs n) (rep η) (q n).2.2 ∧
      rectangleEquation h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => fam (q n).1) ((0, δs n), η) = 0
  have hex : ∀ᶠ n in atTop, ∃ η, IsGood n η := by
    filter_upwards [hband, hnear (r - r₁) (sub_pos.2 hr₁r)] with n hδ hn
    obtain ⟨-, ⟨hpos, hB, hhol⟩, -⟩ := hbad n
    have hh' : (q n).2.1 = h + δs n := (add_sub_cancel h (q n).2.1).symm
    rw [hh'] at hpos hB hhol
    obtain ⟨hx, hv, hy, hz⟩ :=
      Δ.rectangle_moved_bounds hij hjl hlo hio (hfam (q n).1) hpos hB hP hhol he.contMDiff
    obtain ⟨η, -, hη⟩ := H.exists_bandSection_of_bounds (p := p) (hC := hC) hp' he hδ hhol hx hv
      hy hz hrρ fun a ha => ⟨(hn a ha).1, by
        have := (hn a ha).2
        rw [dist_eq_norm] at this
        linarith [hle a, norm_le_norm_add_norm_sub' (Ψ (a, stripForm (q n).2.2
          (bandPoint h (δs n) a))) (rep ξ₀ a)]⟩
    exact ⟨η, hη, H.rectangleEquation_eq_zero (c := (0 : EuclideanSpace ℝ (Fin 0))) hhol hη⟩
  set η : ℕ → PuncturedSections D.d hC p := fun n =>
    if hn : ∃ η, IsGood n η then hn.choose else ξ₀
  have hη : ∀ᶠ n in atTop, IsGood n (η n) :=
    hex.mono fun n hn => by simp only [η, dif_pos hn]; exact hn.choose_spec
  have hsup : ∀ m > 0, ∀ᶠ n in atTop, ∀ a, ‖rep (η n) a - rep ξ₀ a‖ ≤ m := fun m hm => by
    filter_upwards [hnear m hm, hη] with n hn hg a
    by_cases ha : a ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ)
    · rw [← rectangleStrip_eq] at ha
      rw [← (H.inverse_bandPoint hg.1 ha).2, ← dist_eq_norm]
      exact (hn a ha).2
    · rw [Punctured.rep_of_notMem _ ha, Punctured.rep_of_notMem _ ha, sub_zero, norm_zero]
      exact hm.le
  have hco : ∀ K : Option ℕ, ∃ R', IsPuncturedCoeff ({0, h} : Finset ℝ)
      ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ R'
      (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => K.elim (fam J) fun n => fam (q n).1)
      (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) =>
        K.elim (fam J) fun n => fam (q n).1) :=
    fun K => hcoef x y z v h hh Φ Ψ V₀ W₀ ρ R H univ _ isOpen_univ (by
      cases K <;> exact (hfam _).isSmoothRectangleFamilies 0)
  obtain ⟨Rc, hagree, hclose⟩ := hconv x y z v h hh Φ Ψ V₀ W₀ ρ R H _ J hJ
  have hd₀ := hcoef.differentiableAt (hC := hC) hp hp' hh H isOpen_univ
    ((hfam J).isSmoothRectangleFamilies 0) (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hδ₀
    hξ₀.exists_norm_le
  have hpair : Tendsto (fun n => (n, ((0 : EuclideanSpace ℝ (Fin 0)), δs n))) atTop
      (atTop ×ˢ 𝓝 ((0 : EuclideanSpace ℝ (Fin 0)), δ₀)) :=
    tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds hδs)
  have hlim : Tendsto η atTop (𝓝 ξ₀) :=
    H.tendsto_section_of_rectangleEquation_eq_zero hp hp' hco hagree hδs hδ₀
      (fun ε hε => (hpair.eventually (hclose δ₀ hδ₀ r hrρ ε hε)).mono fun n hn a ha w hw =>
        (hn a ha w hw).1) hr₁r hrρ hle
      (H.rectangleEquation_eq_zero (c := (0 : EuclideanSpace ℝ (Fin 0))) hu.2.2 hξ₀) hd₀ hF hsup
      (hη.mono fun n hn => hn.2)
  obtain ⟨n, hn, hnO⟩ := (hη.and ((hδs.prodMk_nhds hlim).eventually hO)).exists
  exact (hbad n).2.2 ⟨η n, hnO, hn⟩

include hij hjl hlo hio hP he hp hp' in
/-- For one family nearby rectangles are near sections, in every set of its rectangles. -/
theorem hasNearbyRectangleSections_const {J : RectangleFields D.Surface D.d}
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
    (hcoef : HasRectangleCoefficients (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      Δ.nearDiagonal Δ.metric P σ)
    (piece : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))) :
    HasNearbyRectangleSections (D.curve i) (D.curve j) (D.curve l) (D.curve o) p
      (fun _ : Unit => J) fun _ => piece := by
  refine Δ.hasNearbyRectangleSections hij hjl hlo hio hP he hp hp' (fun _ => hJ) hcoef ?_ _
  intro x y z v h _ Φ Ψ V₀ W₀ ρ R _ _ _ _
  refine ⟨0, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun δ₀ _ r _ ε hε => Eventually.of_forall ?_⟩
  intro _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;>
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun a => ?_ <;>
    simp [mul_nonneg hε.le (norm_nonneg a)]

end MultiAnalyticData

end FloerAnalysis
