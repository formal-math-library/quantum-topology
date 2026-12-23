/-
Smoothness on the blown-up pairs of points of a form pulled back by the difference of an immersion.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.ConeEstimate
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient

/-!
# Pull-backs by the difference of an immersion

A form on `M × F` which in polar coordinates `(y, r w)` extends smoothly to `r = 0`, pulled back by
`(x, y) ↦ (y, e x - e y)` and cut off, is smooth on the blown-up two-point space.

## Main definitions

* `BVBFV.pairDifference`: the map `(x, y) ↦ (y, e x - e y)`.

## Main results

* `BVBFV.formInChartB_pullback_apply_eq`: a pull-back read in any charts.
* `BVBFV.isSmoothOnTwoPoints_cutOffPullback`: the smoothness.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Reading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- A pull-back read in any chart of the source and any chart of the target. -/
theorem formInChartB_pullback_apply_eq {f : M → N} {x₀ : M} {y₀ : N} {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hfz : f ((extChartAt I x₀).symm z) ∈ (extChartAt I' y₀).source)
    (hf : MDifferentiableAt I I' f ((extChartAt I x₀).symm z))
    (η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V) :
    Manifold.formInChartB I x₀ (Manifold.pullback I I' f η) z =
      (Manifold.formInChartB I' y₀ η
        ((extChartAt I' y₀ ∘ f ∘ (extChartAt I x₀).symm) z)).compContinuousLinearMap
          (fderivWithin ℝ (extChartAt I' y₀ ∘ f ∘ (extChartAt I x₀).symm) (range I) z) := by
  set p : M := (extChartAt I x₀).symm z with hp
  have hpc : p ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target hz
  have hfc : f p ∈ (chartAt H' y₀).source := by rwa [← extChartAt_source (I := I')]
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, E) (range I) z :=
    I.uniqueMDiffOn z (extChartAt_target_subset_range x₀ hz)
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z :=
    mdifferentiableWithinAt_extChartAt_symm hz
  have h2 : MDifferentiableWithinAt 𝓘(ℝ, E) I' (f ∘ (extChartAt I x₀).symm) (range I) z :=
    hf.comp_mdifferentiableWithinAt z h1
  have e1 : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E') (extChartAt I' y₀ ∘ f ∘ (extChartAt I x₀).symm)
      (range I) z = (mfderiv I' 𝓘(ℝ, E') (extChartAt I' y₀) (f p)).comp
        (mfderivWithin 𝓘(ℝ, E) I' (f ∘ (extChartAt I x₀).symm) (range I) z) :=
    mfderiv_comp_mfderivWithin z (mdifferentiableAt_extChartAt hfc) h2 hU
  have e2 : mfderivWithin 𝓘(ℝ, E) I' (f ∘ (extChartAt I x₀).symm) (range I) z =
      (mfderiv I I' f p).comp (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z) :=
    mfderiv_comp_mfderivWithin z hf h1 hU
  have e3 : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z =
      tangentCoordChange I x₀ p p := by
    have := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hpc
    rwa [show extChartAt I x₀ p = z from (extChartAt I x₀).right_inv hz] at this
  have key : ∀ u : E', tangentCoordChange I' y₀ (f p) (f p)
      (tangentCoordChange I' (f p) y₀ (f p) u) = u := fun u =>
    (tangentCoordChange_comp (I := I') ⟨⟨mem_extChartAt_source (f p), hfz⟩,
      mem_extChartAt_source (f p)⟩).trans
        (tangentCoordChange_self (I := I') (mem_extChartAt_source (f p)))
  rw [← mfderivWithin_eq_fderivWithin, e1, e2, e3,
    Manifold.mfderiv_extChartAt_eq_tangentCoordChange hfc]
  ext v
  have e4 : (extChartAt I' y₀).symm ((extChartAt I' y₀ ∘ f ∘ (extChartAt I x₀).symm) z) = f p :=
    (extChartAt I' y₀).left_inv hfz
  show _ = Manifold.formInChartB I' y₀ η ((extChartAt I' y₀ ∘ f ∘ (extChartAt I x₀).symm) z) _
  rw [Manifold.formInChart_apply, Manifold.formInChart_apply, e4]
  refine (Manifold.pullback_apply f η p _).trans
    (congrArg (fun w : Fin k → TangentSpace I' (f p) => η (f p) w) (funext fun i => ?_))
  exact (key _).symm

end Reading

variable {n : ℕ} (P : PolarisedManifold n) {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The map `(x, y) ↦ (y, e x - e y)`. -/
def pairDifference (e : P.M → F) (q : P.M × P.M) : P.M × F :=
  (q.2, e q.1 - e q.2)

omit [FiniteDimensional ℝ F] in
/-- It is smooth. -/
theorem contMDiff_pairDifference {e : P.M → F} (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) ∞ e) :
    ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) ∞
      (pairDifference P e) :=
  contMDiff_snd.prodMk ((he.comp contMDiff_fst).sub (he.comp contMDiff_snd))

variable {k : ℕ}

/-- The cut-off pull-back of a form on `M × F`. -/
def cutOffPullback (e : P.M → F) (χ : P.M × P.M → ℝ)
    (ψ : (q : P.M × F) → TangentSpace ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) q [⋀^Fin k]→L[ℝ] ℝ) :
    P.PairForm k := fun q =>
  χ q • Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F))
    (pairDifference P e) ψ q

/-- The form read in nearby coordinates, at positive scales. -/
def nearbyReading (x₀ : P.M) (η : P.PairForm k) (c : NearbyPair n) :
    NearbyPair n [⋀^Fin k]→L[ℝ] ℝ :=
  (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η
    (nearbyPairMap c)).compContinuousLinearMap (fderiv ℝ nearbyPairMap c)

/-- The perturbation of nearby coordinates into the positive scales. -/
def scalesUp (c : NearbyPair n) (ε : ℝ) : NearbyPair n :=
  (c.1, c.2.1 + ε, c.2.2.1 + (ε * (1 + |c.2.2.2.2 0|)) • EuclideanSpace.single 0 1,
    c.2.2.2.1 + ε, c.2.2.2.2)

/-- The coordinates of the pairs in nearby coordinates are smooth. -/
theorem contDiff_nearbyPairMap : ContDiff ℝ ∞ (nearbyPairMap (n := n)) := by
  have hh : ContDiff ℝ ∞ fun c : NearbyPair n =>
      (WithLp.toLp 2 (Fin.cons 0 fun i => c.1 i) : EuclideanSpace ℝ (Fin (n + 1))) := by
    refine contDiff_euclidean.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using contDiff_const
    · have h : ContDiff ℝ ∞ fun c : NearbyPair n => EuclideanSpace.proj (𝕜 := ℝ) j c.1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_fst
      simpa using h
  have ht : ContDiff ℝ ∞ fun c : NearbyPair n => c.2.1 := contDiff_fst.comp contDiff_snd
  have hp : ContDiff ℝ ∞ fun c : NearbyPair n => c.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hr : ContDiff ℝ ∞ fun c : NearbyPair n => c.2.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hw : ContDiff ℝ ∞ fun c : NearbyPair n => c.2.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact (hh.add (ht.smul hp)).prodMk (hh.add (ht.smul (hp.add (hr.smul hw))))

/-- The second point minus the first. -/
theorem nearbyPairMap_sub (c : NearbyPair n) :
    (nearbyPairMap c).1 = (nearbyPairMap c).2 + (c.2.1 * c.2.2.2.1) • -c.2.2.2.2 := by
  simp only [nearbyPairMap]
  module

/-- A point of the domain is eventually moved to positive scales inside the domain. -/
theorem eventually_scalesUp (x₀ : P.M) {c : NearbyPair n} (hc : c ∈ nearbyPairDomain P x₀) :
    Tendsto (scalesUp c) (𝓝[>] (0 : ℝ)) (𝓝[nearbyPairDomain P x₀] c) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (scalesUp c ε).2.1 ∧ 0 < (scalesUp c ε).2.2.2.1 := by
  obtain ⟨ht, hr, hw, hp, hq, -, h1, h2⟩ := hc
  have hcont : Continuous (scalesUp c) := by
    unfold scalesUp
    fun_prop
  have hlim : Tendsto (scalesUp c) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    have := hcont.tendsto 0
    simp only [scalesUp, zero_mul, add_zero, zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hpos : ∀ ε : ℝ, 0 < ε → 0 < (scalesUp c ε).2.1 ∧ 0 < (scalesUp c ε).2.2.2.1 := fun ε hε =>
    ⟨show 0 < c.2.1 + ε by linarith, show 0 < c.2.2.2.1 + ε by linarith⟩
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩, eventually_of_mem self_mem_nhdsWithin hpos⟩
  have hrange : range (𝓡∂ (n + 1)) = {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace (n + 1)
  have hcoord : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ (scalesUp c ε).2.2.1 0 ∧
      0 ≤ ((scalesUp c ε).2.2.1 + (scalesUp c ε).2.2.2.1 • (scalesUp c ε).2.2.2.2) 0 ∧
      (nearbyPairMap (scalesUp c ε)).1 ∈ range (𝓡∂ (n + 1)) ∧
      (nearbyPairMap (scalesUp c ε)).2 ∈ range (𝓡∂ (n + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hp' : 0 ≤ (scalesUp c ε).2.2.1 0 := by
      simp [scalesUp]
      positivity
    have hq' : 0 ≤ ((scalesUp c ε).2.2.1 +
        (scalesUp c ε).2.2.2.1 • (scalesUp c ε).2.2.2.2) 0 := by
      simp [scalesUp] at hq ⊢
      nlinarith [neg_abs_le (c.2.2.2.2 0)]
    refine ⟨hp', hq', ?_, ?_⟩ <;> rw [hrange]
    · show 0 ≤ (_ + (scalesUp c ε).2.1 • (scalesUp c ε).2.2.1) 0
      simpa using mul_nonneg (hpos ε hε).1.le hp'
    · show 0 ≤ (_ + (scalesUp c ε).2.1 •
        ((scalesUp c ε).2.2.1 + (scalesUp c ε).2.2.2.1 • (scalesUp c ε).2.2.2.2)) 0
      simpa [mul_add] using mul_nonneg (hpos ε hε).1.le hq'
  have hn := (contDiff_nearbyPairMap (n := n)).continuous.tendsto c |>.comp hlim
  have hT : ∀ {a : EuclideanSpace ℝ (Fin (n + 1))},
      a ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target →
      (extChartAt (𝓡∂ (n + 1)) x₀).target ∈ 𝓝[range (𝓡∂ (n + 1))] a := fun ha =>
    extChartAt_target_mem_nhdsWithin_of_mem ha
  have t1 : Tendsto (fun ε => (nearbyPairMap (scalesUp c ε)).1) (𝓝[>] 0)
      (𝓝[range (𝓡∂ (n + 1))] (nearbyPairMap c).1) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).comp hn, hcoord.mono fun ε h => h.2.2.1⟩
  have t2 : Tendsto (fun ε => (nearbyPairMap (scalesUp c ε)).2) (𝓝[>] 0)
      (𝓝[range (𝓡∂ (n + 1))] (nearbyPairMap c).2) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).comp hn, hcoord.mono fun ε h => h.2.2.2⟩
  filter_upwards [hcoord, t1.eventually (hT h1), t2.eventually (hT h2),
    eventually_of_mem self_mem_nhdsWithin hpos] with ε hε e1 e2 hp'
  exact ⟨hp'.1.le, hp'.2.le, hw, hε.1, hε.2.1, Or.inr hp'.2, e1, e2⟩

variable {e : P.M → F} (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) ∞ e)
  (hinj : ∀ x, Function.Injective (mvfderiv (𝓡∂ (n + 1)) e x))
  {χ : P.M × P.M → ℝ} (hχ : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ) ∞ χ)
  {ψ : (q : P.M × F) → TangentSpace ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) q [⋀^Fin k]→L[ℝ] ℝ}
  {Ω : Set (P.M × F)}
  (hΩ : ∀ y u, (¬∀ v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) e y v) u = 0) → (y, u) ∈ Ω)
  (hψ : ∀ q ∈ Ω, ContDiffWithinAt ℝ ∞
    (Manifold.formInChartB ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) q ψ)
    (range ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F))) (extChartAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) q q))
  (hO : ∀ q ∈ tsupport χ, q.1 ≠ q.2 → pairDifference P e q ∈ Ω)
  (hpolar : ∀ x₀ : P.M, ∃ Q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F →
      (ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F) [⋀^Fin k]→L[ℝ] ℝ,
    ContDiffOn ℝ ∞ Q {p | p.2.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
      ((extChartAt (𝓡∂ (n + 1)) x₀).symm p.2.1, p.2.2) ∈ Ω} ∧
    ∀ p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F,
      p.2.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target →
      ((extChartAt (𝓡∂ (n + 1)) x₀).symm p.2.1, p.2.2) ∈ Ω → 0 < p.1 →
      Q p = (Manifold.formInChartB ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) (x₀, 0) ψ
        (p.2.1, p.1 • p.2.2)).compContinuousLinearMap
          (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F => (p.2.1, p.1 • p.2.2)) p))

include he hχ hψ hO in
omit [FiniteDimensional ℝ F] in
/-- Off the diagonal the cut-off pull-back is smooth. -/
theorem contDiffOn_formInChartB_cutOffPullback (x₀ : P.M × P.M) :
    ContDiffOn ℝ ∞ (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀
        (cutOffPullback P e χ ψ))
      ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀).target ∩
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀).symm ⁻¹' {x | x.1 ≠ x.2}) := by
  rintro z ⟨hz, hne⟩
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set q := (extChartAt II x₀).symm z with hq
  refine (Manifold.contDiffWithinAt_formInChart x₀ hz ?_).mono
    (inter_subset_left.trans (extChartAt_target_subset_range x₀))
  by_cases hs : q ∈ tsupport χ
  · have h1 := Manifold.contDiffWithinAt_formInChart_pullback (I := II)
      (Eventually.of_forall fun q' => contMDiff_pairDifference P he q') (x := q)
      (hψ _ (hO q hs hne))
    have h2 : ContDiffWithinAt ℝ ∞ (fun z' => χ ((extChartAt II q).symm z')) (range II)
        (extChartAt II q q) := by
      have := (contMDiffAt_iff.1 (hχ q)).2
      simpa [Function.comp_def, chartAt_self_eq] using this
    exact (h2.smul h1).congr (fun z' _ => rfl) rfl
  · have hz0 : ∀ᶠ z' in 𝓝[range II] (extChartAt II q q),
        Manifold.formInChartB II q (cutOffPullback P e χ ψ) z' = 0 := by
      have hsymm : Tendsto (extChartAt II q).symm (𝓝[range II] (extChartAt II q q)) (𝓝 q) := by
        have := (continuousAt_extChartAt_symm (I := II) q).tendsto
        rw [extChartAt_to_inv] at this
        exact this.mono_left nhdsWithin_le_nhds
      filter_upwards [hsymm.eventually (notMem_tsupport_iff_eventuallyEq.1 hs)] with z' hz'
      refine ContinuousAlternatingMap.ext fun v => ?_
      show χ ((extChartAt II q).symm z') * _ = 0
      rw [show χ ((extChartAt II q).symm z') = 0 from hz', zero_mul]
    exact contDiffWithinAt_const.congr_of_eventuallyEq hz0
      (hz0.self_of_nhdsWithin (mem_range_self _))

include he hinj hΩ hpolar hχ hψ hO in
/-- **Smoothness on the blown-up pairs.** -/
theorem isSmoothOnTwoPoints_cutOffPullback :
    IsSmoothOnTwoPoints P (cutOffPullback P e χ ψ) := by
  refine ⟨contDiffOn_formInChartB_cutOffPullback P he hχ hψ hO, fun x₀ => ?_⟩
  set φ := extChartAt (𝓡∂ (n + 1)) x₀ with hφ
  set η := cutOffPullback P e χ ψ with hη
  set D := nearbyPairDomain P x₀ with hD
  set expr : NearbyPair n → NearbyPair n [⋀^Fin k]→L[ℝ] ℝ := nearbyReading P x₀ η with hexpr
  -- near every point of the domain the reading at positive scales extends smoothly
  have hext : ∀ c₀ ∈ D, ∃ U, IsOpen U ∧ c₀ ∈ U ∧
      ∃ L : NearbyPair n → NearbyPair n [⋀^Fin k]→L[ℝ] ℝ, ContDiffOn ℝ ∞ L (U ∩ D) ∧
        ∀ c ∈ U ∩ D, 0 < c.2.1 → 0 < c.2.2.2.1 → L c = expr c := by
    intro c₀ hc₀
    obtain ⟨-, -, hw₀, -, -, -, hm₁, hm₂⟩ := hc₀
    by_cases h0 : c₀.2.1 * c₀.2.2.2.1 = 0
    swap
    · -- at positive scales the pairs are off the diagonal
      have hUo : IsOpen {c : NearbyPair n | c.2.1 * c.2.2.2.1 ≠ 0} :=
        isOpen_ne_fun (by fun_prop) continuous_const
      refine ⟨_, hUo, h0, expr, ?_, fun c _ _ _ => rfl⟩
      have hmaps : MapsTo nearbyPairMap ({c : NearbyPair n | c.2.1 * c.2.2.2.1 ≠ 0} ∩ D)
          ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).target ∩
            (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).symm ⁻¹' {x | x.1 ≠ x.2}) := by
        rintro c ⟨hc, -, -, hw, -, -, -, h1, h2⟩
        rw [extChartAt_prod]
        refine ⟨⟨h1, h2⟩, fun heq => ?_⟩
        have h := congrArg φ (show φ.symm (nearbyPairMap c).1 = φ.symm (nearbyPairMap c).2 from heq)
        rw [φ.right_inv h1, φ.right_inv h2, nearbyPairMap_sub, add_eq_left] at h
        rcases smul_eq_zero.1 h with h | h
        · exact hc h
        · exact hw (neg_eq_zero.1 h)
      exact (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        (((contDiffOn_formInChartB_cutOffPullback P he hχ hψ hO (x₀, x₀)).comp
          contDiff_nearbyPairMap.contDiffOn hmaps).prodMk
          (contDiff_nearbyPairMap.fderiv_right (by simp)).contDiffOn)).congr fun c _ => rfl
    -- at a vanishing scale, the difference of the immersion in polar coordinates
    set a₀ := (nearbyPairMap c₀).2 with ha₀
    have hab₀ : (nearbyPairMap c₀).1 = a₀ := by rw [nearbyPairMap_sub, h0, zero_smul, add_zero]
    have ha₀s : φ.symm a₀ ∈ φ.source := φ.map_target hm₂
    obtain ⟨G, κ, hκ, hGs, hG⟩ := exists_chartExtension he x₀ ha₀s (hinj _)
    obtain ⟨r, hr, hval, hest⟩ := hG (κ / 2) (by positivity)
    rw [show extChartAt (𝓡∂ (n + 1)) x₀ (φ.symm a₀) = a₀ from φ.right_inv hm₂] at hval hest
    obtain ⟨Hq, W, hH, hWo, haW, hHq, hH0⟩ := Hadamard.exists_twoPointQuotient
      (g := fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) => G p.2)
      (a := a₀) (Eventually.of_forall fun p => (hGs.comp contDiff_snd).contDiffAt)
    obtain ⟨Q, hQ, hQeq⟩ := hpolar x₀
    set R : NearbyPair n → ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F := fun c =>
      (c.2.1 * c.2.2.2.1, (nearbyPairMap c).2,
        Hq ((nearbyPairMap c).2, c.2.1 * c.2.2.2.1, -c.2.2.2.2)) with hR
    have hRs : ContDiff ℝ ∞ R := by
      have hρ : ContDiff ℝ ∞ fun c : NearbyPair n => c.2.1 * c.2.2.2.1 :=
        (contDiff_fst.comp contDiff_snd).mul
          (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
      have hb : ContDiff ℝ ∞ fun c : NearbyPair n => (nearbyPairMap c).2 :=
        contDiff_snd.comp contDiff_nearbyPairMap
      exact hρ.prodMk (hb.prodMk (hH.comp (hb.prodMk (hρ.prodMk
        (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).neg))))
    set U : Set (NearbyPair n) := {c | (nearbyPairMap c).1 ∈ Metric.ball a₀ r} ∩
      {c | (nearbyPairMap c).2 ∈ Metric.ball a₀ r} ∩
      {c | ((nearbyPairMap c).2, (nearbyPairMap c).2) ∈ W} ∩
      {c | ((nearbyPairMap c).2, (nearbyPairMap c).1) ∈ W} with hU
    have hnc := (contDiff_nearbyPairMap (n := n)).continuous
    have hUo : IsOpen U :=
      (((Metric.isOpen_ball.preimage (continuous_fst.comp hnc)).inter
        (Metric.isOpen_ball.preimage (continuous_snd.comp hnc))).inter
        (hWo.preimage ((continuous_snd.comp hnc).prodMk (continuous_snd.comp hnc)))).inter
        (hWo.preimage ((continuous_snd.comp hnc).prodMk (continuous_fst.comp hnc)))
    have hc₀U : c₀ ∈ U := by
      refine ⟨⟨⟨?_, Metric.mem_ball_self hr⟩, haW⟩, ?_⟩
      · rw [mem_ofPred_eq, hab₀]
        exact Metric.mem_ball_self hr
      · rw [mem_ofPred_eq, hab₀]
        exact haW
    have hquot : ∀ c ∈ U, (c.2.1 * c.2.2.2.1) • (R c).2.2 =
        G (nearbyPairMap c).1 - G (nearbyPairMap c).2 := fun c hc => by
      have h := hHq (nearbyPairMap c).2 (c.2.1 * c.2.2.2.1) (-c.2.2.2.2) hc.1.2
        (by rw [← nearbyPairMap_sub]; exact hc.2)
      rwa [← nearbyPairMap_sub] at h
    -- the polar coordinates stay in the domain of the polar extension
    have hRΩ : ∀ c ∈ U ∩ D, (R c).2.1 ∈ φ.target ∧ (φ.symm (R c).2.1, (R c).2.2) ∈ Ω := by
      rintro c ⟨hc, -, -, hw, -, -, -, h1, h2⟩
      refine ⟨h2, hΩ _ _ fun horth => hw ?_⟩
      have hv := hval _ ⟨hc.1.1.2, extChartAt_target_subset_range x₀ h2⟩
      obtain ⟨hlow, hdiff⟩ := hest _ hc.1.1.2
      have horth' : ∀ v, inner ℝ (fderiv ℝ G (nearbyPairMap c).2 v) (R c).2.2 = 0 := fun v => by
        rw [hv.2.2 v]
        exact horth _
      by_cases hρ : c.2.1 * c.2.2.2.1 = 0
      · have h := hH0 (nearbyPairMap c).2 (-c.2.2.2.2) hc.1.2
        have h' : (R c).2.2 = fderiv ℝ G (nearbyPairMap c).2 (-c.2.2.2.2) := by
          simp only [hR, hρ]
          exact h
        have h0' := horth' (-c.2.2.2.2)
        rw [h', inner_self_eq_zero] at h0'
        have h3 := hlow (-c.2.2.2.2)
        rw [h0', norm_zero, norm_neg] at h3
        exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h3 hκ)
      · have hd := hdiff _ hc.1.1.1
        rw [← hquot c hc] at hd
        have h := eq_zero_of_orthogonal _ hlow (η := κ / 2) (by linarith) hd fun v => by
          rw [inner_smul_right, horth' v, mul_zero]
        rw [nearbyPairMap_sub, add_sub_cancel_left, smul_eq_zero, neg_eq_zero] at h
        exact h.resolve_left hρ
    refine ⟨U, hUo, hc₀U, fun c => (χ (φ.symm (nearbyPairMap c).1, φ.symm (nearbyPairMap c).2)) •
      (Q (R c)).compContinuousLinearMap (fderiv ℝ R c), ?_, ?_⟩
    · have h0 : ContDiffOn ℝ ∞ (fun c => (Q (R c)).compContinuousLinearMap (fderiv ℝ R c))
          (U ∩ D) :=
        (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
          ((hQ.comp hRs.contDiffOn hRΩ).prodMk
            (hRs.fderiv_right (by simp)).contDiffOn)).congr fun c _ => rfl
      refine ContDiffOn.smul (f := fun c : NearbyPair n =>
        χ (φ.symm (nearbyPairMap c).1, φ.symm (nearbyPairMap c).2)) ?_ h0
      have h1 : ContDiffOn ℝ ∞ (fun z => χ ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (x₀, x₀)).symm z))
          (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).target := by
        refine ContMDiffOn.contDiffOn ?_
        exact hχ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (x₀, x₀))
      refine (h1.comp contDiff_nearbyPairMap.contDiffOn fun c hc => ?_).congr fun c _ => ?_
      · rw [extChartAt_prod]
        exact ⟨hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2⟩
      · rw [extChartAt_prod]
        rfl
    · rintro c ⟨hc, hcD⟩ ht hr'
      have hcD' := hcD
      obtain ⟨-, -, -, -, -, -, h1, h2⟩ := hcD'
      set ab := nearbyPairMap c with hab
      have hρ : 0 < c.2.1 * c.2.2.2.1 := mul_pos ht hr'
      have hab' : ab ∈ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).target := by
        rw [extChartAt_prod]
        exact ⟨h1, h2⟩
      have hsymm : (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).symm ab =
          (φ.symm ab.1, φ.symm ab.2) := by
        rw [extChartAt_prod]
        rfl
      set G' : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin (n + 1)) × F := fun p => (p.2, G p.1 - G p.2) with hG'
      have hG's : ContDiff ℝ ∞ G' :=
        contDiff_snd.prodMk ((hGs.comp contDiff_fst).sub (hGs.comp contDiff_snd))
      -- the map in charts is the extension
      set J : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin (n + 1)) × F :=
        extChartAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) (x₀, (0 : F)) ∘ pairDifference P e ∘
          (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).symm with hJ
      have hJev : J =ᶠ[𝓝[range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))] ab] G' := by
        have hN : ∀ᶠ z in 𝓝[range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))] ab,
            z.1 ∈ Metric.ball a₀ r ∧ z.2 ∈ Metric.ball a₀ r :=
          eventually_of_mem (mem_nhdsWithin_of_mem_nhds
            ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hc.1.1.1, hc.1.1.2⟩))
            fun _ h => h
        filter_upwards [hN, self_mem_nhdsWithin] with z hz hzr
        rw [ModelWithCorners.range_prod] at hzr
        have hv1 := hval _ ⟨hz.1, hzr.1⟩
        have hv2 := hval _ ⟨hz.2, hzr.2⟩
        simp only [hJ, hG', Function.comp_apply, PartialEquiv.prod_coe, extChartAt_prod,
          extChartAt_self_apply, pairDifference]
        rw [hv1.2.1, hv2.2.1]
        exact Prod.ext (φ.right_inv hv2.1) rfl
      have habr : ab ∈ range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) :=
        extChartAt_target_subset_range _ hab'
      have hfz : pairDifference P e
          ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).symm ab) ∈
          (extChartAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) (x₀, (0 : F))).source := by
        rw [hsymm, extChartAt_prod]
        exact ⟨φ.map_target h2, by simp [chartAt_self_eq]⟩
      have hread := formInChartB_pullback_apply_eq (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (I' := (𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) (y₀ := (x₀, (0 : F))) hab' hfz
        ((contMDiff_pairDifference P he _).mdifferentiableAt (by simp)) ψ
      rw [hJev.fderivWithin_eq_of_mem habr,
        ((hG's.differentiable (by simp)) ab).fderivWithin
          (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).uniqueDiffOn ab habr),
        show (extChartAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) (x₀, (0 : F)) ∘ pairDifference P e ∘
          (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).symm) ab =
          G' ab from hJev.self_of_nhdsWithin habr] at hread
      -- the extension in nearby coordinates is the polar map after `R`
      set Pol : ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F → EuclideanSpace ℝ (Fin (n + 1)) × F :=
        fun p => (p.2.1, p.1 • p.2.2) with hPol
      have hcomp : G' ∘ nearbyPairMap =ᶠ[𝓝 c] Pol ∘ R :=
        eventually_of_mem (hUo.mem_nhds hc) fun d hd =>
          Prod.ext rfl (hquot d hd).symm
      have hder := hcomp.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp _ (hG's.differentiable (by simp) _)
          (contDiff_nearbyPairMap.differentiable (by simp) c),
        fderiv_comp _ ((show ContDiff ℝ ∞ Pol from (contDiff_fst.comp contDiff_snd).prodMk
            (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))).differentiable (by simp) _)
          (hRs.differentiable (by simp) c)] at hder
      have hval' := hcomp.self_of_nhds
      obtain ⟨hR1, hR2⟩ := hRΩ c ⟨hc, hcD⟩
      refine ContinuousAlternatingMap.ext fun v => ?_
      show χ (φ.symm ab.1, φ.symm ab.2) * (Q (R c)) (fderiv ℝ R c ∘ v) = expr c v
      rw [hQeq (R c) hR1 hR2 hρ]
      show _ = (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η ab)
        (fderiv ℝ nearbyPairMap c ∘ v)
      have hη' : ∀ w,
          (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η ab) w =
          χ (φ.symm ab.1, φ.symm ab.2) *
            (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)
              (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
                ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) (pairDifference P e) ψ) ab) w := fun w => by
        rw [← hsymm]
        rfl
      rw [hη', hread]
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      rw [show ((R c).2.1, (R c).1 • (R c).2.2) = G' ab from hval'.symm]
      congr 2
      funext i
      exact (DFunLike.congr_fun hder (v i)).symm
  refine ⟨fun c => limUnder (𝓝[>] (0 : ℝ)) fun ε => expr (scalesUp c ε), ?_, ?_⟩
  · intro c₀ hc₀
    obtain ⟨U, hUo, hcU, L, hL, hLeq⟩ := hext c₀ hc₀
    have hlim : ∀ c ∈ U ∩ D, limUnder (𝓝[>] (0 : ℝ)) (fun ε => expr (scalesUp c ε)) = L c := by
      intro c hc
      obtain ⟨hT, hpos⟩ := eventually_scalesUp P x₀ hc.2
      have hUev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), scalesUp c ε ∈ U ∩ D :=
        hT.eventually (inter_mem (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hc.1))
          self_mem_nhdsWithin)
      have hLc : Tendsto (fun ε => L (scalesUp c ε)) (𝓝[>] 0) (𝓝 (L c)) :=
        (hL.continuousOn c hc).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hT.mono_right nhdsWithin_le_nhds, hUev⟩)
      refine (hLc.congr' ?_).limUnder_eq
      filter_upwards [hUev, hpos] with ε hε hε'
      exact hLeq _ hε hε'.1 hε'.2
    exact ((hL.congr hlim) c₀ ⟨hcU, hc₀⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hcU)) self_mem_nhdsWithin)
  · intro c hc ht hr'
    obtain ⟨U, hUo, hcU, L, hL, hLeq⟩ := hext c hc
    obtain ⟨hT, hpos⟩ := eventually_scalesUp P x₀ hc
    have hUev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), scalesUp c ε ∈ U ∩ D :=
      hT.eventually (inter_mem (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hcU)) self_mem_nhdsWithin)
    have hLc : Tendsto (fun ε => L (scalesUp c ε)) (𝓝[>] 0) (𝓝 (L c)) :=
      (hL.continuousOn c ⟨hcU, hc⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hT.mono_right nhdsWithin_le_nhds, hUev⟩)
    refine ((hLc.congr' ?_).limUnder_eq).trans (hLeq c ⟨hcU, hc⟩ ht hr')
    filter_upwards [hUev, hpos] with ε hε hε'
    exact hLeq _ hε hε'.1 hε'.2

end BVBFV
