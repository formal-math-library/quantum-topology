/-
Gauge fixings of abelian BF theory on the unit interval.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.Interval
import Canon.Lemmas.Manifold.IntervalPairs

/-!
# Gauge fixings on the unit interval

The propagators of the interval: `H (x - y)` for the mixed polarisation with `0` in the
`A`-representation and `H (x - y) - x` for two `A`-ends; `BVBFV.IntervalModel.gauge` treats two
`B`-ends.

## Main definitions

* `BVBFV.IntervalPropagator.mixedGauge`, `BVBFV.IntervalPropagator.gaugeA`.

## Main results

* `BVBFV.IntervalPropagator.isPropagator_kernel`: the criterion.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.IntervalPropagator

open Manifold IntervalForms IntervalModel

/-- The polarisation with the left end in the `A`-representation. -/
def leftEnd : Set Ends :=
  range Sum.inl

/-- The kernel `H (x - y) + a x + b y + c`. -/
def kernel (s : Set Ends) (a b c : ℝ) : (interval s).PairForm 0 :=
  pairFun (stepAffine a b c)

/-- The value of a preferred chart of the segment is affine in the parameter. -/
theorem exists_chart_affine (x₀ : unitInterval) :
    ∃ δ β : ℝ, δ * δ = 1 ∧ ((x₀ : ℝ) < 1 → δ = 1 ∧ β = 0) ∧
      ∀ u ∈ (extChartAt (𝓡∂ 1) x₀).target,
        (((extChartAt (𝓡∂ 1) x₀).symm u : unitInterval) : ℝ) = β + δ * u 0 := by
  by_cases h : (x₀ : ℝ) < 1
  · refine ⟨1, 0, by norm_num, fun _ => ⟨rfl, rfl⟩, fun u hu => ?_⟩
    have h1 := (extChartAt (𝓡∂ 1) x₀).right_inv hu
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h1
    simp [extChartAt, Icc_chartedSpaceChartAt_of_le_top h, IccLeftChart] at h2 ⊢
    linarith
  · refine ⟨-1, 1, by norm_num, fun h' => absurd h' h, fun u hu => ?_⟩
    have h1 := (extChartAt (𝓡∂ 1) x₀).right_inv hu
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h1
    simp [extChartAt, Icc_chartedSpaceChartAt_of_top_le (not_lt.1 h), IccRightChart] at h2 ⊢
    linarith

/-- The first point of a nearby pair. -/
theorem nearbyPairMap_fst (c : NearbyPair 0) :
    (nearbyPairMap c).1 0 = c.2.1 * c.2.2.1 0 := by
  simp [nearbyPairMap]

/-- The second point of a nearby pair. -/
theorem nearbyPairMap_snd (c : NearbyPair 0) :
    (nearbyPairMap c).2 0 = c.2.1 * (c.2.2.1 0 + c.2.2.2.1 * c.2.2.2.2 0) := by
  simp [nearbyPairMap]
  ring

/-- **The kernels are smooth on the blown-up space of pairs.** -/
theorem isSmoothOnTwoPoints_kernel (s : Set Ends) (a b c : ℝ) :
    IsSmoothOnTwoPoints (interval s) (kernel s a b c) := by
  refine ⟨fun x₀ => contDiffOn_formInChart_pairFun
    (fun _ hx => contMDiffAt_stepAffine a b c hx) x₀, fun x₀ => ?_⟩
  obtain ⟨δ, β, hδ, -, hval⟩ := exists_chart_affine x₀
  set g : NearbyPair 0 → ℝ := fun d => (if δ * d.2.2.2.2 0 < 0 then 1 else 0) +
    (a * (β + δ * (d.2.1 * d.2.2.1 0)) +
      b * (β + δ * (d.2.1 * (d.2.2.1 0 + d.2.2.2.1 * d.2.2.2.2 0))) + c) with hg
  refine ⟨fun d => ContinuousAlternatingMap.constOfIsEmpty ℝ (NearbyPair 0) (Fin 0) (g d),
    ?_, ?_⟩
  · refine (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (NearbyPair 0) ℝ
      (Fin 0)).contDiff.comp_contDiffOn (ContDiffOn.add ?_ ?_)
    · intro d hd
      have hw : d.2.2.2.2 0 ≠ 0 := fun h0 => hd.2.2.1 (PiLp.ext fun i => by
        rw [Subsingleton.elim (α := Fin 1) i 0]
        exact h0)
      have hne : δ * d.2.2.2.2 0 ≠ 0 :=
        mul_ne_zero (fun h => by rw [h] at hδ; norm_num at hδ) hw
      have hcont : Continuous fun e : NearbyPair 0 => δ * e.2.2.2.2 0 :=
        continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
      refine (contDiffWithinAt_const (c := if δ * d.2.2.2.2 0 < 0 then (1 : ℝ) else 0))
        |>.congr_of_eventuallyEq ?_ rfl
      refine nhdsWithin_le_nhds ?_
      rcases lt_or_gt_of_ne hne with h | h
      · filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds h] with e he
        rw [if_pos he, if_pos h]
      · filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds h] with e he
        rw [if_neg (not_lt.2 he.le), if_neg (not_lt.2 h.le)]
    · have ht : ContDiff ℝ ∞ fun d : NearbyPair 0 => d.2.1 := contDiff_fst.comp contDiff_snd
      have hp : ContDiff ℝ ∞ fun d : NearbyPair 0 => d.2.2.1 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp
          (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
      have hr : ContDiff ℝ ∞ fun d : NearbyPair 0 => d.2.2.2.1 :=
        contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
      have hw : ContDiff ℝ ∞ fun d : NearbyPair 0 => d.2.2.2.2 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp
          (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
      exact (((contDiff_const.mul (contDiff_const.add (contDiff_const.mul (ht.mul hp)))).add
        (contDiff_const.mul (contDiff_const.add (contDiff_const.mul
          (ht.mul (hp.add (hr.mul hw))))))).add contDiff_const).contDiffOn
  · intro d hd ht hr
    obtain ⟨-, -, -, -, -, -, h1, h2⟩ := hd
    ext v
    show g d = stepAffine a b c
      ((extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) ((x₀ : unitInterval), (x₀ : unitInterval))).symm
        (nearbyPairMap d))
    rw [extChartAt_prod]
    show g d = stepAffine a b c ((extChartAt (𝓡∂ 1) (x₀ : unitInterval)).symm (nearbyPairMap d).1,
      (extChartAt (𝓡∂ 1) (x₀ : unitInterval)).symm (nearbyPairMap d).2)
    have key : ∀ (z : unitInterval × unitInterval) (A B : ℝ), (z.1 : ℝ) = A → (z.2 : ℝ) = B →
        stepAffine a b c z = (if B < A then 1 else 0) + (a * A + b * B + c) := by
      rintro z A B rfl rfl
      rfl
    refine Eq.trans ?_ (key _ _ _ (hval _ h1) (hval _ h2)).symm
    rw [nearbyPairMap_fst, nearbyPairMap_snd, hg]
    have hpos : 0 < d.2.1 * d.2.2.2.1 := mul_pos ht hr
    have hiff : β + δ * (d.2.1 * (d.2.2.1 0 + d.2.2.2.1 * d.2.2.2.2 0)) <
        β + δ * (d.2.1 * d.2.2.1 0) ↔ δ * d.2.2.2.2 0 < 0 := by
      constructor
      · intro h
        by_contra h'
        nlinarith [mul_nonneg hpos.le (not_lt.1 h')]
      · intro h
        nlinarith [mul_neg_of_pos_of_neg hpos h]
    simp only [hiff]

/-- An interior point of the interval is neither end. -/
theorem pos_and_lt_one_of_isInteriorPoint {s : Set Ends} {y : (interval s).M}
    (hy : (𝓡∂ (0 + 1)).IsInteriorPoint y) :
    0 < ((show unitInterval from y) : ℝ) ∧ ((show unitInterval from y) : ℝ) < 1 := by
  obtain ⟨-, -, hrange, -, -⟩ := (interval s).isBoundary
  have hne : ∀ z, (interval s).incl z ≠ y := fun z hz =>
    ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hy)
      (show y ∈ (𝓡∂ (0 + 1)).boundary (interval s).M from hrange ▸ ⟨z, hz⟩)
  constructor
  · exact lt_of_le_of_ne (show unitInterval from y).2.1 fun h =>
      hne (Sum.inl 0) (show endMap (Sum.inl 0) = (show unitInterval from y) from Subtype.ext h)
  · exact lt_of_le_of_ne (show unitInterval from y).2.2 fun h =>
      hne (Sum.inr 0) (show endMap (Sum.inr 0) = (show unitInterval from y) from Subtype.ext h.symm)

/-- At an interior point the chart agrees with the orientation. -/
theorem chartSign_eq_one {s : Set Ends} {y : (interval s).M}
    (hy : (𝓡∂ (0 + 1)).IsInteriorPoint y) : chartSign (interval s) y = 1 := by
  have h : (Manifold.Orientation.icc (0 : ℝ) 1).toFun (show unitInterval from y) =
      Manifold.Orientation.line := if_pos (pos_and_lt_one_of_isInteriorPoint hy).2
  exact (congrArg (fun o => Manifold.frameSign o _) h).trans frameSign_line

/-- Points near an interior one along the line. -/
theorem eventually_spherePair {s : Set Ends} {y : (interval s).M}
    (hy : (𝓡∂ (0 + 1)).IsInteriorPoint y)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ((show unitInterval from (spherePair (interval s) y r u).1) : ℝ) =
      ((show unitInterval from y) : ℝ) + r * (u : EuclideanSpace ℝ (Fin (0 + 1))) 0 := by
  set z : unitInterval := y
  set e := extChartAt (𝓡∂ 1) z
  obtain ⟨δ, β, -, hone, hval⟩ := exists_chart_affine z
  obtain ⟨rfl, rfl⟩ := hone (pos_and_lt_one_of_isInteriorPoint hy).2
  have hnhds : e.target ∈ 𝓝 (e z) := by
    have hy' : (𝓡∂ 1).IsInteriorPoint z := hy
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hy')]
    exact extChartAt_target_mem_nhdsWithin z
  have htend : Tendsto (fun r : ℝ => e z + r • (u : EuclideanSpace ℝ (Fin 1))) (𝓝 0) (𝓝 (e z)) := by
    have hc : Continuous fun r : ℝ => e z + r • (u : EuclideanSpace ℝ (Fin 1)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hc.tendsto (0 : ℝ)
  filter_upwards [nhdsWithin_le_nhds (htend.eventually hnhds)] with r hr
  have h0 := hval (e z) (mem_extChartAt_target z)
  rw [(extChartAt (𝓡∂ 1) z).left_inv (mem_extChartAt_source z), zero_add, one_mul] at h0
  refine (hval _ hr).trans ?_
  show 0 + 1 * (e z 0 + r * (u : EuclideanSpace ℝ (Fin (0 + 1))) 0) = _
  rw [zero_add, one_mul, ← h0]

/-- **The criterion for a kernel to be a propagator.** -/
theorem isPropagator_kernel {s : Set Ends} (a b c : ℝ)
    (repA : ∀ p, (interval s).cohomologyA p →ₗ[ℝ] (interval s).closedA p)
    (repB : ∀ p, (interval s).cohomologyB p →ₗ[ℝ] (interval s).closedB p)
    (hA : ∀ z ∈ s, ∀ y, endMap z ≠ y → stepAffine a b c (endMap z, y) = 0)
    (hB : ∀ z ∉ s, ∀ x, x ≠ endMap z → stepAffine a b c (x, endMap z) = 0)
    (hdual : ∃ (r : Fin (0 + 2) → ℕ)
      (eA : ∀ p : Fin (0 + 2), Basis (Fin (r p)) ℝ ((interval s).cohomologyA p))
      (eB : ∀ p : Fin (0 + 2), Basis (Fin (r p)) ℝ ((interval s).cohomologyB (0 + 1 - p))),
      (∀ p i j, (interval s).wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 =
        if i = j then 1 else 0) ∧
      ∀ (x : (interval s).M × (interval s).M) (w : Fin 1 → _), x.1 ≠ x.2 →
        a * dt x.1 ![(w 0).1] + b * dt x.2 ![(w 0).2] =
          ∑ p : Fin (0 + 2), (-1) ^ (0 + (0 + 1) * (p : ℕ)) * ∑ i,
            crossValue ((repA _ (eA p i)).1.1 x.1) ((repB _ (eB p i)).1.1 x.2) w) :
    IsPropagator (interval s) repA repB (kernel s a b c) := by
  obtain ⟨r, eA, eB, hd, hsum⟩ := hdual
  refine ⟨isSmoothOnTwoPoints_kernel s a b c, fun z hz y hy _ _ => hA z hz y hy,
    fun z hz x hx _ _ => hB z hz x hx, ⟨r, eA, eB, hd, fun x hx w => ?_⟩, fun y hy => ?_⟩
  · exact (extDeriv_pairFun_stepAffine a b c hx w).trans (hsum x w hx)
  · have hval : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 + 2 * a * r = chartSign (interval s) y *
        Manifold.integral (𝓡 0) (Manifold.sphereOrientation 0)
          (Manifold.pullback (𝓡 0) ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) (spherePair (interval s) y r)
            (kernel s a b c)) := by
      filter_upwards [eventually_spherePair hy northPoint, eventually_spherePair hy southPoint,
        self_mem_nhdsWithin] with r hn hs hr
      rw [chartSign_eq_one hy, one_mul, integral_sphereZero]
      show _ = stepAffine a b c (spherePair (interval s) y r northPoint) -
        stepAffine a b c (spherePair (interval s) y r southPoint)
      have hr0 : (0 : ℝ) < r := hr
      simp only [northPoint, southPoint, PiLp.single_eq_same, PiLp.neg_apply, mul_one,
        mul_neg] at hn hs
      unfold stepAffine
      show _ = (if ((show unitInterval from y) : ℝ) < _ then (1 : ℝ) else 0) + _ -
        ((if ((show unitInterval from y) : ℝ) < _ then (1 : ℝ) else 0) + _)
      rw [show ((show unitInterval from (spherePair (interval s) y r northPoint).1) : ℝ) = _ from
        hn, show ((show unitInterval from (spherePair (interval s) y r southPoint).1) : ℝ) = _
        from hs]
      rw [if_pos (by linarith), if_neg (by linarith)]
      show _ = 1 + (a * _ + b * ((show unitInterval from y) : ℝ) + c) -
        (0 + (a * _ + b * ((show unitInterval from y) : ℝ) + c))
      ring
    refine Tendsto.congr' hval (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    have hc : Continuous fun r : ℝ => 1 + 2 * a * r :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa using hc.tendsto (0 : ℝ)

/-- A linear section of the class map on a line of classes. -/
def lineRep {s : Set Ends} {q : ℕ} (z : LinearMap.ker (relativeExtDerivLinear (𝓡∂ 1)
      unitInterval (𝓡 0) ends s q))
    (hz : Function.Bijective fun c : ℝ =>
      c • relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) q z) :
    relativeDeRhamCohomology (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) q →ₗ[ℝ]
      LinearMap.ker (relativeExtDerivLinear (𝓡∂ 1) unitInterval (𝓡 0) ends s q) :=
  LinearMap.toSpanSingleton ℝ _ z ∘ₗ (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ℝ _ (relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) q z))
    hz).symm.toLinearMap

/-- It is a section. -/
theorem class_lineRep {s : Set Ends} {q : ℕ} (z : LinearMap.ker (relativeExtDerivLinear (𝓡∂ 1)
      unitInterval (𝓡 0) ends s q))
    (hz : Function.Bijective fun c : ℝ =>
      c • relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) q z)
    (x : relativeDeRhamCohomology (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) q) :
    relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) q (lineRep z hz x) = x := by
  set e := LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ℝ _
      (relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) q z)) hz
  show relativeClass _ _ _ _ _ _ (e.symm x • z) = x
  rw [map_smul]
  exact e.apply_symm_apply x

/-- The basis of a line of classes. -/
def lineBasis {s : Set Ends} {q : ℕ} (z : LinearMap.ker (relativeExtDerivLinear (𝓡∂ 1)
      unitInterval (𝓡 0) ends s q))
    (hz : Function.Bijective fun c : ℝ =>
      c • relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) q z) :
    Basis (Fin 1) ℝ (relativeDeRhamCohomology (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) q) :=
  (Basis.singleton (Fin 1) ℝ).map (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ℝ _
      (relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) q z)) hz)

/-- The representative of the basis vector. -/
theorem lineRep_lineBasis {s : Set Ends} {q : ℕ} (z : LinearMap.ker (relativeExtDerivLinear (𝓡∂ 1)
      unitInterval (𝓡 0) ends s q))
    (hz : Function.Bijective fun c : ℝ =>
      c • relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) q z) (i : Fin 1) :
    lineRep z hz (lineBasis z hz i) = z := by
  set e := LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ℝ _
      (relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) q z)) hz
  show e.symm ((Basis.singleton (Fin 1) ℝ).map e i) • z = z
  rw [Basis.map_apply, LinearEquiv.symm_apply_apply, Basis.singleton_apply, one_smul]

/-- The vanishing cohomology relative to the left end. -/
theorem subsingleton_left (k : ℕ) :
    Subsingleton ((interval leftEnd).cohomologyA k) ∧
      Subsingleton ((interval leftEnd).cohomologyB k) := by
  have h0 : (leftEnd).Nonempty := ⟨Sum.inl 0, 0, rfl⟩
  have h1 : leftEnd ≠ univ := fun h => by
    obtain ⟨x, hx⟩ := (h ▸ mem_univ (Sum.inr 0) : Sum.inr 0 ∈ leftEnd)
    exact Sum.inl_ne_inr hx
  have h2 : (leftEndᶜ).Nonempty := nonempty_compl.2 h1
  have h3 : leftEndᶜ ≠ univ := fun h => h0.ne_empty (compl_univ_iff.1 h)
  rcases k with _ | _ | k
  · exact ⟨subsingleton_cohomology_zero h0, subsingleton_cohomology_zero h2⟩
  · exact ⟨subsingleton_cohomology_one h1, subsingleton_cohomology_one h3⟩
  · exact ⟨subsingleton_cohomology_of_two_le (Nat.le_add_left 2 k),
      subsingleton_cohomology_of_two_le (Nat.le_add_left 2 k)⟩

/-- The integral of the product of the constant one and a one-form. -/
theorem wedgeIntegral_ofFun_one (s : Set Ends)
    (θ : (x : (interval s).M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (0 + 1)]→L[ℝ] ℝ) :
    (interval s).wedgeIntegral (ofFun fun _ => (1 : ℝ)) θ =
      Manifold.integral (𝓡∂ (0 + 1)) (interval s).orientation θ :=
  (LocalCohomology.pairing_degree_zero (by rw [finrank_euclideanSpace_fin])
    fun _ => Or.inl rfl).trans (one_mul _)

/-- The gauge fixing of the mixed polarisation: the propagator `H (x - y)`. -/
def mixedGauge : GaugeFixing (interval leftEnd) where
  repA _ := 0
  classA_repA p x := by
    have := (subsingleton_left p).1
    exact Subsingleton.elim _ _
  repB _ := 0
  classB_repB p x := by
    have := (subsingleton_left p).2
    exact Subsingleton.elim _ _
  propagator := kernel leftEnd 0 0 0
  isPropagator := by
    refine isPropagator_kernel 0 0 0 _ _ (fun z hz y _ => ?_) (fun z hz x _ => ?_) ?_
    · obtain ⟨z, rfl⟩ := hz
      simp [stepAffine, endMap, not_lt.2 (show (0 : ℝ) ≤ (y : ℝ) from y.2.1)]
    · rcases z with z | z
      · exact absurd ⟨z, rfl⟩ hz
      · simp [stepAffine, endMap, not_lt.2 (show (x : ℝ) ≤ 1 from x.2.2)]
    · have hA := fun p : Fin (0 + 2) => (subsingleton_left (p : ℕ)).1
      have hB := fun p : Fin (0 + 2) => (subsingleton_left (0 + 1 - (p : ℕ))).2
      refine ⟨fun _ => 0, fun p => Basis.empty _, fun p => Basis.empty _,
        fun p i => i.elim0, fun x w _ => ?_⟩
      simp

/-- The condition that two `A`-ends leave the class of `dt`. -/
theorem bijective_classDt_univ :
    Function.Bijective fun c : ℝ =>
      c • relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part univ) 1 (closedDt univ) :=
  bijective_smul_classDt rfl

/-- The condition that two `A`-ends leave the class of the constant one. -/
theorem bijective_classOne_compl :
    Function.Bijective fun c : ℝ => c • relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap
      (part ((univ : Set Ends)ᶜ)) 0 (closedOne compl_univ) :=
  bijective_smul_classOne compl_univ

/-- The gauge fixing of two `A`-ends: the propagator `H (x - y) - x`. -/
def gaugeA : GaugeFixing (interval univ) where
  repA
    | 0 => 0
    | 1 => lineRep _ bijective_classDt_univ
    | _ + 2 => 0
  classA_repA
    | 0, x => @Subsingleton.elim _ (subsingleton_cohomology_zero univ_nonempty) _ _
    | 1, x => class_lineRep _ bijective_classDt_univ x
    | k + 2, x =>
      @Subsingleton.elim _ (subsingleton_cohomology_of_two_le (Nat.le_add_left 2 k)) _ _
  repB
    | 0 => lineRep _ bijective_classOne_compl
    | _ + 1 => 0
  classB_repB
    | 0, x => class_lineRep _ bijective_classOne_compl x
    | 1, x => @Subsingleton.elim _
        (subsingleton_cohomology_one (compl_ne_univ.2 (univ_nonempty (α := Ends)))) _ _
    | k + 2, x =>
      @Subsingleton.elim _ (subsingleton_cohomology_of_two_le (Nat.le_add_left 2 k)) _ _
  propagator := kernel univ (-1) 0 0
  isPropagator := by
    refine isPropagator_kernel (-1) 0 0 _ _ (fun z _ y hy => ?_) (fun z hz => absurd trivial hz) ?_
    · rcases z with z | z
      · simp [stepAffine, endMap, not_lt.2 (show (0 : ℝ) ≤ (y : ℝ) from y.2.1)]
      · have h1 : (y : ℝ) < 1 := lt_of_le_of_ne y.2.2 fun h => hy (Subtype.ext h.symm)
        simp [stepAffine, endMap, h1]
    · have hsA : Subsingleton ((interval univ).cohomologyA 0) :=
        subsingleton_cohomology_zero univ_nonempty
      have hsB : Subsingleton ((interval univ).cohomologyB 1) :=
        subsingleton_cohomology_one (compl_ne_univ.2 (univ_nonempty (α := Ends)))
      refine ⟨![0, 1], fun p => match p with
          | ⟨0, _⟩ => (have := hsA; (Basis.empty _ : Basis (Fin 0) ℝ ((interval univ).cohomologyA 0)))
          | ⟨1, _⟩ => lineBasis _ bijective_classDt_univ,
        fun p => match p with
          | ⟨0, _⟩ => (have := hsB; (Basis.empty _ : Basis (Fin 0) ℝ ((interval univ).cohomologyB 1)))
          | ⟨1, _⟩ => lineBasis _ bijective_classOne_compl, ?_, fun x w _ => ?_⟩
      · refine fun p => match p with
          | ⟨0, _⟩ => fun i => i.elim0
          | ⟨1, _⟩ => fun i j => ?_
        refine Eq.trans ?_ (if_pos (@Subsingleton.elim (Fin 1) _ i j)).symm
        show (interval univ).wedgeIntegral
          (lineRep _ bijective_classOne_compl (lineBasis _ bijective_classOne_compl i)).1.1
          (lineRep _ bijective_classDt_univ (lineBasis _ bijective_classDt_univ j)).1.1 = 1
        refine Eq.trans (congrArg₂ (fun u v => (interval univ).wedgeIntegral u v)
          (congrArg (fun u => u.1.1) (lineRep_lineBasis _ bijective_classOne_compl i))
          (congrArg (fun u => u.1.1) (lineRep_lineBasis _ bijective_classDt_univ j))) ?_
        exact (wedgeIntegral_ofFun_one univ dt).trans integral_dt
      · rw [Fin.sum_univ_two]
        show _ = (-1 : ℝ) ^ 0 * ∑ i : Fin 0, _ + (-1) ^ 1 * ∑ i : Fin 1, crossValue
          ((lineRep _ bijective_classDt_univ (lineBasis _ bijective_classDt_univ i)).1.1 x.1)
          ((lineRep _ bijective_classOne_compl (lineBasis _ bijective_classOne_compl i)).1.1 x.2) w
        simp only [Fin.sum_univ_zero, Fin.sum_univ_one, lineRep_lineBasis, mul_zero, zero_add,
          pow_one, zero_mul, add_zero]
        refine congrArg (-1 * ·) (Eq.symm ?_)
        refine (wedgeValue_one_zero _ _ w).trans ((mul_one _).trans ?_)
        exact congrArg (dt x.1) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)

end BVBFV.IntervalPropagator

end
