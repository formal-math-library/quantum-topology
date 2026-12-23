/-
Derivations of the sheaf of real analytic functions.
-/
import Canon.Lemmas.ComplementaryLemmas.DensityOperators.Coordinates

/-!
# Derivations of real analytic functions

Hadamard's lemma for real analytic functions, and its consequence that a derivation of the sheaf of
real analytic functions is a combination of partial derivatives.
-/

universe u

open scoped Manifold Topology ContDiff
open TopologicalSpace Set Module

noncomputable section

namespace ComplementaryLemmas.DensityOperators

section Model

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- **Hadamard's lemma** for analytic functions: `f z = f x + G z (z - x)` near `x`, with `G`
analytic and `G x` the derivative of `f`. -/
theorem exists_analyticAt_hadamard {f : E → F} {x : E} (hf : AnalyticAt ℝ f x) :
    ∃ G : E → E →L[ℝ] F, AnalyticAt ℝ G x ∧ G x = fderiv ℝ f x ∧
      ∀ᶠ z in 𝓝 x, f z = f x + G z (z - x) := by
  obtain ⟨q, r, hq⟩ := hf
  have hpos : 0 < q.shift.radius := by
    rw [q.radius_shift]
    exact hq.r_pos.trans_le hq.r_le
  have hG := (q.shift.hasFPowerSeriesOnBall hpos).comp_sub x
  rw [zero_add] at hG
  have hs : q.shift.unshift (f x) = q := by
    funext n
    cases n with
    | zero =>
      ext v
      exact (hq.coeff_zero v).symm
    | succ n =>
      ext v
      change (q (n + 1)).curryRight (Fin.init v) (v (Fin.last n)) = _
      rw [ContinuousMultilinearMap.curryRight_apply, Fin.snoc_init_self]
  have hU := hG.unshift (z := f x)
  rw [hs] at hU
  have he := (hq.mono (lt_min hq.r_pos hpos) (min_le_left _ _)).unique
    (hU.mono (lt_min hq.r_pos hpos) (min_le_right _ _))
  have hev : ∀ᶠ z in 𝓝 x, f z = f x + q.shift.sum (z - x) (z - x) := by
    filter_upwards [Metric.eball_mem_nhds x (lt_min hq.r_pos hpos)] with z hz using he hz
  refine ⟨fun z => q.shift.sum (z - x), hG.analyticAt, ?_, hev⟩
  have hd : HasFDerivAt (fun z => f x + q.shift.sum (z - x) (z - x)) (q.shift.sum (x - x)) x := by
    have h1 := (hG.analyticAt.differentiableAt.hasFDerivAt.clm_apply
      ((hasFDerivAt_id x).sub_const x)).const_add (f x)
    refine h1.congr_fderiv ?_
    ext v
    simp
  exact (hd.congr_of_eventuallyEq hev).fderiv.symm

end Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ω M] [I.Boundaryless]

/-- Hadamard's lemma on a manifold: near `y` a real analytic function is its value at `y` plus a
combination of the coordinates centred at `y`, with the partial derivatives as coefficients. -/
theorem exists_restrict_eq_add_sum (p : M) {V : Opens M}
    (hV : (V : Set M) ⊆ (chartAt H p).source) (f : realAnalyticSubalgebra I M V) (y : V) :
    ∃ (B : Opens M) (hB : B ≤ V) (hy : y.1 ∈ B)
      (g : Fin (finrank ℝ E) → realAnalyticSubalgebra I M B),
      realAnalyticRestrict hB f = algebraMap ℂ _ (f.1 y) +
        ∑ i, (realAnalyticRestrict hB (coord I p hV i) -
          algebraMap ℂ _ ((coord I p hV i).1 y)) * g i ∧
      ∀ i, (g i).1 ⟨y.1, hy⟩ = (coordDeriv I p hV i f).1 y := by
  obtain ⟨G, hG, hG0, hev⟩ := exists_analyticAt_hadamard (analyticAt_chartRep I f y.2 (hV y.2))
  have hc : ContinuousAt (extChartAt I p) y.1 := continuousAt_extChartAt' (by
    rw [extChartAt_source]; exact hV y.2)
  have hN : ∀ᶠ x in 𝓝 y.1, x ∈ V ∧ AnalyticAt ℝ G (extChartAt I p x) ∧
      chartRep I p f.1 (extChartAt I p x) = chartRep I p f.1 (extChartAt I p y.1) +
        G (extChartAt I p x) (extChartAt I p x - extChartAt I p y.1) :=
    (V.isOpen.eventually_mem y.2).and
      ((hc.eventually hG.eventually_analyticAt).and (hc.eventually hev))
  obtain ⟨B, hBs, hBo, hyB⟩ := eventually_nhds_iff.1 hN
  have hB : (⟨B, hBo⟩ : Opens M) ≤ V := fun x hx => (hBs x hx).1
  refine ⟨⟨B, hBo⟩, hB, hyB, fun i => ⟨fun x => G (extChartAt I p x.1) (finBasis ℝ E i),
    mem_of_analyticAt I ((SetLike.coe_subset_coe.2 hB).trans hV)
      (g := fun z => G z (finBasis ℝ E i)) fun x hx =>
        ((ContinuousLinearMap.apply ℝ ℂ (finBasis ℝ E i)).analyticAt _).comp (hBs x hx).2.1⟩,
      ?_, ?_⟩
  · refine Subtype.ext (funext fun x => ?_)
    have h := (hBs x.1 x.2).2.2
    rw [chartRep_extChartAt I f.1 ⟨x.1, hB x.2⟩ (hV (hB x.2)),
      chartRep_extChartAt I f.1 y (hV y.2)] at h
    change f.1 ⟨x.1, hB x.2⟩ = _
    rw [h]
    conv_lhs => rw [← (finBasis ℝ E).sum_repr (extChartAt I p x.1 - extChartAt I p y.1)]
    rw [map_sum]
    change _ = f.1 y + (∑ i, _ : realAnalyticSubalgebra I M ⟨B, hBo⟩).1 x
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (coordFunctional E i (extChartAt I p x.1) -
      coordFunctional E i (extChartAt I p y.1)) * G (extChartAt I p x.1) (finBasis ℝ E i)
    rw [← map_sub, coordFunctional_apply, map_smul, Complex.real_smul]
  · intro i
    change G (extChartAt I p y.1) (finBasis ℝ E i) = _
    rw [hG0, partialDeriv_apply]

/-- Multiplication by a real analytic function, as an endomorphism of the sheaf of real analytic
functions. -/
def mulEndo (W : Opens M) : realAnalyticSubalgebra I M W →ₐ[ℂ] analyticEndomorphisms I M W where
  toFun a := ⟨fun V => LinearMap.mulLeft ℂ (realAnalyticRestrict V.2 a), fun _ _ _ _ => rfl⟩
  map_one' := Subtype.ext (funext fun _ => LinearMap.ext fun f => one_mul f)
  map_mul' a b := Subtype.ext (funext fun V => LinearMap.ext fun f =>
    mul_assoc (realAnalyticRestrict V.2 a) (realAnalyticRestrict V.2 b) f)
  map_zero' := Subtype.ext (funext fun _ => LinearMap.ext fun f => zero_mul f)
  map_add' a b := Subtype.ext (funext fun V => LinearMap.ext fun f =>
    add_mul (realAnalyticRestrict V.2 a) (realAnalyticRestrict V.2 b) f)
  commutes' c := Subtype.ext (funext fun _ => LinearMap.ext fun f =>
    (Algebra.smul_def c f).symm)

/-- A coordinate derivation of the chart at `p`, as an endomorphism of the sheaf of real analytic
functions. -/
def derivEndo (p : M) {W : Opens M} (hW : (W : Set M) ⊆ (chartAt H p).source)
    (i : Fin (finrank ℝ E)) : analyticEndomorphisms I M W :=
  ⟨fun V => (coordDeriv I p ((SetLike.coe_subset_coe.2 V.2).trans hW) i).toLinearMap,
    fun V _ h f => partialDeriv_restrict I p ((SetLike.coe_subset_coe.2 V.2).trans hW) h _ f⟩

/-- **A derivation of the sheaf of real analytic functions is a combination of partial
derivatives.** -/
theorem eq_sum_mul_derivEndo (p : M) {W : Opens M} (hW : (W : Set M) ⊆ (chartAt H p).source)
    {Q : analyticEndomorphisms I M W} (hQ : ∀ V f g, Q.1 V (f * g) = f * Q.1 V g + Q.1 V f * g) :
    Q = ∑ i, mulEndo I W (Q.1 ⟨W, le_rfl⟩ (coord I p hW i)) * derivEndo I p hW i := by
  refine Subtype.ext (funext fun V => LinearMap.ext fun f => Subtype.ext (funext fun y => ?_))
  have hV := (SetLike.coe_subset_coe.2 V.2).trans hW
  obtain ⟨B, hB, hy, g, hf, hg⟩ := exists_restrict_eq_add_sum I p hV f y
  let B' : {V : Opens M // V ≤ W} := ⟨B, hB.trans V.2⟩
  have h1 : Q.1 B' 1 = 0 := by
    have h := hQ B' 1 1
    rwa [mul_one, one_mul, mul_one, left_eq_add] at h
  have hc (c : ℂ) : Q.1 B' (algebraMap ℂ _ c) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  have hx (i : Fin (finrank ℝ E)) : (Q.1 B' ((realAnalyticRestrict hB (coord I p hV i) -
      algebraMap ℂ _ ((coord I p hV i).1 y)) * g i)).1 ⟨y.1, hy⟩ =
      (Q.1 ⟨W, le_rfl⟩ (coord I p hW i)).1 ⟨y.1, V.2 y.2⟩ * (coordDeriv I p hV i f).1 y := by
    have hr : Q.1 B' (realAnalyticRestrict hB (coord I p hV i)) =
        realAnalyticRestrict (hB.trans V.2) (Q.1 ⟨W, le_rfl⟩ (coord I p hW i)) :=
      Q.2 ⟨W, le_rfl⟩ B' (hB.trans V.2) (coord I p hW i)
    rw [hQ, map_sub, hc, sub_zero, hr]
    change ((coord I p hV i).1 y - (coord I p hV i).1 y) * _ +
      (Q.1 ⟨W, le_rfl⟩ (coord I p hW i)).1 ⟨y.1, V.2 y.2⟩ * (g i).1 ⟨y.1, hy⟩ = _
    rw [sub_self, zero_mul, zero_add, hg]
  have hl : (Q.1 V f).1 y = (Q.1 B' (realAnalyticRestrict hB f)).1 ⟨y.1, hy⟩ := by
    rw [Q.2 V B' hB f]
    rfl
  rw [hl, hf, map_add, hc, zero_add, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply,
    AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx i

end ComplementaryLemmas.DensityOperators
