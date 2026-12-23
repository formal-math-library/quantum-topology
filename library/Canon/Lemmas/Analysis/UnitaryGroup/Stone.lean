import Canon.Lemmas.Analysis.UnitaryGroup.Generator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Stone's theorem: generators are self-adjoint

The generator of a strongly continuous one-parameter unitary group is a self-adjoint operator,
and it determines the group.  Here `A` is the generator of `U` when its graph consists of the
pairs `(x, z)` such that `t ↦ U t x` has derivative `i z` at `0`.

## Main results

* `UnitaryGroup.exists_generator`: every group has a generator, and it is self-adjoint.
* `UnitaryGroup.isSelfAdjoint_generator`: any such operator is self-adjoint.
* `UnitaryGroup.eq_of_generator`: the generator determines the group.
-/

open scoped InnerProductSpace LinearPMap Topology BoundedContinuousFunction
open MeasureTheory Filter Complex

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U V : ℝ → H →L[ℂ] H} {A : H →ₗ.[ℂ] H}

namespace UnitaryGroup

/-- The vectors at which the group is differentiable are dense. -/
theorem dense_differentiable (hU : UnitaryGroup U) :
    Dense {x | ∃ z, HasDerivAt (fun t => U t x) (I • z) 0} := by
  intro x
  choose g g' xg hg1 _ hgx _ hxg using exists_cutoff
  refine mem_closure_of_tendsto (f := fun n => hU.calculus (g n) x) (b := atTop) ?_
    (.of_forall fun n => ⟨hU.calculus (xg n) x, ?_⟩)
  · simpa using hU.tendsto_calculus (f := 1) hg1
      (fun u => exists_approx_weyl_sum.tendsto_cutoff.{0} hgx u) x
  · have hb : ∀ t, ‖TrigPoly.char t * g n - TrigPoly.char 0 * g n‖ ≤ ‖xg n‖ * |t| := fun t => by
      refine (BoundedContinuousFunction.norm_le
        (mul_nonneg (norm_nonneg _) (abs_nonneg _))).2 fun u => ?_
      simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.mul_apply,
        TrigPoly.char_apply, zero_mul, ofReal_zero, exp_zero, one_mul, ← sub_one_mul, norm_mul]
      calc ‖exp ((t * u : ℝ) * I) - 1‖ * ‖g n u‖ ≤ |t * u| * ‖g n u‖ := by
            gcongr
            rw [mul_comm _ I]
            exact Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = ‖xg n u‖ * |t| := by
            rw [hxg, norm_mul, norm_real, Real.norm_eq_abs, abs_mul]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ((xg n).norm_coe_le_norm u) (abs_nonneg _)
    have h := hU.hasDerivAt_calculus (F := fun t => TrigPoly.char t * g n)
      (F' := I • xg n) (C := ‖xg n‖) hb (fun u => ?_) (hasDerivAt_const (0 : ℝ) x)
    · simpa [_root_.map_mul, hU.calculus_char] using h
    · simp only [BoundedContinuousFunction.mul_apply, TrigPoly.char_apply,
        BoundedContinuousFunction.coe_smul, hxg, smul_eq_mul]
      have h2 := (((((hasDerivAt_id (0 : ℝ)).mul_const u).ofReal_comp).mul_const
        I).cexp).mul_const (g n u)
      simpa [mul_comm, mul_left_comm, mul_assoc] using h2

omit [CompleteSpace H] in
/-- The derivatives at `0` are symmetric. -/
theorem inner_deriv_symm (hU : UnitaryGroup U) {x y a b : H}
    (ha : HasDerivAt (fun t => U t x) (I • a) 0) (hb : HasDerivAt (fun t => U t y) (I • b) 0) :
    ⟪a, y⟫_ℂ = ⟪x, b⟫_ℂ := by
  have h := ha.inner ℂ hb
  simp only [hU.zero_apply, inner_smul_left, inner_smul_right, conj_I] at h
  have h0 : HasDerivAt (fun t : ℝ => ⟪U t x, U t y⟫_ℂ) 0 0 := by
    simpa only [hU.inner_map] using hasDerivAt_const (0 : ℝ) ⟪x, y⟫_ℂ
  have := h.unique h0
  have h2 : I * (⟪x, b⟫_ℂ - ⟪a, y⟫_ℂ) = 0 := by linear_combination this
  exact ((sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left I_ne_zero))).symm

omit [CompleteSpace H] in
/-- The hypothesis on the graph gives the derivative at a point of the domain. -/
theorem hasDerivAt_of_mem (hA : ∀ x z, (x, z) ∈ A.graph ↔ HasDerivAt (fun t => U t x) (I • z) 0)
    (x : A.domain) : HasDerivAt (fun t => U t (x : H)) (I • A x) 0 :=
  (hA _ _).1 (A.mem_graph x)

/-- The domain of the generator is dense. -/
theorem dense_domain (hU : UnitaryGroup U)
    (hA : ∀ x z, (x, z) ∈ A.graph ↔ HasDerivAt (fun t => U t x) (I • z) 0) :
    Dense (A.domain : Set H) := by
  refine hU.dense_differentiable.mono fun x hx => ?_
  obtain ⟨z, hz⟩ := hx
  exact LinearPMap.mem_domain_of_mem_graph ((hA x z).2 hz)

/-- **Stone's theorem**: the generator of a unitary group is self-adjoint. -/
theorem isSelfAdjoint_generator (hU : UnitaryGroup U)
    (hA : ∀ x z, (x, z) ∈ A.graph ↔ HasDerivAt (fun t => U t x) (I • z) 0) :
    IsSelfAdjoint A := by
  have hd := hU.dense_domain hA
  have hformal : A.IsFormalAdjoint A := fun x y =>
    hU.inner_deriv_symm (hasDerivAt_of_mem hA x) (hasDerivAt_of_mem hA y)
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm (LinearPMap.le_of_le_graph fun p hp => ?_) (hformal.le_adjoint hd)
  obtain ⟨y, w⟩ := p
  obtain ⟨⟨y', hy'⟩, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 hp
  simp only at h1 h2
  subst h1
  have hpair : ∀ x : A.domain, ⟪w, (x : H)⟫_ℂ = ⟪y', A x⟫_ℂ := fun x => by
    rw [← h2]
    exact LinearPMap.adjoint_isFormalAdjoint hd ⟨y', hy'⟩ x
  -- move along the group inside the domain
  have hmove : ∀ (t : ℝ) (x : A.domain), ∃ h : U t (x : H) ∈ A.domain, A ⟨_, h⟩ = U t (A x) := by
    intro t x
    have h : (U t (x : H), U t (A x)) ∈ A.graph := by
      refine (hA _ _).2 ?_
      have hx := ((U t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_of_mem hA x)
      simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', map_smul] at hx
      refine hx.congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp only [hU.apply_apply, add_comm]
    have hm := LinearPMap.mem_domain_of_mem_graph h
    exact ⟨hm, LinearPMap.mem_graph_snd_inj A (A.mem_graph ⟨_, hm⟩) h rfl⟩
  have hint : ∀ t, U t y' - y' = ∫ s in (0 : ℝ)..t, U s (I • w) := by
    intro t
    refine hd.eq_of_inner_right ℂ fun x hx => ?_
    have hder : ∀ s, HasDerivAt (fun r => ⟪x, U r y'⟫_ℂ) ⟪x, U s (I • w)⟫_ℂ s := by
      intro s
      have hrot : (fun r => ⟪x, U r y'⟫_ℂ) = fun r => ⟪U (-r) x, y'⟫_ℂ := funext fun r => by
        conv_rhs => rw [← hU.inner_map r, hU.apply_apply, add_neg_cancel, hU.zero_apply]
      rw [hrot]
      have hneg := HasDerivAt.scomp s (hU.hasDerivAt_apply (hasDerivAt_of_mem hA ⟨x, hx⟩) (-s))
        (hasDerivAt_neg s)
      have h := hneg.inner ℂ (hasDerivAt_const s y')
      obtain ⟨hm, hAm⟩ := hmove (-s) ⟨x, hx⟩
      have hval : ⟪x, U s (I • w)⟫_ℂ = ⟪((-1 : ℝ) • U (-s) (I • A ⟨x, hx⟩) : H), y'⟫_ℂ := by
        conv_lhs => rw [← hU.inner_map (-s), hU.neg_apply_apply]
        have hp : ⟪U (-s) x, w⟫_ℂ = ⟪U (-s) (A ⟨x, hx⟩), y'⟫_ℂ := by
          rw [← hAm, ← inner_conj_symm, hpair ⟨_, hm⟩, inner_conj_symm]
        simp only [map_smul, inner_smul_right, hp, neg_one_smul, inner_neg_left, inner_smul_left,
          conj_I]
        ring
      rw [hval]
      simpa [Function.comp_def] using h
    have hc : Continuous fun r => ⟪x, U r (I • w)⟫_ℂ := hU.continuous_inner x _
    rw [inner_sub_right, ← innerSL_apply_apply ℂ x (∫ s in (0 : ℝ)..t, U s (I • w)),
      ← ContinuousLinearMap.intervalIntegral_comp_comm _ ((hU.continuous _).intervalIntegrable _ _)]
    simp only [innerSL_apply_apply]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
      (hc.intervalIntegrable _ _), hU.zero_apply]
  refine (hA _ _).2 ?_
  have h := (intervalIntegral.integral_hasDerivAt_right
    ((hU.continuous (I • w)).intervalIntegrable 0 0)
    ((hU.continuous _).stronglyMeasurableAtFilter _ _)
    (hU.continuous _).continuousAt).add_const y'
  rw [hU.zero_apply] at h
  refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp only [← hint, sub_add_cancel]

/-- Every group has a generator, and it is self-adjoint. -/
theorem exists_generator (hU : UnitaryGroup U) :
    ∃ A : H →ₗ.[ℂ] H, (∀ x z, (x, z) ∈ A.graph ↔ HasDerivAt (fun t => U t x) (I • z) 0) ∧
      IsSelfAdjoint A := by
  let g : Submodule ℂ (H × H) :=
    { carrier := {p | HasDerivAt (fun t => U t p.1) (I • p.2) 0}
      zero_mem' := by simpa using hasDerivAt_const (0 : ℝ) (0 : H)
      add_mem' := fun {p q} hp hq => by simpa [smul_add] using! hp.add hq
      smul_mem' := fun a p hp => by simpa [smul_comm a I] using! hp.const_smul a }
  have hg : ∀ p ∈ g, p.1 = 0 → p.2 = 0 := by
    rintro ⟨x, z⟩ hp hx
    simp only at hx
    subst hx
    have hp' : HasDerivAt (fun t => U t (0 : H)) (I • z) 0 := hp
    simp only [_root_.map_zero] at hp'
    exact (smul_eq_zero.1 (hp'.unique (hasDerivAt_const (0 : ℝ) (0 : H)))).resolve_left I_ne_zero
  refine ⟨g.toLinearPMap, fun x z => ?_, ?_⟩
  · rw [g.toLinearPMap_graph_eq hg]
    rfl
  · refine hU.isSelfAdjoint_generator fun x z => ?_
    rw [g.toLinearPMap_graph_eq hg]
    rfl

/-- The generator determines the group. -/
theorem eq_of_generator (hU : UnitaryGroup U) (hV : UnitaryGroup V)
    (hA : ∀ x z, (x, z) ∈ A.graph ↔ HasDerivAt (fun t => U t x) (I • z) 0)
    (hA' : ∀ x z, (x, z) ∈ A.graph ↔ HasDerivAt (fun t => V t x) (I • z) 0) : U = V := by
  have hd := hU.dense_domain hA
  funext t
  refine ContinuousLinearMap.ext_on (hd.mono Submodule.subset_span) fun x hx => ?_
  suffices h : V (-t) (U t x) = x by
    have h2 := congrArg (fun z => V t z) h
    simpa [hV.apply_apply, hV.zero_apply] using h2
  refine hd.eq_of_inner_right ℂ fun y hy => ?_
  -- `r ↦ ⟪U (-r) y, V (t - r) x⟫` is constant
  have hder : ∀ r, HasDerivAt (fun r => ⟪V r y, U r x⟫_ℂ) 0 r := by
    intro r
    have hmem : (U r x, U r (A ⟨x, hx⟩)) ∈ A.graph ∧ (V r y, V r (A ⟨y, hy⟩)) ∈ A.graph := by
      constructor
      · refine (hA _ _).2 ?_
        have h := ((U r).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_of_mem hA ⟨x, hx⟩)
        simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', map_smul] at h
        refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
        simp only [hU.apply_apply, add_comm]
      · refine (hA' _ _).2 ?_
        have h := ((V r).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_of_mem hA' ⟨y, hy⟩)
        simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', map_smul] at h
        refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
        simp only [hV.apply_apply, add_comm]
    have hsymm := hU.inner_deriv_symm ((hA _ _).1 hmem.2) ((hA _ _).1 hmem.1)
    have h := (hV.hasDerivAt_apply (hasDerivAt_of_mem hA' ⟨y, hy⟩) r).inner ℂ
      (hU.hasDerivAt_apply (hasDerivAt_of_mem hA ⟨x, hx⟩) r)
    refine h.congr_deriv ?_
    simp only [map_smul, inner_smul_left, inner_smul_right, conj_I, hsymm]
    ring
  have hconst := is_const_of_deriv_eq_zero (𝕜 := ℝ) (fun r => (hder r).differentiableAt)
    (fun r => (hder r).deriv) t 0
  simp only [hU.zero_apply, hV.zero_apply] at hconst
  rw [← hV.inner_map t, hV.apply_apply, add_neg_cancel, hV.zero_apply]
  exact hconst

end UnitaryGroup
