/-
The differential operators of a feed, their unitary groups and the relabellings.
-/
import Canon.Lemmas.Analysis.UnitaryGroup.PhaseTranslation
import Canon.Lemmas.Cluster.QuantumIntertwiner.Elementary
import Canon.Lemmas.Cluster.QuantumIntertwiner.Gauge

/-!
# The differential operators of a feed

Fock and Goncharov represent the logarithms of the quantum coordinates of a feed `(I, ε, d)` on
`L²(ℝ^I)` by the operators `x_p = π i ħ_p ∂/∂a_p - ∑ ε_pq a_q` and `x̃_p = x_p + ∑ ε_pq b_q`, where
`b_q = 2 a_q` and `ħ_p = ħ / d_p` (formulas (69) and (78)). They are self-adjoint, and functions of
them are used. The library gives these operators by their unitary groups. Here the differential
operators are written down on the Schwartz functions: their closures are the generators of these
groups, and the groups are the only ones with these generators.

An automorphism of a feed acts on `L²(ℝ^I)` by a permutation of the coordinates. Up to a scalar this
is the only operator that carries the operators `x_p` and `a_p` of one feed to those of the other.

* `Checks.FeedGenerators.eq_xGroup_iff`, `Checks.FeedGenerators.eq_oppositeXGroup_iff`: the groups.
* `Checks.FeedGenerators.intertwines_iff`: the permutations of coordinates.
-/

open Cluster MeasureTheory Schrodinger
open scoped SchwartzMap LinearPMap

noncomputable section

namespace Checks.FeedGenerators

universe u

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- The differential operator `π i ħ_p ∂/∂a_p + s ∑ ε_pq a_q` on Schwartz functions. -/
def symbol (f : RationalFeed I) (ħ s : ℝ) (p : I) : 𝓢(I → ℝ, ℂ) →ₗ[ℂ] 𝓢(I → ℝ, ℂ) where
  toFun h := (Real.pi * Complex.I * ((ħ / f.d p : ℝ) : ℂ)) •
      LineDeriv.lineDerivOp (Pi.single p (1 : ℝ) : I → ℝ) h +
    SchwartzMap.smulLeftCLM ℂ (fun a : I → ℝ => ((s * ∑ q, (f.ε p q : ℝ) * a q : ℝ) : ℂ)) h
  map_add' g h := by
    simp only [map_add, LineDerivAdd.lineDerivOp_add, smul_add]
    abel
  map_smul' c h := by
    simp only [RingHom.id_apply, map_smul, LineDerivSMul.lineDerivOp_smul, smul_add, smul_comm c]

/-- The same operator in `L²(ℝ^I)`, with the Schwartz functions as its domain. -/
def operator (f : RationalFeed I) (ħ s : ℝ) (p : I) : L2 I →ₗ.[ℂ] L2 I :=
  ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap.prod
    ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).toLinearMap ∘ₗ
      symbol f ħ s p)).range.toLinearPMap

/-- The value of the differential operator. -/
theorem symbol_apply (f : RationalFeed I) (ħ s : ℝ) (p : I) (h : 𝓢(I → ℝ, ℂ)) (a : I → ℝ) :
    symbol f ħ s p h a = Real.pi * Complex.I * ((ħ / f.d p : ℝ) : ℂ) *
        fderiv ℝ h a (Pi.single p 1) + ((s * ∑ q, (f.ε p q : ℝ) * a q : ℝ) : ℂ) * h a := by
  have hg : Function.HasTemperateGrowth
      fun a : I → ℝ => ((s * ∑ q, (f.ε p q : ℝ) * a q : ℝ) : ℂ) := by
    convert (Complex.ofRealCLM.comp (s • f.logMonomial p)).hasTemperateGrowth using 2 with a
    simp [RationalFeed.logMonomial]
  simp only [symbol, LinearMap.coe_mk, AddHom.coe_mk, add_apply, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- The closure of the operator is the generator of the group of the phases `s t ∑ ε_pq a_q` and the
translations by `-π ħ_p t e_p`. -/
theorem closure_operator (f : RationalFeed I) (ħ s : ℝ) (p : I) :
    (operator f ħ s p).IsClosable ∧ (operator f ħ s p).closure =
      UnitaryGroup.generator fun t : ℝ => phase ⟨fun a => t * (s • f.logMonomial p) a + t ^ 2 * 0,
        by fun_prop⟩ * translation (t • Pi.single p (-(Real.pi * (ħ / f.d p)))) := by
  refine closure_eq_generator_phase_translation (by simp [f.logMonomial_single]) (symbol f ħ s p)
    (fun h a => ?_) rfl
  have hv : (Pi.single p (-(Real.pi * (ħ / f.d p))) : I → ℝ) =
      (-(Real.pi * (ħ / f.d p))) • Pi.single p (1 : ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [symbol_apply, hv, map_smul, Complex.real_smul]
  simp only [smul_apply, smul_eq_mul, RationalFeed.logMonomial, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply]
  push_cast
  linear_combination (Real.pi * (ħ / f.d p) * fderiv ℝ h a (Pi.single p 1)) * Complex.I_sq

/-- **The group of `x_p`.** The operator `π i ħ_p ∂/∂a_p - ∑ ε_pq a_q` on Schwartz functions has a
closure, and `exp (i t x_p)` is the unitary group with this generator. -/
theorem eq_xGroup_iff (f : RationalFeed I) (ħ : ℝ) (p : I) {U : ℝ → L2 I →L[ℂ] L2 I}
    (hU : UnitaryGroup U) :
    (operator f ħ (-1) p).IsClosable ∧
      (U = f.xGroup ħ p ↔ UnitaryGroup.generator U = (operator f ħ (-1) p).closure) := by
  obtain ⟨h1, h2⟩ := closure_operator f ħ (-1) p
  have hX : (fun t : ℝ => phase ⟨fun a => t * ((-1 : ℝ) • f.logMonomial p) a + t ^ 2 * 0,
      by fun_prop⟩ * translation (t • Pi.single p (-(Real.pi * (ħ / f.d p))))) =
        f.xGroup ħ p := by
    funext t
    rw [RationalFeed.xGroup, ← Pi.single_smul, smul_eq_mul]
    congr 2
    · ext a
      simp
    · congr 1
      ring
  rw [hX] at h2
  exact ⟨h1, fun e => by rw [e, h2], fun e =>
    hU.eq_of_generator_eq (f.unitaryGroup_xGroup ħ p) (e.trans h2)⟩

/-- **The group of `x̃_p`.** The operator `π i ħ_p ∂/∂a_p + ∑ ε_pq a_q` on Schwartz functions has a
closure, and `exp (i t x̃_p)` is the unitary group with this generator. -/
theorem eq_oppositeXGroup_iff (f : RationalFeed I) (ħ : ℝ) (p : I) {U : ℝ → L2 I →L[ℂ] L2 I}
    (hU : UnitaryGroup U) :
    (operator f ħ 1 p).IsClosable ∧
      (U = f.oppositeXGroup ħ p ↔ UnitaryGroup.generator U = (operator f ħ 1 p).closure) := by
  obtain ⟨h1, h2⟩ := closure_operator f ħ 1 p
  have hX : (fun t : ℝ => phase ⟨fun a => t * ((1 : ℝ) • f.logMonomial p) a + t ^ 2 * 0,
      by fun_prop⟩ * translation (t • Pi.single p (-(Real.pi * (ħ / f.d p))))) =
        f.oppositeXGroup ħ p := by
    funext t
    rw [RationalFeed.oppositeXGroup, ← Pi.single_smul, smul_eq_mul]
    congr 2
    · ext a
      simp
    · congr 1
      ring
  rw [hX] at h2
  exact ⟨h1, fun e => by rw [e, h2], fun e =>
    hU.eq_of_generator_eq (f.unitaryGroup_oppositeXGroup ħ p) (e.trans h2)⟩

section Relabelling

variable {J : Type u} [Fintype J] [DecidableEq J] {f : RationalFeed I} {g : RationalFeed J}
  {σ : I ≃ J}

omit [DecidableEq I] [DecidableEq J] in
/-- The permutation of the coordinates carries the coordinates `a_(σ p)` to the coordinates
`a_p`. -/
theorem relabelling_positionGroup (σ : I ≃ J) (p : I) (t : ℝ) (h : L2 J) :
    relabelling σ (positionGroup (σ p) t h) = positionGroup p t (relabelling σ h) := by
  refine Lp.ext ?_
  have hq : Measure.QuasiMeasurePreserving (fun (a : I → ℝ) j => a (σ.symm j)) volume volume :=
    (volume_preserving_arrowCongr' σ (.refl ℝ) (.id volume)).quasiMeasurePreserving
  filter_upwards [coeFn_relabelling σ (positionGroup (σ p) t h),
    hq.ae (coeFn_phase ⟨fun x => t * x (σ p), by fun_prop⟩ h), coeFn_relabelling σ h,
    coeFn_phase ⟨fun x => t * x p, by fun_prop⟩ (relabelling σ h)] with a h1 h2 h3 h4
  rw [positionGroup, positionGroup] at *
  rw [h1, h2, h4, h3]
  simp

/-- The permutation of the coordinates by a feed isomorphism carries `x_(σ p)` to `x_p`. -/
theorem relabelling_xGroup (hσ : f.IsIsomorphism g σ) (ħ : ℝ) (p : I) (t : ℝ) (h : L2 J) :
    relabelling σ (g.xGroup ħ (σ p) t h) = f.xGroup ħ p t (relabelling σ h) := by
  rw [f.xGroup_eq, g.xGroup_eq, RationalFeed.relabelling_doubleSystem σ hσ.1 hσ.2]
  congr 2
  refine Prod.ext (funext fun q => ?_) rfl
  simp [QuantumTeichmuller.doubleX, QuantumTeichmuller.xFrame, Pi.single_apply]

/-- **The operator of a feed automorphism.** Up to a scalar the permutation of the coordinates is
the only operator that carries the coordinates `a_(σ p)` to `a_p` and the operators `x_(σ p)` to
`x_p`. -/
theorem intertwines_iff (hσ : f.IsIsomorphism g σ) {ħ : ℝ} (hħ : 0 < ħ) (T : L2 J →L[ℂ] L2 I) :
    (∀ p t h, T (positionGroup (σ p) t h) = positionGroup p t (T h) ∧
        T (g.xGroup ħ (σ p) t h) = f.xGroup ħ p t (T h)) ↔
      ∃ c : ℂ, T = c • relabelling σ := by
  have hs : ∀ h, relabelling σ.symm (relabelling σ h) = h := fun h => by
    have := DFunLike.congr_fun (relabelling_trans σ.symm σ) h
    rw [Equiv.symm_trans_self, relabelling_refl] at this
    exact this.symm
  have hs' : ∀ h, relabelling σ (relabelling σ.symm h) = h := fun h => by
    have := DFunLike.congr_fun (relabelling_trans σ σ.symm) h
    rw [Equiv.self_trans_symm, relabelling_refl] at this
    exact this.symm
  constructor
  · intro hT
    have hx : ∀ p t, Commute (T ∘L relabelling σ.symm) (f.xGroup ħ p t) := fun p t =>
      ContinuousLinearMap.ext fun h => by
        have h1 := (hT p t (relabelling σ.symm h)).2
        have h2 := relabelling_xGroup hσ ħ p t (relabelling σ.symm h)
        rw [hs'] at h2
        simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, ← h1, ← h2, hs]
    have ha : ∀ p t, Commute (T ∘L relabelling σ.symm) (positionGroup p t) := fun p t =>
      ContinuousLinearMap.ext fun h => by
        have h1 := (hT p t (relabelling σ.symm h)).1
        have h2 := relabelling_positionGroup σ p t (relabelling σ.symm h)
        rw [hs'] at h2
        simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, ← h1, ← h2, hs]
    obtain ⟨c, hc⟩ := f.exists_eq_smul_one_of_commute_generators hħ hx ha
    refine ⟨c, ContinuousLinearMap.ext fun h => ?_⟩
    have := DFunLike.congr_fun hc (relabelling σ h)
    simpa [hs] using this
  · rintro ⟨c, rfl⟩ p t h
    simp [relabelling_positionGroup, relabelling_xGroup hσ]

end Relabelling

end Checks.FeedGenerators
