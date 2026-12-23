/-
Conjugations of the boundary operator come from the infinitesimal rule.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorExtension
import Canon.Lemmas.FurtherNotions.BVBFVTests.ConjugationEquiv
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Times
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling

/-!
# Conjugations of the boundary operator come from the infinitesimal rule

In the source the boundary operator changes along a path of data by `dΩ/dt = Ω τ - τ Ω`, and
`BVBFV.IsBoundaryConjugation` is stated for the integrated operator `u`.  By
`BVBFV.isBoundaryConjugation_pathExponential` a solution of the rule gives a conjugation.  Here is
the converse: every conjugation is the value at time one of a path of operators that solves the
rule.  With `u = 1 - X D`, for the vertex variable `X`, the path is `1 - t X D`, and
`τ = X D (1 - t X D)⁻¹`.  Families in the time are polynomials in each order of `X`.

## Main results

* `BVBFV.exists_family`: the operators `W (1 - t X D)⁻¹` are such a family.
* `BVBFV.exists_rule_of_isBoundaryConjugation`: every conjugation comes from the rule.
-/

open scoped Manifold ContDiff Polynomial
open FurtherNotions.BVBFVTests QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Series

variable {R : Type*} [CommRing R] {α : Type*}

/-- A telescoping series. -/
theorem seriesSum_sub_X_smul (H : ℕ → α → PowerSeries R) :
    seriesSum (fun k => H k - (PowerSeries.X : PowerSeries R) • H (k + 1)) = H 0 := by
  refine funext fun l => PowerSeries.ext fun m => ?_
  induction m generalizing H with
  | zero => simp [seriesSum]
  | succ m ih =>
    rw [seriesSum_eq]
    have h := ih fun k => H (k + 1)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sub,
      PowerSeries.coeff_succ_X_mul] at h ⊢
    rw [h]
    ring

/-- The family `F₀ + t X F₁ + t² X² F₂ + ⋯` in the time `t`. -/
def powerFamily (F : ℕ → α → PowerSeries R) : α → PowerSeries R[X] := fun l =>
  PowerSeries.mk fun m => ∑ k ∈ Finset.range (m + 1),
    Polynomial.monomial k (PowerSeries.coeff (m - k) (F k l))

/-- Its values. -/
theorem evalTime_powerFamily (t : R) (F : ℕ → α → PowerSeries R) :
    evalTime t ∘ powerFamily F = seriesSum fun k => PowerSeries.C (t ^ k) • F k := by
  refine funext fun l => PowerSeries.ext fun m => ?_
  rw [Function.comp_apply, coeff_evalTime, powerFamily, PowerSeries.coeff_mk, seriesSum,
    PowerSeries.coeff_mk, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_monomial, mul_comm]
  exact (PowerSeries.coeff_C_mul _ _ _).symm

end Series

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

/-- A family of functionals at the time `t`. -/
def atTime (t : LaurentPolynomial ℂ) :
    timeFunctionals ι G →ₛₗ[evalTime t] symmetricFunctionals ι G where
  toFun F := ⟨evalTime t ∘ F.1, evalTime_mem F.2 t⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (evalTime t) _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_mul (evalTime t) _ _)

/-- A family is known by its values. -/
theorem ext_atTime {F F' : timeFunctionals ι G} (h : ∀ t, atTime t F = atTime t F') : F = F' :=
  Subtype.ext (funext_evalTime fun r => congrArg Subtype.val (h r))

/-- A functional that does not depend on the time, as a family. -/
def constFamily :
    symmetricFunctionals ι G →ₛₗ[constTime (A := LaurentPolynomial ℂ)] timeFunctionals ι G where
  toFun F := ⟨constTime ∘ F.1, constTime_mem_timeFunctionals F.2.1 F.2.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add constTime _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_mul constTime _ _)

/-- It has the value of the functional at all times. -/
theorem atTime_constFamily (t) (F : symmetricFunctionals ι G) : atTime t (constFamily F) = F :=
  Subtype.ext (funext fun _ => evalTime_constTime _ _)

/-- The derivative of a family at the time `t`. -/
def derivAt (t : LaurentPolynomial ℂ) :
    timeFunctionals ι G →+ (List (G.variables ι).Point → StateRing) where
  toFun F := evalTime t ∘ timeDeriv ∘ F.1
  map_zero' := funext fun _ => (congrArg _ (map_zero timeDeriv)).trans (map_zero (evalTime t))
  map_add' _ _ := funext fun _ => (congrArg _ (map_add timeDeriv _ _)).trans
    (map_add (evalTime t) _ _)

/-- The product rule. -/
theorem derivAt_smul (t) (x : PowerSeries (LaurentPolynomial ℂ)[X]) (F : timeFunctionals ι G) :
    derivAt t (x • F) = evalTime t (timeDeriv x) • (atTime t F).1 + evalTime t x • derivAt t F :=
  funext fun l => (congrArg (evalTime t) (timeDeriv_mul x (F.1 l))).trans
    ((map_add (evalTime t) _ _).trans (congrArg₂ (· + ·) (map_mul _ _ _) (map_mul _ _ _)))

/-- What does not depend on the time has derivative zero. -/
theorem derivAt_constFamily (t) (F : symmetricFunctionals ι G) : derivAt t (constFamily F) = 0 :=
  funext fun _ => (congrArg (evalTime t) (timeDeriv_constTime _)).trans (map_zero _)

/-- The product of the time and the vertex variable. -/
def timeX : PowerSeries (LaurentPolynomial ℂ)[X] :=
  PowerSeries.C Polynomial.X * PowerSeries.X

/-- Its values. -/
theorem evalTime_timeX (t) : evalTime t timeX = PowerSeries.C t * PowerSeries.X := by
  simp [timeX, evalTime]

/-- Its derivative. -/
theorem evalTime_timeDeriv_timeX (t) : evalTime t (timeDeriv timeX) = PowerSeries.X := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_evalTime, coeff_timeDeriv, timeX, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    PowerSeries.coeff_X]
  split_ifs <;> simp

section Flow

variable {u : (List (G.variables ι).Point → StateRing) → List (G.variables ι).Point → StateRing}
  (hu : IsUnipotentOn u (symmetricFunctionals ι G))

include hu

/-- An operator that is the identity modulo the vertex variable is `1 - X D`. -/
theorem exists_eq_sub_X_smul : ∃ D : Module.End StateRing (symmetricFunctionals ι G),
    ∀ F, u F.1 = (F - (PowerSeries.X : StateRing) • D F).1 := by
  have h : ∀ F : symmetricFunctionals ι G, (PowerSeries.X : StateRing) • defect u F.1 =
      F.1 - u F.1 := fun F => X_smul_defect (hu.coeff_zero F.1 F.2)
  refine ⟨{ toFun := fun F => ⟨defect u F.1, hu.defect_mem F.2⟩
            map_add' := fun F F' => Subtype.ext (X_smul_cancel ?_)
            map_smul' := fun a F => Subtype.ext (X_smul_cancel ?_) }, fun F => ?_⟩
  · refine (h (F + F')).trans ?_
    refine (congrArg (F.1 + F'.1 - ·) (hu.map_add _ F.2 _ F'.2)).trans ?_
    exact (add_sub_add_comm _ _ _ _).trans ((congrArg₂ (· + ·) (h F) (h F')).symm.trans
      (smul_add _ _ _).symm)
  · refine (h (a • F)).trans ((congrArg (a • F.1 - ·) (hu.map_smul _ F.2 a)).trans ?_)
    exact (smul_sub a F.1 (u F.1)).symm.trans ((congrArg (a • ·) (h F)).symm.trans
      (smul_comm _ _ _))
  · exact (sub_sub_cancel F.1 (u F.1)).symm.trans (congrArg (F.1 - ·) (h F).symm)

variable {D : Module.End StateRing (symmetricFunctionals ι G)}
  (hD : ∀ F, u F.1 = (F - (PowerSeries.X : StateRing) • D F).1)

include hD

/-- The operators `1 - t X D` are invertible. -/
theorem exists_segment (t : LaurentPolynomial ℂ) :
    ∃ v : symmetricFunctionals ι G ≃ₗ[StateRing] symmetricFunctionals ι G,
      ∀ F, v F = F - (PowerSeries.C t * PowerSeries.X : StateRing) • D F := by
  have hv : IsUnipotentOn (fun F => F - (PowerSeries.C t : StateRing) • (F - u F))
      (symmetricFunctionals ι G) :=
    { map_mem := fun F hF => sub_mem hF (Submodule.smul_mem _ _ (sub_mem hF (hu.map_mem F hF)))
      map_add := fun F hF F' hF' => by
        simp only [hu.map_add F hF F' hF', smul_sub, smul_add]
        abel
      map_smul := fun F hF a => by
        simp only [hu.map_smul F hF a, smul_sub, smul_comm a]
      coeff_zero := fun F hF l => by
        have h := hu.coeff_zero F hF l
        simp only [PowerSeries.coeff_zero_eq_constantCoeff] at h
        simp [h]
      mem_of_X_smul_mem := hu.mem_of_X_smul_mem
      seriesSum_mem := hu.seriesSum_mem }
  have h : ∀ F : symmetricFunctionals ι G, (F - (PowerSeries.C t * PowerSeries.X : StateRing) •
      D F).1 = F.1 - (PowerSeries.C t : StateRing) • (F.1 - u F.1) := fun F => by
    rw [hD]
    simp [mul_smul]
  refine ⟨LinearEquiv.ofBijective (LinearMap.id - (PowerSeries.C t * PowerSeries.X : StateRing) • D)
    ⟨fun F F' e => Subtype.ext (hv.injOn F.2 F'.2 ?_), fun F => ?_⟩, fun _ => rfl⟩
  · exact (h F).symm.trans ((congrArg Subtype.val e).trans (h F'))
  · obtain ⟨F', hF', e⟩ := hv.surjOn F.2
    exact ⟨⟨F', hF'⟩, Subtype.ext ((h _).trans e)⟩

omit hu hD

variable {v : LaurentPolynomial ℂ →
    symmetricFunctionals ι G ≃ₗ[StateRing] symmetricFunctionals ι G}
  (hv : ∀ t F, v t F = F - (PowerSeries.C t * PowerSeries.X : StateRing) • D F)

include hv

/-- **The operators `W (1 - t X D)⁻¹` are a family**, polynomial in `t` in each order. -/
theorem exists_family (W : Module.End StateRing (symmetricFunctionals ι G)) :
    ∃ f : symmetricFunctionals ι G →ₛₗ[constTime (A := LaurentPolynomial ℂ)] timeFunctionals ι G,
      (∀ t F, atTime t (f F) = W ((v t).symm F)) ∧
        ∀ F l, (∀ k, (W ((D ^ k) F)).1 l = 0) → (f F).1 l = 0 := by
  let p (F : symmetricFunctionals ι G) : List (G.variables ι).Point →
    PowerSeries (LaurentPolynomial ℂ)[X] := powerFamily fun k => (W ((D ^ k) F)).1
  have hp : ∀ t F, evalTime t ∘ p F = (W ((v t).symm F)).1 := fun t F => by
    obtain ⟨F, rfl⟩ := (v t).surjective F
    rw [LinearEquiv.symm_apply_apply, evalTime_powerFamily]
    let H : ℕ → List (G.variables ι).Point → StateRing := fun k =>
      (PowerSeries.C (t ^ k) : StateRing) • (W ((D ^ k) F)).1
    have h : (fun k => (PowerSeries.C (t ^ k) : StateRing) • (W ((D ^ k) (v t F))).1) =
        fun k => H k - (PowerSeries.X : StateRing) • H (k + 1) := funext fun k => by
      have e : (D ^ k) (v t F) = (D ^ k) F -
          (PowerSeries.C t * PowerSeries.X : StateRing) • (D ^ (k + 1)) F := by
        rw [hv, map_sub, map_smul, pow_succ, Module.End.mul_apply]
      rw [e, map_sub, map_smul]
      simp only [H, Submodule.coe_sub, Submodule.coe_smul, smul_sub, smul_smul, pow_succ, map_mul]
      ring_nf
    rw [h, seriesSum_sub_X_smul]
    simp [H]
  have hm : ∀ F, p F ∈ timeFunctionals ι G := fun F => mem_timeFunctionals_of_evalTime fun r => by
    rw [hp]
    exact (W _).2
  have ha : ∀ t F, atTime t ⟨p F, hm F⟩ = W ((v t).symm F) := fun t F => Subtype.ext (hp t F)
  refine ⟨{ toFun := fun F => ⟨p F, hm F⟩
            map_add' := fun F F' => ext_atTime fun t => ?_
            map_smul' := fun a F => ext_atTime fun t => ?_ }, ha, fun F l h => ?_⟩
  · rw [map_add, ha, ha, ha, map_add, map_add]
  · rw [map_smulₛₗ (atTime t), evalTime_constTime, ha, ha, map_smul, map_smul]
  · exact PowerSeries.ext fun m => by simp [p, powerFamily, h]

/-- **The derivative of `W (1 - t X D)⁻¹`** is `W (1 - t X D)⁻¹ X D (1 - t X D)⁻¹`. -/
theorem derivAt_family {W : Module.End StateRing (symmetricFunctionals ι G)}
    {f : symmetricFunctionals ι G →ₛₗ[constTime (A := LaurentPolynomial ℂ)] timeFunctionals ι G}
    (hf : ∀ t F, atTime t (f F) = W ((v t).symm F)) (t F) :
    derivAt t (f F) = (atTime t (f ((PowerSeries.X : StateRing) • D ((v t).symm F)))).1 := by
  have h : ∀ F, f F = constFamily (W F) + timeX • f (D F) := fun F => ext_atTime fun t => by
    rw [map_add, map_smulₛₗ (atTime t), atTime_constFamily, evalTime_timeX, hf, hf, ← map_smul,
      ← map_add]
    refine congrArg W ((v t).symm_apply_eq.2 ?_)
    rw [map_add, map_smul, LinearEquiv.apply_symm_apply, hv, sub_add_cancel]
  obtain ⟨F, rfl⟩ := (v t).surjective F
  rw [LinearEquiv.symm_apply_apply, map_smulₛₗ f, map_smulₛₗ (atTime t), evalTime_constTime, hv,
    map_sub, map_smulₛₗ f, map_sub, derivAt_smul, h F, map_add, derivAt_smul, derivAt_constFamily,
    evalTime_timeX, evalTime_timeDeriv_timeX, timeDeriv_constTime, evalTime_constTime]
  simp

/-- **The operators `v = 1 - t X D` and `v Ω₀ v⁻¹` solve the rule** for the family
`τ = X D (1 - t X D)⁻¹`. -/
theorem exists_solution (Ω₀ : Module.End StateRing (symmetricFunctionals ι G)) :
    ∃ τ Ω U : symmetricFunctionals ι G →ₛₗ[constTime (A := LaurentPolynomial ℂ)]
        timeFunctionals ι G,
      (∀ F l, (∀ k, ((D ^ (k + 1)) F).1 l = 0) → (τ F).1 l = 0) ∧
      (∀ t F, atTime t (Ω F) = v t (Ω₀ ((v t).symm F)) ∧ atTime t (U F) = v t F) ∧
      ∀ t F, derivAt t (Ω F) = (atTime t (Ω ((PowerSeries.X : StateRing) • atTime t (τ F))) -
          (PowerSeries.X : StateRing) • atTime t (τ (atTime t (Ω F)))).1 ∧
        derivAt t (U F) = -((PowerSeries.X : StateRing) • atTime t (τ (atTime t (U F)))).1 := by
  obtain ⟨τ, hτ, hτ₀⟩ := exists_family hv D
  obtain ⟨f, hf, -⟩ := exists_family hv Ω₀
  obtain ⟨g, hg, -⟩ := exists_family hv (D * Ω₀)
  let U := constFamily (ι := ι) (G := G) - timeX • constFamily.comp D
  have hU : ∀ t F, atTime t (U F) = v t F := fun t F => by
    simp only [U, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sub,
      map_smulₛₗ, atTime_constFamily, evalTime_timeX, hv]
  have hX : ∀ t F, atTime t ((f - timeX • g) F) = v t (Ω₀ ((v t).symm F)) := fun t F => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smulₛₗ, evalTime_timeX, hv,
      hf, hg, Module.End.mul_apply]
  refine ⟨τ, f - timeX • g, U, fun F l h => hτ₀ F l fun k => ?_, fun t F => ⟨hX t F, hU t F⟩,
    fun t F => ⟨?_, ?_⟩⟩
  · rw [← Module.End.mul_apply, ← pow_succ']
    exact h k
  · rw [hX, hX, hτ, hτ, LinearEquiv.symm_apply_apply, LinearMap.sub_apply, map_sub,
      LinearMap.smul_apply, derivAt_smul, derivAt_family hv hf, derivAt_family hv hg, hf, hg, hg,
      evalTime_timeX, evalTime_timeDeriv_timeX,
      hv t (Ω₀ ((v t).symm ((PowerSeries.X : StateRing) • _)))]
    exact (sub_add_eq_sub_sub_swap _ _ _)
  · rw [hU, hτ, LinearEquiv.symm_apply_apply]
    simp only [U, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sub,
      derivAt_smul, derivAt_constFamily, evalTime_timeDeriv_timeX, atTime_constFamily]
    simp

end Flow

variable [T2Space N] [CompactSpace N] {V : Interaction n M ι}
  {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {oN : Manifold.Orientation (𝓡 n) N}
  {u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
    List ((G.boundaryData η).variables ι).Point → StateRing}

/-- **Every conjugation of the boundary operator comes from the rule** `dΩ/dt = Ω τ - τ Ω` for a
family `τ` of order one or more in the vertex variable `X`: it is the value at time one of the
solution of `dU/dt = -τ U` with value `1` at time zero.  Here `τ` is written as `X τ`. -/
theorem exists_rule_of_isBoundaryConjugation (hn : n ≠ 0) (hA : IsClopen G.aPart)
    (hΩ : ∀ F ∈ symmetricFunctionals ι (G.boundaryData η),
      boundaryOperator V (G.boundaryData G.eta) oN F ∈ symmetricFunctionals ι (G.boundaryData η))
    (hu : IsBoundaryConjugation G η V oN u) :
    ∃ τ Ω U : symmetricFunctionals ι (G.boundaryData η) →ₛₗ[@constTime (LaurentPolynomial ℂ) _]
        timeFunctionals ι (G.boundaryData η),
      (∀ F m, HasDegree m F.1 → HasDegree m (τ F).1) ∧
      (∀ F, (atTime 0 (Ω F)).1 = boundaryOperator V (G.boundaryData G.eta) oN F.1 ∧
        (atTime 1 (Ω F)).1 = boundaryOperator V (G.boundaryData η) oN F.1 ∧
        atTime 0 (U F) = F ∧ (atTime 1 (U F)).1 = u F.1) ∧
      ∀ t F, derivAt t (Ω F) = (atTime t (Ω ((PowerSeries.X : StateRing) • atTime t (τ F))) -
          (PowerSeries.X : StateRing) • atTime t (τ (atTime t (Ω F)))).1 ∧
        derivAt t (U F) = -((PowerSeries.X : StateRing) • atTime t (τ (atTime t (U F)))).1 := by
  have hS : IsUnipotentOn u (symmetricFunctionals ι (G.boundaryData η)) :=
    { map_mem := fun F hF => ⟨(hu F hF.1 hF.2).1, (hu F hF.1 hF.2).2.1⟩
      map_add := fun F hF F' hF' => (hu F hF.1 hF.2).2.2.1 F' hF'.1 hF'.2
      map_smul := fun F hF => (hu F hF.1 hF.2).2.2.2.1
      coeff_zero := fun F hF => (hu F hF.1 hF.2).2.2.2.2.2.1
      mem_of_X_smul_mem := fun F => mem_symmetricFunctionals_of_X_smul_mem
      seriesSum_mem := fun F => seriesSum_mem_symmetricFunctionals }
  obtain ⟨D, hD⟩ := exists_eq_sub_X_smul hS
  choose v hv using exists_segment hS hD
  have h0 : ∀ F, v 0 F = F := fun F => by simp [hv]
  have h1 : ∀ F, (v 1 F).1 = u F.1 := fun F => by simp [hv, hD]
  have hd : ∀ m (F : symmetricFunctionals ι (G.boundaryData η)), HasDegree m F.1 →
      HasDegree m (D F).1 := fun m F hF l hl => by
    have h := congrFun (hD F) l
    rw [(hu F.1 F.2.1 F.2.2).2.2.2.2.1 m hF l hl] at h
    have h' : (F - (PowerSeries.X : StateRing) • D F).1 l = F.1 l - PowerSeries.X * (D F).1 l :=
      rfl
    rw [h', hF l hl, zero_sub, zero_eq_neg] at h
    exact PowerSeries.X_mul_cancel (h.trans (mul_zero _).symm)
  have hadd := StatementNotions.BVBFV.boundaryOperator_add (V := V) (oN := oN)
    (G := G.boundaryData G.eta) hn hA
  have hsmul := QuantisationTheory.BVBFV.StateScaling.boundaryOperator_smul (V := V) (oN := oN)
    (G := G.boundaryData G.eta)
  obtain ⟨τ, Ω, U, h₀, h, h'⟩ := exists_solution hv
    { toFun := fun F => ⟨boundaryOperator V (G.boundaryData G.eta) oN F.1, hΩ F.1 F.2⟩
      map_add' := fun F F' => Subtype.ext (hadd F.1 F'.1)
      map_smul' := fun a F => Subtype.ext (hsmul a F.1) }
  refine ⟨τ, Ω, U, fun F m hm l hl => h₀ F l fun k => ?_, fun F => ⟨?_, ?_, ?_, ?_⟩, h'⟩
  · have hk : ∀ k, HasDegree m ((D ^ k) F).1 := fun k => by
      induction k with
      | zero => exact hm
      | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hd m _ ih
    exact hk (k + 1) l hl
  · rw [(h 0 F).1, h0, (v 0).symm_apply_eq.2 (h0 F).symm]
    rfl
  · obtain ⟨F, rfl⟩ := (v 1).surjective F
    rw [(h 1 _).1, LinearEquiv.symm_apply_apply, h1, h1]
    exact (hu F.1 F.2.1 F.2.2).2.2.2.2.2.2
  · rw [(h 0 F).2, h0]
  · rw [(h 1 F).2, h1]

end BVBFV

end
