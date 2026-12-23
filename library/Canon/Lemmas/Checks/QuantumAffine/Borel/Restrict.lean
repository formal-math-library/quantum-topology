import Canon.Lemmas.GarsideBaxter.Prefundamental.Restriction
import Canon.Lemmas.QuantumAffine.DrinfeldTuple
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringSimple

/-!
# Finite-dimensional modules and the Borel algebra

Restriction to the Borel algebra takes the simple type 1 modules to the modules `L(Ψ)` whose
ℓ-weight is `Ψ_i(z) = q_i ^ deg P_i * P_i (z q_i⁻¹) / P_i (z q_i)` for polynomials `P_i` of constant
term `1`. The action of the quantum affine algebra is the only one that extends that of the Borel
algebra.

## Main definitions

* `Checks.QuantumAffine.Borel.polynomialLWeight`: the ℓ-weight of a tuple of polynomials.

## Main results

* `Checks.QuantumAffine.Borel.exists_linearMap`: the action extends in at most one way.
* `Checks.QuantumAffine.Borel.exists_restrict_isSimpleOfLWeight`: the modules `L(Ψ)` extend.
* `Checks.QuantumAffine.Borel.exists_polynomials`: they are the restrictions of simple modules.
-/

open QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter
open scoped ModuleCat

namespace Checks.QuantumAffine.Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The ℓ-weight `q_i ^ deg P_i * P_i (z q_i⁻¹) / P_i (z q_i)` of a tuple of polynomials. -/
noncomputable def polynomialLWeight (C : CartanDatum I) (q : ℂˣ) (P : I → Polynomial ℂ) (i : I) :
    PowerSeries ℂ :=
  PowerSeries.C ((qPow C q i : ℂ) ^ (P i).natDegree) *
    ((P i).comp (Polynomial.C (((qPow C q i)⁻¹ : ℂˣ) : ℂ) * Polynomial.X) : Polynomial ℂ) *
      (((P i).comp (Polynomial.C (qPow C q i : ℂ) * Polynomial.X) : Polynomial ℂ) :
        PowerSeries ℂ)⁻¹

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- A linear map that commutes with the Borel algebra commutes with the quantum affine algebra. -/
theorem exists_linearMap {V W : TypeOneModule C q}
    (φ : Borel.restrict C q V →ₗ[borel C q] Borel.restrict C q W) :
    ∃ ψ : V →ₗ[QuantumAffine C q] W,
      ∀ v, Baxter.toRestrict W (ψ v) = φ (Baxter.toRestrict V v) := by
  let φ₀ : V →ₗ[ℂ] W := (Baxter.toRestrict W).symm.toLinearMap ∘ₗ φ.restrictScalars ℂ ∘ₗ
    (Baxter.toRestrict V).toLinearMap
  let P : TypeOneModule C q := QuantumAffineExampleModules.prodModule V W
  let N : Submodule ℂ P := φ₀.graph
  have hφ : ∀ v, Baxter.toRestrict W (φ₀ v) = φ (Baxter.toRestrict V v) := fun v =>
    (Baxter.toRestrict W).apply_symm_apply _
  have hN : ∀ z ∈ (borel C q).map P.loopEnd, N ≤ N.comap z := by
    rintro _ ⟨b, hb, rfl⟩ p (hp : p.2 = φ₀ p.1)
    obtain ⟨u, rfl⟩ : ∃ u, toLoop C q u = b := RingQuot.mkAlgHom_surjective ℂ _ b
    change P.loopEnd (toLoop C q u) p ∈ N
    rw [Baxter.loopEnd_toLoop_apply]
    have h : u • φ₀ p.1 = φ₀ (u • p.1) := (Baxter.toRestrict W).injective <| by
      rw [hφ, ← Baxter.smul_toRestrict W u hb, ← Baxter.smul_toRestrict V u hb, hφ, map_smul]
    exact (congrArg (u • ·) hp).trans h
  have hst := smul_mem_of_isStable P.typeOne.1 (qPow_sub_inv_ne_zero hq) (N := N)
    ⟨fun i n => hN _ (Prefundamental.loopEnd_x_mem hC hind hq P 1 i n),
      fun i n => hN _ (Prefundamental.loopEnd_x_mem hC hind hq P (-1) i n), fun y => hN _ (by
        rcases y with y | y <;> exact Prefundamental.loopEnd_phiMode_mem hC hind hq P _ y.1 y.2)⟩
  exact ⟨{ φ₀ with map_smul' := fun a v => (hst a (v, φ₀ v) rfl).symm }, hφ⟩

/-- The restriction of a simple type 1 module with a highest ℓ-weight vector. -/
theorem isSimpleOfLWeight_restrict {V : TypeOneModule C q} [IsSimpleModule (QuantumAffine C q) V]
    {P : I → Polynomial ℂ} {v : V} (hv : IsHighestLWeightVector C q V P v) :
    Borel.IsSimpleOfLWeight C q (Borel.restrict C q V) (polynomialLWeight C q P) := by
  have := Prefundamental.isSimpleModule_restrict hC hind hq V
  have h0 : Baxter.toRestrict V v ≠ 0 := fun h => hv.1 ((LinearEquiv.map_eq_zero_iff _).1 h)
  refine ⟨this, GarsideBaxter.Borel.isHighestLWeight_of_generator h0
    (IsSimpleModule.span_singleton_eq_top _ h0) (fun i => ?_) fun i n =>
      ⟨GarsideBaxter.Borel.phi_mem_borel hC hind hq i n, ?_⟩⟩
  · exact (Baxter.smul_toRestrict V (x C q 1 i 0) (Borel.e C q i).2 v).trans
      (by rw [hv.2.2.1, map_zero])
  · obtain ⟨h1, Ψ, hΨ, hP, -⟩ := hv.2.2.2 i
    have hΨ' : Ψ 1 = polynomialLWeight C q P i := by
      rw [polynomialLWeight, PowerSeries.eq_mul_inv_iff_mul_eq, hP, Polynomial.coe_mul,
        Polynomial.coe_C]
      rw [Polynomial.coeff_zero_eq_eval_zero] at h1
      simp [Polynomial.coeff_zero_eq_eval_zero, h1]
    rw [Baxter.smul_toRestrict, ← map_smul, ← hΨ', ← hΨ]
    simp

/-- **The modules `L(Ψ)`** of the ℓ-weights of polynomials are restrictions of type 1 modules. -/
theorem exists_restrict_isSimpleOfLWeight {P : I → Polynomial ℂ} (hP : ∀ i, (P i).coeff 0 = 1) :
    ∃ V : TypeOneModule C q, IsSimpleModule (QuantumAffine C q) V ∧
      Borel.IsSimpleOfLWeight C q (Borel.restrict C q V) (polynomialLWeight C q P) := by
  obtain ⟨V, _, _, _, _, hf, hs, h1, -, -, v, hv, -⟩ := exists_simple_typeOne_of_isDrinfeldTuple.{0}
    (q := q) hC (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩))
    (P := fun i => (P i).comp (Polynomial.C (qPow C q i : ℂ) * Polynomial.X)) fun i => by
      simpa [Polynomial.coeff_zero_eq_eval_zero] using hP i
  let W : TypeOneModule C q := @TypeOneModule.mk _ C q V _ _ _ _ hf h1
  have : IsSimpleModule (QuantumAffine C q) W := hs
  refine ⟨W, hs, isSimpleOfLWeight_restrict hC hind hq (v := v) ?_⟩
  have hfr : (fun i => frPolynomial C q i ((P i).comp
      (Polynomial.C (qPow C q i : ℂ) * Polynomial.X))) = P := funext fun i => by
    simp [frPolynomial, Polynomial.comp_assoc, ← mul_assoc, ← map_mul]
  rw [← hfr]
  exact hv

/-- **Every simple type 1 module** restricts to such a module `L(Ψ)`. -/
theorem exists_polynomials (V : TypeOneModule C q) [IsSimpleModule (QuantumAffine C q) V] :
    ∃ P : I → Polynomial ℂ, (∀ i, (P i).coeff 0 = 1) ∧
      Borel.IsSimpleOfLWeight C q (Borel.restrict C q V) (polynomialLWeight C q P) := by
  obtain ⟨P, -, -, v, hv, -⟩ := exists_hasDrinfeldTuple hC hq V.typeOne
  exact ⟨_, fun i => (hv.2.2.2 i).1, isSimpleOfLWeight_restrict hC hind hq hv⟩

end Checks.QuantumAffine.Borel
