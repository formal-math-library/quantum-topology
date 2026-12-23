import Canon.Lemmas.ClassicalLanglands.Exponential.Action
import Canon.RingTheory.WeylAlgebra.Holonomic
import Canon.Lemmas.ClassicalLanglands.Exponential.Polynomial
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The exponential D-module on the line

In characteristic zero the exponential module is holonomic and simple, and it is not the
structure sheaf, which has a horizontal section.

## Main results

* `AffineDModule.holonomic_exponential`
* `AffineDModule.isSimpleModule_exponential`
* `AffineDModule.isEmpty_exponential_iso_structureSheaf`
-/

noncomputable section

open CategoryTheory MvPolynomial

universe u

namespace AffineDModule

variable {k : Type u} [Field k]

/-- A D-module is holonomic if it is so for some compatible structure over the constants which is
the one restricted along the constants. -/
theorem holonomic_of_module_eq {ι : Type} [Fintype ι] {M : ModuleCat.{u} (WeylAlgebra k ι)}
    {iM : Module k M} (e : Module.restrictScalars k (WeylAlgebra k ι) M = iM)
    {tM : @IsScalarTower k (WeylAlgebra k ι) M _ _ iM.toSMul}
    (h : @WeylAlgebra.IsHolonomic k _ ι _ M _ iM _ tM) : WeylAlgebra.holonomic k ι M := by
  subst e
  exact h

variable (k)

/-- The exponential module is holonomic. -/
theorem holonomic_exponential : WeylAlgebra.holonomic k (Fin 1) (exponential k) := by
  let _ : Module (WeylAlgebra k (Fin 1)) (MvPolynomial (Fin 1) k) := (exponential k).isModule
  have : IsScalarTower k (WeylAlgebra k (Fin 1)) (MvPolynomial (Fin 1) k) :=
    IsScalarTower.of_algebraMap_smul fun c p => algebraMap_smul_expSection c p
  have hfin : Module.Finite (WeylAlgebra k (Fin 1)) (MvPolynomial (Fin 1) k) := by
    refine ⟨{1}, Submodule.eq_top_iff'.2 fun p => ?_⟩
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨WeylAlgebra.ofPolynomial p,
      (ofPolynomial_smul_expSection p 1).trans (congrArg expSection (mul_one p))⟩
  have h := ExponentialOperator.isHolonomic_of_degree (k := k) (ι := Fin 1) hfin
    (fun i p => by
      have e : (WeylAlgebra.X i : WeylAlgebra k (Fin 1)) • p = MvPolynomial.X i * p := by
        rw [← WeylAlgebra.ofPolynomial_X]
        exact ofPolynomial_smul_expSection _ p
      rw [e]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, add_comm])
    (fun i p => by
      obtain rfl := Subsingleton.elim i 0
      rw [show (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • p = pderiv 0 p + p from
        D_smul_expSection 0 p]
      refine (totalDegree_add _ _).trans (max_le ?_ (Nat.le_succ _))
      by_cases hp : pderiv (0 : Fin 1) p = 0
      · simp [hp]
      · exact (ExponentialOperator.totalDegree_pderiv_lt hp).le.trans (Nat.le_succ _))
  have e := Module.ext' (Module.restrictScalars k (WeylAlgebra k (Fin 1)) (exponential k))
    (inferInstanceAs (Module k (MvPolynomial (Fin 1) k)))
    fun c p => algebraMap_smul_expSection c p
  exact holonomic_of_module_eq (M := exponential k) e h

/-- In characteristic zero the exponential module is simple. -/
theorem isSimpleModule_exponential [CharZero k] :
    IsSimpleModule (WeylAlgebra k (Fin 1)) (exponential k) := by
  have : Nontrivial (exponential k) := inferInstanceAs (Nontrivial (MvPolynomial (Fin 1) k))
  rw [isSimpleModule_iff]
  refine ⟨fun N => ?_⟩
  let N' : Submodule k (MvPolynomial (Fin 1) k) :=
    { carrier := {p | expSection p ∈ N}
      add_mem' := fun hp hq => N.add_mem hp hq
      zero_mem' := N.zero_mem
      smul_mem' := fun c p hp => by
        have := N.smul_mem (algebraMap k (WeylAlgebra k (Fin 1)) c) hp
        exact (congrArg (· ∈ N) (algebraMap_smul_expSection c p)).mp this }
  have hN' := ExponentialOperator.eq_bot_or_eq_top (fun _ : Fin 1 => (1 : k)) N'
    (fun i p hp => by
      have := N.smul_mem (WeylAlgebra.ofPolynomial (MvPolynomial.X i)) hp
      exact (congrArg (· ∈ N) (ofPolynomial_smul_expSection (MvPolynomial.X i) p)).mp this)
    (fun i p hp => by
      obtain rfl := Subsingleton.elim i 0
      have := N.smul_mem (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) hp
      show pderiv 0 p + (1 : k) • p ∈ N'
      rw [one_smul]
      exact (congrArg (· ∈ N) (D_smul_expSection 0 p)).mp this)
  rcases hN' with h | h
  · left
    refine eq_bot_iff.2 fun x hx => ?_
    have hx' : (show MvPolynomial (Fin 1) k from x) ∈ N' := hx
    rw [h, Submodule.mem_bot] at hx'
    exact hx'
  · right
    refine eq_top_iff.2 fun x _ => ?_
    have hx' : (show MvPolynomial (Fin 1) k from x) ∈ N' := by rw [h]; trivial
    exact hx'

/-- In characteristic zero the exponential module is not the structure sheaf. -/
theorem isEmpty_exponential_iso_structureSheaf [CharZero k] :
    IsEmpty (exponential k ≅ structureSheaf k (Fin 1)) := by
  refine ⟨fun e => ?_⟩
  let one : structureSheaf k (Fin 1) := functionSection (1 : MvPolynomial (Fin 1) k)
  have h1 : (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • one = 0 :=
    (D_smul_functionSection 0 1).trans (congrArg functionSection (pderiv_one))
  have h2 : e.inv one = (0 : exponential k) := by
    have h : (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) •
        expSection (show MvPolynomial (Fin 1) k from e.inv one) = 0 := by
      show (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • e.inv one = 0
      rw [← map_smul, h1, map_zero]
    refine ExponentialOperator.injective_pderiv_add_smul (one_ne_zero (α := k)) (0 : Fin 1)
      (a₁ := show MvPolynomial (Fin 1) k from e.inv one) (a₂ := 0) ?_
    rw [map_zero]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      Derivation.coeFn_coe, one_smul]
    exact (D_smul_expSection 0 _).symm.trans h
  have h3 : one = 0 := by
    rw [← e.inv_hom_id_apply one, h2, map_zero]
  exact one_ne_zero (α := MvPolynomial (Fin 1) k) h3

end AffineDModule

end
