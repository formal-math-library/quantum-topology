import Canon.Lemmas.DerivedGeometry.EtaleLift.QuotientHomology
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap

/-!
# The homology of degree zero of `A[x]`

The homology of degree zero of `A[x]` is the polynomial ring over that of `A`, and `A[x]` has
homology in the degrees where `A` has some.

## Main results

* `CommDGAlgCat.bijective_eval₂Hom_adjoinedVariable`
* `CommDGAlgCat.subsingleton_homologyModule_adjoinVariables`
-/

universe u

open CategoryTheory

namespace MvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S} {v : σ → S}

/-- A polynomial ring is one in the translates of its variables by constants. -/
theorem bijective_eval₂Hom_sub (c : σ → R) (h : Function.Bijective (eval₂Hom φ v)) :
    Function.Bijective (eval₂Hom φ fun s => v s - φ (c s)) := by
  let a : MvPolynomial σ R →+* MvPolynomial σ R := eval₂Hom C fun s => X s - C (c s)
  let b : MvPolynomial σ R →+* MvPolynomial σ R := eval₂Hom C fun s => X s + C (c s)
  have hab : a.comp b = RingHom.id _ := ringHom_ext (by simp [a, b]) (by simp [a, b])
  have hba : b.comp a = RingHom.id _ := ringHom_ext (by simp [a, b]) (by simp [a, b])
  have e : eval₂Hom φ (fun s => v s - φ (c s)) = (eval₂Hom φ v).comp a :=
    ringHom_ext (by simp [a]) (by simp [a])
  rw [e]
  exact h.comp (Function.bijective_iff_has_inverse.2 ⟨b, fun x => RingHom.congr_fun hba x,
    fun x => RingHom.congr_fun hab x⟩)

end MvPolynomial

namespace CommDGAlgCat

open MvPolynomial DerivedGeometry

variable {k : Type u} [CommRing k] (A : CommDGAlgCat.{u} k) (σ : Type)

variable {A σ} in
/-- The coefficients of a polynomial cycle. -/
theorem coeff_polynomialCycle (p : MvPolynomial σ (zeroCycles A)) (e : σ →₀ ℕ) :
    ((polynomialCycle A σ p).1 : VariableExtension A σ).coeff e = (coeff e p).1 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e' c =>
    refine (congrArg (fun t : VariableExtension A σ => t.coeff e)
      (polynomialCycle_monomial A σ e' c)).trans ?_
    rw [coeff_monomial]
    split_ifs with h
    · subst h
      simp
    · simp [h]
  | add p p' hp hp' =>
    rw [map_add, coeff_add]
    exact congrArg₂ (· + ·) hp hp'

/-- **The homology of `A[x]` in degree zero** is the polynomial ring over that of `A`. -/
theorem bijective_eval₂Hom_adjoinedVariable :
    Function.Bijective (eval₂Hom (zeroHomologyMap (toAdjoinVariables A σ)).toRingHom fun s =>
      toZeroHomology _ (adjoinedVariable A σ s)) := by
  have e (p : MvPolynomial σ (zeroCycles A)) :
      eval₂Hom (zeroHomologyMap (toAdjoinVariables A σ)).toRingHom (fun s =>
        toZeroHomology _ (adjoinedVariable A σ s)) (map (toZeroHomology A).toRingHom p) =
      toZeroHomology _ (polynomialCycle A σ p) := by
    refine RingHom.congr_fun (f := (eval₂Hom (zeroHomologyMap (toAdjoinVariables A σ)).toRingHom
      fun s => toZeroHomology _ (adjoinedVariable A σ s)).comp (map (toZeroHomology A).toRingHom))
      (g := (toZeroHomology _).toRingHom.comp (polynomialCycle A σ))
      (ringHom_ext (fun r => ?_) fun s => ?_) p
    · simp [polynomialCycle]
    · simp [polynomialCycle]
  refine ⟨(injective_iff_map_eq_zero _).2 fun p hp => ?_, fun z => ?_⟩
  · obtain ⟨p, rfl⟩ := map_surjective (toZeroHomology A).toRingHom Ideal.Quotient.mk_surjective p
    rw [e] at hp
    obtain ⟨w, hw, hd⟩ := (Ideal.Quotient.eq_zero_iff_mem (I := zeroBoundaries _)).1 hp
    refine MvPolynomial.ext _ _ fun i => ?_
    rw [coeff_map, coeff_zero]
    refine (Ideal.Quotient.eq_zero_iff_mem (I := zeroBoundaries A)).2
      ⟨(w : VariableExtension A σ).coeff i, hw i, ?_⟩
    exact (VariableExtension.coeff_d w i).symm.trans
      ((congrArg (fun t : VariableExtension A σ => t.coeff i) hd).trans (coeff_polynomialCycle p i))
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := polynomialCycle_surjective z
    exact ⟨_, e p⟩

variable {A} in
/-- Adjoining variables to an algebra without homology in degree `q` creates none. -/
theorem subsingleton_homologyModule_adjoinVariables {q : ℤ}
    (h : Subsingleton (A.homologyModule q)) :
    Subsingleton ((adjoinVariables A σ).homologyModule q) := by
  suffices h' : ∀ z, z = (0 : (adjoinVariables A σ).homologyModule q) from
    ⟨fun a b => (h' a).trans (h' b).symm⟩
  intro z
  obtain ⟨z, rfl⟩ := toHomologyModule_surjective q z
  refine (toHomologyModule_eq_zero_iff z).2 (((homologyClasses A q).variableClass_eq_zero_iff z).1
    ((CycleClasses.classCoord σ _ _).injective (Finsupp.ext fun e => Subsingleton.elim _ _)))

end CommDGAlgCat
