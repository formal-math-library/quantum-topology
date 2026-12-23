import Canon.Lemmas.DerivedGeometry.DeRhamLine.Transport
import Canon.Lemmas.LanglandsStatement.WeylSymbol
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The first Weyl algebra as a module over the polynomials

A module over the Weyl algebra on one index is a module over the polynomials in the coordinate,
and the Weyl algebra itself is free over them, acting on the left, on the powers of `∂`.
-/

noncomputable section

open Polynomial

namespace DerivedGeometry.DeRhamLine

universe u v w

variable {k : Type u} [Field k] {ι : Type v} [Unique ι]
variable (k ι) in
/-- The inclusion of the polynomials in the coordinate. -/
def coordPoly : k[X] →ₐ[k] WeylAlgebra k ι := aeval (WeylAlgebra.X default)

/-- The polynomials act on a module over the Weyl algebra through the coordinate. -/
@[reducible]
def polynomialModule (k : Type u) [Field k] (ι : Type v) [Unique ι] (M : Type w) [AddCommGroup M]
    [Module (WeylAlgebra k ι) M] : Module k[X] M :=
  Module.compHom M (coordPoly k ι).toRingHom

/-- Left multiplication by the polynomials in the coordinate. -/
@[reducible]
def leftPolynomialModule (k : Type u) [Field k] (ι : Type v) [Unique ι] :
    Module k[X] (WeylAlgebra k ι) :=
  polynomialModule k ι (WeylAlgebra k ι)

attribute [local instance] leftPolynomialModule

/-- The isomorphism target of the symbol as iterated polynomials. -/
def iteratedToSymbols : k[X][X] →+* MvPolynomial (ι ⊕ ι) k :=
  eval₂RingHom (aeval (MvPolynomial.X (Sum.inl default))).toRingHom
    (MvPolynomial.X (Sum.inr default))

/-- Iterated polynomials are the polynomials in the two variables. -/
theorem iteratedToSymbols_bijective :
    Function.Bijective (iteratedToSymbols : k[X][X] →+* MvPolynomial (ι ⊕ ι) k) := by
  let ψ : MvPolynomial (ι ⊕ ι) k →ₐ[k] k[X][X] :=
    MvPolynomial.aeval (Sum.elim (fun _ => C X) fun _ => X)
  have h₁ : ψ.toRingHom.comp iteratedToSymbols = RingHom.id k[X][X] := by
    refine Polynomial.ringHom_ext (fun p => ?_) ?_
    · simp only [iteratedToSymbols, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
      rw [← aeval_algHom_apply]
      simp only [ψ, MvPolynomial.aeval_X, Sum.elim_inl]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, hp, hq, map_add]
      | monomial n c => simp [← C_mul_X_pow_eq_monomial, Polynomial.algebraMap_apply]
    · simp [iteratedToSymbols, ψ]
  have h₂ : iteratedToSymbols.comp ψ.toRingHom = RingHom.id (MvPolynomial (ι ⊕ ι) k) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · simp [iteratedToSymbols, ψ, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    · rcases i with i | i <;> simp [iteratedToSymbols, ψ, Unique.eq_default i]
  exact ⟨Function.LeftInverse.injective (g := ψ.toRingHom) fun x => RingHom.congr_fun h₁ x,
    Function.RightInverse.surjective (g := ψ.toRingHom) fun x => RingHom.congr_fun h₂ x⟩

/-- The symbol of `q(X) ∂^j`. -/
theorem symbol_coordPoly_mul_D_pow (q : k[X]) (j : ℕ) :
    WeylAlgebra.symbol k ι (coordPoly k ι q * WeylAlgebra.D default ^ j) =
      iteratedToSymbols (monomial j q) := by
  have hx : coordPoly k ι q =
      Monodromic.Weyl.xPoly (aeval (MvPolynomial.X default) q : MvPolynomial ι k) := by
    rw [← aeval_algHom_apply, Monodromic.Weyl.xPoly, WeylAction.commutingEval_X]
    rfl
  have hd : (WeylAlgebra.D default : WeylAlgebra k ι) ^ j =
      Monodromic.Weyl.dPoly ((MvPolynomial.X default : MvPolynomial ι k) ^ j) := by
    rw [map_pow, Monodromic.Weyl.dPoly, WeylAction.commutingEval_X]
  change WeylAlgebra.symbolAction k ι (_ * _) 1 = _
  rw [map_mul, Module.End.mul_apply, hx, hd, Monodromic.Weyl.action_dPoly_one,
    Monodromic.Weyl.action_xPoly, iteratedToSymbols, coe_eval₂RingHom, eval₂_monomial, map_pow,
    MvPolynomial.rename_X, ← aeval_algHom_apply, MvPolynomial.rename_X]
  rfl

/-- The combinations `∑ q_j(X) ∂^j` give every element exactly once. -/
theorem linearCombination_D_pow_bijective :
    Function.Bijective (Finsupp.linearCombination k[X]
      fun j : ℕ => (WeylAlgebra.D default : WeylAlgebra k ι) ^ j) := by
  refine (Monodromic.Weyl.symbol_bijective.of_comp_iff' _).1 ?_
  have h : (fun l => WeylAlgebra.symbol k ι (Finsupp.linearCombination k[X]
      (fun j : ℕ => (WeylAlgebra.D default : WeylAlgebra k ι) ^ j) l)) =
      fun l => iteratedToSymbols (toFinsuppIso k[X] |>.symm (AddMonoidAlgebra.ofCoeff l)) := by
    funext l
    induction l using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, ← map_add, ← map_add]; rfl
    | single j q =>
      rw [Finsupp.linearCombination_single]
      exact symbol_coordPoly_mul_D_pow q j
  rw [Function.comp_def, h]
  exact iteratedToSymbols_bijective.comp
    ((toFinsuppIso k[X]).symm.bijective.comp AddMonoidAlgebra.coeffEquiv.symm.bijective)

/-- The powers of `∂` form a basis of the Weyl algebra over the polynomials. -/
def dPowBasis : Module.Basis ℕ k[X] (WeylAlgebra k ι) :=
  Module.Basis.ofRepr (LinearEquiv.ofBijective _ linearCombination_D_pow_bijective).symm

/-- The basis vectors are the powers of `∂`. -/
theorem dPowBasis_apply (j : ℕ) :
    dPowBasis j = (WeylAlgebra.D default : WeylAlgebra k ι) ^ j := by
  refine (Finsupp.linearCombination_single k[X] 1 j).trans ?_
  rw [one_smul]

end DerivedGeometry.DeRhamLine

end
