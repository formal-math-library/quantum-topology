import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Additive
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Product
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Torus
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Characters of the multiplicative and the additive group

A regular function on the multiplicative group that respects products is a power of the coordinate,
and an algebraic homomorphism from the additive to the multiplicative group has derivative zero.
-/

noncomputable section

open HopfAlgebra Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.RegularFunctions

variable {k : Type*} [Field k] [Infinite k]

/-- An algebraic character of the multiplicative group is a power of the coordinate. -/
theorem exists_eq_zpow (χ : kˣ →* k) (hχ : (χ : kˣ → k) ∈ (units k).toSubalgebra) :
    ∃ n : ℤ, ∀ z, χ z = (z ^ n : kˣ) := by
  let p (n : ℤ) : kˣ →* k := (Units.coeHom k).comp (zpowGroupHom n)
  by_contra! h
  have hp : χ ∉ Set.range p := by
    rintro ⟨n, rfl⟩
    obtain ⟨z, hz⟩ := h n
    exact hz rfl
  have hs (f : (units k).Ring) : (fun z => (units k).eval z f) ∈
      Submodule.span k ((fun χ : kˣ →* k => ⇑χ) '' Set.range p) := by
    obtain ⟨q, rfl⟩ := (laurentToUnits_bijective k).2 f
    simp only [eval_laurentToUnits]
    induction q using LaurentPolynomial.induction_on' with
    | add q r hq hr =>
      simp only [map_add]
      exact add_mem hq hr
    | C_mul_T n a =>
      simp only [LaurentPolynomial.eval₂_C_mul_T]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨p n, ⟨n, rfl⟩, rfl⟩)
  exact (linearIndependent_monoidHom kˣ k).notMem_span_image hp (hs ⟨χ, hχ⟩)

/-- An algebraic homomorphism from the additive to the multiplicative group has derivative zero. -/
theorem differential_eq_zero (φ : Multiplicative k →* kˣ)
    (hφ : ∀ f ∈ (units k).toSubalgebra, (fun t => f (φ t)) ∈ (additive k).toSubalgebra) :
    differential φ hφ = 0 := by
  let e := AlgEquiv.ofBijective _ (aeval_additiveCoordinate_bijective k)
  have hu : IsUnit (e.symm (comap φ hφ (unitsCoordinate k : (units k).Ring))) :=
    ((unitsCoordinate k).isUnit.map (comap φ hφ)).map e.symm
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 hu
  refine LieHom.ext fun η => (unitsLieEquiv k).injective ?_
  change PointDerivation.toForm k _ η (comap φ hφ (unitsCoordinate k : (units k).Ring)) = 0
  rw [← e.apply_symm_apply (comap φ hφ _), ← hr]
  change PointDerivation.toForm k _ η (aeval (additiveCoordinate k) (C r)) = 0
  rw [aeval_C, toForm_algebraMap]

end ComplementaryLemmas.RegularFunctions
