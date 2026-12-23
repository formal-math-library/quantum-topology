/-
The image of the gluing map of balanced Chekhov–Fock algebras.
-/
import Canon.QuantumTrace.GluingHom
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The image of the gluing map of balanced Chekhov–Fock algebras

Every edge of an ideal triangulation grades the balanced Chekhov–Fock algebra by the exponent at
that edge, so the Laurent polynomials coact on the algebra.  When two boundary edges are glued, the
balanced algebra of the glued surface is the equaliser of the two coactions.

## Main definitions

* `Checks.GluingExactness.edgeCoaction`: the coaction of an edge.

## Main results

* `Checks.GluingExactness.edgeCoaction_monomial`: its values at the monomials.
* `Checks.GluingExactness.mem_range_balancedHom_iff`: the image of the gluing map is the set of
  elements on which the coactions of the two glued edges agree.
-/

open Skein LaurentPolynomial
open scoped TensorProduct

noncomputable section

namespace Checks.GluingExactness

section Torus

variable {R : Type*} [CommRing R] (q : Rˣ) {Λ : Type*} [AddCommGroup Λ] (ω : Λ →+ Λ →+ ℤ)

/-- The coaction of the Laurent polynomials on a quantum torus that is graded by `d`. -/
def coaction (d : Λ →+ ℤ) : QuantumTorus R q ω →ₐ[R] R[T;T⁻¹] ⊗[R] QuantumTorus R q ω :=
  QuantumTorus.lift (fun a => T (d a) ⊗ₜ QuantumTorus.e q ω a)
    (fun a b => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← T_add, QuantumTorus.e_mul_e,
        TensorProduct.tmul_smul, map_add])
    (by rw [map_zero, QuantumTorus.e_zero]; rfl)

/-- The coaction multiplies the generator of the exponent `a` by `T ^ d(a)`. -/
theorem coaction_e (d : Λ →+ ℤ) (a : Λ) :
    coaction q ω d (QuantumTorus.e q ω a) = T (d a) ⊗ₜ QuantumTorus.e q ω a :=
  QuantumTorus.lift_e _ _ _ a

variable {q ω}

/-- Two coactions agree on an element exactly when the two degrees agree on its monomials. -/
theorem coaction_eq_iff (d d' : Λ →+ ℤ) (x : QuantumTorus R q ω) :
    coaction q ω d x = coaction q ω d' x ↔
      ∀ a, QuantumTorus.coeff q ω x a ≠ 0 → d a = d' a := by
  constructor
  · intro h a ha
    let κ : R[T;T⁻¹] ⊗[R] QuantumTorus R q ω →ₗ[R] R[T;T⁻¹] :=
      (TensorProduct.rid R R[T;T⁻¹]).toLinearMap ∘ₗ
        LinearMap.lTensor R[T;T⁻¹] (Finsupp.lapply a ∘ₗ QuantumTorus.coeff q ω)
    have key : ∀ d : Λ →+ ℤ, κ (coaction q ω d x) = QuantumTorus.coeff q ω x a • T (d a) := by
      intro d
      have h1 : κ ∘ₗ (coaction q ω d).toLinearMap =
          (LinearMap.toSpanSingleton R R[T;T⁻¹] (T (d a))) ∘ₗ
            (Finsupp.lapply a ∘ₗ QuantumTorus.coeff q ω) := by
        refine QuantumTorus.linearMap_ext fun b => ?_
        change κ (coaction q ω d (QuantumTorus.e q ω b)) = QuantumTorus.coeff q ω _ a • T (d a)
        rw [coaction_e, QuantumTorus.coeff_e]
        change (QuantumTorus.coeff q ω _ a) • T (d b) = _
        rw [QuantumTorus.coeff_e]
        by_cases hb : b = a
        · rw [hb]
        · rw [Finsupp.single_eq_of_ne (Ne.symm hb), zero_smul, zero_smul]
      exact LinearMap.congr_fun h1 x
    have h2 := congrArg degree ((key d).symm.trans ((congrArg κ h).trans (key d')))
    rw [smul_eq_C_mul, smul_eq_C_mul, degree_C_mul_T _ _ ha, degree_C_mul_T _ _ ha] at h2
    exact WithBot.coe_injective h2
  · intro h
    have hx := (QuantumTorus.basis q ω).linearCombination_repr x
    rw [QuantumTorus.coeff_eq_repr, Finsupp.linearCombination_apply, Finsupp.sum] at hx
    rw [← hx, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [QuantumTorus.basis_apply, map_smul, map_smul, coaction_e, coaction_e,
      h a (Finsupp.mem_support_iff.1 ha)]

end Torus

section Edge

open Surface

variable {R : Type*} [CommRing R] (w : Rˣ) {F E : Type*} [Fintype F] (side : F → Fin 3 → E)

/-- The exponent at the edge `a` of a balanced monomial. -/
def exponentAt (a : E) : balancedExponents side →+ ℤ :=
  (Pi.evalAddMonoidHom (fun _ => ℤ) a).comp (balancedExponents side).subtype

/-- The balanced algebra is the quantum torus of the balanced exponents. -/
def balancedEquiv : QuantumTorus R w (((edgeForm side).compl₂ (balancedExponents side).subtype).comp
    (balancedExponents side).subtype) ≃ₐ[R] ChekhovFock.balanced (R := R) w side :=
  QuantumTorus.latticeEquiv w (edgeForm side) (balancedExponents side)

/-- The coaction of the Laurent polynomials on the balanced algebra at the edge `a`. -/
def edgeCoaction (a : E) : ChekhovFock.balanced (R := R) w side →ₐ[R]
    R[T;T⁻¹] ⊗[R] ChekhovFock.balanced (R := R) w side :=
  (Algebra.TensorProduct.map (AlgHom.id R R[T;T⁻¹]) (balancedEquiv w side).toAlgHom).comp
    ((coaction w _ (exponentAt side a)).comp (balancedEquiv w side).symm.toAlgHom)

/-- The coaction at an edge, read in the quantum torus of the balanced exponents, is the coaction
for the grading by the exponent at the edge. -/
theorem edgeCoaction_balancedEquiv (a : E) (x) :
    edgeCoaction (R := R) w side a (balancedEquiv w side x) =
      Algebra.TensorProduct.map (AlgHom.id R R[T;T⁻¹]) (balancedEquiv w side).toAlgHom
        (coaction w _ (exponentAt side a) x) := by
  simp [edgeCoaction]

/-- The coaction at an edge multiplies a monomial by the power of the variable whose exponent is
that of the monomial at the edge. -/
theorem edgeCoaction_monomial (a : E) {k : E → ℤ} (hk : k ∈ balancedExponents side) :
    edgeCoaction w side a ⟨ChekhovFock.monomial w side k,
        ChekhovFock.monomial_mem_balanced w side hk⟩ =
      T (k a) ⊗ₜ (⟨ChekhovFock.monomial w side k, ChekhovFock.monomial_mem_balanced w side hk⟩ :
        ChekhovFock.balanced (R := R) w side) := by
  have h := edgeCoaction_balancedEquiv (R := R) w side a (QuantumTorus.e w _ ⟨k, hk⟩)
  rw [coaction_e, Algebra.TensorProduct.map_tmul] at h
  have e : balancedEquiv (R := R) w side (QuantumTorus.e w _ ⟨k, hk⟩) =
      ⟨ChekhovFock.monomial w side k, ChekhovFock.monomial_mem_balanced w side hk⟩ :=
    IdealTriangulation.latticeEquiv_e w side ⟨k, hk⟩
  rw [← e]
  exact h

end Edge

section Gluing

open Surface IdealTriangulation

universe u v v'

variable {S₁ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S] {F₁ F : Type v} [Fintype F₁]
  [Fintype F] {E₁ E : Type v'} {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E}
  {R : Type*} [CommRing R]

/-- **The image of the gluing map** of balanced Chekhov–Fock algebras consists of the elements on
which the coactions of the two glued edges agree. -/
theorem mem_range_balancedHom_iff (G : SelfGluing T₁ T) (w : Rˣ)
    (x : ChekhovFock.balanced w T₁.side) :
    x ∈ Set.range (G.balancedHom w) ↔
      edgeCoaction w T₁.side G.edge₁ x = edgeCoaction w T₁.side G.edge₂ x := by
  obtain ⟨y, rfl⟩ := (balancedEquiv (R := R) w T₁.side).surjective x
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id R R[T;T⁻¹])
      (balancedEquiv (R := R) w T₁.side).toAlgHom) :=
    (Algebra.TensorProduct.congr AlgEquiv.refl (balancedEquiv (R := R) w T₁.side)).injective
  rw [edgeCoaction_balancedEquiv, edgeCoaction_balancedEquiv, hinj.eq_iff, coaction_eq_iff]
  have h : balancedEquiv (R := R) w T₁.side y ∈ Set.range (G.balancedHom w) ↔
      y ∈ (QuantumTorus.map (R := R) (q := w) _ G.restrict_edgeForm_eq).range := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(balancedEquiv (R := R) w T.side).symm x, (balancedEquiv w T₁.side).injective hx⟩
    · rintro ⟨x, rfl⟩
      refine ⟨balancedEquiv (R := R) w T.side x, congrArg (balancedEquiv w T₁.side)
        (congrArg (QuantumTorus.map (R := R) (q := w) _ G.restrict_edgeForm_eq)
          ((balancedEquiv (R := R) w T.side).symm_apply_apply x))⟩
  rw [h, QuantumTorus.range_map, QuantumTorus.mem_latticeSubalgebra_iff_coeff]
  refine forall_congr' fun k => ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  refine imp_congr_right fun _ => ⟨?_, fun hk => ?_⟩
  · rintro ⟨k, rfl⟩
    exact congrArg k.1 ((G.edgeMap_eq_iff _ _).2 (.inr (.inl ⟨rfl, rfl⟩)))
  · obtain ⟨k', hk', h'⟩ := G.exists_comp_edgeMap_eq k.2 hk
    exact ⟨⟨k', hk'⟩, Subtype.ext h'⟩

end Gluing

end Checks.GluingExactness

end
