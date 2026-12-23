/-
Diagonalizable groups acting on the symplectic plane.
-/
import Canon.Lemmas.ComplementaryLemmas.HamiltonianSpace.PoissonCoaction
import Canon.Lemmas.Poisson.PlaneBracket
import Canon.RepresentationTheory.GeometricLanglands.Relative.Anomaly
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Hamiltonian actions on the plane

The diagonalizable group `D = Spec k[Λ]` acts on the symplectic plane by a character `w` on `x` and
its inverse on `y`. This is a Hamiltonian space with moment map `x y`, over every field and also for
finite groups `D`.

## Main results

* `ComplementaryLemmas.nondegenerate_planeBracket`: the plane is symplectic.
* `ComplementaryLemmas.weightPlane`: the Hamiltonian space.
-/

noncomputable section

open HopfAlgebra MvPolynomial PoissonPlane TensorProduct WithConv

namespace ComplementaryLemmas

variable {k : Type*} [Field k]

/-- The bracket of the symplectic plane is nondegenerate. -/
theorem nondegenerate_planeBracket : (planeBracket (1 : Plane k)).Nondegenerate := by
  have hD (f : Plane k) : (planeBracket (1 : Plane k)).hamiltonianDerivation.liftKaehlerDifferential
      (KaehlerDifferential.D k _ f) = (planeBracket 1).hamiltonian f :=
    Derivation.liftKaehlerDifferential_comp_D _ _
  have key (a b g : Plane k) :
      (planeBracket (1 : Plane k)).hamiltonianDerivation.liftKaehlerDifferential
        (a • KaehlerDifferential.D k _ (X 0) + b • KaehlerDifferential.D k _ (X 1)) g =
      a * pderiv 1 g - b * pderiv 0 g := by
    rw [map_add, map_smul, map_smul, hD, hD]
    change a * (planeBracket (1 : Plane k)).bracket (X 0) g +
      b * (planeBracket (1 : Plane k)).bracket (X 1) g = _
    simp [planeBracket_apply, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    ring
  have rep (w : Ω[Plane k⁄k]) : ∃ a b : Plane k,
      w = a • KaehlerDifferential.D k _ (X 0) + b • KaehlerDifferential.D k _ (X 1) := by
    have := (KaehlerDifferential.mvPolynomialBasis k (Fin 2)).sum_repr w
    rw [Fin.sum_univ_two] at this
    simp only [KaehlerDifferential.mvPolynomialBasis_apply] at this
    exact ⟨_, _, this.symm⟩
  have h01 : pderiv 0 (X 1 : Plane k) = 0 := pderiv_X_of_ne (by decide)
  have h10 : pderiv 1 (X 0 : Plane k) = 0 := pderiv_X_of_ne (by decide)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨a, b, rfl⟩ := rep w
    have h0 := key a b (X 0)
    have h1 := key a b (X 1)
    rw [hw] at h0 h1
    simp [h01, h10] at h0 h1
    simp [h0, ← h1]
  · intro D
    refine ⟨D (X 1) • KaehlerDifferential.D k _ (X 0) + (-D (X 0)) • KaehlerDifferential.D k _ (X 1),
      MvPolynomial.derivation_ext fun i => ?_⟩
    rw [key]
    fin_cases i <;> simp [h01, h10]

/-- The contraction `(φ ⊗ id) : H ⊗ A → A` with a linear form. -/
abbrev contract {H A : Type*} [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
    (φ : H →ₗ[k] k) : H ⊗[k] A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A

/-- The product rule for the contraction with a tangent vector at `1`. -/
theorem contract_mul {H A : Type*} [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
    (ξ : tangentAtOne k H) (y z : H ⊗[k] A) :
    contract (ξ : H →ₗ[k] k) (y * z) = contract Coalgebra.counit y * contract (ξ : H →ₗ[k] k) z +
      contract Coalgebra.counit z * contract (ξ : H →ₗ[k] k) y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [add_mul, map_add, hy, hy']; ring
  | tmul h a =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [mul_add, map_add, hz, hz']; ring
    | tmul h' a' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, contract, LinearMap.coe_comp,
        LinearEquiv.coe_coe, Function.comp_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        (mem_tangentAtOne k H).1 ξ.2, Algebra.smul_def, map_add, map_mul]
      ring

/-- The infinitesimal action `f ↦ (ξ ⊗ id) (ρ f)` of a tangent vector at `1` is a derivation. -/
def actionDerivation {H A : Type*} [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
    (X : ComoduleAlgebra k H A) (ξ : tangentAtOne k H) : Derivation k A A :=
  Derivation.mk' (contract (ξ : H →ₗ[k] k) ∘ₗ X.coaction.toLinearMap) fun f g => by
    have hε (f : A) : contract Coalgebra.counit (X.coaction f) = f := LinearMap.congr_fun X.counit f
    change contract (ξ : H →ₗ[k] k) (X.coaction (f * g)) =
      f • contract (ξ : H →ₗ[k] k) (X.coaction g) + g • contract (ξ : H →ₗ[k] k) (X.coaction f)
    rw [map_mul, contract_mul, hε, hε, smul_eq_mul, smul_eq_mul]

variable (k) {Λ : Type*} [AddCommGroup Λ]

/-- The coaction `x ↦ t^v ⊗ x`, `y ↦ t^w ⊗ y` of the group of characters `Λ` on the plane. -/
def weightCoaction (v w : Λ) : Plane k →ₐ[k] AddMonoidAlgebra k Λ ⊗[k] Plane k :=
  aeval ![AddMonoidAlgebra.single v 1 ⊗ₜ X 0, AddMonoidAlgebra.single w 1 ⊗ₜ X 1]

/-- The weight of `x`. -/
theorem weightCoaction_X_zero (v w : Λ) :
    weightCoaction k v w (X 0) = AddMonoidAlgebra.single v 1 ⊗ₜ X 0 := by
  simp [weightCoaction]

/-- The weight of `y`. -/
theorem weightCoaction_X_one (v w : Λ) :
    weightCoaction k v w (X 1) = AddMonoidAlgebra.single w 1 ⊗ₜ X 1 := by
  simp [weightCoaction]

/-- The group of characters `Λ` acts on the plane, on `x` by `v` and on `y` by `w`. -/
def weightVariety (v w : Λ) : ComoduleAlgebra k (AddMonoidAlgebra k Λ) (Plane k) where
  coaction := weightCoaction k v w
  coassoc := by
    have h : (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k (AddMonoidAlgebra k Λ))
          (AlgHom.id k (Plane k))).comp (weightCoaction k v w) =
        (Algebra.TensorProduct.assoc k k k (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k Λ)
          (Plane k)).symm.toAlgHom.comp ((Algebra.TensorProduct.map
            (AlgHom.id k (AddMonoidAlgebra k Λ)) (weightCoaction k v w)).comp
              (weightCoaction k v w)) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i <;> simp [weightCoaction]
    exact congrArg AlgHom.toLinearMap h
  counit := by
    have h : (Algebra.TensorProduct.lid k (Plane k)).toAlgHom.comp ((Algebra.TensorProduct.map
          (Bialgebra.counitAlgHom k (AddMonoidAlgebra k Λ)) (AlgHom.id k (Plane k))).comp
            (weightCoaction k v w)) = AlgHom.id k _ := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i <;> simp [weightCoaction]
    exact congrArg AlgHom.toLinearMap h

variable {k}

/-- A character and its inverse. -/
theorem single_mul_single_neg (w : Λ) :
    (AddMonoidAlgebra.single w 1 * AddMonoidAlgebra.single (-w) 1 : AddMonoidAlgebra k Λ) = 1 := by
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, ← AddMonoidAlgebra.one_def]

/-- A tangent vector at `1` takes opposite values on inverse characters. -/
theorem tangent_single_neg (ξ : tangentAtOne k (AddMonoidAlgebra k Λ)) (w : Λ) :
    ξ.1 (AddMonoidAlgebra.single (-w) 1) = -ξ.1 (AddMonoidAlgebra.single w 1) := by
  have h := (mem_tangentAtOne k _).1 ξ.2 (AddMonoidAlgebra.single w 1)
    (AddMonoidAlgebra.single (-w) 1)
  have h1 := (mem_tangentAtOne k _).1 ξ.2 1 1
  rw [single_mul_single_neg] at h
  simp only [mul_one, Bialgebra.counit_one, one_mul] at h1
  simp only [AddMonoidAlgebra.counit_single, CommSemiring.counit_apply, one_mul] at h
  linear_combination -h - h1

variable (k) in
/-- The comoment map `ξ ↦ ξ(t^w) x y`. -/
def weightComoment (w : Λ) : tangentAtOne k (AddMonoidAlgebra k Λ) →ₗ[k] Plane k where
  toFun ξ := ξ.1 (AddMonoidAlgebra.single w 1) • (X 0 * X 1)
  map_add' ξ η := by simp [add_smul]
  map_smul' c ξ := by simp [mul_smul]

variable (k) in
/-- The group of characters `Λ` acts on the symplectic plane, by `w` on `x` and by `w⁻¹` on `y`, with
moment map `x y`. -/
def weightPlane (w : Λ) : HamiltonianSpace k (AddMonoidAlgebra k Λ) (Plane k) where
  toComoduleAlgebra := weightVariety k w (-w)
  poisson := planeBracket 1
  nondegenerate := nondegenerate_planeBracket
  symplectic := map_bracket_of_adjoin _ (adjoin_range_X (R := k) (σ := Fin 2)) (by
    have h01 : pderiv 0 (X 1 : Plane k) = 0 := pderiv_X_of_ne (by decide)
    have h10 : pderiv 1 (X 0 : Plane k) = 0 := pderiv_X_of_ne (by decide)
    have h (w : Λ) := single_mul_single_neg (k := k) w
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    change weightCoaction k w (-w) _ = LinearMap.BilinMap.baseChange _ _
      (weightCoaction k w (-w) _) (weightCoaction k w (-w) _)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, weightCoaction_X_zero, weightCoaction_X_one,
        LinearMap.BilinMap.baseChange_tmul, planeBracket_apply, h01, h10, pderiv_X_self, h,
        mul_comm (AddMonoidAlgebra.single (-w) (1 : k))] <;>
      simp [Algebra.TensorProduct.one_def, tmul_neg])
  comoment := weightComoment k w
  isMoment ξ f := by
    have h01 : pderiv 0 (X 1 : Plane k) = 0 := pderiv_X_of_ne (by decide)
    have h10 : pderiv 1 (X 0 : Plane k) = 0 := pderiv_X_of_ne (by decide)
    have e : (planeBracket 1).hamiltonian (weightComoment k w ξ) =
        -actionDerivation (weightVariety k w (-w)) ξ := by
      refine MvPolynomial.derivation_ext fun i => ?_
      have hi : actionDerivation (weightVariety k w (-w)) ξ (X i) =
        contract ξ.1 (weightCoaction k w (-w) (X i)) := rfl
      change (planeBracket 1).bracket (weightComoment k w ξ) (X i) =
        -(actionDerivation (weightVariety k w (-w)) ξ (X i))
      rw [hi]
      fin_cases i
      · simp [weightCoaction, weightComoment, planeBracket_apply, h10]
      · simp [weightCoaction, weightComoment, planeBracket_apply, h01, tangent_single_neg]
    exact congrArg (fun D : Derivation k (Plane k) (Plane k) => D f) e
  equivariant ξ η ζ h := by
    have hζ : ζ.1 (AddMonoidAlgebra.single w 1) = 0 := by
      rw [h]
      simp [convBracket, mul_comm]
    simp only [weightComoment, LinearMap.coe_mk, AddHom.coe_mk, hζ, zero_smul, map_smul,
      LinearMap.smul_apply, (planeBracket 1).bracket_self, smul_zero]
  equivariant_point R _ _ g ξ t h := by
    have h1 := congrArg (fun φ => φ.ofConv (AddMonoidAlgebra.single w 1)) h
    have hg : g (AddMonoidAlgebra.single w 1) * g (AddMonoidAlgebra.single (-w) 1) = 1 := by
      rw [← map_mul, single_mul_single_neg, map_one]
    have ht (t : R ⊗[k] tangentAtOne k (AddMonoidAlgebra k Λ)) :
        (weightComoment k w).lTensor R t =
          tangentAtOneForm k _ R t (AddMonoidAlgebra.single w 1) ⊗ₜ (X 0 * X 1) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t u ht hu => simp only [map_add, ht, hu, LinearMap.add_apply, add_tmul]
      | tmul r η => simp [weightComoment, tangentAtOneForm, smul_tmul]
    have hξ : tangentAtOneForm k _ R t (AddMonoidAlgebra.single w 1) =
        algebraMap k R (ξ.1 (AddMonoidAlgebra.single w 1)) := by
      simp only [LinearMap.convMul_apply, AddMonoidAlgebra.comul_single] at h1
      simp at h1
      linear_combination g (AddMonoidAlgebra.single (-w) 1) * -h1 +
        (algebraMap k R (ξ.1 (AddMonoidAlgebra.single w 1)) -
          tangentAtOneForm k _ R t (AddMonoidAlgebra.single w 1)) * hg
    change g.toLinearMap.rTensor _ (weightCoaction k w (-w) (weightComoment k w ξ)) = _
    rw [ht, hξ]
    simp only [weightComoment, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_mul,
      weightCoaction_X_zero, weightCoaction_X_one, Algebra.TensorProduct.tmul_mul_tmul,
      single_mul_single_neg, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one,
      Algebra.algebraMap_eq_smul_one, smul_tmul']

end ComplementaryLemmas

end
