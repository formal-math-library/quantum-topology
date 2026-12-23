/-
The Harish-Chandra pair of the affine vector fields on the line and the scalings.
-/
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.AbelianPair
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Comodule
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Derivation.Lie

/-!
# Affine vector fields on the line

The vector fields `(a + b X) d/dX` on the affine line form a Lie algebra of dimension two.  The
multiplicative group acts on it by the scalings of the line, and its Lie algebra is spanned by the
field `X d/dX`.

## Main definitions

All names are in `ComplementaryLemmas`.

* `affineFields`: the Lie algebra of affine vector fields.
* `affineField`: the field `(a + b X) d/dX`.
* `affinePair`: the Harish-Chandra pair of this Lie algebra and the multiplicative group.
-/

noncomputable section

open HopfAlgebra LieAlgebra Polynomial TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

variable (k : Type*) [Field k]

/-- The affine vector fields `(a + b X) d/dX` on the line. -/
def affineFields : LieSubalgebra k (Derivation k k[X] k[X]) where
  carrier := {ξ | ∃ a b : k, ξ X = C a + C b * X}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro ξ η ⟨a, b, h⟩ ⟨c, d, h'⟩
    exact ⟨a + c, b + d, by simp [h, h']; ring⟩
  smul_mem' := by
    rintro r ξ ⟨a, b, h⟩
    exact ⟨r * a, r * b, by simp [h, smul_eq_C_mul]; ring⟩
  lie_mem' := by
    rintro ξ η ⟨a, b, h⟩ ⟨c, d, h'⟩
    refine ⟨a * d - c * b, 0, ?_⟩
    rw [Derivation.commutator_apply, h', h, map_add, map_add, derivation_C, derivation_C, C_mul',
      C_mul', Derivation.map_smul, Derivation.map_smul, h, h']
    simp only [smul_eq_C_mul, map_sub, map_mul, map_zero]
    ring

/-- The field `(a + b X) d/dX`. -/
def affineField : (k × k) ≃ₗ[k] affineFields k where
  toFun p := ⟨mkDerivation k (C p.1 + C p.2 * X), p.1, p.2, mkDerivation_X _ _⟩
  map_add' p q := Subtype.ext (derivation_ext (by
    simp [mkDerivation_X]
    ring))
  map_smul' r p := Subtype.ext (derivation_ext (by
    simp [mkDerivation_X, smul_eq_C_mul]
    ring))
  invFun ξ := ((ξ.1 X).coeff 0, (ξ.1 X).coeff 1)
  left_inv p := by simp [mkDerivation_X]
  right_inv := by
    rintro ⟨ξ, a, b, h⟩
    exact Subtype.ext (derivation_ext (by simp [mkDerivation_X, h]))

/-- The Lie algebra of the affine vector fields has finite dimension. -/
instance : FiniteDimensional k (affineFields k) := (affineField k).finiteDimensional

variable {k}

/-- The value of the field at the coordinate. -/
theorem affineField_X (p : k × k) : (affineField k p).1 X = C p.1 + C p.2 * X :=
  mkDerivation_X _ _

/-- The bracket of two fields. -/
theorem lie_affineField (p q : k × k) :
    ⁅affineField k p, affineField k q⁆ = affineField k (p.1 * q.2 - q.1 * p.2, 0) :=
  Subtype.ext (derivation_ext (by
    rw [LieSubalgebra.coe_bracket, Derivation.commutator_apply, affineField_X, affineField_X,
      affineField_X, map_add, map_add, derivation_C, derivation_C, C_mul', C_mul',
      Derivation.map_smul, Derivation.map_smul, affineField_X, affineField_X]
    simp only [smul_eq_C_mul, map_sub, map_mul, map_zero]
    ring))

/-- A vector of weight `n` for the multiplicative group has an expansion. -/
theorem RegularFunctions.isExpansion_of_weight {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : kˣ → Module.End k V} {a : PointDerivation k (units k).Ring → Module.End k V} {v : V}
    (n : ℤ)
    (hρ : ∀ c, ρ c v = ((c ^ n : kˣ) : k) • v)
    (ha : ∀ ξ, a ξ v = (n * PointDerivation.toForm k (units k).Ring ξ
      (unitsCoordinate k : (units k).Ring)) • v) :
    (units k).IsExpansion ρ a v
      (v ⊗ₜ ((unitsCoordinate k ^ n : (units k).Ringˣ) : (units k).Ring)) :=
  ⟨fun x ↦ by simp [hρ], fun ξ ↦ by
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, toForm_units_zpow, ha]⟩

/-- The derivative of an algebraic representation of the multiplicative group on a vector of weight
`n` is the multiplication by `n`. -/
theorem RegularFunctions.IsAlgebraic.derivative_of_weight {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k kˣ V} {a : PointDerivation k (units k).Ring → Module.End k V}
    (h : (units k).IsAlgebraic ρ a) {v : V} {n : ℤ} (hv : ∀ c, ρ c v = ((c ^ n : kˣ) : k) • v)
    (ξ : PointDerivation k (units k).Ring) :
    a ξ v = (n * PointDerivation.toForm k (units k).Ring ξ
      (unitsCoordinate k : (units k).Ring)) • v := by
  obtain ⟨t, ht⟩ := h.exists_isExpansion v
  have hu := isExpansion_of_weight (ρ := ρ) (a := fun ξ ↦ (n * PointDerivation.toForm k
    (units k).Ring ξ (unitsCoordinate k : (units k).Ring)) • 1) n hv fun ξ ↦ rfl
  rw [← ht.2, ht.unique hu, hu.2]
  rfl

variable (k) in
/-- The multiplicative group acts on the affine vector fields by the scalings of the line. -/
def affineScaling : Representation k kˣ (affineFields k) where
  toFun c := (affineField k).toLinearMap ∘ₗ
    LinearMap.prodMap (((c⁻¹ : kˣ) : k) • .id) .id ∘ₗ (affineField k).symm.toLinearMap
  map_one' := LinearMap.ext fun ξ ↦ by simp
  map_mul' c d := LinearMap.ext fun ξ ↦ by simp [mul_assoc, mul_comm]

/-- The scaling of a field. -/
theorem affineScaling_affineField (c : kˣ) (p : k × k) :
    affineScaling k c (affineField k p) = affineField k (((c⁻¹ : kˣ) : k) * p.1, p.2) := by
  simp [affineScaling]

/-- The scaling of a field is its conjugate by the automorphism `f ↦ f(c X)`. -/
theorem affineScaling_aeval (c : kˣ) (ξ : affineFields k) (f : k[X]) :
    (affineScaling k c ξ).1 (aeval (C (c : k) * X) f) = aeval (C (c : k) * X) (ξ.1 f) := by
  obtain ⟨p, rfl⟩ := (affineField k).surjective ξ
  rw [affineScaling_affineField]
  change mkDerivation k _ _ = aeval _ (mkDerivation k _ _)
  rw [mkDerivation_apply, mkDerivation_apply, smul_eq_mul, smul_eq_mul, map_mul, ← comp_eq_aeval,
    derivative_comp]
  have h : C (c : k) * C ((c⁻¹ : kˣ) : k) = 1 := by rw [← C_mul, ← Units.val_mul]; simp
  simp only [derivative_mul, derivative_C, derivative_X, map_add, map_mul, aeval_C, aeval_X,
    ← C_eq_algebraMap, zero_mul, zero_add, mul_one, ← comp_eq_aeval]
  linear_combination (derivative f).comp (C (c : k) * X) * C p.1 * h

variable (k) in
/-- The fields `b X d/dX`. -/
def scalingField : k →ₗ⁅k⁆ affineFields k where
  toLinearMap := (affineField k).toLinearMap ∘ₗ LinearMap.inr k k k
  map_lie' {a b} := by
    refine Eq.trans ?_ (lie_affineField (0, a) (0, b)).symm
    rw [LieRing.of_associative_ring_bracket, mul_comm b a, sub_self]
    simp

/-- The field `b X d/dX` is the affine field with coefficients `0` and `b`. -/
theorem scalingField_apply (b : k) : scalingField k b = affineField k (0, b) :=
  rfl

/-- The action on the affine vector fields is algebraic, and its derivative is the bracket. -/
theorem isAlgebraic_affineScaling [Infinite k] :
    (RegularFunctions.units k).IsAlgebraic (affineScaling k) fun ξ ↦
      LieAlgebra.ad k (affineFields k) (scalingField k (RegularFunctions.unitsLieEquiv k ξ)) := by
  refine RegularFunctions.isAlgebraic_of_forall_exists fun v ↦ ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := (affineField k).surjective v
  have h : affineField k (a, b) = affineField k (a, 0) + affineField k (0, b) := by
    rw [← map_add]
    simp
  rw [h]
  refine (RegularFunctions.expandable (S := RegularFunctions.units k) (affineScaling k) _).add_mem
    ⟨_, RegularFunctions.isExpansion_of_weight (-1) (fun c ↦ ?_) fun ξ ↦ ?_⟩
    ⟨_, RegularFunctions.isExpansion_of_weight 0 (fun c ↦ ?_) fun ξ ↦ ?_⟩
  · rw [affineScaling_affineField, ← map_smul]
    simp
  · rw [LieAlgebra.ad_apply, scalingField_apply, lie_affineField, ← map_smul]
    simp [RegularFunctions.unitsLieEquiv_apply, mul_comm]
  · rw [affineScaling_affineField, ← map_smul]
    simp
  · rw [LieAlgebra.ad_apply, scalingField_apply, lie_affineField, ← map_smul]
    simp

variable (k) in
/-- The Harish-Chandra pair of the affine vector fields on the line and the scalings of the line,
over an infinite field. -/
def affinePair [Infinite k] : HarishChandraPair k (affineFields k) kˣ where
  regular := RegularFunctions.units k
  Ad := MonoidHom.toHomUnits (affineScaling k)
  map_lie c x y := by
    obtain ⟨p, rfl⟩ := (affineField k).surjective x
    obtain ⟨q, rfl⟩ := (affineField k).surjective y
    simp only [MonoidHom.coe_toHomUnits, affineScaling_affineField, lie_affineField]
    congr 2
    ring
  lieAlgebra := (scalingField k).range
  lieEquiv := (RegularFunctions.unitsLieEquiv k).trans (LieEquiv.ofInjective (scalingField k)
    fun a b h ↦ congrArg Prod.snd ((affineField k).injective h))
  lieEquiv_adjoint c ξ := by
    rw [RegularFunctions.adjoint_eq_self]
    refine Eq.trans ?_ (affineScaling_affineField c (0, RegularFunctions.unitsLieEquiv k ξ)).symm
    rw [mul_zero]
    rfl
  exists_hasDerivative x hx := by
    obtain ⟨ℓ, hℓ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k x).1 hx)
    exact ⟨ℓ, hℓ, isAlgebraic_affineScaling.hasDerivative ℓ⟩

end ComplementaryLemmas
