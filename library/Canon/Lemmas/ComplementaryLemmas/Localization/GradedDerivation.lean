import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Derivations of a graded algebra act on homogeneous fractions

A derivation of a commutative algebra extends to exactly one derivation of every localization, by
the quotient rule.  If the algebra is graded and the derivation has degree zero, the extension takes
fractions of degree zero to fractions of degree zero.

## Main definitions

* `ComplementaryLemmas.Localization.localDerivation`: the extension to a localization.
* `ComplementaryLemmas.Localization.degreeZero`: the Lie algebra of derivations of degree zero.
* `ComplementaryLemmas.Localization.fractionDerivation`: the action on homogeneous fractions.
-/

universe u

noncomputable section

open HomogeneousLocalization

namespace ComplementaryLemmas.Localization

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- The derivation of a localization that extends a derivation of the ring. -/
def localDerivation (S : Submonoid A) (D : Derivation k A A) :
    Derivation k (Localization S) (Localization S) :=
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization S) S
  (((Algebra.linearMap A (Localization S) ∘ₗ D.liftKaehlerDifferential).liftBaseChange
    (Localization S)) ∘ₗ (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A
      (Localization S)).symm.toLinearMap).compDer (KaehlerDifferential.D k (Localization S))

/-- The extended derivation agrees with the derivation on the ring. -/
theorem localDerivation_algebraMap (S : Submonoid A) (D : Derivation k A A) (a : A) :
    localDerivation S D (algebraMap A _ a) = algebraMap A _ (D a) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization S) S
  simp [localDerivation, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

/-- A fraction times its denominator. -/
theorem algebraMap_mul_mk (S : Submonoid A) (a : A) (s : S) :
    algebraMap A (Localization S) s * Localization.mk a s = algebraMap A _ a := by
  rw [Localization.mk_eq_mk', IsLocalization.mk'_spec']

/-- The quotient rule. -/
theorem localDerivation_mk (S : Submonoid A) (D : Derivation k A A) (a : A) (s : S) :
    localDerivation S D (Localization.mk a s) =
      Localization.mk (D a * s - a * D s) (s * s) := by
  have hx := algebraMap_mul_mk S a s
  have h := congrArg (localDerivation S D) hx
  rw [Derivation.leibniz, localDerivation_algebraMap, localDerivation_algebraMap, smul_eq_mul,
    smul_eq_mul] at h
  rw [Localization.mk_eq_mk'_apply (_ - _), IsLocalization.eq_mk'_iff_mul_eq, map_sub, map_mul,
    map_mul, Submonoid.coe_mul, map_mul]
  linear_combination algebraMap A (Localization S) s * h - algebraMap A _ (D s) * hx

/-- Derivations of a localization that agree on the ring are equal. -/
theorem derivation_localization_ext (S : Submonoid A)
    {D D' : Derivation k (Localization S) (Localization S)}
    (h : ∀ a : A, D (algebraMap A _ a) = D' (algebraMap A _ a)) : D = D' := by
  ext x
  induction x with | H x =>
  have hx := algebraMap_mul_mk S x.1 x.2
  have h₁ := congrArg D hx
  have h₂ := congrArg D' hx
  rw [Derivation.leibniz] at h₁ h₂
  refine (IsLocalization.map_units (Localization S) x.2).mul_left_cancel ?_
  rw [h, h] at h₁
  simp only [smul_eq_mul] at h₁ h₂
  linear_combination h₁ - h₂

/-- Localization of derivations respects brackets. -/
theorem localDerivation_lie (S : Submonoid A) (D D' : Derivation k A A) :
    localDerivation S ⁅D, D'⁆ = ⁅localDerivation S D, localDerivation S D'⁆ :=
  derivation_localization_ext S fun a ↦ by
    simp [localDerivation_algebraMap, Derivation.commutator_apply]

/-- Localization of derivations respects sums. -/
theorem localDerivation_add (S : Submonoid A) (D D' : Derivation k A A) :
    localDerivation S (D + D') = localDerivation S D + localDerivation S D' :=
  derivation_localization_ext S fun a ↦ by simp [localDerivation_algebraMap]

/-- Localization of derivations respects multiples. -/
theorem localDerivation_smul (S : Submonoid A) (c : k) (D : Derivation k A A) :
    localDerivation S (c • D) = c • localDerivation S D :=
  derivation_localization_ext S fun a ↦ by simp [localDerivation_algebraMap, Algebra.smul_def,
    IsScalarTower.algebraMap_apply k A (Localization S)]

variable (𝒜 : ℕ → Submodule k A)

/-- The derivations of degree zero of a graded algebra. -/
def degreeZero : LieSubalgebra k (Derivation k A A) where
  carrier := {D | ∀ i, ∀ a ∈ 𝒜 i, D a ∈ 𝒜 i}
  zero_mem' i _ _ := zero_mem (𝒜 i)
  add_mem' hD hD' i a ha := add_mem (hD i a ha) (hD' i a ha)
  smul_mem' c _ hD i a ha := (𝒜 i).smul_mem c (hD i a ha)
  lie_mem' hD hD' i a ha := sub_mem (hD i _ (hD' i a ha)) (hD' i _ (hD i a ha))

variable {𝒜} [GradedAlgebra 𝒜]

/-- The quotient rule for fractions of the same degree. -/
def quotientRule {S : Submonoid A} (D : degreeZero 𝒜) (c : NumDenSameDeg 𝒜 S) :
    NumDenSameDeg 𝒜 S where
  deg := c.deg + c.deg
  num := ⟨D.1 c.num * c.den - c.num * D.1 c.den, sub_mem
    (SetLike.mul_mem_graded (D.2 _ _ c.num.2) c.den.2)
    (SetLike.mul_mem_graded c.num.2 (D.2 _ _ c.den.2))⟩
  den := ⟨c.den * c.den, SetLike.mul_mem_graded c.den.2 c.den.2⟩
  den_mem := mul_mem c.den_mem c.den_mem

/-- The quotient rule gives the extended derivation. -/
theorem val_mk_quotientRule {S : Submonoid A} (D : degreeZero 𝒜) (c : NumDenSameDeg 𝒜 S) :
    (HomogeneousLocalization.mk (quotientRule D c)).val =
      localDerivation S D.1 (HomogeneousLocalization.mk c).val := by
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk, localDerivation_mk]
  rfl

/-- The extended derivation takes homogeneous fractions to homogeneous fractions. -/
theorem exists_val_eq {S : Submonoid A} (D : degreeZero 𝒜) (y : HomogeneousLocalization 𝒜 S) :
    ∃ z : HomogeneousLocalization 𝒜 S, z.val = localDerivation S D.1 y.val := by
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective y
  exact ⟨_, val_mk_quotientRule D c⟩

/-- The action of a derivation of degree zero on homogeneous fractions. -/
def fractionDerivation {S : Submonoid A} (D : degreeZero 𝒜) (y : HomogeneousLocalization 𝒜 S) :
    HomogeneousLocalization 𝒜 S := (exists_val_eq D y).choose

/-- The action on homogeneous fractions is that of the extended derivation. -/
theorem val_fractionDerivation {S : Submonoid A} (D : degreeZero 𝒜)
    (y : HomogeneousLocalization 𝒜 S) :
    (fractionDerivation D y).val = localDerivation S D.1 y.val := (exists_val_eq D y).choose_spec

/-- The derivative of a homogeneous fraction is given by the quotient rule. -/
theorem fractionDerivation_mk {S : Submonoid A} (D : degreeZero 𝒜) (c : NumDenSameDeg 𝒜 S) :
    fractionDerivation D (HomogeneousLocalization.mk c) =
      HomogeneousLocalization.mk (quotientRule D c) :=
  HomogeneousLocalization.val_injective _
    ((val_fractionDerivation D _).trans (val_mk_quotientRule D c).symm)

/-- The action on homogeneous fractions is additive. -/
theorem fractionDerivation_add {S : Submonoid A} (D : degreeZero 𝒜)
    (y z : HomogeneousLocalization 𝒜 S) :
    fractionDerivation D (y + z) = fractionDerivation D y + fractionDerivation D z :=
  HomogeneousLocalization.val_injective _ (by simp [val_fractionDerivation])

/-- The product rule for homogeneous fractions. -/
theorem fractionDerivation_mul {S : Submonoid A} (D : degreeZero 𝒜)
    (y z : HomogeneousLocalization 𝒜 S) :
    fractionDerivation D (y * z) = y * fractionDerivation D z + z * fractionDerivation D y :=
  HomogeneousLocalization.val_injective _ (by simp [val_fractionDerivation])

/-- The derivative of zero is zero. -/
theorem fractionDerivation_zero {S : Submonoid A} (D : degreeZero 𝒜) :
    fractionDerivation D (0 : HomogeneousLocalization 𝒜 S) = 0 :=
  HomogeneousLocalization.val_injective _ (by simp [val_fractionDerivation])

/-- The action on homogeneous fractions is additive in the derivation. -/
theorem fractionDerivation_add_left {S : Submonoid A} (D D' : degreeZero 𝒜)
    (y : HomogeneousLocalization 𝒜 S) :
    fractionDerivation (D + D') y = fractionDerivation D y + fractionDerivation D' y :=
  HomogeneousLocalization.val_injective _ <| by
    rw [HomogeneousLocalization.val_add, val_fractionDerivation, val_fractionDerivation,
      val_fractionDerivation]
    exact DFunLike.congr_fun (localDerivation_add S D.1 D'.1) _

/-- The action on homogeneous fractions respects brackets. -/
theorem fractionDerivation_lie {S : Submonoid A} (D D' : degreeZero 𝒜)
    (y : HomogeneousLocalization 𝒜 S) :
    fractionDerivation ⁅D, D'⁆ y =
      fractionDerivation D (fractionDerivation D' y) -
        fractionDerivation D' (fractionDerivation D y) :=
  HomogeneousLocalization.val_injective _ <| by
    rw [HomogeneousLocalization.val_sub, val_fractionDerivation, val_fractionDerivation,
      val_fractionDerivation, val_fractionDerivation, val_fractionDerivation]
    exact DFunLike.congr_fun (localDerivation_lie S D.1 D'.1) _

/-- The action on homogeneous fractions respects multiples of the derivation. -/
theorem fractionDerivation_smul {S : Submonoid A} (c : k) (D : degreeZero 𝒜)
    (y z : HomogeneousLocalization 𝒜 S) (hz : z.val = algebraMap A _ (algebraMap k A c)) :
    fractionDerivation (c • D) y = z * fractionDerivation D y :=
  HomogeneousLocalization.val_injective _ <| by
    rw [HomogeneousLocalization.val_mul, val_fractionDerivation, val_fractionDerivation, hz,
      ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
    exact DFunLike.congr_fun (localDerivation_smul S c D.1) _

/-- The derivative of a scalar is zero. -/
theorem fractionDerivation_scalar {S : Submonoid A} (c : k) (D : degreeZero 𝒜)
    (z : HomogeneousLocalization 𝒜 S) (hz : z.val = algebraMap A _ (algebraMap k A c)) :
    fractionDerivation D z = 0 :=
  HomogeneousLocalization.val_injective _ <| by
    rw [HomogeneousLocalization.val_zero, val_fractionDerivation, hz, localDerivation_algebraMap,
      Derivation.map_algebraMap, map_zero]

end ComplementaryLemmas.Localization
