/-
Commutative rings split by weights.
-/
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Commutative rings split by weights

A splitting of a commutative ring `R` by weights is a family of additive maps, the parts of the
weights `j ∈ ℤ`.  Examples are the projections of a graded ring to its pieces, and the family of
identity maps.  The elements of weight zero form a subring `K`, and those of weight one a module
`L` over `K`.  Let `B` be an algebra over `K`, and let `1` be a sum of products of elements of
weights `1` and `-1`.  Then a linear map from `L` to `B` is the same as an element of weight `-1` of
`B ⊗ R`.

## Main definitions and results

* `ComplementaryLemmas.PeriodicCohomology.RingWeights`: a splitting by weights.
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.tensor`: the splitting of `B ⊗ R`.
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.existsUnique_tmul_one`: an element of weight zero of
  `B ⊗ R` is an element of `B`.
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.exists_algHom_tmul_one`: a homomorphism to `B ⊗ R`
  with values of weight zero is a homomorphism to `B`.
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.exists_twist`: the element of `B ⊗ R` of a linear map
  from `L` to `B`.
-/

universe u v

open TensorProduct

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology

/-- A splitting of a commutative ring by weights: additive maps, one for every integer `j`, that
give the part of weight `j` of an element.  The part of weight `i + j` of the product of an element
`r` of weight `i` with an element `s` is the product of `r` with the part of weight `j` of `s`, and
`1` has weight `0`.  The parts of different weights need not be independent. -/
structure RingWeights (R : Type u) [CommRing R] where
  /-- The part of weight `j` of an element. -/
  part (j : ℤ) : R →+ R
  part_mul (i j : ℤ) (r s : R) : part (i + j) (part i r * s) = part i r * part j s
  part_one : part 0 1 = 1

namespace RingWeights

variable {R : Type u} [CommRing R] (p : RingWeights R)

/-- The parts are idempotent. -/
theorem part_part (j : ℤ) (r : R) : p.part j (p.part j r) = p.part j r := by
  have h := p.part_mul j 0 r 1
  rwa [add_zero, mul_one, p.part_one, mul_one] at h

/-- The product with an element of weight `i`. -/
theorem part_mul_of {i j k : ℤ} (h : i + j = k) {r : R} (hr : p.part i r = r) (s : R) :
    p.part k (r * s) = r * p.part j s := by
  rw [← h, ← hr, p.part_mul, hr]

/-- The powers of an element of weight `i`. -/
theorem part_pow {i : ℤ} {r : R} (hr : p.part i r = r) (n : ℕ) :
    p.part (n * i) (r ^ n) = r ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero, p.part_one]
  | succ n h => rw [pow_succ', p.part_mul_of (j := n * i) (by push_cast; ring) hr, h]

variable {K : Type u} [CommRing K] [Algebra K R]
  (h₀ : ∀ k : K, p.part 0 (algebraMap K R k) = algebraMap K R k)

/-- The parts as linear maps over a ring of elements of weight zero. -/
def linearPart (j : ℤ) : R →ₗ[K] R where
  __ := p.part j
  map_smul' k r := by
    change p.part j (k • r) = k • p.part j r
    rw [Algebra.smul_def, Algebra.smul_def, p.part_mul_of (zero_add j) (h₀ k)]

variable (B : Type v) [CommRing B] [Algebra K B]

/-- The splitting of the tensor product with an algebra over a ring of elements of weight zero. -/
def tensor : RingWeights (B ⊗[K] R) where
  part j := ((p.linearPart h₀ j).lTensor B).toAddMonoidHom
  part_mul i j r s := by
    change (p.linearPart h₀ (i + j)).lTensor B ((p.linearPart h₀ i).lTensor B r * s) =
      (p.linearPart h₀ i).lTensor B r * (p.linearPart h₀ j).lTensor B s
    induction r using TensorProduct.induction_on with
    | zero => rw [map_zero, zero_mul, map_zero, zero_mul]
    | add r r' h h' => rw [map_add, add_mul, map_add, h, h', add_mul]
    | tmul b r =>
      induction s using TensorProduct.induction_on with
      | zero => rw [mul_zero, map_zero, map_zero, mul_zero]
      | add s s' h h' => rw [mul_add, map_add, h, h', map_add, mul_add]
      | tmul c s =>
        rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
          LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        exact congrArg _ (p.part_mul i j r s)
  part_one := congrArg (1 ⊗ₜ[K] ·) p.part_one

/-- The part of an elementary tensor. -/
theorem tensor_part_tmul (j : ℤ) (b : B) (r : R) :
    (p.tensor h₀ B).part j (b ⊗ₜ[K] r) = b ⊗ₜ[K] p.part j r :=
  rfl

variable {B} (hi : Function.Injective (algebraMap K R))
  (hs : ∀ r, p.part 0 r = r → ∃ k, algebraMap K R k = r)

include h₀ hi hs

omit B in
/-- The part of weight zero is a linear map from `R` to its elements of weight zero. -/
theorem exists_retraction : ∃ π : R →ₗ[K] K, ∀ r, algebraMap K R (π r) = p.part 0 r := by
  choose π hπ using fun r => hs (p.part 0 r) (p.part_part 0 r)
  refine ⟨{ toFun := π, map_add' := fun r s => hi ?_, map_smul' := fun k r => hi ?_ }, hπ⟩
  · rw [map_add, hπ, hπ, hπ, map_add]
  · rw [RingHom.id_apply, smul_eq_mul, map_mul, hπ, hπ]
    exact ((p.linearPart h₀ 0).map_smul k r).trans (Algebra.smul_def _ _)

/-- **The elements of weight zero** of `B ⊗ R` are the elements of `B`. -/
theorem existsUnique_tmul_one {c : B ⊗[K] R} (hc : (p.tensor h₀ B).part 0 c = c) :
    ∃! b : B, b ⊗ₜ[K] (1 : R) = c := by
  obtain ⟨π, hπ⟩ := p.exists_retraction h₀ hi hs
  let ρ : B ⊗[K] R →ₗ[K] B := (TensorProduct.rid K B).toLinearMap.comp (π.lTensor B)
  have h₁ (b : B) (r : R) : ρ (b ⊗ₜ r) = π r • b := by
    change TensorProduct.rid K B (π.lTensor B (b ⊗ₜ r)) = _
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  have h₂ (c : B ⊗[K] R) : ρ c ⊗ₜ[K] (1 : R) = (p.tensor h₀ B).part 0 c := by
    induction c using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, zero_tmul]
    | add c c' h h' => rw [map_add, map_add, add_tmul, h, h']
    | tmul b r =>
      rw [h₁, tensor_part_tmul, smul_tmul, Algebra.smul_def, mul_one, hπ]
  refine ⟨ρ c, (h₂ c).trans hc, fun b hb => ?_⟩
  have h₃ : π 1 = 1 := hi (by rw [hπ, p.part_one, map_one])
  rw [← hb, h₁, h₃, one_smul]

/-- A homomorphism to `B ⊗ R` with values of weight zero is a homomorphism to `B`. -/
theorem exists_algHom_tmul_one {A : Type*} [CommRing A] [Algebra K A] (f : A →ₐ[K] B ⊗[K] R)
    (hf : ∀ a, (p.tensor h₀ B).part 0 (f a) = f a) :
    ∃ χ : A →ₐ[K] B, ∀ a, χ a ⊗ₜ[K] (1 : R) = f a := by
  let i : B →ₐ[K] B ⊗[K] R := Algebra.TensorProduct.includeLeft
  have h (b : B) : (p.tensor h₀ B).part 0 (i b) = i b :=
    (p.tensor_part_tmul h₀ B 0 b 1).trans (congrArg _ p.part_one)
  have hi' : Function.Injective i := fun b b' hb =>
    (p.existsUnique_tmul_one h₀ hi hs (h b')).unique hb rfl
  refine ⟨(AlgEquiv.ofInjective i hi').symm.toAlgHom.comp (f.codRestrict i.range fun a =>
    (p.existsUnique_tmul_one h₀ hi hs (hf a)).exists), fun a => ?_⟩
  exact congrArg Subtype.val ((AlgEquiv.ofInjective i hi').apply_symm_apply _)

variable {L : Type v} [AddCommGroup L] [Module K L] {c : L →ₗ[K] R} (hc : Function.Injective c)
  (h₁ : ∀ l, p.part 1 (c l) = c l)
  (h : (1 : R) ∈ AddSubgroup.closure {a | ∃ r l, p.part (-1) r = r ∧ r * c l = a})

omit hi

include hc h₁ h

/-- **The element of a linear map.**  Let `L` be a module of elements of weight one, such that `1`
is a sum of products of elements of `L` with elements of weight `-1`.  A linear map `g` from `L` to
`B` with nilpotent values is the product with a nilpotent element of weight `-1` of `B ⊗ R`. -/
theorem exists_twist (g : L →ₗ[K] B) (hg : ∀ l, IsNilpotent (g l)) : ∃ θ : B ⊗[K] R,
    (p.tensor h₀ B).part (-1) θ = θ ∧ IsNilpotent θ ∧
      ∀ l, (1 : B) ⊗ₜ[K] c l * θ = g l ⊗ₜ[K] (1 : R) := by
  have key (a : R)
      (ha : a ∈ AddSubgroup.closure {a | ∃ r l, p.part (-1) r = r ∧ r * c l = a}) :
      ∃ θ : B ⊗[K] R, (p.tensor h₀ B).part (-1) θ = θ ∧ IsNilpotent θ ∧
        ∀ l, (1 : B) ⊗ₜ[K] c l * θ = g l ⊗ₜ[K] a := by
    induction ha using AddSubgroup.closure_induction with
    | zero => exact ⟨0, map_zero _, IsNilpotent.zero, fun l => by rw [mul_zero, tmul_zero]⟩
    | add a b _ _ ha hb =>
      obtain ⟨θ, h₁, h₂, h₃⟩ := ha
      obtain ⟨η, h₁', h₂', h₃'⟩ := hb
      exact ⟨θ + η, by rw [map_add, h₁, h₁'], (Commute.all _ _).isNilpotent_add h₂ h₂', fun l => by
        rw [mul_add, h₃, h₃', tmul_add]⟩
    | neg a _ ha =>
      obtain ⟨θ, h₁, h₂, h₃⟩ := ha
      exact ⟨-θ, by rw [map_neg, h₁], h₂.neg, fun l => by rw [mul_neg, h₃, tmul_neg]⟩
    | mem a ha =>
      obtain ⟨r, l, hr, rfl⟩ := ha
      refine ⟨g l ⊗ₜ r, ?_, ?_, fun m => ?_⟩
      · rw [tensor_part_tmul, hr]
      · obtain ⟨n, hn⟩ := hg l
        exact ⟨n, by rw [Algebra.TensorProduct.tmul_pow, hn, zero_tmul]⟩
      · have hk (l : L) : ∃ k, algebraMap K R k = r * c l := hs _ (by
          rw [p.part_mul_of (j := 1) (by norm_num) hr, h₁])
        obtain ⟨k, hk₁⟩ := hk l
        obtain ⟨k', hk₂⟩ := hk m
        have e : k' • l = k • m := hc (by
          rw [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, hk₁, hk₂]
          ring)
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm (c m), ← hk₁, ← hk₂,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← smul_tmul, ← smul_tmul,
          ← map_smul, ← map_smul, e]
  exact key 1 h

end RingWeights

end ComplementaryLemmas.PeriodicCohomology
