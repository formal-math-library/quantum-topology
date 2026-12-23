/-
The exponential carries the primitive elements of a completed Hopf algebra to the group-like ones.
-/
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Primitive and group-like elements of a completed Hopf algebra

Let `A` be a graded bialgebra over a commutative ring that contains the rational numbers, with the
scalars as its part of degree `0`. The coproduct of `A` extends to the graded completion, degree by
degree, and there the exponential and the logarithm are inverse bijections between the primitive
elements, with `δ p = 1 ⊗ p + p ⊗ 1`, and the group-like ones, invertible with `δ g = g ⊗ g`.

## Main results

* `Checks.GroupLikeExp.bijOn_exp`: the exponential is a bijection from the primitive elements to
  the group-like ones.
* `Checks.GroupLikeExp.invOn_log_exp`: the logarithm is its inverse.
-/

open GradedCompletion TensorProduct Coalgebra

noncomputable section

namespace Checks.GroupLikeExp

variable {R A : Type*} [CommRing R] [Ring A] [Bialgebra R A]

/-- The series over `A ⊗ A`: no condition on the terms. -/
instance gradedMonoidTop : SetLike.GradedMonoid fun _ : ℕ => (⊤ : Submodule R (A ⊗[R] A)) where
  one_mem := trivial
  mul_mem _ _ _ _ _ _ := trivial

variable (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜]

/-- An algebra map to `A ⊗ A`, applied to every term of a series. -/
def lift (φ : A →ₐ[R] A ⊗[R] A) :
    GradedCompletion 𝒜 →ₐ[R] GradedCompletion fun _ : ℕ => (⊤ : Submodule R (A ⊗[R] A)) :=
  GradedCompletion.map φ fun _ _ _ => Submodule.mem_top

/-- The primitive elements of the completion: `δ p = 1 ⊗ p + p ⊗ 1`, degree by degree. -/
def primitives : Set (GradedCompletion 𝒜) :=
  {p | ∀ d, comul (R := R) (component 𝒜 d p) = 1 ⊗ₜ component 𝒜 d p + component 𝒜 d p ⊗ₜ 1}

/-- The group-like elements of the completion: the invertible `g` with `δ g = g ⊗ g`, degree by
degree. -/
def groupLikes : Set (GradedCompletion 𝒜) :=
  {g | IsUnit g ∧ ∀ d, comul (R := R) (component 𝒜 d g) =
    ∑ p ∈ Finset.antidiagonal d, component 𝒜 p.1 g ⊗ₜ component 𝒜 p.2 g}

variable {𝒜}

/-- An algebra map to `A ⊗ A` is applied to every term. -/
theorem component_lift (φ : A →ₐ[R] A ⊗[R] A) (d : ℕ) (x : GradedCompletion 𝒜) :
    component _ d (lift 𝒜 φ x) = φ (component 𝒜 d x) :=
  component_map φ _ d x

/-- The term of degree `d` of `x ⊗ y`. -/
theorem component_lift_mul (d : ℕ) (x y : GradedCompletion 𝒜) :
    component _ d (lift 𝒜 Algebra.TensorProduct.includeLeft x *
        lift 𝒜 Algebra.TensorProduct.includeRight y) =
      ∑ p ∈ Finset.antidiagonal d, component 𝒜 p.1 x ⊗ₜ component 𝒜 p.2 y := by
  simp only [component_mul, component_lift, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The two factors of `A ⊗ A` commute. -/
theorem commute_lift (x y : GradedCompletion 𝒜) :
    Commute (lift 𝒜 Algebra.TensorProduct.includeLeft x)
      (lift 𝒜 Algebra.TensorProduct.includeRight y) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_lift_mul, component_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [component_lift, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    Prod.fst_swap, Prod.snd_swap]

/-- An element is primitive when its coproduct is the sum of its two copies. -/
theorem mem_primitives_iff {p : GradedCompletion 𝒜} :
    p ∈ primitives 𝒜 ↔ lift 𝒜 (Bialgebra.comulAlgHom R A) p =
      lift 𝒜 Algebra.TensorProduct.includeLeft p + lift 𝒜 Algebra.TensorProduct.includeRight p := by
  have h (d : ℕ) : component _ d (lift 𝒜 Algebra.TensorProduct.includeLeft p +
      lift 𝒜 Algebra.TensorProduct.includeRight p) =
        1 ⊗ₜ component 𝒜 d p + component 𝒜 d p ⊗ₜ 1 := by
    rw [map_add, component_lift, component_lift, add_comm]
    rfl
  refine ⟨fun hp => GradedCompletion.ext fun d => ?_, fun hp d => ?_⟩
  · rw [h, component_lift]
    exact hp d
  · rw [← h, ← hp, component_lift]
    rfl

/-- An element is group-like when it is invertible and its coproduct is the product of its two
copies. -/
theorem mem_groupLikes_iff {g : GradedCompletion 𝒜} :
    g ∈ groupLikes 𝒜 ↔ IsUnit g ∧ lift 𝒜 (Bialgebra.comulAlgHom R A) g =
      lift 𝒜 Algebra.TensorProduct.includeLeft g *
        lift 𝒜 Algebra.TensorProduct.includeRight g := by
  refine and_congr_right fun _ =>
    ⟨fun h => GradedCompletion.ext fun d => ?_, fun h d => ?_⟩
  · rw [component_lift_mul, ← h d, component_lift]
    rfl
  · rw [← component_lift_mul, ← h, component_lift]
    rfl

section Connected

variable (h0 : 𝒜 0 = 1)
include h0

/-- The term of degree `0` is a scalar, which the counit reads off. -/
theorem algebraMap_counit_component_zero (x : GradedCompletion 𝒜) :
    algebraMap R A (counit (component 𝒜 0 x)) = component 𝒜 0 x := by
  obtain ⟨c, hc⟩ : component 𝒜 0 x ∈ (1 : Submodule R A) := h0 ▸ component_mem 0 x
  rw [← hc]
  simp [Algebra.algebraMap_eq_smul_one]

/-- A primitive element has no term of degree `0`. -/
theorem component_zero_of_mem_primitives {p : GradedCompletion 𝒜} (hp : p ∈ primitives 𝒜) :
    component 𝒜 0 p = 0 := by
  have h := congrArg (fun t => TensorProduct.lid R A (counit.rTensor A t)) (hp 0)
  simpa only [rTensor_counit_comul, map_add, LinearMap.rTensor_tmul, Bialgebra.counit_one, lid_tmul,
    one_smul, left_eq_add, ← Algebra.algebraMap_eq_smul_one,
    algebraMap_counit_component_zero h0] using h

/-- A group-like element begins with `1`. -/
theorem component_zero_of_mem_groupLikes {g : GradedCompletion 𝒜} (hg : g ∈ groupLikes 𝒜) :
    component 𝒜 0 g = 1 := by
  have h := congrArg (fun t => TensorProduct.lid R A (counit.rTensor A t)) (hg.2 0)
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, rTensor_counit_comul,
    LinearMap.rTensor_tmul, lid_tmul, one_smul] at h
  rw [Algebra.smul_def, algebraMap_counit_component_zero h0] at h
  obtain ⟨x, hx⟩ := hg.1.exists_right_inv
  have hx0 : component 𝒜 0 g * component 𝒜 0 x = 1 := by
    rw [← component_zero_mul, hx, component_zero_one]
  calc component 𝒜 0 g = component 𝒜 0 g * (component 𝒜 0 g * component 𝒜 0 x) := by
        rw [hx0, mul_one]
    _ = 1 := by rw [← mul_assoc, ← h, hx0]

variable [Algebra ℚ R]

/-- The exponential of a primitive element is group-like. -/
theorem exp_mem_groupLikes {p : GradedCompletion 𝒜} (hp : p ∈ primitives 𝒜) :
    exp p ∈ groupLikes 𝒜 := by
  have hp0 := component_zero_of_mem_primitives h0 hp
  refine mem_groupLikes_iff.2 ⟨isUnit_of_component_zero_eq_one _ (component_zero_exp p), ?_⟩
  have hc (φ : A →ₐ[R] A ⊗[R] A) : component _ 0 (lift 𝒜 φ p) = 0 := by
    rw [component_lift, hp0, map_zero]
  calc lift 𝒜 (Bialgebra.comulAlgHom R A) (exp p)
      = exp (lift 𝒜 (Bialgebra.comulAlgHom R A) p) := map_exp _ _ p
    _ = exp (lift 𝒜 Algebra.TensorProduct.includeLeft p) *
          exp (lift 𝒜 Algebra.TensorProduct.includeRight p) := by
        rw [mem_primitives_iff.1 hp, exp_add (hc _) (hc _) (commute_lift p p)]
    _ = _ := congrArg₂ _ (map_exp _ _ p).symm (map_exp _ _ p).symm

/-- The logarithm of a group-like element is primitive. -/
theorem log_mem_primitives {g : GradedCompletion 𝒜} (hg : g ∈ groupLikes 𝒜) :
    log g ∈ primitives 𝒜 := by
  have hg0 := component_zero_of_mem_groupLikes h0 hg
  have hc (φ : A →ₐ[R] A ⊗[R] A) : component _ 0 (lift 𝒜 φ g) = 1 := by
    rw [component_lift, hg0, map_one]
  refine mem_primitives_iff.2 ?_
  calc lift 𝒜 (Bialgebra.comulAlgHom R A) (log g)
      = log (lift 𝒜 (Bialgebra.comulAlgHom R A) g) := map_log _ _ g
    _ = log (lift 𝒜 Algebra.TensorProduct.includeLeft g) +
          log (lift 𝒜 Algebra.TensorProduct.includeRight g) := by
        rw [(mem_groupLikes_iff.1 hg).2, log_mul (hc _) (hc _) (commute_lift g g)]
    _ = _ := congrArg₂ _ (map_log _ _ g).symm (map_log _ _ g).symm

/-- The logarithm inverts the exponential between the primitive and the group-like elements. -/
theorem invOn_log_exp : Set.InvOn log exp (primitives 𝒜) (groupLikes 𝒜) :=
  ⟨fun _ hp => log_exp (component_zero_of_mem_primitives h0 hp),
    fun _ hg => exp_log (component_zero_of_mem_groupLikes h0 hg)⟩

/-- **The exponential is a bijection from the primitive elements to the group-like ones** of the
graded completion. -/
theorem bijOn_exp : Set.BijOn exp (primitives 𝒜) (groupLikes 𝒜) :=
  (invOn_log_exp h0).bijOn (fun _ hp => exp_mem_groupLikes h0 hp)
    fun _ hg => log_mem_primitives h0 hg

end Connected

end Checks.GroupLikeExp

end
