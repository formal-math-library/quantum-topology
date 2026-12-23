import Canon.Lemmas.ComplementaryLemmas.RapoportZink.CyclicCubic.Basic
import Canon.Lemmas.ComplementaryLemmas.RapoportZink.MatrixQuotient

/-!
# A quotient of the cyclic order on which the reduced norm is not the determinant

Let `k` be a field of characteristic `2` with a root `t` of `X³ + X² - 2X - 1`. The algebra
`k ⊗ CyclicOrder O` acts on a space with basis `e`, `Π e`, `f` in which `O[θ]` acts on `e` through
`θ ↦ t` and on the two others through `θ ↦ t⁴`. It is a quotient of the algebra, of dimension `3`.
-/

open Polynomial TensorProduct

noncomputable section

universe u

namespace ComplementaryLemmas.CyclicCubic

variable {O : Type*} [CommRing O] {k : Type u} [Field k] [Algebra O k] (t : k)
  (ht : t ^ 3 + t ^ 2 - 2 * t - 1 = 0)

/-- The action of `x` on the quotient: `O[θ]` acts on the three basis vectors through `θ ↦ t`,
`θ ↦ t⁴` and `θ ↦ t⁴`, and `Π` takes the first basis vector to the second and the others to `0`. -/
def actMatrix (x : CyclicOrder O) : Matrix (Fin 3) (Fin 3) k :=
  !![evalAt t ht x.a, 0, 0;
    evalAt t ht (rotate (rotate x.b)), evalAt t ht (rotate (rotate x.a)), 0;
    0, 0, evalAt t ht (rotate (rotate x.a))]

/-- The quotient map on the order: the action of `x` on the sum of the first and the third basis
vectors. -/
def quotientMap : CyclicOrder O →ₗ[O] (Fin 3 → k) where
  toFun x :=
    ![evalAt t ht x.a, evalAt t ht (rotate (rotate x.b)), evalAt t ht (rotate (rotate x.a))]
  map_add' x y := by
    simp only [CyclicOrder.add_a, CyclicOrder.add_b, map_add, Matrix.cons_add_cons,
      Matrix.empty_add_empty]
  map_smul' r x := by
    simp only [CyclicOrder.smul_a, CyclicOrder.smul_b, map_smul, Matrix.smul_cons,
      Matrix.smul_empty, RingHom.id_apply]

theorem quotientMap_apply (x : CyclicOrder O) : quotientMap t ht x =
    ![evalAt t ht x.a, evalAt t ht (rotate (rotate x.b)), evalAt t ht (rotate (rotate x.a))] :=
  rfl

variable [CharP k 2]

theorem two_eq_zero : (2 : k) = 0 := CharTwo.two_eq_zero

theorem quotientMap_mul (d x : CyclicOrder O) :
    quotientMap t ht (d * x) = (actMatrix t ht d).mulVec (quotientMap t ht x) := by
  rw [quotientMap_apply, quotientMap_apply, actMatrix]
  simp only [CyclicOrder.mul_a, CyclicOrder.mul_b, map_add, map_mul, map_ofNat,
    rotate_rotate_rotate, two_eq_zero, zero_mul, add_zero, Matrix.cons_mulVec, Matrix.empty_mulVec,
    Matrix.cons_dotProduct_cons, Matrix.dotProduct_of_isEmpty]
  ring_nf

theorem evalAt_rotate_rotate_theta : evalAt t ht (rotate (rotate (theta O))) = t ^ 4 := by
  simp only [rotate_theta, map_sub, map_pow, map_ofNat, evalAt_theta, two_eq_zero, sub_zero]
  ring

include ht in
theorem pow_four_sub_ne_zero : t ^ 4 - t ≠ 0 := fun h => by
  have h0 : t = 0 := pow_eq_zero_iff (three_ne_zero) |>.1 (by
    linear_combination t * ht - h + t ^ 2 * (two_eq_zero (k := k)) : t ^ 3 = 0)
  rw [h0] at ht
  norm_num at ht

theorem quotientMap_surjective :
    Function.Surjective ((quotientMap (O := O) t ht).liftBaseChange k) := by
  intro y
  obtain ⟨s, hs⟩ : ∃ s, s * (t ^ 4 - t) = y 2 - y 0 :=
    ⟨_, div_mul_cancel₀ _ (pow_four_sub_ne_zero t ht)⟩
  refine ⟨(y 0 - s * t) ⊗ₜ 1 + s ⊗ₜ CyclicOrder.ofCubic (theta O) +
    y 1 ⊗ₜ CyclicOrder.uniformizer O, ?_⟩
  simp only [map_add, LinearMap.liftBaseChange_tmul, quotientMap_apply, map_one, map_zero,
    evalAt_theta, evalAt_rotate_rotate_theta, CyclicOrder.one_a, CyclicOrder.one_b,
    CyclicOrder.ofCubic_a, CyclicOrder.ofCubic_b, CyclicOrder.uniformizer_a,
    CyclicOrder.uniformizer_b, Matrix.smul_cons, Matrix.smul_empty, Matrix.cons_add_cons,
    Matrix.empty_add_empty, smul_eq_mul]
  funext i
  fin_cases i
  · change (y 0 - s * t) * 1 + s * t + y 1 * 0 = y 0
    ring
  · change (y 0 - s * t) * 0 + s * 0 + y 1 * 1 = y 1
    ring
  · change (y 0 - s * t) * 1 + s * t ^ 4 + y 1 * 0 = y 2
    linear_combination hs

/-- The kernel of the quotient map: a submodule of `k ⊗ O_D` with a quotient of dimension `3`. -/
def stableKernel : Module.Grassmannian k (k ⊗[O] CyclicOrder O) 3 :=
  MatrixQuotient.kernel (quotientMap_surjective t ht)

/-- The submodule is stable under left multiplication. -/
theorem mul_mem_stableKernel (c x : k ⊗[O] CyclicOrder O)
    (hx : x ∈ (stableKernel (O := O) t ht).toSubmodule) :
    c * x ∈ (stableKernel (O := O) t ht).toSubmodule :=
  MatrixQuotient.liftBaseChange_mul_eq_zero (quotientMap_mul t ht) c x hx

end ComplementaryLemmas.CyclicCubic
