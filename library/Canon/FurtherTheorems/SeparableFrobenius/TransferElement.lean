/-
The transfer of bicentral elements along Morita contexts.
-/
import Canon.Frobenius.Triple
import Canon.Lemmas.Morita.Pairing

/-!
# The transfer of bicentral elements along Morita contexts

Let `A` and `B` be algebras over a commutative ring `k`. A bicentral element `e = ∑ xᵢ ⊗ yᵢ` of
`A ⊗ A` is the same as a map of bimodules, and so it can be transferred along a Morita context
between `A` and `B`.

## Main definition

* `FurtherTheorems.SeparableFrobenius.transferElement f e`: the bicentral element `f_* e` of `B ⊗ B`.
-/

universe u

open CategoryTheory Morita MulOpposite Bimodule

open scoped TensorProduct

namespace FurtherTheorems.SeparableFrobenius

/-- A bicentral element `e` satisfies `(a ⊗ b) e = e (b ⊗ a)`. -/
theorem tmul_mul_of_isBicentralElement {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {e : A ⊗[k] A} (he : Frobenius.IsBicentralElement e) (a b : A) :
    (a ⊗ₜ[k] b) * e = e * (b ⊗ₜ[k] a) := by
  have h₁ := he a 1
  have h₂ := he 1 b
  simp only [← Algebra.TensorProduct.one_def, mul_one, one_mul] at h₁ h₂
  rw [← mul_one a, ← one_mul b, ← Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, ← h₂, ← mul_assoc,
    h₁, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k} (f : Context A B)

/-- The linear map `a ↦ η⁻¹ (m a ⊗ n)` from `A` to `B`, for a Morita context `(M, N, ε, η)` between
`A` and `B` and elements `m` of `M` and `n` of `N`. It is linear in `m` and `n`, too. -/
def sandwich : f.M.carrier →ₗ[k] f.N.carrier →ₗ[k] A.carrier →ₗ[k] B.carrier :=
  LinearMap.mk₂ k
    (fun m n =>
      { toFun := fun a => f.pairB (f.M.str.rsmul (op a) m) n
        map_add' := fun a b => by simp [Context.pairB]
        map_smul' := fun c a => by simp [Context.pairB] })
    (fun m m' n => by ext a; simp [Context.pairB])
    (fun c m n => by ext a; simp [Context.pairB])
    (fun m n n' => by ext a; simp [Context.pairB])
    fun c m n => by ext a; simp [Context.pairB]

/-- The values of `sandwich`. -/
theorem sandwich_apply (m : f.M.carrier) (n : f.N.carrier) (a : A.carrier) :
    sandwich f m n a = f.pairB (f.M.str.rsmul (op a) m) n :=
  rfl

/-- The sum `∑ η⁻¹ (m xᵢ ⊗ n') ⊗ η⁻¹ (m' yᵢ ⊗ n)` for a bicentral element `∑ xᵢ ⊗ yᵢ` depends only
on the elements `m ⊗ n` and `m' ⊗ n'` of `M ⊗_A N`. -/
theorem map_sandwich_rsmul {e : A.carrier ⊗[k] A.carrier} (he : Frobenius.IsBicentralElement e)
    (a a' : A.carrier) (m m' : f.M.carrier) (n n' : f.N.carrier) :
    TensorProduct.map (sandwich f (f.M.str.rsmul (op a) m) n')
        (sandwich f (f.M.str.rsmul (op a') m') n) e =
      TensorProduct.map (sandwich f m (f.N.str.lsmul a' n'))
        (sandwich f m' (f.N.str.lsmul a n)) e := by
  have h : ∀ t : A.carrier ⊗[k] A.carrier,
      TensorProduct.map (sandwich f m n') (sandwich f m' n) (a ⊗ₜ a' * t) =
          TensorProduct.map (sandwich f (f.M.str.rsmul (op a) m) n')
            (sandwich f (f.M.str.rsmul (op a') m') n) t ∧
        TensorProduct.map (sandwich f m n') (sandwich f m' n) (t * a' ⊗ₜ a) =
          TensorProduct.map (sandwich f m (f.N.str.lsmul a' n'))
            (sandwich f m' (f.N.str.lsmul a n)) t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [sandwich_apply, Context.pairB, tmul_rsmul]
    | add t t' h h' => simp only [mul_add, add_mul, map_add, h, h', and_self]
  rw [← (h e).1, ← (h e).2, tmul_mul_of_isBicentralElement he]

/-- The map `(m ⊗ n, m' ⊗ n') ↦ ∑ η⁻¹ (m xᵢ ⊗ n') ⊗ η⁻¹ (m' yᵢ ⊗ n)` on `M ⊗_A N`, for a Morita
context `(M, N, ε, η)` between `A` and `B` and a bicentral element `∑ xᵢ ⊗ yᵢ` of `A ⊗ A`. -/
def transferMap {e : A.carrier ⊗[k] A.carrier} (he : Frobenius.IsBicentralElement e) :
    (f.M ≫ f.N).carrier →ₗ[k] (f.M ≫ f.N).carrier →ₗ[k] B.carrier ⊗[k] B.carrier :=
  Tensor.lift
    (LinearMap.mk₂ k
      (fun m n => Tensor.lift
        (LinearMap.mk₂ k
          (fun m' n' => TensorProduct.map (sandwich f m n') (sandwich f m' n) e)
          (by simp [TensorProduct.map_add_right]) (by simp [TensorProduct.map_smul_right])
          (by simp [TensorProduct.map_add_left]) (by simp [TensorProduct.map_smul_left]))
        fun a m' n' => by simpa using map_sandwich_rsmul f he 1 a m m' n n')
      (fun _ _ _ => Tensor.ext (LinearMap.ext₂ fun _ _ => by simp [TensorProduct.map_add_left]))
      (fun _ _ _ => Tensor.ext (LinearMap.ext₂ fun _ _ => by simp [TensorProduct.map_smul_left]))
      (fun _ _ _ => Tensor.ext (LinearMap.ext₂ fun _ _ => by simp [TensorProduct.map_add_right]))
      fun _ _ _ => Tensor.ext (LinearMap.ext₂ fun _ _ => by simp [TensorProduct.map_smul_right]))
    fun a m n => Tensor.ext (LinearMap.ext₂ fun m' n' => by
      simpa using map_sandwich_rsmul f he a 1 m m' n n')

/-- The transferred map respects the left actions of `B` and exchanges the right ones. -/
theorem transferMap_smul {e : A.carrier ⊗[k] A.carrier} (he : Frobenius.IsBicentralElement e)
    (b c b' c' : B.carrier) (s t : (f.M ≫ f.N).carrier) :
    transferMap f he ((f.M ≫ f.N).str.lsmul b ((f.M ≫ f.N).str.rsmul (op c) s))
        ((f.M ≫ f.N).str.lsmul b' ((f.M ≫ f.N).str.rsmul (op c') t)) =
      (b ⊗ₜ b') * transferMap f he s t * (c' ⊗ₜ c) := by
  induction s using Tensor.induction_on with
  | zero => simp
  | add s s' h h' => simp only [map_add, LinearMap.add_apply, mul_add, add_mul, h, h']
  | tmul m n =>
    induction t using Tensor.induction_on with
    | zero => simp
    | add t t' h h' => simp only [map_add, mul_add, add_mul, h, h']
    | tmul m' n' =>
      suffices h : ∀ u : A.carrier ⊗[k] A.carrier,
          TensorProduct.map (sandwich f (f.M.str.lsmul b m) (f.N.str.rsmul (op c') n'))
              (sandwich f (f.M.str.lsmul b' m') (f.N.str.rsmul (op c) n)) u =
            (b ⊗ₜ b') * TensorProduct.map (sandwich f m n') (sandwich f m' n) u * (c' ⊗ₜ c) from h e
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, sandwich_apply,
          ← f.pairB_lsmul, ← f.pairB_rsmul, f.M.str.lsmul_rsmul]
      | add u v hu hv => simp only [mul_add, add_mul, map_add, hu, hv]

/-- The **transfer** `f_* e` of a bicentral element `e` of `A ⊗ A` along a Morita context
`f = (M, N, ε, η)` between `A` and `B`. It is a bicentral element of `B ⊗ B`.

A bicentral element `∑ xᵢ ⊗ yᵢ` is the same as a map of bimodules from `A ⊗ A` to `A ⊗ A` with the
right actions exchanged, `a ⊗ a' ↦ ∑ a xᵢ ⊗ a' yᵢ`; the element is the value at `1 ⊗ 1`. Tensored
with two copies of `M` and `N`, this map becomes the map `transferMap` on `M ⊗_A N`, hence on `B`,
as `η` is an isomorphism from `B` to `M ⊗_A N`. The value of that at `1 ⊗ 1` is `f_* e`.

See more: schommer-pries-thesis-2d-extended-tqft p.264
See more: schommer-pries-thesis-2d-extended-tqft p.265 -/
def transferElement (e : {e : A.carrier ⊗[k] A.carrier // Frobenius.IsBicentralElement e}) :
    {e : B.carrier ⊗[k] B.carrier // Frobenius.IsBicentralElement e} :=
  ⟨transferMap f e.2 (f.unit.hom (1 : B.carrier)) (f.unit.hom (1 : B.carrier)), fun w z => by
    have h (b : B.carrier) : (f.M ≫ f.N).str.lsmul b (f.unit.hom (1 : B.carrier)) =
        (f.M ≫ f.N).str.rsmul (op b) (f.unit.hom (1 : B.carrier)) := by
      rw [← Alg2.map_lsmul, ← Alg2.map_rsmul]
      simp
    rw [← transferMap_smul, ← transferMap_smul]
    simp [h]⟩

end FurtherTheorems.SeparableFrobenius
