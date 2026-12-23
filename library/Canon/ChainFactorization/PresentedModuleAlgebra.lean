/-
Module algebras given by generators and relations.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Module algebras given by generators and relations

Let `H` be a bialgebra over a commutative ring `k` and `X` a module over `H`.  The action of `H`
extends to the tensor algebra of `X` by `h · (a b) = ∑ (h₁ · a) (h₂ · b)`, and the quotient of the
tensor algebra by the smallest stable two-sided ideal that contains a given set of relations is
again a module algebra.

* `ChainFactorization.tensorAlgebraAction ρ`: the module algebra `T(X)`.
* `ChainFactorization.PresentedAlgebra ρ S`: the quotient by the stable ideal of `S`.
* `ChainFactorization.PresentedAlgebra.action ρ S`: its action.
-/

open Coalgebra TensorProduct WithConv
open scoped RingTheory.LinearMap

noncomputable section

namespace ChainFactorization

variable {k H : Type*} [CommRing k] [Ring H] [Bialgebra k H]
  {X : Type*} [AddCommGroup X] [Module k X] (ρ : H →ₐ[k] Module.End k X)

/-- The orbit map `x ↦ (h ↦ h · x)` of the generators, into the convolution algebra. -/
def genOrbit : X →ₗ[k] WithConv (H →ₗ[k] TensorAlgebra k X) where
  toFun x := toConv (TensorAlgebra.ι k ∘ₗ ρ.toLinearMap.flip x)
  map_add' x y := by ext h; simp
  map_smul' c x := by ext h; simp

/-- The orbit map `t ↦ (h ↦ h · t)` of the tensor algebra: the homomorphism of algebras into the
convolution algebra that extends `genOrbit`. -/
def tensorOrbit : TensorAlgebra k X →ₐ[k] WithConv (H →ₗ[k] TensorAlgebra k X) :=
  TensorAlgebra.lift k (genOrbit ρ)

theorem tensorOrbit_ι (x : X) (h : H) :
    (tensorOrbit ρ (TensorAlgebra.ι k x)).ofConv h = TensorAlgebra.ι k (ρ h x) := by
  simp [tensorOrbit, genOrbit]

/-- The action of `h` on the tensor algebra, as a linear function of `h`. -/
def tensorAct : H →ₗ[k] Module.End k (TensorAlgebra k X) where
  toFun h :=
    { toFun := fun t => (tensorOrbit ρ t).ofConv h
      map_add' := fun s t => by simp
      map_smul' := fun c t => by simp }
  map_add' h h' := by ext t; simp
  map_smul' c h := by ext t; simp

theorem tensorAct_apply (h : H) (t : TensorAlgebra k X) :
    tensorAct ρ h t = (tensorOrbit ρ t).ofConv h :=
  rfl

theorem tensorAct_ι (h : H) (x : X) :
    tensorAct ρ h (TensorAlgebra.ι k x) = TensorAlgebra.ι k (ρ h x) :=
  tensorOrbit_ι ρ x h

/-- `h · (s t) = ∑ (h₁ · s) (h₂ · t)`. -/
theorem tensorAct_mul {ι : Type*} {h : H} (S : Finset ι) (l r : ι → H)
    (hS : ∑ i ∈ S, l i ⊗ₜ[k] r i = comul h) (s t : TensorAlgebra k X) :
    tensorAct ρ h (s * t) = ∑ i ∈ S, tensorAct ρ (l i) s * tensorAct ρ (r i) t := by
  rw [tensorAct_apply, map_mul, LinearMap.convMul_apply, ← hS]
  simp [tensorAct_apply]

theorem tensorAct_algebraMap (h : H) (c : k) :
    tensorAct ρ h (algebraMap k _ c) = counit (R := k) h • algebraMap k _ c := by
  rw [tensorAct_apply, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, ofConv_smul, LinearMap.smul_apply, smul_comm]
  congr 1
  rw [LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one]

theorem tensorAct_one : tensorAct ρ (1 : H) = LinearMap.id := by
  refine LinearMap.ext fun t => ?_
  induction t using TensorAlgebra.induction with
  | algebraMap c => rw [tensorAct_algebraMap]; simp
  | ι x => rw [tensorAct_ι]; simp
  | mul a b ha hb =>
    have hc : comul (R := k) (1 : H) = (1 : H) ⊗ₜ[k] 1 := Bialgebra.comul_one
    rw [tensorAct_mul ρ ({()} : Finset Unit) (fun _ => 1) (fun _ => 1) (by simp [hc])]
    simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

theorem tensorAct_mul_left (g h : H) :
    tensorAct ρ (g * h) = tensorAct ρ g ∘ₗ tensorAct ρ h := by
  refine LinearMap.ext fun t => ?_
  induction t using TensorAlgebra.induction generalizing g h with
  | algebraMap c =>
    rw [LinearMap.comp_apply, tensorAct_algebraMap, tensorAct_algebraMap, map_smul,
      tensorAct_algebraMap, smul_smul, Bialgebra.counit_mul, mul_comm]
  | ι x => simp [tensorAct_ι]
  | mul a b ha hb =>
    rw [LinearMap.comp_apply, tensorAct_mul ρ _ _ _ (ℛ k h).eq, map_sum,
      tensorAct_mul ρ ((ℛ k g).index ×ˢ (ℛ k h).index)
        (fun p => (ℛ k g).left p.1 * (ℛ k h).left p.2)
        (fun p => (ℛ k g).right p.1 * (ℛ k h).right p.2)
        (by rw [Bialgebra.comul_mul, ← (ℛ k g).eq, ← (ℛ k h).eq, Finset.sum_mul_sum,
              Finset.sum_product]
            simp)]
    simp only [ha, hb, LinearMap.comp_apply, tensorAct_mul ρ _ _ _ (ℛ k g).eq]
    rw [Finset.sum_product, Finset.sum_comm]
  | add a b ha hb => simp [map_add, ha g h, hb g h]

/-- **The tensor algebra of an `H`-module** as an `H`-module algebra: `H` acts on the generators
by `ρ` and on products through its coproduct. -/
def tensorAlgebraAction : Bialgebra.ModuleAlgebra k H (TensorAlgebra k X) where
  act := AlgHom.ofLinearMap (tensorAct ρ) (tensorAct_one ρ) (tensorAct_mul_left ρ)
  act_mul h a b := by
    show tensorAct ρ h (a * b) = _
    rw [tensorAct_mul ρ _ _ _ (ℛ k h).eq, ← (ℛ k h).eq]
    simp [TensorProduct.sum_tmul]
  act_one h := by
    show tensorAct ρ h 1 = _
    rw [← map_one (algebraMap k (TensorAlgebra k X)), tensorAct_algebraMap]

/-- The generators of the smallest stable ideal that contains `S`: the translates of `S`, each
related to `0`. -/
def PresentedRel (S : Set (TensorAlgebra k X)) (a b : TensorAlgebra k X) : Prop :=
  b = 0 ∧ ∃ r ∈ S, ∃ h : H, tensorAct ρ h r = a

/-- The algebra generated by the `H`-module `X` with the relations `S = 0`: the quotient of the
tensor algebra of `X` by the smallest two-sided ideal that contains `S` and is stable under
`H`. -/
abbrev PresentedAlgebra (S : Set (TensorAlgebra k X)) : Type _ :=
  RingQuot (PresentedRel ρ S)

namespace PresentedAlgebra

variable (S : Set (TensorAlgebra k X))

/-- The quotient map. -/
abbrev mk : TensorAlgebra k X →ₐ[k] PresentedAlgebra ρ S :=
  RingQuot.mkAlgHom k (PresentedRel ρ S)

/-- The translates of a relation vanish. -/
theorem mk_tensorAct_eq_zero {r : TensorAlgebra k X} (hr : r ∈ S) (h : H) :
    mk ρ S (tensorAct ρ h r) = 0 := by
  rw [RingQuot.mkAlgHom_rel k (show PresentedRel ρ S _ 0 from ⟨rfl, r, hr, h, rfl⟩), map_zero]

/-- The relations hold. -/
theorem mk_eq_zero {r : TensorAlgebra k X} (hr : r ∈ S) : mk ρ S r = 0 := by
  simpa [tensorAct_one] using mk_tensorAct_eq_zero ρ S hr 1

/-- The orbit map into the quotient. -/
def preOrbit : TensorAlgebra k X →ₐ[k] WithConv (H →ₗ[k] PresentedAlgebra ρ S) :=
  TensorAlgebra.lift k
    { toFun := fun x => toConv ((mk ρ S).toLinearMap ∘ₗ (genOrbit ρ x).ofConv)
      map_add' := fun x y => by ext h; simp
      map_smul' := fun c x => by ext h; simp }

theorem preOrbit_apply (t : TensorAlgebra k X) (h : H) :
    (preOrbit ρ S t).ofConv h = mk ρ S (tensorAct ρ h t) := by
  induction t using TensorAlgebra.induction generalizing h with
  | algebraMap c =>
    rw [tensorAct_algebraMap, map_smul, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ofConv_smul,
      LinearMap.smul_apply, smul_comm]
    congr 1
    rw [LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one]
  | ι x => rw [tensorAct_ι]; simp [preOrbit, genOrbit]
  | mul a b ha hb =>
    rw [map_mul, tensorAct_mul ρ _ _ _ (ℛ k h).eq, map_sum]
    rw [LinearMap.convMul_apply, ← (ℛ k h).eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
    rw [map_mul, ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The orbit map of the quotient. -/
def orbit : PresentedAlgebra ρ S →ₐ[k] WithConv (H →ₗ[k] PresentedAlgebra ρ S) :=
  RingQuot.liftAlgHom k ⟨preOrbit ρ S, by
    rintro _ _ ⟨rfl, r, hr, g, rfl⟩
    ext h
    rw [preOrbit_apply, preOrbit_apply, map_zero, map_zero]
    change mk ρ S (((tensorAct ρ h) ∘ₗ tensorAct ρ g) r) = 0
    rw [← tensorAct_mul_left]
    exact mk_tensorAct_eq_zero ρ S hr _⟩

/-- The action on the quotient, as a linear function of `h`. -/
def actLinear : H →ₗ[k] Module.End k (PresentedAlgebra ρ S) where
  toFun h :=
    { toFun := fun a => (orbit ρ S a).ofConv h
      map_add' := fun s t => by simp
      map_smul' := fun c t => by simp }
  map_add' h h' := by ext t; simp
  map_smul' c h := by ext t; simp

/-- The action on classes. -/
theorem actLinear_mk (h : H) (t : TensorAlgebra k X) :
    actLinear ρ S h (mk ρ S t) = mk ρ S (tensorAct ρ h t) := by
  change (orbit ρ S (mk ρ S t)).ofConv h = _
  rw [orbit, mk, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact preOrbit_apply ρ S t h

/-- The presented algebra is an `H`-module algebra. -/
def action : Bialgebra.ModuleAlgebra k H (PresentedAlgebra ρ S) where
  act := AlgHom.ofLinearMap (actLinear ρ S)
    (LinearMap.ext fun a => by
      obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective k (PresentedRel ρ S) a
      rw [actLinear_mk, tensorAct_one]; rfl)
    (fun g h => LinearMap.ext fun a => by
      obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective k (PresentedRel ρ S) a
      rw [actLinear_mk, tensorAct_mul_left, Module.End.mul_apply, actLinear_mk, actLinear_mk]
      rfl)
  act_mul h a b := by
    obtain ⟨s, rfl⟩ := RingQuot.mkAlgHom_surjective k (PresentedRel ρ S) a
    obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective k (PresentedRel ρ S) b
    show actLinear ρ S h (mk ρ S s * mk ρ S t) = _
    rw [← map_mul, actLinear_mk, tensorAct_mul ρ _ _ _ (ℛ k h).eq, map_sum, ← (ℛ k h).eq]
    simp [TensorProduct.sum_tmul, actLinear_mk]
  act_one h := by
    show actLinear ρ S h 1 = _
    rw [← map_one (mk ρ S), actLinear_mk, ← map_one (algebraMap k (TensorAlgebra k X)),
      tensorAct_algebraMap, map_smul]

@[simp]
theorem action_mk (h : H) (t : TensorAlgebra k X) :
    (action ρ S).act h (mk ρ S t) = mk ρ S (tensorAct ρ h t) :=
  actLinear_mk ρ S h t

end PresentedAlgebra

end ChainFactorization

end
