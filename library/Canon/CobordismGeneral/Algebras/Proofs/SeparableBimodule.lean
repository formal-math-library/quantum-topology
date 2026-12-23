/-
Finite projective bimodules over separable algebras.
-/
import Canon.CobordismGeneral.Algebras.Proofs.DualBasisAdjoint
import Canon.Lemmas.Algebra.SemisimpleTensorPerfect
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Finite bimodules over separable algebras have adjoints

Let `k` be a commutative ring.  A separability element turns a dual basis of a bimodule over `k`
into a dual basis over the algebra, so bimodules between separable algebras that are finite and
projective over `k` have adjoints on both sides.  When the algebras are finite and projective over
`k`, so are these adjoints.  Over a field this concerns the finite-dimensional bimodules.

## Main results

* `CobordismGeneral.Algebras.nonempty_leftDualBasis_of_isSeparableAlgebra`
* `CobordismGeneral.Algebras.nonempty_dualBasis_of_isSeparableAlgebra`
* `CobordismGeneral.Algebras.finite_of_adjunction`
* `CobordismGeneral.Algebras.projective_of_adjunction`
* `CobordismGeneral.Algebras.exists_adjoints_of_isSeparableAlgebra`
* `CobordismGeneral.Algebras.isSeparableAlgebra_op`
-/

noncomputable section

universe u

open CategoryTheory Bicategory MulOpposite Morita
open scoped TensorProduct

namespace CobordismGeneral.Algebras

open Morita.Bimodule

section

variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]

/-- The opposite of a separable algebra is separable. -/
theorem isSeparableAlgebra_op (h : Frobenius.IsSeparableAlgebra k R) :
    Frobenius.IsSeparableAlgebra k Rᵐᵒᵖ := by
  obtain ⟨e, he, h1⟩ := h
  let σ : R ⊗[k] R →ₗ[k] Rᵐᵒᵖ ⊗[k] Rᵐᵒᵖ :=
    (TensorProduct.map (opLinearEquiv k).toLinearMap (opLinearEquiv k).toLinearMap) ∘ₗ
      (TensorProduct.comm k R R).toLinearMap
  have hl : ∀ (w : R) (t : R ⊗[k] R),
      (op w ⊗ₜ[k] (1 : Rᵐᵒᵖ)) * σ t = σ (t * ((1 : R) ⊗ₜ[k] w)) := fun w t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [σ]
    | add u v hu hv => simp only [map_add, mul_add, add_mul, hu, hv]
  have hr : ∀ (w : R) (t : R ⊗[k] R),
      σ t * ((1 : Rᵐᵒᵖ) ⊗ₜ[k] op w) = σ ((w ⊗ₜ[k] (1 : R)) * t) := fun w t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [σ]
    | add u v hu hv => simp only [map_add, mul_add, add_mul, hu, hv]
  have hm : ∀ t : R ⊗[k] R, LinearMap.mul' k Rᵐᵒᵖ (σ t) = op (LinearMap.mul' k R t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [σ]
    | add u v hu hv => simp only [map_add, op_add, hu, hv]
  refine ⟨σ e, fun w => ?_, by rw [hm, h1, op_one]⟩
  rw [← op_unop w, hl, hr, he]

end

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- A bimodule over a separable algebra on its left that is finite and projective over the ground
ring has a finite dual basis over that algebra. -/
theorem nonempty_leftDualBasis_of_isSeparableAlgebra
    (hA : Frobenius.IsSeparableAlgebra k A.carrier) (M : A ⟶ B) [Module.Finite k M.carrier]
    [Module.Projective k M.carrier] : Nonempty (LeftDualBasis M) := by
  obtain ⟨e, he, h1⟩ := hA
  obtain ⟨n, p, i, -, -, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective k M.carrier
  let b : Fin n → M.carrier := fun j => p (Pi.single j 1)
  let c : Fin n → M.carrier →ₗ[k] k := fun j => LinearMap.proj j ∘ₗ i
  have hb : ∀ m, ∑ j, c j m • b j = m := fun m => by
    conv_rhs => rw [← LinearMap.id_apply (R := k) m, ← hpi, LinearMap.comp_apply,
      ← LinearMap.sum_single_apply _ (i m), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rfl
  let g : Fin n → M.carrier → A.carrier ⊗[k] A.carrier →ₗ[k] A.carrier := fun j m =>
    TensorProduct.lift (LinearMap.mk₂ k
      (fun u v => c j (M.str.lsmul v m) • u)
      (fun u u' v => smul_add _ u u') (fun c u v => smul_comm _ c u)
      (fun u v v' => by simp [add_smul]) (fun c u v => by simp [mul_smul]))
  have hg : ∀ j m u v, g j m (u ⊗ₜ[k] v) = c j (M.str.lsmul v m) • u := fun j m u v => rfl
  have g_add : ∀ j m m' t, g j (m + m') t = g j m t + g j m' t := fun j m m' t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [hg, add_smul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
  have g_smul : ∀ j (c : k) m t, g j (c • m) t = c • g j m t := fun j c m t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [hg, mul_smul]
    | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]
  have g_right : ∀ j (a : A.carrier) m t,
      g j (M.str.lsmul a m) t = g j m (t * ((1 : A.carrier) ⊗ₜ[k] a)) := fun j a m t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [hg]
    | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy]
  have g_left : ∀ j (a : A.carrier) m t,
      g j m ((a ⊗ₜ[k] (1 : A.carrier)) * t) = a * g j m t := fun j a m t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [hg]
    | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
  have g_sum : ∀ m t, ∑ j, M.str.lsmul (g j m t) (b j) =
      M.str.lsmul (LinearMap.mul' k A.carrier t) m := fun m t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      rw [LinearMap.mul'_apply, map_mul, Module.End.mul_apply]
      conv_rhs => rw [← hb (M.str.lsmul v m), map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hg, map_smul, LinearMap.smul_apply, map_smul]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib, hx, hy]
  exact ⟨⟨_, b, fun j =>
    { toFun := fun m => g j m e
      map_add' := fun m m' => g_add j m m' e
      map_smul' := fun c m => g_smul j c m e },
    fun j a m => by
      change g j (M.str.lsmul a m) e = a * g j m e
      rw [g_right, ← he, g_left],
    fun m => (g_sum m e).trans (by rw [h1, map_one, Module.End.one_apply])⟩⟩

/-- A bimodule over a separable algebra on its right that is finite and projective over the ground
ring has a finite dual basis over that algebra. -/
theorem nonempty_dualBasis_of_isSeparableAlgebra
    (hB : Frobenius.IsSeparableAlgebra k B.carrier) (M : A ⟶ B) [Module.Finite k M.carrier]
    [Module.Projective k M.carrier] : Nonempty (BimoduleCat.DualBasis M) := by
  -- read `M` as a bimodule between the opposite algebras, with the sides exchanged
  let M' : Alg2.of k B.carrierᵐᵒᵖ ⟶ Alg2.of k A.carrierᵐᵒᵖ :=
    BimoduleCat.of (X := M.carrier)
      { lsmul := M.str.rsmul
        rsmul := M.str.lsmul.comp (AlgEquiv.opOp k A.carrier).symm.toAlgHom
        lsmul_rsmul := fun b a x => (M.str.lsmul_rsmul _ b x).symm }
  have : Module.Finite k M'.carrier := ‹Module.Finite k M.carrier›
  have : Module.Projective k M'.carrier := ‹Module.Projective k M.carrier›
  obtain ⟨d⟩ := nonempty_leftDualBasis_of_isSeparableAlgebra (isSeparableAlgebra_op hB) M'
  exact ⟨⟨d.r, d.x, fun i => ⟨(opLinearEquiv k).symm.toLinearMap ∘ₗ d.f i, fun b m =>
    congrArg unop (d.f_lsmul i (op b) m)⟩, d.sum_eq⟩⟩

variable {M : A ⟶ B} {N : B ⟶ A}

/-- Both ends of an adjunction are direct summands, over the ground ring, of a power of the algebra
through which the counit maps. -/
theorem exists_retract_of_adjunction (adj : M ⊣ N) : ∃ r : ℕ,
    (∃ (i : M.carrier →ₗ[k] Fin r → B.carrier) (p : (Fin r → B.carrier) →ₗ[k] M.carrier),
      p ∘ₗ i = LinearMap.id) ∧
    ∃ (i : N.carrier →ₗ[k] Fin r → B.carrier) (p : (Fin r → B.carrier) →ₗ[k] N.carrier),
      p ∘ₗ i = LinearMap.id := by
  obtain ⟨P⟩ := nonempty_adjointPairing adj
  refine ⟨P.r, ⟨LinearMap.pi fun i => P.pair (P.y i), LinearMap.lsum k (fun _ => B.carrier) k
      fun i => (M.str.rsmul.toLinearMap.flip (P.x i)) ∘ₗ (opLinearEquiv k).toLinearMap,
      LinearMap.ext fun m => ?_⟩,
    LinearMap.pi fun i => P.pair.flip (P.x i), LinearMap.lsum k (fun _ => B.carrier) k
      fun i => N.str.lsmul.toLinearMap.flip (P.y i), LinearMap.ext fun n => ?_⟩
  · simp only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    exact P.sum_rsmul m
  · simp only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    exact P.sum_lsmul n

/-- Both ends of an adjunction are finite over the ground ring when the algebra through which the
counit maps is. -/
theorem finite_of_adjunction [Module.Finite k B.carrier] (adj : M ⊣ N) :
    Module.Finite k M.carrier ∧ Module.Finite k N.carrier :=
  let ⟨_, ⟨i, p, h⟩, i', p', h'⟩ := exists_retract_of_adjunction adj
  ⟨Module.Finite.of_surjective p fun m => ⟨i m, LinearMap.congr_fun h m⟩,
    Module.Finite.of_surjective p' fun n => ⟨i' n, LinearMap.congr_fun h' n⟩⟩

/-- Both ends of an adjunction are projective over the ground ring when the algebra through which
the counit maps is. -/
theorem projective_of_adjunction [Module.Projective k B.carrier] (adj : M ⊣ N) :
    Module.Projective k M.carrier ∧ Module.Projective k N.carrier := by
  obtain ⟨r, ⟨i, p, h⟩, i', p', h'⟩ := exists_retract_of_adjunction adj
  have := Module.Projective.of_equiv' (DFinsupp.linearEquivFunOnFintype (R := k)
    (M := fun _ : Fin r => B.carrier))
  exact ⟨.of_split i p h, .of_split i' p' h'⟩

/-- Let two separable algebras and a bimodule between them be finite and projective over the ground
ring.  Then the bimodule has a left and a right adjoint, both finite and projective. -/
theorem exists_adjoints_of_isSeparableAlgebra [Module.Finite k A.carrier]
    [Module.Projective k A.carrier] [Module.Finite k B.carrier] [Module.Projective k B.carrier]
    (hA : Frobenius.IsSeparableAlgebra k A.carrier) (hB : Frobenius.IsSeparableAlgebra k B.carrier)
    (M : A ⟶ B) [Module.Finite k M.carrier] [Module.Projective k M.carrier] :
    (∃ L : B ⟶ A, (Module.Finite k L.carrier ∧ Module.Projective k L.carrier) ∧
        Nonempty (L ⊣ M)) ∧
      ∃ R : B ⟶ A, (Module.Finite k R.carrier ∧ Module.Projective k R.carrier) ∧
        Nonempty (M ⊣ R) := by
  obtain ⟨l⟩ := nonempty_leftDualBasis_of_isSeparableAlgebra hA M
  obtain ⟨r⟩ := nonempty_dualBasis_of_isSeparableAlgebra hB M
  have hl := (leftPairing M l).adjunction
  have hr := (rightPairing M r).adjunction
  exact ⟨⟨_, ⟨(finite_of_adjunction hl).1, (projective_of_adjunction hl).1⟩, ⟨hl⟩⟩,
    ⟨_, ⟨(finite_of_adjunction hr).2, (projective_of_adjunction hr).2⟩, ⟨hr⟩⟩⟩

end CobordismGeneral.Algebras
