/-
Morita invariance of finite separable algebras.
-/
import Canon.CobordismGeneral.Algebras.Proofs.DualBasisAdjoint
import Canon.Lemmas.Morita.Pairing
import Canon.Morita.ContextOps
import Canon.Frobenius.Separable
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Morita invariance of finite separable algebras

If an algebra has a Morita context with a finite-dimensional separable algebra then it is itself
finite-dimensional and separable: a separability element is transported through the two pairings.

## Main results

* `CobordismGeneral.Algebras.finite_of_context`
* `CobordismGeneral.Algebras.isSeparableAlgebra_of_context`
* `CobordismGeneral.Algebras.finite_separable_of_equivalence`
-/

noncomputable section

universe u

open CategoryTheory Bicategory MulOpposite Morita
open scoped TensorProduct

namespace CobordismGeneral.Algebras

open Morita.Bimodule

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- Some elements of the two bimodules of a context pair to the units of the two algebras. -/
theorem exists_sum_pair_eq_one (c : Context A B) :
    (∃ (r : ℕ) (n : Fin r → c.N.carrier) (m : Fin r → c.M.carrier),
      ∑ i, c.pairA (n i) (m i) = 1) ∧
    ∃ (r : ℕ) (m : Fin r → c.M.carrier) (n : Fin r → c.N.carrier),
      ∑ i, c.pairB (m i) (n i) = 1 := by
  obtain ⟨r, n, m, h⟩ := exists_sum_tmul (c.counit.inv (1 : A.carrier))
  obtain ⟨s, m', n', h'⟩ := exists_sum_tmul (c.unit.hom (1 : B.carrier))
  refine ⟨⟨r, n, m, ?_⟩, ⟨s, m', n', ?_⟩⟩
  · have e := Alg2.inv_hom_apply c.counit (1 : A.carrier)
    rw [h, map_sum] at e
    exact e
  · have e := Alg2.hom_inv_apply c.unit (1 : B.carrier)
    rw [h', map_sum] at e
    exact e

/-- The linear map carrying an element `b` of the second algebra to the pairing of `y · b`
with `x`. -/
def transferMap (c : Context A B) (y : c.N.carrier) (x : c.M.carrier) :
    B.carrier →ₗ[k] A.carrier :=
  BimoduleCat.Hom.toLinearMap c.counit.hom ∘ₗ (tmul c.N.str c.M.str).flip x ∘ₗ
    c.N.str.rsmul.toLinearMap.flip y ∘ₗ (opLinearEquiv k).toLinearMap

/-- The value of a transfer map. -/
theorem transferMap_apply (c : Context A B) (y : c.N.carrier) (x : c.M.carrier) (b : B.carrier) :
    transferMap c y x b = c.pairA (c.N.str.rsmul (op b) y) x :=
  rfl

/-- The product of two values of the pairing of the first algebra, through that of the second. -/
theorem pairA_mul_pairA (c : Context A B) (y z : c.N.carrier) (x w : c.M.carrier) :
    c.pairA y x * c.pairA z w = c.pairA (c.N.str.rsmul (op (c.pairB x z)) y) w := by
  rw [← c.lsmul_pairA, c.pairA_lsmul]

/-- When the second pairing sums to the unit on `m'` and `n'`, transferring both factors of a
tensor and multiplying is transferring its product. -/
theorem mul'_sum_map_transferMap (c : Context A B) {r s : ℕ} (n : Fin r → c.N.carrier)
    (m : Fin r → c.M.carrier) (m' : Fin s → c.M.carrier) (n' : Fin s → c.N.carrier)
    (h : ∑ j, c.pairB (m' j) (n' j) = 1) (t : B.carrier ⊗[k] B.carrier) :
    LinearMap.mul' k A.carrier
        (∑ i, ∑ j, TensorProduct.map (transferMap c (n i) (m' j)) (transferMap c (n' j) (m i)) t) =
      ∑ i, transferMap c (n i) (m i) (LinearMap.mul' k B.carrier t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc LinearMap.mul' k A.carrier (∑ j, c.pairA (c.N.str.rsmul (op u) (n i)) (m' j) ⊗ₜ[k]
            c.pairA (c.N.str.rsmul (op v) (n' j)) (m i))
        = ∑ j, transferMap c (n i) (m i) (u * (c.pairB (m' j) (n' j) * v)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [LinearMap.mul'_apply, pairA_mul_pairA, c.pairB_rsmul, transferMap_apply]
          conv_rhs => rw [op_mul, map_mul, Module.End.mul_apply]
      _ = _ := by
          rw [← map_sum, ← Finset.mul_sum, ← Finset.sum_mul, h, one_mul, LinearMap.mul'_apply]
  | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]

/-- An algebra with a Morita context to a finitely generated one is finitely generated as a
module over the ground ring. -/
theorem finite_of_context (c : Context A B) [Module.Finite k B.carrier] :
    Module.Finite k A.carrier := by
  obtain ⟨⟨r, n, m, h⟩, -⟩ := exists_sum_pair_eq_one c
  -- `a = ∑ᵢⱼ (nⱼ · [mⱼ, a · nᵢ], mᵢ)`
  refine Module.Finite.of_surjective
    (LinearMap.lsum k (fun _ : Fin r × Fin r => B.carrier) k fun p =>
      transferMap c (n p.2) (m p.1)) fun a =>
    ⟨fun p => c.pairB (m p.2) (c.N.str.lsmul a (n p.1)), ?_⟩
  simp only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, transferMap_apply, Fintype.sum_prod_type]
  calc ∑ i, ∑ j, c.pairA
        (c.N.str.rsmul (op (c.pairB (m j) (c.N.str.lsmul a (n i)))) (n j)) (m i)
      = ∑ i, ∑ j, c.pairA (n j) (m j) * c.pairA (c.N.str.lsmul a (n i)) (m i) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [← c.lsmul_pairA, c.pairA_lsmul]
    _ = a := by
        simp only [← Finset.sum_mul, h, one_mul, c.pairA_lsmul, ← Finset.mul_sum, mul_one]

/-- An algebra with a Morita context to a separable one is separable. -/
theorem isSeparableAlgebra_of_context (c : Context A B)
    (hB : Frobenius.IsSeparableAlgebra k B.carrier) :
    Frobenius.IsSeparableAlgebra k A.carrier := by
  obtain ⟨e, he, h1⟩ := hB
  obtain ⟨⟨r, n, m, hA⟩, ⟨s, m', n', hB'⟩⟩ := exists_sum_pair_eq_one c
  let L := transferMap c
  have hL : ∀ y x b, L y x b = c.pairA (c.N.str.rsmul (op b) y) x := transferMap_apply c
  let Ψ : B.carrier ⊗[k] B.carrier →ₗ[k] A.carrier ⊗[k] A.carrier :=
    ∑ i, ∑ j, TensorProduct.map (L (n i) (m' j)) (L (n' j) (m i))
  have hΨ : ∀ u v, Ψ (u ⊗ₜ[k] v) = ∑ i, ∑ j,
      c.pairA (c.N.str.rsmul (op u) (n i)) (m' j) ⊗ₜ[k]
        c.pairA (c.N.str.rsmul (op v) (n' j)) (m i) := fun u v => by
    simp [Ψ, LinearMap.sum_apply, hL]
  have hmul : ∀ t, LinearMap.mul' k A.carrier (Ψ t) =
      ∑ i, L (n i) (m i) (LinearMap.mul' k B.carrier t) := fun t => by
    simpa only [Ψ, LinearMap.sum_apply] using mul'_sum_map_transferMap c n m m' n' hB' t
  refine ⟨Ψ e, fun a => ?_, ?_⟩
  · -- move `a` across through `n_i` and `m_i`
    let β : Fin r → Fin r → B.carrier := fun l i => c.pairB (m l) (c.N.str.lsmul a (n i))
    let G : B.carrier ⊗[k] B.carrier →ₗ[k] A.carrier ⊗[k] A.carrier := ∑ i, ∑ l, ∑ j,
      TensorProduct.map (L (n l) (m' j)) (L (n' j) (m i)) ∘ₗ
        LinearMap.mulLeft k ((β l i) ⊗ₜ[k] (1 : B.carrier))
    let G' : B.carrier ⊗[k] B.carrier →ₗ[k] A.carrier ⊗[k] A.carrier := ∑ i, ∑ l, ∑ j,
      TensorProduct.map (L (n l) (m' j)) (L (n' j) (m i)) ∘ₗ
        LinearMap.mulRight k ((1 : B.carrier) ⊗ₜ[k] (β l i))
    have hG : ∀ t, (a ⊗ₜ[k] (1 : A.carrier)) * Ψ t = G t := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        have ha : ∀ i, c.N.str.lsmul a (n i) = ∑ l, c.N.str.rsmul (op (β l i)) (n l) := fun i => by
          simp only [β, ← c.lsmul_pairA, ← LinearMap.sum_apply, ← map_sum, hA, map_one,
            Module.End.one_apply]
        have ha' : ∀ i j, a * c.pairA (c.N.str.rsmul (op u) (n i)) (m' j) =
            ∑ l, L (n l) (m' j) (β l i * u) := fun i j => by
          rw [← c.pairA_lsmul, c.N.str.lsmul_rsmul, ha, map_sum]
          simp only [hL, op_mul, map_mul, Module.End.mul_apply]
          rw [Context.pairA, map_sum, LinearMap.sum_apply, map_sum]
        rw [hΨ]
        simp only [Finset.mul_sum, G, LinearMap.sum_apply, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          TensorProduct.map_tmul, ha', TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        simp only [hL]
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    have hG' : ∀ t, G' t = Ψ t * ((1 : A.carrier) ⊗ₜ[k] a) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        rw [hΨ]
        have hβ : ∀ j l i, c.pairA (c.N.str.rsmul (op (v * β l i)) (n' j)) (m i) =
            c.pairA (c.N.str.rsmul (op v) (n' j)) (m l) * (a * c.pairA (n i) (m i)) :=
          fun j l i => by
          rw [← c.pairA_lsmul, pairA_mul_pairA, op_mul, map_mul, Module.End.mul_apply]
        simp only [Finset.sum_mul, G', LinearMap.sum_apply, LinearMap.comp_apply,
          LinearMap.mulRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          TensorProduct.map_tmul, hL, hβ]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← TensorProduct.tmul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hA, mul_one]
      | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    rw [hG, ← hG']
    simp only [G, G', LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, he _]
  · rw [hmul, h1]
    simp only [hL, op_one, map_one, Module.End.one_apply, hA]

/-- An adjoint equivalence in the Morita bicategory is a Morita context. -/
def contextOfEquivalence (e : Bicategory.Equivalence B A) : Context A B where
  M := e.hom
  N := e.inv
  unit := e.unit
  counit := e.counit
  left_triangle := by
    have h := congrArg (· ≫ (ρ_ e.hom).hom) e.left_triangle_hom
    simpa [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso] using h
  right_triangle := by
    have h := congrArg (· ≫ (λ_ e.inv).hom) e.right_triangle_hom
    simpa [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso] using h

/-- An algebra that is equivalent in the Morita bicategory to a finite separable algebra is
itself finite and separable. -/
theorem finite_separable_of_equivalence (e : Bicategory.Equivalence A B)
    [Module.Finite k B.carrier] (hB : Frobenius.IsSeparableAlgebra k B.carrier) :
    Module.Finite k A.carrier ∧ Frobenius.IsSeparableAlgebra k A.carrier :=
  ⟨finite_of_context (contextOfEquivalence e).symm,
    isSeparableAlgebra_of_context (contextOfEquivalence e).symm hB⟩

end CobordismGeneral.Algebras
