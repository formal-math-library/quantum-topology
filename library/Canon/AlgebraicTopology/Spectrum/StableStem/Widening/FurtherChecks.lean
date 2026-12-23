import Canon.AlgebraicTopology.Spectrum.StableStem
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace QuadraticMap.ArfSymplectic

open Finset

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- The sign `(-1)^z` of an element of `ℤ/2` turns sums into products. -/
theorem neg_one_pow_val_add (x y : ZMod 2) :
    (-1 : ℤ) ^ (x + y).val = (-1) ^ x.val * (-1) ^ y.val := by
  revert x y
  decide

/-- The sign `(-1)^z` of a finite sum in `ℤ/2` is the product of the signs. -/
theorem neg_one_pow_val_sum {ι : Type*} (s : Finset ι) (z : ι → ZMod 2) :
    (-1 : ℤ) ^ (∑ i ∈ s, z i).val = ∏ i ∈ s, (-1 : ℤ) ^ (z i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [sum_insert hk, prod_insert hk, neg_one_pow_val_add, ih]

/-- A quadratic form on a sum whose terms are pairwise orthogonal for the polar form is the sum
of its values on the terms. -/
theorem map_sum_of_polar_eq_zero (q : QuadraticForm (ZMod 2) V) {ι : Type*} (s : Finset ι)
    (w : ι → V) (h : ∀ i j, i ≠ j → polar q (w i) (w j) = 0) :
    q (∑ i ∈ s, w i) = ∑ i ∈ s, q (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hp : polar q (w k) (∑ i ∈ s, w i) = 0 := by
      rw [← polarBilin_apply_apply, map_sum]
      refine sum_eq_zero fun i hi => ?_
      rw [polarBilin_apply_apply]
      exact h k i (by rintro rfl; exact hk hi)
    have key : q (w k + ∑ i ∈ s, w i) =
        q (w k) + q (∑ i ∈ s, w i) + polar q (w k) (∑ i ∈ s, w i) := by
      simp only [polar]
      abel
    rw [sum_insert hk, sum_insert hk, key, hp, ih, add_zero]

/-- In `ℤ/2` every element is idempotent. -/
theorem zmod_two_mul_self (u : ZMod 2) : u * u = u := by
  revert u
  decide

/-- The value of a quadratic form over `ℤ/2` on `u • x + v • y`. -/
theorem map_smul_add_smul (q : QuadraticForm (ZMod 2) V) (u v : ZMod 2) (x y : V) :
    q (u • x + v • y) = u * q x + v * q y + u * v * polar q x y := by
  have key : q (u • x + v • y) = q (u • x) + q (v • y) + polar q (u • x) (v • y) := by
    simp only [polar]
    abel
  rw [key, QuadraticMap.map_smul, QuadraticMap.map_smul, polar_smul_left, polar_smul_right,
    zmod_two_mul_self, zmod_two_mul_self, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_assoc]

/-- The sign sum of one hyperbolic block: `∑_{u,v} (-1)^{u α + v β + u v} = 2 (-1)^{α β}`. -/
theorem sum_sign_block (α β : ZMod 2) :
    ∑ p : ZMod 2 × ZMod 2, (-1 : ℤ) ^ (p.1 * α + p.2 * β + p.1 * p.2).val =
      2 * (-1 : ℤ) ^ (α * β).val := by
  revert α β
  decide

/-- The sign of an element of `ℤ/2` as a choice between `1` and `-1`. -/
theorem neg_one_pow_val_eq_ite (z : ZMod 2) :
    (-1 : ℤ) ^ z.val = if z = 0 then 1 else -1 := by
  revert z
  decide

/-- The Arf invariant over a symplectic basis: for `a b : Fin g → V` jointly a basis, with
`polar q (a i) (b j) = δ_ij` and the polar form zero on `a`–`a` and `b`–`b` pairs, the
majority-vote value `arf q` is `∑ i, q (a i) * q (b i)`.
Catalogue: ht-con-arf-invariant-quadratic-refinement-of-the-intersection-form. -/
theorem arf_eq_sum_mul [Fintype V] {g : ℕ} (q : QuadraticForm (ZMod 2) V) (a b : Fin g → V)
    (hli : LinearIndependent (ZMod 2) (Sum.elim a b))
    (hsp : ⊤ ≤ Submodule.span (ZMod 2) (Set.range (Sum.elim a b)))
    (hab : ∀ i j, polar q (a i) (b j) = if i = j then 1 else 0)
    (haa : ∀ i j, polar q (a i) (a j) = 0)
    (hbb : ∀ i j, polar q (b i) (b j) = 0) :
    arf q = ∑ i, q (a i) * q (b i) := by
  classical
  let e := Module.Basis.mk hli hsp
  let E : (Fin g → ZMod 2 × ZMod 2) ≃ V :=
    (Equiv.arrowProdEquivProdArrow (Fin g) (fun _ => ZMod 2) (fun _ => ZMod 2)).trans
      ((Equiv.sumArrowEquivProdArrow (Fin g) (Fin g) (ZMod 2)).symm.trans e.equivFun.symm.toEquiv)
  have hE : ∀ c, E c = ∑ i, ((c i).1 • a i + (c i).2 • b i) := by
    intro c
    simp [E, e, Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type, Module.Basis.mk_apply,
      Finset.sum_add_distrib, Equiv.arrowProdEquivProdArrow, Equiv.sumArrowEquivProdArrow]
  have hq : ∀ c : Fin g → ZMod 2 × ZMod 2, q (E c) =
      ∑ i, ((c i).1 * q (a i) + (c i).2 * q (b i) + (c i).1 * (c i).2) := by
    intro c
    rw [hE, map_sum_of_polar_eq_zero]
    · refine sum_congr rfl fun i _ => ?_
      rw [map_smul_add_smul, hab, if_pos rfl, mul_one]
    · intro i j hij
      rw [polar_add_left, polar_add_right, polar_add_right, polar_smul_left, polar_smul_left,
        polar_smul_left, polar_smul_left, polar_smul_right, polar_smul_right, polar_smul_right,
        polar_smul_right, haa, hbb, hab, if_neg hij, polar_comm, hab, if_neg (Ne.symm hij)]
      simp
  have hS : ∑ x : V, (-1 : ℤ) ^ (q x).val =
      2 ^ g * (-1 : ℤ) ^ (∑ i, q (a i) * q (b i)).val := by
    rw [← E.sum_comp]
    simp_rw [hq, neg_one_pow_val_sum]
    rw [← Fintype.prod_sum (fun i (p : ZMod 2 × ZMod 2) =>
      (-1 : ℤ) ^ (p.1 * q (a i) + p.2 * q (b i) + p.1 * p.2).val)]
    simp_rw [sum_sign_block]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hC : ∑ x : V, (-1 : ℤ) ^ (q x).val =
      ((univ.filter fun x => q x = 0).card : ℤ) - (univ.filter fun x => q x = 1).card := by
    simp_rw [neg_one_pow_val_eq_ite]
    rw [sum_ite]
    have hf : (univ.filter fun x => ¬ q x = 0) = univ.filter fun x => q x = 1 := by
      refine filter_congr fun x _ => ?_
      generalize q x = z
      revert z
      decide
    rw [hf]
    simp
    ring
  rw [hC] at hS
  have hP : (0 : ℤ) < 2 ^ g := by positivity
  generalize (2 : ℤ) ^ g = P at hS hP
  unfold arf
  generalize ∑ i, q (a i) * q (b i) = r at hS
  generalize (univ.filter fun x => q x = 0).card = n0 at hS ⊢
  generalize (univ.filter fun x => q x = 1).card = n1 at hS ⊢
  have hr : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hr r with rfl | rfl
  · have h1 : ((-1 : ℤ) ^ (0 : ZMod 2).val) = 1 := by decide
    rw [h1] at hS
    rw [if_neg (by omega)]
  · have h1 : ((-1 : ℤ) ^ (1 : ZMod 2).val) = -1 := by decide
    rw [h1] at hS
    rw [if_pos (by omega)]

/-- The Arf invariant of a quadratic refinement `r` of a bilinear form `B` over `ℤ/2`, computed
on a symplectic basis of `B`: for `a b : Fin g → V` jointly a basis, with `B (a i) (b j) = δ_ij`
and `B` zero on `a`–`a` and `b`–`b` pairs, `arf r = ∑ i, r (a i) * r (b i)`.
Catalogue: ht-con-arf-invariant-quadratic-refinement-of-the-intersection-form. -/
theorem QuadraticRefinement.arf_eq_sum_mul [Fintype V] {g : ℕ}
    {B : LinearMap.BilinForm (ZMod 2) V} (r : B.QuadraticRefinement) (a b : Fin g → V)
    (hli : LinearIndependent (ZMod 2) (Sum.elim a b))
    (hsp : ⊤ ≤ Submodule.span (ZMod 2) (Set.range (Sum.elim a b)))
    (hab : ∀ i j, B (a i) (b j) = if i = j then 1 else 0)
    (haa : ∀ i j, B (a i) (a j) = 0)
    (hbb : ∀ i j, B (b i) (b j) = 0) :
    arf r.toQuadraticForm = ∑ i, r.toQuadraticForm (a i) * r.toQuadraticForm (b i) := by
  have hB : ∀ x y, polar r.toQuadraticForm x y = B x y := fun x y => by
    rw [← polarBilin_apply_apply, r.polarBilin_eq]
  refine QuadraticMap.ArfSymplectic.arf_eq_sum_mul r.toQuadraticForm a b hli hsp ?_ ?_ ?_
  · intro i j
    rw [hB, hab]
  · intro i j
    rw [hB, haa]
  · intro i j
    rw [hB, hbb]

end QuadraticMap.ArfSymplectic
