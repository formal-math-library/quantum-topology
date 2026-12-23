import Canon.CharacterStack.Points
import Canon.Lemmas.Hopf.SmoothReduced
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Closed subgroups of a complex affine group from subgroups of points

Let `H` be the algebra of functions of an affine group over the complex numbers. A subgroup `N` of
its complex points gives a subgroup of the points with values in every commutative algebra: the
points that vanish on the functions that vanish on `N`. It is normal if `N` is and `H` is smooth.

## Main definitions

* `Checks.ReductivePoints.closedSubgroup N R`: the points with values in `R`.

## Main results

* `Checks.ReductivePoints.lmul_map_eq_zero`: identities in `A ⊗ A` may be checked at pairs of
  complex points.
* `Checks.ReductivePoints.closedSubgroup_normal`: the subgroups are normal.
-/

open CategoryTheory TensorProduct WithConv HopfPoint AffineGroup

noncomputable section

namespace Checks.ReductivePoints

section Tensor

variable {A : Type*} [CommRing A] [Algebra ℂ A] {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Let `f` and `g` be maps of algebras from `A` to `R` that vanish on the functions that vanish at
the points of `S` and of `T`.  If an element of `A ⊗ A` vanishes at the pairs of points of `S` and
`T`, then `f` and `g` together send it to zero. -/
theorem lmul_map_eq_zero {S T : Set (A →ₐ[ℂ] ℂ)} {f g : A →ₐ[ℂ] R}
    (hf : ∀ a, (∀ p ∈ S, p a = 0) → f a = 0) (hg : ∀ a, (∀ q ∈ T, q a = 0) → g a = 0)
    {t : A ⊗[ℂ] A} (ht : ∀ p ∈ S, ∀ q ∈ T,
      Algebra.TensorProduct.lmul' ℂ (Algebra.TensorProduct.map p q t) = 0) :
    Algebra.TensorProduct.lmul' ℂ (Algebra.TensorProduct.map f g t) = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ R
  let E := TensorProduct.equivFinsuppOfBasisLeft (N := A) b
  have h1 (i) : g (E (f.toLinearMap.rTensor A t) i) = 0 := by
    refine hg _ fun q hq => ?_
    have e₁ (t : A ⊗[ℂ] A) : q (E (f.toLinearMap.rTensor A t) i) =
        b.repr (f (TensorProduct.rid ℂ A (q.toLinearMap.lTensor A t))) i := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
      | tmul x y => simp [E, mul_comm]
    have e₂ (p : A →ₐ[ℂ] ℂ) (t : A ⊗[ℂ] A) : p (TensorProduct.rid ℂ A (q.toLinearMap.lTensor A t)) =
        Algebra.TensorProduct.lmul' ℂ (Algebra.TensorProduct.map p q t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => simp [mul_comm]
    rw [e₁, hf _ fun p hp => (e₂ p t).trans (ht p hp q hq), map_zero, Finsupp.zero_apply]
  have h2 (t : A ⊗[ℂ] A) : Algebra.TensorProduct.lmul' ℂ (Algebra.TensorProduct.map f g t) =
      Algebra.TensorProduct.lmul' ℂ (g.toLinearMap.lTensor R (f.toLinearMap.rTensor A t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp
  rw [h2, ← E.symm_apply_apply (f.toLinearMap.rTensor A t),
    TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [h1]

end Tensor

section Subgroup

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- The points, with values in `R`, that vanish on the functions that vanish on the subgroup `N` of
the group of complex points. -/
def closedSubgroup (N : Subgroup (Points ℂ H ℂ)) (R : Type) [CommRing R] [Algebra ℂ R] :
    Subgroup (Points ℂ H R) where
  carrier := {g | ∀ a, (∀ p ∈ N, p.hom a = 0) → g.hom a = 0}
  mul_mem' {g h} hg hh a ha := by
    refine lmul_map_eq_zero (S := Points.hom '' (N : Set (Points ℂ H ℂ)))
      (T := Points.hom '' (N : Set (Points ℂ H ℂ)))
      (fun a ha => hg a fun p hp => ha _ ⟨p, hp, rfl⟩)
      (fun a ha => hh a fun p hp => ha _ ⟨p, hp, rfl⟩) ?_
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact ha (p * q) (mul_mem hp hq)
  one_mem' a ha := by
    have := ha 1 (one_mem N)
    rw [Points.one_hom_apply] at this ⊢
    rw [show Coalgebra.counit (R := ℂ) a = 0 from this, map_zero]
  inv_mem' {g} hg a ha := hg _ fun p hp => ha p⁻¹ (inv_mem hp)

/-- The closed subgroup of a normal subgroup is normal, on the points in every algebra. -/
theorem closedSubgroup_normal [Algebra.Smooth ℂ H] {N : Subgroup (Points ℂ H ℂ)} (hN : N.Normal)
    (R : Type) [CommRing R] [Algebra ℂ R] : (closedSubgroup N R).Normal where
  conj_mem h hh g a ha := by
    let G₁ : Points ℂ H (H ⊗[ℂ] H) := .of Algebra.TensorProduct.includeLeft
    let G₂ : Points ℂ H (H ⊗[ℂ] H) := .of Algebra.TensorProduct.includeRight
    have e {R' : Type} [CommRing R'] [Algebra ℂ R'] (g h : Points ℂ H R') :
        (g * h * g⁻¹).hom a = Algebra.TensorProduct.lmul' ℂ
          (Algebra.TensorProduct.map g.hom h.hom ((G₁ * G₂ * G₁⁻¹).hom a)) := by
      let φ : H ⊗[ℂ] H →ₐ[ℂ] R' :=
        (Algebra.TensorProduct.lmul' ℂ).comp (Algebra.TensorProduct.map g.hom h.hom)
      have h₁ : Points.map φ G₁ = g := Points.ext fun x => by simp [φ, G₁]
      have h₂ : Points.map φ G₂ = h := Points.ext fun x => by simp [φ, G₂]
      conv_lhs => rw [← h₁, ← h₂, ← map_inv, ← map_mul, ← map_mul]
      rfl
    rw [e]
    refine lmul_map_eq_zero (S := Set.univ) (T := Points.hom '' (N : Set (Points ℂ H ℂ)))
      (fun a ha => ?_) (fun a ha => hh a fun p hp => ha _ ⟨p, hp, rfl⟩) ?_
    · rw [eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun p => ha p trivial, map_zero]
    · rintro p - _ ⟨q, hq, rfl⟩
      exact (e (.of p) q).symm.trans (ha _ (hN.conj_mem q hq _))

end Subgroup

end Checks.ReductivePoints
