/-
The Zariski tangent space of a subset of an affine algebraic set.
-/
import Canon.AlgebraicSet.Zariski
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Zariski tangent spaces of subsets of an algebraic set

An affine algebraic set is given by its points and its algebra of regular functions, an algebra of
functions on the points.  Its tangent vectors at a point are the derivations of the functions there,
and the vectors tangent to a subset are those along which the functions that vanish on the subset
have derivative zero.

## Main definitions

* `tangentSpace A Z x`: the Zariski tangent space at `x` of the subset `Z`.
-/

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

/-- The **Zariski tangent space** at `x` of a subset `Z` of an affine algebraic set with algebra of
regular functions `A`: the derivations `D` of `A` at `x`, the linear forms with
`D (f h) = f(x) D h + h(x) D f`, that vanish on the regular functions vanishing on `Z`.

See more: standard textbooks
Convention: a tangent vector, a linear form on `m/m²`, is given as the derivative in its direction; `Z` counts with its ring of functions, so it has the tangent space of its Zariski closure, zero at a point outside. -/
def tangentSpace {k V : Type*} [Field k] (A : Subalgebra k (V → k)) (Z : Set V) (x : V) :
    Submodule k (Module.Dual k A) where
  carrier := {D | (∀ f h : A, D (f * h) = f.1 x * D h + h.1 x * D f) ∧
    ∀ f ∈ AlgebraicSet.vanishingIdeal A Z, D f = 0}
  add_mem' {D E} hD hE := ⟨fun f h => by simp only [LinearMap.add_apply, hD.1, hE.1]; ring,
    fun f hf => by simp [hD.2 f hf, hE.2 f hf]⟩
  zero_mem' := by simp
  smul_mem' r D hD := ⟨fun f h => by simp only [LinearMap.smul_apply, hD.1, smul_eq_mul]; ring,
    fun f hf => by simp [hD.2 f hf]⟩

end ComparisonTheorems.GoldmanBracket
