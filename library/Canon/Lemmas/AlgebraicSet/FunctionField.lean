/-
Curves in an algebraic set: restriction of regular functions to the field of rational functions,
irreducible subsets, transport of places along isomorphisms of fields.
-/
import Canon.AlgebraicSet.Curve
import Canon.Lemmas.AlgebraicSet.Line

/-!
# Regular functions and places in the function field of a curve

For an irreducible curve `C` in an algebraic set with algebra of regular functions `A`, the
algebra map `A → k(C)` is the restriction of regular functions to `C`. Two regular functions
have the same image exactly when they agree at every point of `C`, and the image of a regular
function is a constant exactly when the function is constant on `C`. When the points of the
algebraic set are closed, an irreducible closed subset of `C` with two distinct points is `C`.

An isomorphism `e : K ≃ₐ[k] L` of fields over `k` carries the places of `L` to places of `K`:
the valuation ring of the transported place is the preimage under `e` of the original one.
A polynomial with constant coefficients in an element regular at a place is regular there.
-/

open Topology

namespace AlgebraicSet

namespace Curve

variable {k : Type*} [Field k] [IsAlgClosed k] {V : Type*} {A : Subalgebra k (V → k)}

/-- Two regular functions have the same restriction in the function field of a curve exactly
when they agree at every point of the curve. -/
theorem algebraMap_functionField_eq_iff (C : Curve A) (f g : A) :
    algebraMap A C.functionField f = algebraMap A C.functionField g ↔
      ∀ x ∈ C.carrier, (f : V → k) x = (g : V → k) x := by
  rw [← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
  change (∀ x ∈ C.carrier, ((f - g : A) : V → k) x = 0) ↔ _
  simp [sub_eq_zero]

/-- The restriction of a regular function to a curve is a constant of the function field
exactly when the function takes that constant value at every point of the curve. -/
theorem algebraMap_functionField_eq_const_iff (C : Curve A) (f : A) (c : k) :
    algebraMap A C.functionField f = algebraMap k C.functionField c ↔
      ∀ x ∈ C.carrier, (f : V → k) x = c := by
  rw [IsScalarTower.algebraMap_apply k A C.functionField, algebraMap_functionField_eq_iff]
  simp

/-- In an algebraic set whose points are closed, an irreducible closed subset of a curve that
contains two distinct points is the whole curve. -/
theorem eq_carrier_of_isIrreducible_of_ne (C : Curve A)
    (hpt : ∀ x : V, IsClosed[zariskiTopology A] {x}) {Z : Set V}
    (hZ : @IsIrreducible V (zariskiTopology A) Z) (hZc : IsClosed[zariskiTopology A] Z)
    (hZC : Z ⊆ C.carrier) {p q : V} (hp : p ∈ Z) (hq : q ∈ Z) (hpq : p ≠ q) :
    Z = C.carrier := by
  let _ := zariskiTopology A
  have : T1Space V := ⟨hpt⟩
  have hdim : topologicalKrullDim C.carrier ≤ 1 := le_of_eq C.dim_eq_one
  have hZ'c : IsClosed (Subtype.val ⁻¹' Z : Set C.carrier) := hZc.preimage continuous_subtype_val
  have hZ'i : IsIrreducible (Subtype.val ⁻¹' Z : Set C.carrier) := by
    refine ⟨⟨⟨p, hZC hp⟩, hp⟩, ?_⟩
    rintro u v hu hv ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hu
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hv
    obtain ⟨z, hz, hzU, hzW⟩ := hZ.2 U W hU hW ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
    exact ⟨⟨z, hZC hz⟩, hz, hzU, hzW⟩
  have huniv : IsIrreducible (Set.univ : Set C.carrier) :=
    @IrreducibleSpace.isIrreducible_univ _ _ (Subtype.irreducibleSpace C.isIrreducible)
  rcases (Order.krullDim_le_one_iff.1 hdim) ⟨_, hZ'i, hZ'c⟩ with hmin | hmax
  · have hle : (⟨{⟨p, hZC hp⟩}, isIrreducible_singleton, isClosed_singleton⟩ :
        TopologicalSpace.IrreducibleCloseds C.carrier) ≤ ⟨_, hZ'i, hZ'c⟩ := by
      intro x hx
      have hx' : x = ⟨p, hZC hp⟩ := hx
      rw [hx']
      exact hp
    have hq' : (⟨q, hZC hq⟩ : C.carrier) = ⟨p, hZC hp⟩ := hmin hle hq
    exact absurd (congrArg Subtype.val hq') hpq.symm
  · have hle : (⟨_, hZ'i, hZ'c⟩ : TopologicalSpace.IrreducibleCloseds C.carrier) ≤
        ⟨Set.univ, huniv, isClosed_univ⟩ := fun _ _ => trivial
    refine Set.Subset.antisymm hZC fun x hx => ?_
    exact hmax hle (Set.mem_univ (⟨x, hx⟩ : C.carrier))

end Curve

namespace Place

open Polynomial

variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

/-- The place of `K` corresponding to a place `y` of `L` under an isomorphism `e` of fields
over `k`: an element of `K` is regular at it exactly when its image under `e` is regular at
`y`. -/
noncomputable def comap (e : K ≃ₐ[k] L) (y : Place k L) : Place k K where
  ring := y.ring.comap (e.toRingEquiv : K →+* L)
  algebraMap_mem c := by
    rw [ValuationSubring.mem_comap]
    simpa using y.algebraMap_mem c
  isDiscreteValuationRing :=
    @ValuationSubring.isDiscreteValuationRing_comap _ _ _ _ y.ring y.isDiscreteValuationRing
      e.toRingEquiv

/-- An element is regular at the transported place exactly when its image is regular at the
original place. -/
theorem mem_comap_ring_iff (e : K ≃ₐ[k] L) (y : Place k L) (z : K) :
    z ∈ (comap e y).ring ↔ e z ∈ y.ring :=
  Iff.rfl

/-- A polynomial with constant coefficients in an element regular at a place is regular at
the place. -/
theorem aeval_mem (x : Place k K) {z : K} (hz : z ∈ x.ring) (p : k[X]) :
    aeval z p ∈ x.ring := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact mul_mem (x.algebraMap_mem a) (pow_mem hz n)

end Place

end AlgebraicSet
