/-
Subspaces that are stable under semilinear maps fixing a basis.
-/
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Descent of subspaces

Let `V` be a vector space over `L` with a basis, and let ring endomorphisms of `L` act on `V`
through the coordinates. A subspace that is stable under these actions is spanned by its vectors
with invariant coordinates.

## Main definitions

* `ComplementaryLemmas.coordMap`: the action of a ring endomorphism on the coordinates.

## Main results

* `ComplementaryLemmas.span_invariant_eq`: a stable subspace is spanned by its invariant vectors.
-/

open Module

noncomputable section

namespace ComplementaryLemmas

variable {L V ι I : Type*} [Field L] [AddCommGroup V] [Module L V]

/-- The semilinear map that fixes the vectors of a basis. -/
def coordMap (b : Basis ι L V) (s : L →+* L) : V →ₛₗ[s] V where
  toFun x := b.repr.symm ((b.repr x).mapRange s (map_zero s))
  map_add' x y := by rw [map_add, Finsupp.mapRange_add (map_add s), map_add]
  map_smul' c x := by
    rw [map_smul, ← map_smul b.repr.symm]
    congr 1
    ext i
    simp

variable (b : Basis ι L V)

/-- The coordinates of the image of a vector. -/
theorem repr_coordMap (s : L →+* L) (x : V) (i : ι) :
    b.repr (coordMap b s x) i = s (b.repr x i) := by
  simp [coordMap]

/-- The vectors of the basis are fixed. -/
theorem coordMap_basis (s : L →+* L) (i : ι) : coordMap b s (b i) = b i := by
  classical
  refine b.ext_elem fun j => ?_
  rw [repr_coordMap, b.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

/-- A subspace that is stable under the action of ring endomorphisms on the coordinates is spanned
by its vectors with invariant coordinates. -/
theorem span_invariant_eq (s : I → L →+* L) {U : Submodule L V}
    (hU : ∀ i, ∀ x ∈ U, coordMap b (s i) x ∈ U) :
    Submodule.span L {x | x ∈ U ∧ ∀ i j, s i (b.repr x j) = b.repr x j} = U := by
  refine le_antisymm (Submodule.span_le.2 fun x hx => hx.1) fun u hu => ?_
  induction hn : (b.repr u).support.card using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hu0 : u = 0
    · rw [hu0]
      exact zero_mem _
    obtain ⟨w, ⟨hw, hw0, hwu⟩, hmin⟩ := (measure fun w => (b.repr w).support.card).wf.has_min
      {w | w ∈ U ∧ w ≠ 0 ∧ (b.repr w).support ⊆ (b.repr u).support} ⟨u, hu, hu0, subset_rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, b.repr w j ≠ 0 := by
      by_contra! hcon
      exact hw0 (b.ext_elem fun i => by rw [hcon, map_zero, Finsupp.zero_apply])
    set v := (b.repr w j)⁻¹ • w with hv
    have hvU : v ∈ U := U.smul_mem _ hw
    have hvi : ∀ i, b.repr v i = (b.repr w j)⁻¹ * b.repr w i := fun i => by simp [hv]
    have hvj : b.repr v j = 1 := by rw [hvi, inv_mul_cancel₀ hj]
    have hvfix : ∀ i l, s i (b.repr v l) = b.repr v l := fun i => by
      have hz : coordMap b (s i) v - v = 0 := by
        by_contra h0
        have hsub : (b.repr (coordMap b (s i) v - v)).support ⊂ (b.repr w).support := by
          refine (Finset.ssubset_iff_of_subset fun l hl => ?_).2
            ⟨j, Finsupp.mem_support_iff.2 hj, fun h => Finsupp.mem_support_iff.1 h ?_⟩
          · refine Finsupp.mem_support_iff.2 fun hl0 => Finsupp.mem_support_iff.1 hl ?_
            rw [map_sub, Finsupp.sub_apply, repr_coordMap, hvi, hl0, mul_zero, map_zero, sub_zero]
          · rw [map_sub, Finsupp.sub_apply, repr_coordMap, hvj, map_one, sub_self]
        exact hmin _ ⟨U.sub_mem (hU i v hvU) hvU, h0, hsub.1.trans hwu⟩ (Finset.card_lt_card hsub)
      intro l
      rw [← repr_coordMap, sub_eq_zero.1 hz]
    have hlt : (b.repr (u - b.repr u j • v)).support ⊂ (b.repr u).support := by
      refine (Finset.ssubset_iff_of_subset fun l hl => ?_).2
        ⟨j, hwu (Finsupp.mem_support_iff.2 hj), fun h => Finsupp.mem_support_iff.1 h ?_⟩
      · refine Finsupp.mem_support_iff.2 fun hl0 => Finsupp.mem_support_iff.1 hl ?_
        have hwl : b.repr w l = 0 := by
          by_contra hwl
          exact Finsupp.mem_support_iff.1 (hwu (Finsupp.mem_support_iff.2 hwl)) hl0
        rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, hvi, hwl, hl0, mul_zero,
          smul_zero, sub_zero]
      · rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, hvj, smul_eq_mul, mul_one,
          sub_self]
    have h1 := ih _ (hn ▸ Finset.card_lt_card hlt) _ (U.sub_mem hu (U.smul_mem _ hvU)) rfl
    have h2 := Submodule.smul_mem _ (b.repr u j)
      (Submodule.subset_span (R := L) (show v ∈ {x | x ∈ U ∧ ∀ i j, s i (b.repr x j) = b.repr x j}
        from ⟨hvU, hvfix⟩))
    simpa using add_mem h1 h2

/-- A semilinear map that takes a finite basis to a basis acts on the coordinates. -/
theorem repr_apply_of_basis {K D n : Type*} [Field K] [AddCommGroup D] [Module K D] [Finite n]
    {j : K →+* L} {e : D →ₛₗ[j] V} {b : Basis n K D} {b' : Basis n L V}
    (hb : ∀ i, e (b i) = b' i) (d : D) (i : n) : b'.repr (e d) i = j (b.repr d i) := by
  have := Fintype.ofFinite n
  classical
  conv_lhs => rw [← b.sum_repr d]
  simp only [map_sum, map_smulₛₗ, hb, b'.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, RingHom.id_apply]

end ComplementaryLemmas
