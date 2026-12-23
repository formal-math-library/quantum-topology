import Canon.Lemmas.Checks.GradedCommutativity
import Canon.RingTheory.Frobenius.Trace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# The cohomology of a torus

The cohomology of a torus is the exterior algebra of its first cohomology.  It is graded
commutative, and the integral makes it a Frobenius algebra.
-/

open ExteriorAlgebra Module Set.powersetCard

namespace ComplementaryLemmas.TorusClasses

/-- Exterior algebras are graded commutative. -/
theorem isGradedComm (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    GradedAlgebra.IsGradedComm fun i : ℕ => ⋀[R]^i M := by
  have key1 : ∀ (m : M) (j : ℕ) (b : ExteriorAlgebra R M), b ∈ ⋀[R]^j M →
      ι R m * b = ((-1 : ℤˣ) ^ j) • (b * ι R m) := by
    intro m j b hb
    induction hb using Submodule.pow_induction_on_left' with
    | algebraMap r => rw [pow_zero, one_smul]; exact (Algebra.commutes r _).symm
    | add x y i hx hy ihx ihy => rw [mul_add, ihx, ihy, add_mul, smul_add]
    | mem_mul m' hm' i x hx ih =>
      obtain ⟨n, rfl⟩ := LinearMap.mem_range.1 hm'
      rw [← mul_assoc, eq_neg_of_add_eq_zero_left (ι_add_mul_swap m n), neg_mul, mul_assoc, ih,
        mul_smul_comm, mul_assoc, Nat.succ_eq_add_one, pow_succ', mul_smul, Units.neg_smul,
        one_smul]
  refine (Checks.GradedCommutativity.isGradedComm_iff _).2 fun i j a b ha hb => ?_
  change a * b = ((-1 : ℤˣ) ^ (i * j)) • (b * a)
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [zero_mul, pow_zero, one_smul]; exact Algebra.commutes r b
  | add x y i hx hy ihx ihy => rw [add_mul, ihx, ihy, mul_add, smul_add]
  | mem_mul m' hm' i x hx ih =>
    obtain ⟨n, rfl⟩ := LinearMap.mem_range.1 hm'
    rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, key1 n j b hb, smul_mul_assoc, smul_smul,
      mul_assoc, Nat.succ_eq_add_one, add_mul, one_mul, pow_add]

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]

instance finite_exteriorAlgebra [FiniteDimensional k V] :
    FiniteDimensional k (ExteriorAlgebra k V) :=
  .of_basis (finBasis k V).ExteriorAlgebra

variable [LinearOrder I] [Fintype I] (b : Basis I k V)

/-- The integral over the torus: the coefficient of the product of all basis elements. -/
noncomputable def integral : ExteriorAlgebra k V →ₗ[k] k :=
  b.ExteriorAlgebra.coord Finset.univ

/-- The integral vanishes outside the top degree. -/
theorem integral_eq_zero {i : ℕ} {x : ExteriorAlgebra k V} (hx : x ∈ ⋀[k]^i V)
    (hi : i ≠ Fintype.card I) : integral b x = 0 := by
  have h : (integral b ∘ₗ (⋀[k]^i V).subtype) = 0 := by
    refine (b.exteriorPower i).ext fun s => ?_
    have h1 : ((b.exteriorPower i s : ⋀[k]^i V) : ExteriorAlgebra k V) = b.ExteriorAlgebra s :=
      (basis_eq_coe_basis b s).symm
    rw [LinearMap.comp_apply, Submodule.subtype_apply, h1, integral, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_eq_of_ne fun h => hi ?_, LinearMap.zero_apply]
    exact s.2.symm.trans ((congrArg Finset.card h).symm.trans Finset.card_univ)
  exact congrArg (fun f => f ⟨x, hx⟩) h

/-- The integral of a product of basis elements is not zero exactly if their sets of indices are
complementary. -/
theorem integral_basis_mul_ne_zero_iff {s t : Finset I} :
    integral b (b.ExteriorAlgebra s * b.ExteriorAlgebra t) ≠ 0 ↔ sᶜ = t := by
  let s' : Set.powersetCard I s.card := ofCard rfl
  let t' : Set.powersetCard I t.card := ofCard rfl
  by_cases h : Disjoint s t
  · have h1 : b.ExteriorAlgebra s * b.ExteriorAlgebra t =
        (permOfDisjoint (s := s') (t := t') h).sign • b.ExteriorAlgebra (s.disjUnion t h) :=
      basis_mul_of_disjoint b s' t' h
    rw [h1, Units.smul_def, map_zsmul, integral, Basis.coord_apply, Basis.repr_self,
      ← Units.smul_def, smul_ne_zero_iff_ne]
    have h2 : s.disjUnion t h = Finset.univ ↔ sᶜ = t := by
      rw [Finset.disjUnion_eq_union]
      refine ⟨fun hu => ?_, fun hc => hc ▸ Finset.union_compl s⟩
      ext i
      have hi : i ∈ s ∪ t := hu ▸ Finset.mem_univ i
      rw [Finset.mem_compl]
      exact ⟨(Finset.mem_union.1 hi).resolve_left, fun ht hs => Finset.disjoint_left.1 h hs ht⟩
    rw [← h2]
    refine ⟨fun h3 => by_contra fun h4 => h3 (Finsupp.single_eq_of_ne (Ne.symm h4)), fun h3 => ?_⟩
    rw [h3, Finsupp.single_eq_same]
    exact one_ne_zero
  · have h1 : b.ExteriorAlgebra s * b.ExteriorAlgebra t = 0 :=
      basis_mul_of_not_disjoint b s' t' h
    rw [h1, map_zero]
    refine ⟨fun h2 => (h2 rfl).elim, fun h2 => (h (h2 ▸ disjoint_compl_right)).elim⟩

/-- The integral makes the cohomology of a torus a Frobenius algebra. -/
theorem isFrobeniusTrace_integral [FiniteDimensional k V] : (integral b).IsFrobeniusTrace := by
  refine fun J hJ => (Submodule.eq_bot_iff J).2 fun x hx => b.ExteriorAlgebra.ext_elem fun s => ?_
  have h := hJ _ (J.mul_mem_left (b.ExteriorAlgebra sᶜ) hx)
  rw [← b.ExteriorAlgebra.sum_repr x, Finset.mul_sum, map_sum, Finset.sum_eq_single s] at h
  · rw [mul_smul_comm, map_smul, smul_eq_mul, mul_eq_zero] at h
    rw [map_zero]
    exact h.resolve_right ((integral_basis_mul_ne_zero_iff b).2 (compl_compl s))
  · intro t _ ht
    rw [mul_smul_comm, map_smul, not_ne_iff.1 (mt (integral_basis_mul_ne_zero_iff b).1 fun h =>
      ht (h.symm.trans (compl_compl s))), smul_zero]
  · exact fun h => (h (Finset.mem_univ s)).elim

/-- The integral of a product of classes of degree one is the determinant of their coordinates. -/
theorem integral_ιMulti {n : ℕ} (b : Basis (Fin n) k V) (v : Fin n → V) :
    integral b (ιMulti k n v) = b.det v := by
  have h : ofFinEmbEquiv.symm (ofCard (Finset.card_fin n)) = RelEmbedding.refl _ :=
    (Equiv.symm_apply_eq _).2 (SetLike.ext fun i =>
      iff_of_true (Finset.mem_univ i) ((mem_ofFinEmbEquiv_iff_mem_range _ i).2 ⟨i, rfl⟩))
  have h1 : b.ExteriorAlgebra Finset.univ = ιMulti k n b := by
    rw [basis_apply_ofCard b (Finset.card_fin n), ιMulti_family, h]
    rfl
  have h2 : (integral b).compAlternatingMap (ιMulti k n) b = 1 := by
    rw [LinearMap.compAlternatingMap_apply, ← h1, integral, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_same]
  have h3 := ((integral b).compAlternatingMap (ιMulti k n)).eq_smul_basis_det b
  rw [h2, one_smul] at h3
  exact congrArg (fun f => f v) h3

end ComplementaryLemmas.TorusClasses
