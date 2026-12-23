import Canon.Lemmas.ClassicalLanglands.BunG.Euler.ChartModule
import Canon.Lemmas.FurtherProofs.BundleQuotient.GeneratedLattice

/-!
# Lattices of bundles with forms and derivations

A regular nondegenerate form on a bundle of degree zero is perfect at every place. Classes of the
first cohomology come from vectors that are regular on the overlap of two charts. Derivations that
keep generators of a lattice keep the lattice.

## Main results

* `CurveField.mem_of_forall_apply_mem_ring`: forms.
* `CurveField.exists_sub_mem_principalPart`: classes on two charts.
* `CurveField.derivation_mem_generatedLattice`: derivations.
-/

open AlgebraicSet Module

namespace CurveField

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] {L : Place k K → Submodule k V}

/-- A derivation that keeps the generators of a lattice keeps the lattice. -/
theorem derivation_mem_generatedLattice {ι : Type*} {D : K → K} {η : V →+ V}
    (hη : ∀ (f : K) v, η (f • v) = D f • v + f • η v) {w : ι → V}
    (hw : ∀ i, ∃ j, η (w i) = w j) {x : Place k K} (hD : ∀ f ∈ x.ring, D f ∈ x.ring) {v : V}
    (hv : v ∈ generatedLattice w x) : η v ∈ generatedLattice w x := by
  induction hv using Submodule.closure_induction with
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add v v' _ _ hv hv' =>
    rw [map_add]
    exact add_mem hv hv'
  | smul_mem r v hv =>
    obtain ⟨f, hf, i, rfl⟩ := hv
    obtain ⟨j, hj⟩ := hw i
    have hr := mul_mem (x.algebraMap_mem r) hf
    rw [← algebraMap_smul K r, smul_smul, hη, hj]
    exact add_mem (smul_mem_generatedLattice w (hD _ hr) i) (smul_mem_generatedLattice w hr j)

variable [IsAlgClosed k] [IsCurveField k K] (hL : IsLatticeFamily L)

include hL

/-- **A regular nondegenerate form on a bundle of degree zero is perfect at every place.** -/
theorem mem_of_forall_apply_mem_ring [FiniteDimensional K V] {B : V →ₗ[K] Dual K V}
    (hB : Function.Injective B) (hreg : ∀ x, ∀ v ∈ L x, ∀ w ∈ L x, B v w ∈ x.ring)
    (hchi : chi L = finrank K V * (1 - genus k K : ℤ)) {x : Place k K} {w : V}
    (hw : ∀ v ∈ L x, B v w ∈ x.ring) : w ∈ L x := by
  have h0 (x : Place k K) (f : K) : f ∈ divisorLattice 0 x ↔ f ∈ x.ring := by
    rw [divisorLattice, Finsupp.coe_zero, Pi.zero_apply, neg_zero, ordGE_zero]
    rfl
  have hB' : LinearMap.IsPerfPair B := .of_bijective B ⟨hB,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hB⟩
  exact (chi_add_chi_le hL hL hB' (D := 0) fun x v hv w hw ↦ (h0 x _).2 (hreg x v hv w hw)).2
    (by rw [hchi, degree, Finsupp.sum_zero_index]; ring) x w fun v hv ↦ (h0 x _).2 (hw v hv)

open Classical in
/-- **Classes of the first cohomology on two charts**: every adele is equivalent to one that
vanishes where `t` is finite and is a vector regular on the overlap elsewhere. -/
theorem exists_sub_mem_principalPart {t : K} (ht : Transcendental k t) {a : Place k K → V}
    (ha : a ∈ adeles L) :
    ∃ w : V, (∀ x : Place k K, t ∈ x.ring → t⁻¹ ∈ x.ring → w ∈ L x) ∧
      (fun x : Place k K ↦ if t ∈ x.ring then 0 else w) - a ∈ principalPart L := by
  obtain ⟨v, hv⟩ := exists_forall_sub_mem_lattice hL ht ha
  let a' : Place k K → V := fun x ↦ if t ∈ x.ring then 0 else a x - v
  have ha' : a' ∈ adeles L := mem_adeles.2 <| (finite_setOf_notMem (k := k) t).subset
    fun x hx hxt ↦ hx (by simp only [a', if_pos hxt]; exact zero_mem _)
  obtain ⟨w, hw⟩ := exists_forall_sub_mem_lattice hL (fun h ↦ ht (inv_inv t ▸ h.inv)) ha'
  refine ⟨w, fun x hx hx' ↦ ?_, Submodule.mem_sup.2
    ⟨_, mem_boundedAdeles.2 fun x ↦ ?_, _, ⟨-v, rfl⟩, sub_add_cancel _ _⟩⟩
  · have := hw x hx'
    rwa [show a' x = 0 from if_pos hx, sub_zero] at this
  · rw [map_neg, sub_neg_eq_add, Pi.add_apply, Pi.sub_apply, diag_apply]
    by_cases hx : t ∈ x.ring
    · rw [if_pos hx, zero_sub, ← sub_eq_neg_add]
      exact hv x hx
    · have := hw x ((x.ring.mem_or_inv_mem t).resolve_left hx)
      rw [if_neg hx]
      rwa [show a' x = a x - v from if_neg hx, ← sub_add] at this

end CurveField
