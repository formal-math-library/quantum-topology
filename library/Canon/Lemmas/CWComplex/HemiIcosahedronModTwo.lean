/-
The second homology modulo 2 of the six-vertex real projective plane.
-/
import Canon.Lemmas.CWComplex.HemiIcosahedronHomology

/-!
# The homology modulo 2 of the six-vertex real projective plane

The six-vertex real projective plane `HemiIcosahedron.Space` has no second integral homology
(`HemiIcosahedron.subsingleton_homology_of_two_le`), but its second homology with coefficients
`ℤ/2` is a line: modulo 2 the sum of the ten triangles is a cycle, because every edge lies on
two triangles, and there is no other cycle besides zero, because any two triangles are joined
by a path of triangles that meet along edges.

The computation is made in the cellular chain complex with coefficients `ℤ/2`, in the bases of
the ten triangles and the fifteen edges: the identity matrix of the `2`-chains is the sum of
`HemiIcosahedron.dualPathMatrix` times the boundary matrix and of the matrix that repeats the
coordinate at the first triangle (`HemiIcosahedron.eq_dualPathMatrix_mulVec_add`).

## Main results

* `HemiIcosahedron.finrank_homology_chainsModTwo_two`: the second homology of the cellular chain
  complex modulo 2 has dimension `1`.
* `HemiIcosahedron.finrank_singularHomology_two_zmod_two`,
  `HemiIcosahedron.finrank_singularHomology_two_of_homotopyEquiv`: the second singular homology
  with coefficients `ℤ/2` of the space, and of every space of its homotopy type, has dimension
  `1`.
* `HemiIcosahedron.subsingleton_singularHomology_two_of_homotopyEquiv`: the second integral
  singular homology of a space of this homotopy type vanishes.
-/

open CategoryTheory Limits Set Topology Topology.RelCWComplex AlgebraicTopology

open scoped Matrix

namespace HemiIcosahedron

attribute [local instance] cwComplex

/-- In a module over `ℤ/2` a sign does not matter. -/
theorem neg_one_pow_zsmul_modTwo {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (i : ℕ)
    (x : M) : (-1 : ℤ) ^ i • x = x := by
  have h2 : x + x = 0 := by
    have h : (1 + 1 : ZMod 2) • x = 0 := by
      rw [show (1 + 1 : ZMod 2) = 0 from by decide, zero_smul]
    rwa [add_smul, one_smul] at h
  have hneg : -x = x := neg_eq_of_add_eq_zero_left h2
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_one_pow, one_zsmul]
  · rw [h.neg_one_pow, neg_one_zsmul, hneg]

/-- The cellular chain complex of the six-vertex projective plane with coefficients `ℤ/2`. -/
noncomputable abbrev chainsModTwo : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  cellularChainComplexB (ZMod 2) (id : Space → Space) (univ : Set Space)

/-- The cellular `3`-chains modulo 2 of the six-vertex projective plane vanish. -/
theorem isZero_chainsModTwo_three : IsZero (chainsModTwo.X 3) := by
  obtain ⟨b, -⟩ := exists_basis_cellularChainComplex_id (ZMod 2) (univ : Set Space) 3
  have hempty : IsEmpty (cell (univ : Set Space) 3) := isEmpty_cell_add_three 0
  have hsub : Subsingleton (chainsModTwo.X 3) := b.repr.toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- Bases of the cellular chains modulo 2 of degrees `2` and `1`, indexed by the rows of the
tables of triangles and of edges, in which the differential sends a triangle to the sum of its
three edges. -/
theorem exists_bases_modTwo :
    ∃ (c : Module.Basis (Fin 10) (ZMod 2) (chainsModTwo.X 2))
      (e : Module.Basis (Fin 15) (ZMod 2) (chainsModTwo.X 1)),
      ∀ k, (chainsModTwo.d 2 1).hom (c k) = ∑ i : Fin 3, e (faceIndex k i) := by
  obtain ⟨b, hb⟩ := TriangulationB.exists_bases_cellularChainComplexB_d (ZMod 2) triangulation
  refine ⟨(b 2).reindex (TriangulationB.ofFacets.facetEquiv (hV := exists_facet_eq)
    facet_strictMono facet_injective).symm, (b 1).reindex edgeEquiv.symm, fun k => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, TriangulationB.ofFacets.facetEquiv_apply]
  refine (hb 1 _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, neg_one_pow_zsmul_modTwo]
  exact congrArg (b 1) (face_triangle k i)

/-- The matrix modulo 2 of the differential from the triangles to the edges, in the bases of the
tables. -/
def boundaryTwoModTwo : Matrix (Fin 15) (Fin 10) (ZMod 2) :=
  Matrix.of fun j k => ∑ i : Fin 3, if faceIndex k i = j then 1 else 0

/-- A matrix which recovers a `2`-chain modulo 2 from its boundary and its coordinate at the
first triangle: the row of a triangle marks the edges crossed by a path of adjacent triangles
from the first triangle to it. -/
def dualPathMatrix : Matrix (Fin 10) (Fin 15) (ZMod 2) :=
  Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0]]

/-- Modulo 2 the sum of the ten triangles is a cycle: every edge lies on two triangles. -/
theorem boundaryTwoModTwo_mulVec_one : boundaryTwoModTwo *ᵥ (fun _ => 1) = 0 := by
  funext j
  revert j
  decide +kernel

/-- The entries of the decomposition of the identity matrix on the `2`-chains modulo 2. -/
theorem sum_dualPathMatrix_mul_boundaryTwoModTwo : ∀ k k' : Fin 10,
    ∑ j, dualPathMatrix k j * boundaryTwoModTwo j k' + (if k' = 0 then 1 else 0) =
      if k = k' then 1 else 0 := by
  decide +kernel

/-- A `2`-chain modulo 2, in coordinates, is determined by its boundary and its coordinate at
the first triangle. -/
theorem eq_dualPathMatrix_mulVec_add (v : Fin 10 → ZMod 2) (k : Fin 10) :
    v k = (dualPathMatrix *ᵥ (boundaryTwoModTwo *ᵥ v)) k + v 0 := by
  have h2 : ∑ k' : Fin 10, (if k' = 0 then (1 : ZMod 2) else 0) * v k' = v 0 := by
    rw [Finset.sum_eq_single 0 (fun k' _ hk => by rw [if_neg hk, zero_mul])
      (fun hk => absurd (Finset.mem_univ _) hk), if_pos rfl, one_mul]
  have h1 : v k = ∑ k', (∑ j, dualPathMatrix k j * boundaryTwoModTwo j k' +
      (if k' = 0 then 1 else 0)) * v k' := by
    rw [Finset.sum_congr rfl fun k' _ => by rw [sum_dualPathMatrix_mul_boundaryTwoModTwo k k'],
      Finset.sum_eq_single k (fun k' _ hk => by rw [if_neg (Ne.symm hk), zero_mul])
        (fun hk => absurd (Finset.mem_univ k) hk), if_pos rfl, one_mul]
  rw [h1]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [h2]
  refine congrArg (· + v 0) ?_
  show ∑ k', (∑ j, dualPathMatrix k j * boundaryTwoModTwo j k') * v k' =
    ∑ j, dualPathMatrix k j * ∑ k', boundaryTwoModTwo j k' * v k'
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k' _ => mul_assoc _ _ _

/-- **The second homology modulo 2 of the cellular chain complex of the six-vertex projective
plane is a line**: the sum of the ten triangles is a cycle modulo 2, it is not a boundary, and
it is the only cycle other than zero. -/
theorem finrank_homology_chainsModTwo_two :
    Module.finrank (ZMod 2) (chainsModTwo.homology 2) = 1 := by
  obtain ⟨c, e, hc⟩ := exists_bases_modTwo
  have hd2 : ∀ w, e.equivFun ((chainsModTwo.d 2 1).hom w) =
      boundaryTwoModTwo *ᵥ c.equivFun w := fun w => by
    have hM : LinearMap.toMatrix c e (chainsModTwo.d 2 1).hom = boundaryTwoModTwo := by
      ext j k
      rw [LinearMap.toMatrix_apply, hc k]
      simp [boundaryTwoModTwo, Finsupp.single_apply]
    rw [← hM]
    exact (LinearMap.toMatrix_mulVec_repr c e _ w).symm
  -- the sum of the triangles is a cycle
  have hu : IsCycle (ZMod 2) chainsModTwo 2 (c.equivFun.symm fun _ => 1) := by
    rw [isCycle_succ_iff]
    apply e.equivFun.injective
    rw [hd2, LinearEquiv.apply_symm_apply, boundaryTwoModTwo_mulVec_one, map_zero]
  -- a cycle is a multiple of the sum of the triangles
  have hker : ∀ z, IsCycle (ZMod 2) chainsModTwo 2 z →
      z = c.equivFun z 0 • c.equivFun.symm fun _ => 1 := by
    intro z hz
    have hζ : boundaryTwoModTwo *ᵥ c.equivFun z = 0 := by
      rw [← hd2, (isCycle_succ_iff (ZMod 2) 1 z).1 hz, map_zero]
    apply c.equivFun.injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    funext k
    rw [eq_dualPathMatrix_mulVec_add (c.equivFun z) k, hζ, Matrix.mulVec_zero]
    simp
  refine finrank_eq_one (cycleClass (ZMod 2) chainsModTwo 2 (c.equivFun.symm fun _ => 1))
    (fun h0 => ?_) fun ξ => ?_
  · obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff (ZMod 2) 2 _ hu).1 h0
    have hsub : Subsingleton (chainsModTwo.X 3) :=
      ModuleCat.isZero_iff_subsingleton.1 isZero_chainsModTwo_three
    have hw0 : w = 0 := Subsingleton.elim _ _
    rw [hw0, map_zero] at hw
    have h1 := congrArg (fun x => c.equivFun x 0) hw
    simp at h1
  · obtain ⟨z, hz, rfl⟩ := exists_cycleClass (ZMod 2) 2 ξ
    refine ⟨c.equivFun z 0, ?_⟩
    exact (cycleClass_smul (ZMod 2) 2 (c.equivFun z 0) _ hu).symm.trans
      (congrArg (cycleClass (ZMod 2) chainsModTwo 2) (hker z hz).symm)

/-- **The second singular homology with coefficients `ℤ/2` of the six-vertex projective plane
has dimension `1`**, although its second integral homology vanishes
(`HemiIcosahedron.subsingleton_homology_of_two_le`). -/
theorem finrank_singularHomology_two_zmod_two :
    Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj
        (TopCat.of Space)) = 1 := by
  have := TriangulationB.finite_cwComplex triangulation
  obtain ⟨e, -⟩ := exists_linearEquiv_isCellularRepresentative_id (ZMod 2) (X := Space) 2
  rw [← finrank_homology_chainsModTwo_two]
  exact ((singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of (ZMod 2) (ZMod 2))
    (B := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) ULift.moduleEquiv.symm 2 Space).trans
      e.symm).finrank_eq

/-- The second homology with coefficients `ℤ/2` of a space that has the homotopy type of the
real projective plane has dimension `1`. -/
theorem finrank_singularHomology_two_of_homotopyEquiv {M : Type} [TopologicalSpace M]
    (h : ContinuousMap.HomotopyEquiv M Space) :
    Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj
        (TopCat.of M)) = 1 := by
  rw [(AlgebraicTopology.singularHomologyLinearEquivOfHomotopyEquiv
    (ModuleCat.of (ZMod 2) (ZMod 2)) 2 h).finrank_eq]
  exact finrank_singularHomology_two_zmod_two

/-- The second integral singular homology of a space that has the homotopy type of the real
projective plane vanishes. -/
theorem subsingleton_singularHomology_two_of_homotopyEquiv {M : Type} [TopologicalSpace M]
    (h : ContinuousMap.HomotopyEquiv M Space) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) := by
  have h2 := subsingleton_homology_of_two_le (k := 2) le_rfl
  exact @Equiv.subsingleton _ _ ((AlgebraicTopology.singularHomologyLinearEquivOfHomotopyEquiv
    (ModuleCat.of ℤ ℤ) 2 h).trans
      (singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ ℤ)
        (B := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv.symm 2 Space)).toEquiv h2

end HemiIcosahedron
