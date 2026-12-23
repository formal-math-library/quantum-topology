/-
The number of ground states of the toric code on a triangulated space.
-/
import Canon.Lemmas.Quantum.CSSCodeDimension
import Canon.Lemmas.Quantum.GroundSpace
import Canon.Lemmas.Quantum.QuantumDoubleZ2
import Canon.Lemmas.Triangulation.CocycleCount
import Canon.Lemmas.Triangulation.CofaceBound

/-!
# The number of ground states of the toric code

The ground space of the toric code on a triangulation `T` of a space `X` has dimension `2 ^ b`,
where `b` is the dimension of the first homology of `X` with coefficients in the field with two
elements. So this number depends on the space alone, and it stays the same when the triangulation
is refined.

The star patterns of the vertices span the image of the transposed boundary of edges, and the
patterns of the triangles span the image of the boundary of triangles. The exponent is the number
of edges less the two ranks, the dimension of the first homology of the simplicial chains, which
is that of the singular ones.

## Main results

* `ComplementaryLemmas.ToricCode.finrank_groundSpace_hamiltonian`: the dimension of the ground space.
* `ComplementaryLemmas.ToricCode.finrank_groundSpace_hamiltonian_eq`: two triangulations of one space
  have ground spaces of one dimension.
-/

open CategoryTheory AlgebraicTopology Module Set Topology.RelCWComplex
open Quantum Quantum.HamiltonianSchema TriangulationB

namespace ComplementaryLemmas.ToricCode

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X)

/-- The incidence of the simplices of dimension `d` with those of dimension `d + 1`, modulo
two. -/
def incidence (d : ℕ) : Matrix (T.Simplex d) (T.Simplex (d + 1)) (ZMod 2) :=
  Matrix.of fun e q => if e.1 ⊆ q.1 then 1 else 0

/-- Modulo two, the faces of a simplex are the simplices of one dimension less inside it. -/
theorem sum_face_eq_incidence {d : ℕ} (q : T.Simplex (d + 1)) (e : T.Simplex d) :
    ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • (Pi.single (q.face i) 1 : T.Simplex d → ZMod 2) e =
      incidence T d e q := by
  classical
  have hsign : ∀ (i : ℕ) (x : ZMod 2), (-1 : ℤ) ^ i • x = x := fun i x => by
    rcases neg_one_pow_eq_or ℤ i with h | h
    · rw [h, one_smul]
    · rw [h, neg_smul, one_smul, ZModModule.neg_eq_self]
  simp only [hsign, Pi.single_apply, incidence, Matrix.of_apply]
  split_ifs with h
  · obtain ⟨i, hi⟩ := Simplex.exists_face_eq h
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun e' => hj (q.face_injective
      (e'.symm.trans hi.symm))) fun h => absurd (Finset.mem_univ i) h, if_pos hi.symm]
  · refine Finset.sum_eq_zero fun i _ => if_neg fun e' => h ?_
    rw [e']
    exact Finset.erase_subset _ _

/-- The first Betti number modulo two and the ranks of the two incidence matrices at the edges add
up to the number of edges. -/
theorem finrank_singularHomology_one_add :
    finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of X)) +
      (incidence T 0).rank + (incidence T 1).rank = Fintype.card (T.Simplex 1) := by
  have : T2Space X := T.toHomeomorph.t2Space
  let _ := T.cwComplex
  have := T.finite_cwComplex
  obtain ⟨b, hb⟩ := T.exists_bases_cellularChainComplexB_d (ZMod 2)
  let K := cellularChainComplexB (ZMod 2) (id : X → X) (univ : Set X)
  have hfin : ∀ n, Module.Finite (ZMod 2) (K.X n) := fun n => Module.Finite.of_basis (b n)
  have hH : finrank (ZMod 2) (K.homology 1) = finrank (ZMod 2)
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of X)) := by
    obtain ⟨e, -⟩ := exists_linearEquiv_isCellularRepresentative_id (ZMod 2) (X := X) 1
    exact ((singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of (ZMod 2) (ZMod 2))
      (B := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) ULift.moduleEquiv.symm 1 X).trans
        e.symm).finrank_eq.symm
  have hrank : ∀ d, finrank (ZMod 2) (LinearMap.range (K.d (d + 1) d).hom) =
      (incidence T d).rank := fun d => by
    classical
    have hmat : LinearMap.toMatrix (b (d + 1)) (b d) (K.d (d + 1) d).hom = incidence T d := by
      ext e q
      rw [LinearMap.toMatrix_apply, hb, ← sum_face_eq_incidence, map_sum, Finset.sum_apply']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_pi_single]
    rw [← hmat, Matrix.rank_eq_finrank_range_toLin _ (b d) (b (d + 1)),
      Matrix.toLin_toMatrix]
  have h1 := K.finrank_homology_succ_add 0
  rw [hH, hrank, hrank, finrank_eq_card_basis (b 1)] at h1
  exact h1

/-- The star patterns of the vertices span a space of the rank of the incidence of vertices with
edges. -/
theorem finrank_span_star : finrank (ZMod 2) (Submodule.span (ZMod 2)
    (range fun (v : Fin T.numVertices) (e : sites {2} T.complex) =>
      if v ∈ (e : Finset (Fin T.numVertices)) then (1 : ZMod 2) else 0)) =
    (incidence T 0).rank := by
  let φ := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (QuantumDouble.edgeEquiv T).symm
  rw [Matrix.rank_eq_finrank_span_row, ← φ.finrank_map_eq, Submodule.map_span]
  refine congrArg (fun s => finrank (ZMod 2) (Submodule.span (ZMod 2) s)) (Set.ext fun x => ?_)
  simp only [mem_range, mem_image, exists_exists_eq_and]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨⟨{v}, T.singleton_mem v, Finset.card_singleton v⟩, funext fun e => by
      simp [φ, incidence, Matrix.row, QuantumDouble.edgeEquiv]⟩
  · rintro ⟨p, rfl⟩
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 p.2.2
    exact ⟨v, funext fun e => by simp [φ, incidence, Matrix.row, QuantumDouble.edgeEquiv, hv]⟩

/-- The patterns of the triangles span a space of the rank of the incidence of edges with
triangles. -/
theorem finrank_span_plaquette : finrank (ZMod 2) (Submodule.span (ZMod 2)
    (range fun (f : sites {3} T.complex) (e : sites {2} T.complex) =>
      if (e : Finset (Fin T.numVertices)) ⊆ f then (1 : ZMod 2) else 0)) =
    (incidence T 1).rank := by
  let φ := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (QuantumDouble.edgeEquiv T).symm
  rw [Matrix.rank_eq_finrank_span_cols, ← φ.finrank_map_eq, Submodule.map_span]
  refine congrArg (fun s => finrank (ZMod 2) (Submodule.span (ZMod 2) s)) (Set.ext fun x => ?_)
  simp only [mem_range, mem_image, exists_exists_eq_and]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(QuantumDouble.triangleEquiv T).symm f, funext fun e => by
      simp [φ, incidence, Matrix.col, QuantumDouble.edgeEquiv, QuantumDouble.triangleEquiv]⟩
  · rintro ⟨q, rfl⟩
    exact ⟨QuantumDouble.triangleEquiv T q, funext fun e => by
      simp [φ, incidence, Matrix.col, QuantumDouble.edgeEquiv, QuantumDouble.triangleEquiv]⟩

/-- **The number of ground states of the toric code.** On a triangulation of a space `X` the
ground space of the toric code has dimension `2 ^ b`, for the dimension `b` of the first homology
of `X` over the field with two elements. -/
theorem finrank_groundSpace_hamiltonian {Je Jm : ℝ} (hJe : 0 < Je) (hJm : 0 < Jm) :
    finrank ℂ (groundSpace (toricCode.hamiltonian T.complex Je Jm)) =
      2 ^ finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of X)) := by
  have hab := fun (v : Fin T.numVertices) (f : sites {3} T.complex) =>
    (dotProduct_comm _ _).trans (toricCode.boundary_dotProduct_star T.complex f v)
  rw [finrank_eq_two_pow_of_mem_iff_forall_string_eq_self _ _ hab _ fun ψ => ?_,
    finrank_span_star, finrank_span_plaquette]
  · congr 1
    have h := finrank_singularHomology_one_add T
    rw [Fintype.card_congr (QuantumDouble.edgeEquiv T)] at h
    omega
  · have h := coe_groundSpace_neg_smul_sum_sub_smul_sum Je Jm hJe hJm
      (toricCode.starOp T.complex) (toricCode.plaquetteOp T.complex)
      (fun _ => norm_pauliXString_apply _) (fun _ => norm_pauliZString_apply _)
      (fun _ => star_pauliXString _) (fun _ => star_pauliZString _)
      (exists_ne_zero_forall_string_eq_self _ _ hab)
    exact Set.ext_iff.1 h ψ

/-- **The number of ground states of the toric code depends on the space alone**: it is the same
for any two triangulations, with any positive couplings. -/
theorem finrank_groundSpace_hamiltonian_eq (T' : TriangulationB X) {Je Jm Je' Jm' : ℝ}
    (hJe : 0 < Je) (hJm : 0 < Jm) (hJe' : 0 < Je') (hJm' : 0 < Jm') :
    finrank ℂ (groundSpace (toricCode.hamiltonian T.complex Je Jm)) =
      finrank ℂ (groundSpace (toricCode.hamiltonian T'.complex Je' Jm')) := by
  rw [finrank_groundSpace_hamiltonian T hJe hJm, finrank_groundSpace_hamiltonian T' hJe' hJm']

end ComplementaryLemmas.ToricCode
