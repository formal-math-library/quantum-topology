/-
Simple strict graph claspers of degree `1` for the periodic lines: the translates of the edge
between two disk-leaves, and the edge together with a translate of itself.
-/
import Canon.Clasper.GraphDegree
import Canon.Lemmas.Clasper.ADegree
import Canon.Lemmas.Clasper.MoveDescent
import Canon.Lemmas.Clasper.ShiftedEdges
import Canon.Lemmas.Clasper.SphereEdge

/-!
# Simple strict graph claspers of degree `1` for the periodic lines

## Main results

* `Clasper.GraphClasper.strictDegree_eq_of_isConnected`: the degree of a connected graph clasper
  is half the number of its disk-leaves and nodes.
* `Clasper.TreeClasper.periodicEdge_shift_spec`: the translates of the edge between two
  disk-leaves are simple strict graph claspers of degree `1` for the periodic lines.
* `Clasper.ForestClasper.slidEdges_spec`: so is the edge together with a translate of itself at
  another height, a graph clasper with two components.
* `Clasper.ForestClasper.not_isPreconnected_carrier_slidEdges`: its surface is not connected.
* `Clasper.doubleCrossedEdge_spec`: the edge with a disk-leaf crossed twice is a strict graph
  clasper of degree `1`.
-/

open Set
open scoped Manifold ContDiff

namespace Clasper

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The degree of a connected graph clasper is half the number of its disk-leaves and nodes. -/
theorem GraphClasper.strictDegree_eq_of_isConnected (G : GraphClasper o γ)
    (h : IsConnected G.carrier) :
    G.strictDegree = ((G.numDiskLeaves + G.numNodes : ℕ) : ℚ) / 2 := by
  unfold GraphClasper.strictDegree
  rw [G.aDegree_of_isConnected h]

end General

namespace TreeClasper

/-- The translates of the edge between two disk-leaves are strict and simple graph claspers of
degree `1` for the periodic lines. -/
theorem periodicEdge_shift_spec (a : ℝ) (n : ℤ) :
    (periodicEdge.shift a n).toGraphClasper.IsStrict ∧
      (periodicEdge.shift a n).toGraphClasper.IsSimple ∧
      (periodicEdge.shift a n).toGraphClasper.strictDegree = 1 := by
  have hS : periodicEdge.toGraphClasper.IsStrict :=
    isStrict_edgeTree periodicLines (exChart_mem_iff_of_segments
      mem_periodicLines_iff_of_mem_diskLeafDomain
      stdFlip_mem_periodicLines_iff_of_mem_diskLeafDomain)
  refine ⟨GraphClasper.IsStrict.map (contMDiff_shiftMap _) (injective_shiftMap _)
    (preserves_shiftMap _) (shiftMap_mem_interior _) (shiftMap_mem_periodicLines a n) hS,
    (isSimple_periodicEdge.shift a n).2, ?_⟩
  rw [GraphClasper.strictDegree_eq_of_isConnected _ (periodicEdge.shift a n).isTree.1]
  show (((2 + 0 : ℕ) : ℕ) : ℚ) / 2 = 1
  norm_num

end TreeClasper

namespace ForestClasper

open TreeClasper

/-- The edge at the height `a` together with the translate of the edge at the height `3` is a
strict and simple graph clasper of degree `1` for the periodic lines. -/
theorem slidEdges_spec (a : ℝ) (ha : 2 ≤ |a - 3|) :
    (slidEdges a ha).toGraphClasper.IsStrict ∧ (slidEdges a ha).toGraphClasper.IsSimple ∧
      (slidEdges a ha).toGraphClasper.strictDegree = 1 := by
  have hap := apart_shift_shift isSurgeryTube_periodicEdge isSurgeryTube_periodicEdge
    (fun _ => abs_fst_lt_one_of_mem_edgeTree_nhd) (fun _ => abs_fst_lt_one_of_mem_edgeTree_nhd)
    (a₁ := a) (a₂ := 3) 0 1 ha
  have hconn : IsConnected (periodicEdge.shift a 0).carrier := (periodicEdge.shift a 0).isTree.1
  have h2 := periodicEdge_shift_spec 3 1
  refine ⟨⟨GraphClasper.isAdmissible_sum_of_isConnected hap hconn Nat.two_pos h2.1.1, rfl⟩,
    fun d => ?_, ?_⟩
  · induction d using Fin.addCases with
    | left i =>
      have e : (slidEdges a ha).diskLeaf
          (Fin.castAdd (periodicEdge.shift 3 1).numDiskLeaves i) =
          (periodicEdge.shift a 0).diskLeaf i := Fin.append_left _ _ i
      rw [e]
      exact (isSimple_periodicEdge.shift a 0).2 i
    | right j =>
      have e : (slidEdges a ha).diskLeaf
          (Fin.natAdd (periodicEdge.shift a 0).numDiskLeaves j) =
          (periodicEdge.shift 3 1).diskLeaf j := Fin.append_right _ _ j
      rw [e]
      exact (isSimple_periodicEdge.shift 3 1).2 j
  · have hle : (periodicEdge.shift a 0).numDiskLeaves + (periodicEdge.shift a 0).numNodes ≤
        (periodicEdge.shift 3 1).toGraphClasper.aDegree := by
      rw [GraphClasper.aDegree_of_isConnected _ (periodicEdge.shift 3 1).isTree.1]
      exact le_refl _
    have hdeg : (slidEdges a ha).toGraphClasper.aDegree = 2 + 0 :=
      GraphClasper.aDegree_sum_of_isConnected hap hconn hle
    unfold GraphClasper.strictDegree
    rw [hdeg]
    norm_num

/-- The surface of the edge at the height `a` together with the translate of the edge at the
height `3` is not connected. -/
theorem not_isPreconnected_carrier_slidEdges (a : ℝ) (ha : 2 ≤ |a - 3|) :
    ¬ IsPreconnected (slidEdges a ha).carrier := by
  intro hpre
  have himg := hpre.image Prod.fst continuous_fst.continuousOn
  have hcar : ∀ x ∈ (slidEdges a ha).carrier, x.1 = a ∨ x.1 = 3 := by
    intro x hx
    rw [carrier_slidEdges] at hx
    exact hx.imp fst_eq_of_mem_carrier_shift fst_eq_of_mem_carrier_shift
  have ha3 : a ≠ 3 := by
    rintro rfl
    norm_num at ha
  have hpa : shiftMap (periodVec a 0) ((0 : ℝ), (0 : ℂ)) ∈ (slidEdges a ha).carrier := by
    rw [carrier_slidEdges, carrier_shift]
    exact Or.inl (mem_image_of_mem _ zero_mem_carrier_periodicEdge)
  have hp3 : shiftMap (periodVec 3 1) ((0 : ℝ), (0 : ℂ)) ∈ (slidEdges a ha).carrier := by
    rw [carrier_slidEdges, carrier_shift (n := 1)]
    exact Or.inr (mem_image_of_mem _ zero_mem_carrier_periodicEdge)
  have h1 : a ∈ Prod.fst '' (slidEdges a ha).carrier :=
    ⟨_, hpa, by show (0 : ℝ) + a = a; rw [zero_add]⟩
  have h2 : (3 : ℝ) ∈ Prod.fst '' (slidEdges a ha).carrier :=
    ⟨_, hp3, by show (0 : ℝ) + 3 = 3; rw [zero_add]⟩
  have hmid : (a + 3) / 2 ∈ Prod.fst '' (slidEdges a ha).carrier := by
    rcases lt_or_gt_of_ne ha3 with h | h
    · exact himg.Icc_subset h1 h2 ⟨by linarith, by linarith⟩
    · exact himg.Icc_subset h2 h1 ⟨by linarith, by linarith⟩
  obtain ⟨z, hz, hz1⟩ := hmid
  have hz1' : z.1 = (a + 3) / 2 := hz1
  rcases hcar z hz with h | h
  · exact ha3 (by linarith)
  · exact ha3 (by linarith)

end ForestClasper

/-- The edge with a disk-leaf crossed by two lines is a strict graph clasper of degree `1`. -/
theorem doubleCrossedEdge_spec :
    doubleCrossedEdge.IsStrict ∧ doubleCrossedEdge.strictDegree = 1 := by
  unfold doubleCrossedEdge
  refine ⟨isStrict_edgeTree _ _, ?_⟩
  rw [GraphClasper.strictDegree_eq_of_isConnected _ (isConnected_edgeTree_carrier _ _)]
  show (((2 + 0 : ℕ) : ℕ) : ℚ) / 2 = 1
  norm_num

end Clasper
