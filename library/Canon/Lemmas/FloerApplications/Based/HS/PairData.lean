/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.MultiDiagram
import Canon.Lemmas.FloerAnalysis.HS.PairData

/-!
# The data of a pair of a multi-diagram, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.HS.PairData`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

namespace MultiDiagram

variable {n : ℕ} (D : MultiDiagram n)

/-- The circles of each family form a curve family. -/
theorem isCurveFamily_curve (i : Fin n) : CurveFamily.IsCurveFamily (D.curve i) :=
  Diag.isCurveFamily_of_isSmoothEmbedding (D.curve_isSmoothEmbedding i) (D.curve_disjoint i)

/-- The circles of all the families have dense complement. -/
theorem dense_compl_curves : Dense (⋃ i, ⋃ c, range (D.curve i c))ᶜ := by
  classical
  have hopen : ∀ i, IsOpen (⋃ c, range (D.curve i c))ᶜ := fun i =>
    (isClosed_iUnion_of_finite fun c =>
      (isCompact_range ((D.isCurveFamily_curve i).continuous c)).isClosed).isOpen_compl
  suffices h : ∀ s : Finset (Fin n), Dense (⋂ i ∈ s, (⋃ c, range (D.curve i c))ᶜ) by
    rw [compl_iUnion]
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (dense_compl_iUnion_range (D.isCurveFamily_curve i)).inter_of_isOpen_left ih (hopen i)

end MultiDiagram

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

/-- The data of the pair `(i, j)`: the same points, open set and metric. -/
@[simps!] def pairData (i j : Fin n) (h : i ≠ j) : AnalyticData (D.pair i j h) where
  marked := Δ.marked
  nearDiagonal := Δ.nearDiagonal
  metric := Δ.metric
  isData := Δ.exists_isNearlySymmetric.elim fun _ hJ => (hJ i j).1
  meetsEveryRegion := by
    intro p hp
    set A := ⋃ k, (range ∘ D.curve i) k ∪ (range ∘ D.curve j) k with hA
    set C := ⋃ l, ⋃ c, range (D.curve l c) with hC
    have hAC : A ⊆ C := iUnion_subset fun k => union_subset
      (fun x hx => mem_iUnion₂.2 ⟨i, k, hx⟩) fun x hx => mem_iUnion₂.2 ⟨j, k, hx⟩
    have hAcl : IsClosed A := isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((D.isCurveFamily_curve i).continuous k)).isClosed.union
        (isCompact_range ((D.isCurveFamily_curve j).continuous k)).isClosed
    have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
    obtain ⟨q, hqA, hqC⟩ := D.dense_compl_curves.inter_open_nonempty _
      hAcl.isOpen_compl.connectedComponentIn ⟨p, mem_connectedComponentIn hp⟩
    obtain ⟨m, hm, hmq⟩ := Δ.meetsEveryRegion q hqC
    refine ⟨m, hm, ?_⟩
    rw [connectedComponentIn_eq hqA]
    exact connectedComponentIn_mono q (compl_subset_compl.2 hAC) hmq
  disjoint_closure := disjoint_union_right.2 ⟨Δ.disjoint_closure i, Δ.disjoint_closure j⟩
  w_mem := Δ.w_mem

end MultiAnalyticData

end FarFloer.Based
