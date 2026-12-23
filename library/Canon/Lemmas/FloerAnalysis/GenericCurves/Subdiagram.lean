/-
The based diagram of some of the circles of a pointed diagram with one basepoint.
-/
import Canon.Lemmas.FloerApplications.Based.Diagram
import Canon.Lemmas.FloerAnalysis.CLS.ConnectedSubfamily
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HS.PairData

/-!
# Diagrams with fewer circles

When a pointed diagram has one basepoint, the complement of the circles of either family is
connected, and stays so when circles are left out.  So any circles of the two families, equally
many, form a based diagram.

## Main definitions

* `FloerAnalysis.GenericCurves.subdiagram`: the based diagram.
-/

open Set HeegaardFloer
open FarFloer

namespace FloerAnalysis.GenericCurves

/-- With one basepoint, fewer circles still have connected complement. -/
theorem existsUnique_mem_connectedComponentIn {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d k m : ℕ} (hk : k = 1) {c : Fin d → Circle → S}
    (hc : CurveFamily.IsCurveFamily c) {w : Fin k → S} (hw : ∀ j, w j ∉ ⋃ i, range (c i))
    (h : ∀ p ∉ ⋃ i, range (c i), ∃! j, w j ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p)
    (ι : Fin m ↪ Fin d) (p : S) (hp : p ∉ ⋃ i, range (c (ι i))) :
    ∃! j, w j ∈ connectedComponentIn (⋃ i, range (c (ι i)))ᶜ p := by
  subst hk
  have hconn : IsPreconnected (⋃ i, range (c i))ᶜ := by
    refine isPreconnected_of_forall (w 0) fun q hq => ?_
    obtain ⟨j, hj, -⟩ := h q hq
    rw [Subsingleton.elim j 0] at hj
    exact ⟨_, connectedComponentIn_subset _ _, hj, mem_connectedComponentIn hq,
      isPreconnected_connectedComponentIn⟩
  have hsub : (⋃ i, range (c i))ᶜ ⊆ (⋃ i, range (c (ι i)))ᶜ :=
    compl_subset_compl.2 (iUnion_subset fun i => subset_iUnion (fun i => range (c i)) (ι i))
  have hconn' : IsPreconnected (⋃ i, range (c (ι i)))ᶜ :=
    hconn.subset_closure hsub (by
      rw [(dense_compl_iUnion_range hc).closure_eq]
      exact subset_univ _)
  exact ⟨0, hconn'.subset_connectedComponentIn hp subset_rfl (hsub (hw 0)),
    fun _ _ => Subsingleton.elim _ _⟩

/-- The based diagram of the circles `ι i` of the lower family and `κ i` of the upper family of a
pointed diagram with one basepoint. -/
@[reducible] def subdiagram (D : PointedDiagram) (hk : D.k = 1) {m : ℕ} (hm : 0 < m)
    (ι κ : Fin m ↪ Fin D.d) : Based.BasedDiagram where
  genus := D.genus
  k := D.k
  d := m
  d_pos := hm
  Surface := D.Surface
  isOfType := D.isOfType
  lower i := D.lower (ι i)
  upper i := D.upper (κ i)
  w := D.w
  lower_isSmoothEmbedding i := D.lower_isSmoothEmbedding (ι i)
  upper_isSmoothEmbedding i := D.upper_isSmoothEmbedding (κ i)
  lower_disjoint _ _ h := D.lower_disjoint (ι.injective.ne h)
  upper_disjoint _ _ h := D.upper_disjoint (κ.injective.ne h)
  transverse i j := D.transverse (ι i) (κ j)
  w_injective := D.w_injective
  w_notMem j h := D.w_notMem j (h.imp
    (fun h => iUnion_subset (fun i => subset_iUnion (fun i => range (D.lower i)) (ι i)) h)
    fun h => iUnion_subset (fun i => subset_iUnion (fun i => range (D.upper i)) (κ i)) h)
  lower_component := existsUnique_mem_connectedComponentIn hk D.isCurveFamily_lower
    (fun j h => D.w_notMem j (Or.inl h)) D.lower_component ι
  upper_component := existsUnique_mem_connectedComponentIn hk D.isCurveFamily_upper
    (fun j h => D.w_notMem j (Or.inr h)) D.upper_component κ

end FloerAnalysis.GenericCurves
