/-
The standard one-edge clasper in the 3-sphere, for a link with two components.
-/
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.LeafLoops
import Canon.Lemmas.Knot.Stereographic

/-!
# A tree clasper for a link in the 3-sphere

The image of a graph clasper under an orientation-preserving embedding is a graph clasper
(`Clasper.GraphClasper.map`).  This file shows that the image of a tree clasper, of an
admissible, a strict or a simple graph clasper is again one, and applies this to the standard
clasper with one edge: its image in the 3-sphere under `Clasper.modelToSphere` is a simple
strict tree clasper for the image of the link of two loops `Clasper.leafLoops`.  This is a graph
clasper for a link in a compact, connected, oriented 3-manifold, the setting of the source.

## Main definitions and results

* `Clasper.GraphClasper.IsTree.map`, `IsAdmissible.map`, `IsStrict.map`, `IsSimple.map`.
* `Clasper.sphereLoops`: the link of two loops in the 3-sphere.
* `Clasper.sphereEdge`: the clasper with one edge for it; `Clasper.carrier_sphereEdge`,
  `Clasper.sphereEdge_spec`, `Clasper.exists_isSurgeryMap_sphereEdge`: its surface, it is a
  simple strict tree clasper, and it is tame.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

namespace GraphClasper

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {γ : Set M} {γ' : Set M'}
  {G : GraphClasper o γ} {j : M → M'} (hj : ContMDiff I I' ∞ j)
  (hinj : Function.Injective j) (hor : o.Preserves o' j) (hint : ∀ x, j x ∈ I'.interior M')
  (hγ : ∀ x, j x ∈ γ' ↔ x ∈ γ)

include hj in
/-- The image of a tree clasper under a topological embedding is a tree clasper. -/
theorem IsTree.map (h : G.IsTree) (hemb : Topology.IsEmbedding j) :
    (G.map o' γ' j hj hinj hor hint hγ).IsTree := by
  refine ⟨?_, ?_⟩
  · rw [carrier_map]
    exact h.1.image _ hj.continuous.continuousOn
  · have hset : ((⋃ v, (G.map o' γ' j hj hinj hor hint hγ).node v) ∪
        ⋃ e, (G.map o' γ' j hj hinj hor hint hγ).edge e) =
        j '' ((⋃ v, G.node v) ∪ ⋃ e, G.edge e) := by
      rw [image_union, image_iUnion, image_iUnion]
      rfl
    rw [hset]
    exact hemb.isSimplyConnected_image.2 h.2

include hj in
/-- The image of an admissible graph clasper is admissible. -/
theorem IsAdmissible.map (h : G.IsAdmissible) :
    (G.map o' γ' j hj hinj hor hint hγ).IsAdmissible := by
  intro y hy
  rw [carrier_map] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨d, hd⟩ := h x hx
  refine ⟨d, ?_⟩
  have h1 : j '' connectedComponentIn G.carrier x ⊆ connectedComponentIn (j '' G.carrier) (j x) :=
    IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image _ hj.continuous.continuousOn)
      (mem_image_of_mem _ (mem_connectedComponentIn hx))
      (image_mono (connectedComponentIn_subset _ _))
  exact (image_mono hd).trans h1

include hj in
/-- The image of a strict graph clasper is strict. -/
theorem IsStrict.map (h : G.IsStrict) : (G.map o' γ' j hj hinj hor hint hγ).IsStrict :=
  ⟨h.1.map hj hinj hor hint hγ, h.2⟩

/-- The image of a simple graph clasper for `γ` is a simple graph clasper for every set which
the map pulls back to `γ`. -/
theorem IsSimple.map (h : G.IsSimple) : (G.map o' γ' j hj hinj hor hint hγ).IsSimple := by
  intro d
  obtain ⟨x, hx⟩ := h d
  refine ⟨j x, ?_⟩
  show j '' G.diskLeaf d ∩ γ' = {j x}
  have h1 : j '' G.diskLeaf d ∩ γ' = j '' (G.diskLeaf d ∩ γ) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      exact ⟨z, ⟨hz, (hγ z).1 hy⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzγ⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (hγ z).2 hzγ⟩
  rw [h1, hx, image_singleton]

end Map

end GraphClasper

/-! ### The 3-sphere -/

/-- The embedding of the model space into the 3-sphere is a topological embedding. -/
theorem isEmbedding_modelToSphere : Topology.IsEmbedding modelToSphere :=
  Knot.isOpenEmbedding_stereoInv.isEmbedding.comp
    modelToEuclidean.toHomeomorph.isEmbedding

/-- The embedding of the model space into the 3-sphere is an immersion. -/
theorem injective_mfderiv_modelToSphere (x : ℝ × ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) modelToSphere x) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) modelToEuclidean x :=
    (modelToEuclidean.contDiff.contMDiff (n := ∞) x).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) Knot.stereoInv (modelToEuclidean x) :=
    (Knot.contMDiff_stereoInv _).mdifferentiableAt (by simp)
  have hc : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) modelToSphere x =
      (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (modelToEuclidean x)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) modelToEuclidean x) := mfderiv_comp x h2 h1
  rw [hc]
  refine (Knot.mfderiv_stereoInv_injective _).comp ?_
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) modelToEuclidean x =
      (modelToEuclidean : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rw [mfderiv_eq_fderiv]
    exact modelToEuclidean.fderiv
  rw [h3]
  exact modelToEuclidean.injective

/-- The link of two loops in the 3-sphere: the image of `Clasper.leafLoops`. -/
def sphereLoops : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  leafLoops.map modelToSphere contMDiff_modelToSphere injective_modelToSphere
    injective_mfderiv_modelToSphere

/-- The link of two loops in the 3-sphere is the image of the link of two loops of the model
space. -/
theorem carrier_sphereLoops : sphereLoops.carrier = modelToSphere '' leafLoops.carrier :=
  Knot.Link.carrier_map _ _ _ _ _

/-- The clasper with one edge in the 3-sphere, for the link of two loops: the image of the
standard clasper with one edge, one loop through each of its two disk-leaves. -/
def sphereEdge : GraphClasper (Manifold.sphereOrientation 3) sphereLoops.carrier :=
  (edgeTree leafLoops.carrier (exChart_mem_iff_of_segments
    (fun _ hp => mem_carrier_leafLoops_iff hp)
    fun _ hp => stdFlip_mem_carrier_leafLoops_iff hp)).map (Manifold.sphereOrientation 3)
    sphereLoops.carrier modelToSphere contMDiff_modelToSphere injective_modelToSphere
    preserves_modelToSphere
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _)
    (fun x => by rw [carrier_sphereLoops]; exact injective_modelToSphere.mem_set_image)

/-- The surface of the clasper with one edge in the 3-sphere is the image of the two discs joined
by the standard band. -/
theorem carrier_sphereEdge :
    sphereEdge.carrier = modelToSphere '' (stdDisc ∪ stdFlip false '' stdDisc ∪ stdBand) :=
  (GraphClasper.carrier_map _ _ _ _ _ _).trans
    (congrArg (modelToSphere '' ·) (edgeTree_carrier _ _))

/-- The clasper with one edge in the 3-sphere is a simple strict tree clasper for the link of two
loops, with two disk-leaves and one edge. -/
theorem sphereEdge_spec : sphereEdge.IsTree ∧ sphereEdge.IsStrict ∧ sphereEdge.IsSimple ∧
    sphereEdge.numDiskLeaves = 2 ∧ sphereEdge.numEdges = 1 :=
  ⟨(isTree_edgeTree _ _).map _ _ _ _ _ isEmbedding_modelToSphere,
    (isStrict_edgeTree _ _).map _ _ _ _ _,
    (isSimple_edgeTree (fun _ hp => mem_carrier_leafLoops_iff hp)
      fun _ hp => stdFlip_mem_carrier_leafLoops_iff hp).map _ _ _ _ _,
    rfl, rfl⟩

/-- The clasper with one edge in the 3-sphere is tame: the surgery map of the clasp, which is
the identity outside a compact subset of the model space, extends by the identity to the
3-sphere. -/
theorem exists_isSurgeryMap_sphereEdge :
    ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      sphereEdge.IsSurgeryMap f := by
  obtain ⟨f, hf, -⟩ := exists_isSurgeryMap_edgeTree leafLoops.carrier
    (exChart_mem_iff_of_segments (fun _ hp => mem_carrier_leafLoops_iff hp)
      fun _ hp => stdFlip_mem_carrier_leafLoops_iff hp)
  exact ⟨_, hf.map contMDiff_modelToSphere injective_modelToSphere preserves_modelToSphere _ _⟩

end Clasper
