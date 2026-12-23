/-
The product over a sphere in the boundary of a strip.
-/
import Canon.Bridge.Proofs.KneserMilnor.Count.Bound
import Canon.Bridge.Proofs.KneserMilnor.Count.Cell

/-!
# The product over a sphere of a strip

The gaps at the crossings of a sphere of a strip, the strips between partner gaps and the cells
between discs give, skeleton by skeleton, an injective product of the sphere with the interval.

* `KneserMilnor.IsStrip.exists_isProductOn`.
-/

open Set Metric Filter Topology Geometry Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {K : SimplicialComplex ℝ E} {φ : E → N} {h : N → ℝ}

/-- A product runs from the sphere of a crossing of a strip over the whole sphere. -/
theorem IsStrip.exists_isProductOn (hp : IsPosition K φ h) {a : E}
    (ha : IsCrossing K (h ∘ φ) a) (hst : IsStrip K φ h (piece h (φ a))) :
    ∃ F, IsProductOn K (h ∘ φ)
      {x ∈ K.space | φ x ∈ connectedComponentIn {u | h u = 0} (φ a)} 4 F := by
  set Sa := connectedComponentIn {u | h u = 0} (φ a)
  set S := {x ∈ K.space | φ x ∈ Sa}
  have haS : φ a ∈ Sa := mem_connectedComponentIn ha.1
  have hzero : ∀ x ∈ S, h (φ x) = 0 := fun x hx =>
    connectedComponentIn_subset {u | h u = 0} (φ a) hx.2
  have hsph : ∀ x ∈ S, connectedComponentIn {u | h u = 0} (φ x) = Sa := fun x hx =>
    (connectedComponentIn_eq hx.2).symm
  have hmemP : ∀ x ∈ S, φ x ∈ piece h (φ a) := fun x hx =>
    connectedComponentIn_mono (φ a) (fun u (hu : h u = 0) => hu.ge) hx.2
  have hcomp : ∀ t ∈ K.faces, ∀ x ∈ S ∩ convexHull ℝ (t : Set E),
      connectedComponentIn ({z | h (φ z) = 0} ∩ convexHull ℝ (t : Set E)) x ⊆ S :=
    fun t ht x hx y hy => ⟨K.convexHull_subset_space ht (connectedComponentIn_subset _ _ hy).2,
      hsph x hx.1 ▸ hp.image_component_subset_sphere ht hy⟩
  have hKc : IsClosed K.space := by
    rw [show K.space = ⋃ t ∈ K.faces, convexHull ℝ (t : Set E) from rfl]
    exact hp.isMesh.finite.isClosed_biUnion fun t _ =>
      (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hSc : IsClosed S := hp.continuousOn_map.preimage_isClosed_of_isClosed hKc
    (isClosed_componentIn hp.isSphereSystem.isCompact_zeros.isClosed _)
  have hgap : ∀ c ∈ S, IsCrossing K (h ∘ φ) c → ∃ b, IsGap K (h ∘ φ) c b := fun c hc hcc =>
    (hp.existsUnique_gap hcc fun v hv =>
      piece_eq_of_mem (hmemP c hc) ▸ hst.apply_vertex_notMem v hv).exists
  have hret : ∀ c ∈ S, ∀ b, IsGap K (h ∘ φ) c b → b ∉ S := fun c hc b hcb hb =>
    hst.not_returning c b hcb (hmemP c hc) (hsph c hc ▸ hb.2)
  obtain ⟨F₂, hF₂, hline⟩ := exists_isProductOn_crossings hp hzero hgap hret
  obtain ⟨F₃, hF₃, -⟩ := hF₂.extend hp.isMesh.finite hp.isTransverseTo hp.isSmoothNear hSc hzero
    le_rfl hcomp fun t ht h3 x hx =>
      exists_cellOver_triangle hp hzero hcomp
        (fun u hu hu3 y hy => hp.exists_side_of_crossed hu hu3 ⟨hzero y hy.1, hy.2⟩ ha
          ((hsph y hy.1).symm ▸ haS))
        hgap (fun u hu hu3 c b c' b' hc hcb => hst.isGap_of_partners c b hcb (hmemP c hc) u hu hu3
          c' b')
        hret hF₂ hline ht h3 hx
  obtain ⟨F₄, hF₄, -⟩ := hF₃.extend hp.isMesh.finite hp.isTransverseTo hp.isSmoothNear hSc hzero
    (by norm_num) hcomp fun t ht h4 x hx =>
      exists_cellOver_tetrahedron hp hcomp
        (fun u hu hu4 y hy => hp.exists_crossing_of_crossed hu hu4 ⟨hzero y hy.1, hy.2⟩ ha
          ((hsph y hy.1).symm ▸ haS))
        hF₃ ht h4 hx
  exact ⟨F₄, hF₄⟩

end KneserMilnor
