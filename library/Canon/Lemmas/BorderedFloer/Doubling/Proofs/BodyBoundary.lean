/-
The bodies of a splitting as manifolds with boundary.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.PieceCuts
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Splitting

/-!
# The boundary of the bodies of a splitting

When the two bodies of a splitting are topological manifolds their boundaries are the punctured
surface closed by the part of the boundary of the manifold in the body.

## Main results

* `BorderedFloer.Gluing.IsPiece.boundary_fst`, `BorderedFloer.Gluing.IsPiece.boundary_snd`.
-/

noncomputable section

open scoped Manifold
open Set Metric Function TopManifold BorderedFloer.PointedMatchedCircle

namespace BorderedFloer.Gluing

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {Y : Type*}
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}
  {e : H.Surface → Y} {Hα Hβ : Set Y} {turn : ℝ → ℝ}

/-- A represented manifold is a topological manifold with the given boundary. -/
private theorem isTopologicalManifold (h : IsPiece H o φ e Hα Hβ turn) :
    IsTopologicalManifold 3 Y ∧ boundary 3 Y = range φ := by
  have : CompactSpace Y := ⟨h.union_eq ▸ h.isCompact_fst.union h.isCompact_snd⟩
  exact ⟨isTopologicalManifold_of_compactSpace fun x => ⟨chartAt _ x, mem_chart_source _ x⟩,
    boundary_eq_modelBoundary.trans h.bordered.isEmbedding_boundary.2.symm⟩

/-- The bodies meet in a set without inner points: it is a surface off the boundary. -/
private theorem interior_inter (h : IsPiece H o φ e Hα Hβ turn) : interior (Hα ∩ Hβ) = ∅ := by
  obtain ⟨hY, hb⟩ := isTopologicalManifold h
  by_contra hne
  obtain ⟨y, hy⟩ := (dense_compl_boundary_of_forall_exists_chart
    hY.exists_halfSpace_chart).inter_open_nonempty _ isOpen_interior
    (nonempty_iff_ne_empty.2 hne)
  have hO : IsOpen (interior (Hα ∩ Hβ) ∩ (boundary 3 Y)ᶜ) := isOpen_interior.inter
    (isClosed_boundary_of_forall_exists_chart hY.exists_halfSpace_chart).isOpen_compl
  have hsub : interior (Hα ∩ Hβ) ∩ (boundary 3 Y)ᶜ ⊆
      range (({H.puncture}ᶜ : Set H.Surface).domRestrict e) := fun z hz => by
    have hz' := interior_subset hz.1
    rw [h.inter_eq] at hz'
    obtain ⟨x, hx, rfl⟩ := hz'.resolve_right fun ⟨t, ht⟩ => hz.2 (hb ▸ ⟨_, ht⟩)
    exact ⟨⟨x, hx⟩, rfl⟩
  have hU := hO.preimage h.isEmbedding.continuous
  have hS : IsTopologicalManifold 2 H.Surface := by
    have := ChartedSpace.secondCountable_of_sigmaCompact ℂ H.Surface
    exact isTopologicalManifold_of_forall_exists_euclidean_chart fun x =>
      ⟨(chartAt ℂ x).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph,
        mem_chart_source ℂ x⟩
  have hg := h.isEmbedding.comp (Topology.IsEmbedding.subtypeVal
    (p := (· ∈ ({H.puncture}ᶜ : Set H.Surface).domRestrict e ⁻¹'
      (interior (Hα ∩ Hβ) ∩ (boundary 3 Y)ᶜ))))
  obtain ⟨x, hx⟩ := hsub hy
  have : Nonempty ↥(({H.puncture}ᶜ : Set H.Surface).domRestrict e ⁻¹'
      (interior (Hα ∩ Hβ) ∩ (boundary 3 Y)ᶜ)) := ⟨x, by rwa [mem_preimage, hx]⟩
  refine absurd (((hS.of_isOpen isOpen_compl_singleton).of_isOpen hU).dim_unique
    (hY.of_isOpenEmbedding ⟨hg, ?_⟩)) (by norm_num)
  rwa [range_comp, Subtype.range_coe, image_preimage_eq_of_subset hsub]

/-- **The boundary of the first body.** -/
theorem IsPiece.boundary_fst (h : IsPiece H o φ e Hα Hβ turn) (hα : IsTopologicalManifold 3 Hα)
    (hβ : IsTopologicalManifold 3 Hβ) : boundary 3 Hα =
      (Subtype.val ⁻¹' (e '' {H.puncture}ᶜ ∪ φ '' Surface.markedComplement Z) : Set Hα) := by
  obtain ⟨hY, hb⟩ := isTopologicalManifold h
  rw [boundary_of_isClosed_cover hY h.isCompact_snd.isClosed h.union_eq (interior_inter h) hα hβ,
    hb, ← Subtype.preimage_coe_self_inter, inter_union_distrib_left, h.inter_eq, h.fst_boundary,
    union_assoc, union_eq_self_of_subset_left (range_subset_iff.2 fun t =>
      mem_image_of_mem φ (markedCircle_mem t).2)]

/-- **The boundary of the second body.** -/
theorem IsPiece.boundary_snd (h : IsPiece H o φ e Hα Hβ turn) (hα : IsTopologicalManifold 3 Hα)
    (hβ : IsTopologicalManifold 3 Hβ) : boundary 3 Hβ =
      (Subtype.val ⁻¹' (e '' {H.puncture}ᶜ ∪ φ '' Surface.markedDisc Z) : Set Hβ) := by
  obtain ⟨hY, hb⟩ := isTopologicalManifold h
  rw [boundary_of_isClosed_cover hY h.isCompact_fst.isClosed (union_comm Hβ Hα ▸ h.union_eq)
    (inter_comm Hβ Hα ▸ interior_inter h) hβ hα, hb, ← Subtype.preimage_coe_self_inter,
    inter_union_distrib_left, inter_comm Hβ Hα, h.inter_eq, h.snd_boundary,
    union_assoc, union_eq_self_of_subset_left (range_subset_iff.2 fun t =>
      mem_image_of_mem φ (markedCircle_mem t).1)]

end BorderedFloer.Gluing
