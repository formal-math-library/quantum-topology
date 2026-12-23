/-
A component of a marked complex as a marked complex.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.CutTowerHomeomorph
import Canon.Bridge.Proofs.Manifold3.Pattern.MarkedCut

/-!
# Components of marked complexes

A component of the space of a finite complex is the space of the subcomplex of the faces in it. Full
sets, edge unions and the boundary restrict to it, and a tower of cuts over that subcomplex is one
over the component of the marked space.

## Main results

* `Manifold3.Pattern.exists_componentComplex`: the subcomplex of a component.
-/

noncomputable section

open Set Geometry TopManifold

namespace Manifold3.Pattern

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The subcomplex of a component**, with the restrictions of full sets, edge unions, boundary and
towers of cuts. -/
theorem exists_componentComplex {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (x : K.space) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.faces ⊆ K.faces ∧
      L.space = connectedComponentIn K.space x ∧
      (∀ s ∈ K.faces, ((convexHull ℝ (s : Set E)) ∩ L.space).Nonempty → s ∈ L.faces) ∧
      (∀ B, IsFullIn K B → IsFullIn L (L.space ∩ B)) ∧
      (∀ G, IsEdgeUnion K G → IsEdgeUnion L (L.space ∩ G)) ∧
      spaceBoundary L = L.space ∩ spaceBoundary K ∧
      ∀ (cusp sides G : Set E) (left : Set ((unitInterval → E) × (unitInterval → E))),
        HasCutTower L.space
            (complexMarking L (L.space ∩ cusp) (L.space ∩ sides) (L.space ∩ G) left) →
          HasCutTower (connectedComponent x)
            ((complexMarking K cusp sides G left).restrict (connectedComponent x)) := by
  classical
  let P := connectedComponentIn K.space (x : E)
  have hP : P = Subtype.val '' connectedComponent x := connectedComponentIn_eq_image x.2
  have hPK : P ⊆ K.space := connectedComponentIn_subset _ _
  have hside : ∀ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ P).Nonempty →
      convexHull ℝ (s : Set E) ⊆ P := by
    rintro s hs ⟨z, hzs, hzP⟩
    refine ((convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn hzs
      (K.convexHull_subset_space hs)).trans (connectedComponentIn_eq hzP).symm.subset
  let L : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ P}
      isRelLowerSet_faces := fun {s} hs => ⟨K.nonempty_of_mem_faces hs.1, fun t ht hne =>
        ⟨K.down_closed hs.1 ht hne, (convexHull_mono (Finset.coe_subset.2 ht)).trans hs.2⟩⟩
      indep := fun hs => K.indep hs.1
      inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  have hspace : L.space = P := by
    refine Subset.antisymm (iUnion₂_subset fun s hs => hs.2) fun z hz => ?_
    obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.1 (hPK hz)
    exact mem_iUnion₂.2 ⟨s, ⟨hs, hside s hs ⟨z, hzs, hz⟩⟩, hzs⟩
  have hmem : ∀ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ L.space).Nonempty → s ∈ L.faces :=
    fun s hs h => ⟨hs, hside s hs (hspace ▸ h)⟩
  have hclopen : IsOpen (Subtype.val ⁻¹' L.space : Set K.space) := by
    have hc : IsClosed (⋃ s ∈ K.faces \ L.faces, convexHull ℝ (s : Set E)) :=
      hK.sdiff.isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull ℝ
    convert! (hc.preimage (continuous_subtype_val (p := (· ∈ K.space)))).isOpen_compl using 1
    ext z
    rw [mem_preimage, mem_compl_iff, mem_preimage, mem_iUnion₂]
    constructor
    · rintro hz ⟨s, ⟨hs, hsL⟩, hzs⟩
      exact hsL (hmem s hs ⟨z, hzs, hz⟩)
    · intro h
      obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.1 z.2
      by_contra hz
      exact h ⟨s, ⟨hs, fun hsL => hz (L.convexHull_subset_space hsL hzs)⟩, hzs⟩
  have hLK : L.space ⊆ K.space := hspace ▸ hPK
  have hcomp : ∀ z : K.space, z ∈ connectedComponent x ↔ (z : E) ∈ L.space := fun z => by
    rw [hspace, hP]
    exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨w, hw, hwz⟩ => Subtype.ext hwz ▸ hw⟩
  let e : L.space ≃ₜ connectedComponent x :=
    { toFun := fun z => ⟨⟨z, hLK z.2⟩, (hcomp _).2 z.2⟩
      invFun := fun z => ⟨z.1, (hcomp _).1 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hbd : spaceBoundary L = L.space ∩ spaceBoundary K := by
    let g : L.space → K.space := fun z => ⟨z, hLK z.2⟩
    have hg : Topology.IsOpenEmbedding g := by
      refine ⟨(Topology.IsEmbedding.inclusion hLK), ?_⟩
      convert! hclopen
      ext z
      exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun h => ⟨⟨z, h⟩, rfl⟩⟩
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, g w, (mem_boundary_iff_of_isOpenEmbedding hg w).2 hw, rfl⟩
    · rintro ⟨hz, w, hw, rfl⟩
      exact ⟨⟨w, hz⟩, (mem_boundary_iff_of_isOpenEmbedding hg ⟨w, hz⟩).1 hw, rfl⟩
  refine ⟨L, hK.subset fun s hs => hs.1, fun s hs => hs.1, hspace, hmem, fun B hB => ?_,
    fun G hG => ?_, hbd, fun cusp sides G left h => ?_⟩
  · refine Subset.antisymm (iUnion₂_subset fun s hs =>
      subset_inter (L.convexHull_subset_space hs.1)
        (hB.convexHull_subset hs.1.1 (hs.2.trans inter_subset_right))) fun z hz => ?_
    obtain ⟨s, ⟨hs, hsB⟩, hzs⟩ := mem_iUnion₂.1 (hB.symm.subset hz.2)
    have hsL := hmem s hs ⟨z, hzs, hz.1⟩
    exact mem_biUnion (x := s) ⟨hsL, subset_inter (L.subset_space hsL) hsB⟩ hzs
  · refine IsEdgeUnion.of_forall_exists fun z hz => ?_
    obtain ⟨s, ⟨hs, hcard, hsG⟩, hzs⟩ := mem_iUnion₂.1 (hG.symm.subset hz.2)
    have hsL := hmem s hs ⟨z, hzs, hz.1⟩
    exact ⟨s, hsL, hcard, subset_inter (L.convexHull_subset_space hsL) hsG, hzs⟩
  · have h' := h.of_homeomorph e
    convert h' using 1
    have himg : ∀ Q : Set E, e '' (Subtype.val ⁻¹' (L.space ∩ Q)) =
        Subtype.val ⁻¹' (Subtype.val ⁻¹' Q : Set K.space) := fun Q => by
      ext z
      exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ hw.2,
        fun hz => ⟨e.symm z, ⟨(e.symm z).2, hz⟩, e.apply_symm_apply z⟩⟩
    have hleft : {σ : (unitInterval → connectedComponent x) × (unitInterval → connectedComponent x) |
          (Subtype.val ∘ σ.1, Subtype.val ∘ σ.2) ∈ {τ : (unitInterval → K.space) ×
            (unitInterval → K.space) | (Subtype.val ∘ τ.1, Subtype.val ∘ τ.2) ∈ left}} =
        (fun σ => (e ∘ σ.1, e ∘ σ.2)) '' {σ : (unitInterval → L.space) × (unitInterval → L.space) |
          (Subtype.val ∘ σ.1, Subtype.val ∘ σ.2) ∈ left} := by
      ext σ
      exact ⟨fun hσ => ⟨(e.symm ∘ σ.1, e.symm ∘ σ.2), hσ,
        Prod.ext (funext fun t => e.apply_symm_apply _) (funext fun t => e.apply_symm_apply _)⟩,
        fun ⟨τ, hτ, hτσ⟩ => hτσ ▸ hτ⟩
    simp only [Marking.image, Marking.restrict, complexMarking, himg, hleft]
    congr 1
    ext z
    constructor
    · intro hz
      refine ⟨e.symm z, ⟨⟨(e.symm z).2, hz.1⟩, hmem _ hz.2 ⟨(z.1 : E), ?_, (e.symm z).2⟩⟩,
        e.apply_symm_apply z⟩
      exact subset_convexHull ℝ _ (Finset.mem_singleton_self (z.1 : E))
    · rintro ⟨w, ⟨⟨-, hwG⟩, hwL⟩, rfl⟩
      exact ⟨hwG, hwL.1⟩

end Manifold3.Pattern
