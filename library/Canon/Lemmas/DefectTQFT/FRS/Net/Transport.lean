/-
Discs, stars and faces carried by local diffeomorphisms.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.DiscGlue
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentExistence
import Canon.Lemmas.DefectTQFT.FRS.Net.Star

/-!
# Nets carried by local diffeomorphisms

An open part of a surface which is diffeomorphic to an open part of another carries the discs in
it to discs, with the same coordinates, and so the stars to stars with the same angles.  A face
whose closure lies in the part goes to a face.

## Main definitions

* `DefectTQFT.Net.Disc.map`: the image of a disc.

## Main results

* `DefectTQFT.Net.IsStar.map`: images of stars.
* `DefectTQFT.Net.connectedComponentIn_map`: images of faces.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [IsManifold (𝓡∂ 2) ∞ Y]

/-- The open partial homeomorphism is smooth in both directions. -/
structure IsSmoothPart (φ : OpenPartialHomeomorph X Y) : Prop where
  smooth : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ φ φ.source
  smooth_symm : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ φ.symm φ.target

variable {φ : OpenPartialHomeomorph X Y}

/-- A chart read through a smooth part is a chart. -/
theorem IsSmoothPart.trans_mem_maximalAtlas (hφ : IsSmoothPart φ)
    {c : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) :
    φ.symm ≫ₕ c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ Y := by
  refine (φ.symm ≫ₕ c).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · exact (contMDiffOn_of_mem_maximalAtlas hc).comp (hφ.smooth_symm.mono inter_subset_left)
      fun x hx => hx.2
  · exact hφ.smooth.comp ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left)
      fun y hy => hy.2

namespace Disc

variable (D : Disc X) (hφ : IsSmoothPart φ) (hD : D.carrier ⊆ φ.source)

/-- The image of a disc inside the source. -/
def map : Disc Y where
  chart := φ.symm ≫ₕ D.chart
  chart_mem := hφ.trans_mem_maximalAtlas D.chart_mem
  centre := D.centre
  centre_mem := D.centre_mem
  radius := D.radius
  radius_pos := D.radius_pos
  subset_target := fun z hz => by
    have ht := D.subset_target hz
    have hs : D.coord.symm z ∈ D.carrier := by
      rw [D.carrier_eq_image]
      exact mem_image_of_mem _ hz
    have hd := D.chart.extend_target (I := 𝓡∂ 2) ▸ ht
    rw [OpenPartialHomeomorph.extend_target]
    refine ⟨⟨hd.1, ?_⟩, hd.2⟩
    show D.chart.symm ((𝓡∂ 2).symm z) ∈ φ.source
    exact hD hs
  centred := D.centred

theorem map_carrier : (D.map hφ hD).carrier = φ '' D.carrier := by
  rw [(D.map hφ hD).carrier_eq_image, D.carrier_eq_image, ← image_comp]
  rfl

theorem map_coord {x : X} (hx : x ∈ D.carrier) : (D.map hφ hD).coord (φ x) = D.coord x := by
  show (𝓡∂ 2) (D.chart (φ.symm (φ x))) = (𝓡∂ 2) (D.chart x)
  rw [φ.left_inv (hD hx)]

end Disc

/-- **Images of stars.** -/
theorem IsStar.map {n : ℕ} {G : Set X} {G' : Set Y} {D : Disc X} {θ : Fin n → ℝ → ℝ}
    (h : IsStar G D θ) (hφ : IsSmoothPart φ) (hD : D.carrier ⊆ φ.source)
    (hG : ∀ x ∈ D.carrier, φ x ∈ G' ↔ x ∈ G) : IsStar G' (D.map hφ hD) θ where
  pos := h.pos
  continuous := h.continuous
  smooth := h.smooth
  separated := h.separated
  image_eq := by
    show (D.map hφ hD).coord '' _ = rays D.centre θ D.radius
    rw [← h.image_eq, D.map_carrier hφ hD]
    ext z
    constructor
    · rintro ⟨_, ⟨hy, x, hx, rfl⟩, rfl⟩
      exact ⟨x, ⟨(hG x hx).1 hy, hx⟩, (D.map_coord hφ hD hx).symm⟩
    · rintro ⟨x, ⟨hxG, hx⟩, rfl⟩
      exact ⟨φ x, ⟨(hG x hx).2 hxG, mem_image_of_mem _ hx⟩, D.map_coord hφ hD hx⟩

omit [ChartedSpace (EuclideanHalfSpace 2) X] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [IsManifold (𝓡∂ 2) ∞ Y] in
/-- **Images of faces.** A component of the complement of `G` with compact closure in the source
goes to one of the complement of a set `G'` which is the image of `G` there. -/
theorem connectedComponentIn_map [T2Space Y] [LocallyConnectedSpace X] {G : Set X} {G' : Set Y}
    (hGc : IsClosed G) {x : X} (hx : x ∉ G)
    (hcpt : IsCompact (closure (connectedComponentIn Gᶜ x)))
    (hsrc : closure (connectedComponentIn Gᶜ x) ⊆ φ.source)
    (hG : ∀ y ∈ φ.source, φ y ∈ G' ↔ y ∈ G) :
    connectedComponentIn G'ᶜ (φ x) = φ '' connectedComponentIn Gᶜ x ∧
      Nonempty (connectedComponentIn G'ᶜ (φ x) ≃ₜ connectedComponentIn Gᶜ x) := by
  set C := connectedComponentIn Gᶜ x with hC
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCs : C ⊆ φ.source := subset_closure.trans hsrc
  have hCG : C ⊆ Gᶜ := connectedComponentIn_subset _ _
  have hcl : closure C ∩ Gᶜ = C := by
    refine Subset.antisymm ?_ fun y hy => ⟨subset_closure hy, hCG hy⟩
    have hsub : C ⊆ closure C ∩ Gᶜ := fun y hy => ⟨subset_closure hy, hCG hy⟩
    exact (isPreconnected_connectedComponentIn.subset_closure hsub
      inter_subset_left).subset_connectedComponentIn (hsub hxC) inter_subset_right
  have hop : IsOpen (φ '' C) :=
    φ.isOpen_image_of_subset_source hGc.isOpen_compl.connectedComponentIn hCs
  have hclo : IsClosed (φ '' closure C) :=
    (hcpt.image_of_continuousOn (φ.continuousOn.mono hsrc)).isClosed
  have hsub : φ '' C ⊆ G'ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ h
    exact hCG hy ((hG y (hCs hy)).1 h)
  have hrel : ∀ z ∈ φ '' closure C, z ∉ G' → z ∈ φ '' C := by
    rintro _ ⟨y, hy, rfl⟩ h
    exact ⟨y, hcl.subset ⟨hy, fun hyG => h ((hG y (hsrc hy)).2 hyG)⟩, rfl⟩
  have heq : connectedComponentIn G'ᶜ (φ x) = φ '' C := by
    refine Subset.antisymm ?_
      ((isPreconnected_connectedComponentIn.image _ (φ.continuousOn.mono hCs)
        ).subset_connectedComponentIn (mem_image_of_mem φ hxC) hsub)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hop
      hclo.isOpen_compl (disjoint_left.2 fun z hz hz' => hz' (image_mono subset_closure hz))
      (fun z hz => ?_) ⟨φ x, mem_connectedComponentIn (hsub (mem_image_of_mem φ hxC)),
        mem_image_of_mem φ hxC⟩
    by_cases h : z ∈ φ '' closure C
    · exact Or.inl (hrel z h (connectedComponentIn_subset _ _ hz))
    · exact Or.inr h
  refine ⟨heq, ⟨(Homeomorph.setCongr heq).trans ?_⟩⟩
  exact (φ.homeomorphOfImageSubsetSource hCs rfl).symm

end

end DefectTQFT.Net
