/-
The seam of a gluing of two-dimensional bordisms: how the components of the two pieces sit in
the components of the gluing.
-/
import Canon.Lemmas.Bordism.SurfaceType

/-!
# The seam of a gluing of two-dimensional bordisms

Let `X` be a gluing of the two-dimensional bordisms `W₁ : M → N` and `W₂ : N → L` along
`j₁ : W₁ → X` and `j₂ : W₂ → X`.  The circles of the middle manifold `N` give the *seam circles*
of `X`.  This file describes the components of `X` as unions of the images of the components of
the two pieces, which are closed sets homeomorphic to these components, meeting along seam
circles of points without planar neighbourhood in either piece.

## Main definitions

* `BordismB.IsGluing.seamCircle h e`: the seam circle of the component `e` of the middle manifold.
* `BordismB.IsGluing.fibreHomeomorphLeft h u`, `BordismB.IsGluing.fibreHomeomorphRight h v`: the
  homeomorphism of a component of a piece onto its image in the gluing.

## Main results

* `BordismB.IsGluing.isClosedEmbedding_left`, `BordismB.IsGluing.isClosedEmbedding_right`.
* `BordismB.IsGluing.injective_seamCircle`: the seam circles are embedded and pairwise disjoint.
* `BordismB.IsGluing.image_fibre_inter_image_fibre`: the images of a component of `W₁` and of a
  component of `W₂` meet exactly along the seam circles that join them.
* `BordismB.IsGluing.fibre_eq`: a component of the gluing is the union of the images of the
  components of the pieces that it contains.
* `BordismB.IsGluing.isOfType_image_fibre_left_iff`,
  `BordismB.IsGluing.isOfType_image_fibre_right_iff`: the image of a component has its type.
* `BordismB.IsGluing.not_isPlanarAt_seamCircle_left`,
  `BordismB.IsGluing.not_isPlanarAt_seamCircle_right`:
  the points of the seam circles have no planar neighbourhood in the images of the pieces.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

namespace IsGluing

open Bruschlinsky ClosedOrientedManifold

variable {M N L : ClosedOrientedManifold 1} {W₁ : BordismB M N} {W₂ : BordismB N L}
  {X : BordismB M L} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The seam circle of a gluing over a component of the middle manifold. -/
def seamCircle (h : IsGluing W₁ W₂ X j₁ j₂) (e : ConnectedComponents N.carrier) :
    C(Circle, X.carrier) :=
  (⟨j₂, h.continuous_right⟩ : C(W₂.carrier, X.carrier)).comp (endCircles W₂ (Sum.inl e))

/-- A seam circle is an incoming circle of the second piece. -/
theorem seamCircle_apply_right (h : IsGluing W₁ W₂ X j₁ j₂) (e : ConnectedComponents N.carrier)
    (z : Circle) : h.seamCircle e z = j₂ (endCircles W₂ (Sum.inl e) z) :=
  rfl

/-- A seam circle is an outgoing circle of the first piece. -/
theorem seamCircle_apply_left (h : IsGluing W₁ W₂ X j₁ j₂) (e : ConnectedComponents N.carrier)
    (z : Circle) : h.seamCircle e z = j₁ (endCircles W₁ (Sum.inr e) z) :=
  ((h.eq_iff _ _).2 ⟨N.param e z, rfl, rfl⟩).symm

/-- The seam circles of a gluing are embedded and pairwise disjoint. -/
theorem injective_seamCircle (h : IsGluing W₁ W₂ X j₁ j₂) :
    Injective fun p : ConnectedComponents N.carrier × Circle => h.seamCircle p.1 p.2 := by
  rintro ⟨e, z⟩ ⟨e', z'⟩ hp
  have h1 : endCircles W₂ (Sum.inl e) z = endCircles W₂ (Sum.inl e') z' := h.injective_right hp
  have h2 := W₂.injective_endCircles (a₁ := (Sum.inl e, z)) (a₂ := (Sum.inl e', z')) h1
  rw [Prod.ext_iff] at h2
  exact Prod.ext (Sum.inl_injective h2.1) h2.2

/-- The first piece is embedded in a gluing as a closed set. -/
theorem isClosedEmbedding_left (h : IsGluing W₁ W₂ X j₁ j₂) : Topology.IsClosedEmbedding j₁ :=
  h.continuous_left.isClosedEmbedding h.injective_left

/-- The second piece is embedded in a gluing as a closed set. -/
theorem isClosedEmbedding_right (h : IsGluing W₁ W₂ X j₁ j₂) : Topology.IsClosedEmbedding j₂ :=
  h.continuous_right.isClosedEmbedding h.injective_right

/-- The images of a component of the first piece and of a component of the second piece meet
exactly along the seam circles that join these components. -/
theorem image_fibre_inter_image_fibre (h : IsGluing W₁ W₂ X j₁ j₂)
    (u : ConnectedComponents W₁.carrier) (v : ConnectedComponents W₂.carrier) :
    j₁ '' (ConnectedComponents.mk ⁻¹' {u}) ∩ j₂ '' (ConnectedComponents.mk ⁻¹' {v}) =
      ⋃ e ∈ {e : ConnectedComponents N.carrier | W₁.compOut e = u ∧ W₂.compIn e = v},
        range (h.seamCircle e) := by
  ext x
  simp only [mem_inter_iff, mem_image, mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq,
    mem_range, exists_prop]
  constructor
  · rintro ⟨⟨w₁, hw₁, rfl⟩, w₂, hw₂, h12⟩
    obtain ⟨y, rfl, rfl⟩ := (h.eq_iff w₁ w₂).1 h12.symm
    obtain ⟨⟨e, z⟩, rfl⟩ := N.bijective_param.2 y
    refine ⟨e, ⟨?_, ?_⟩, z, (h.seamCircle_apply_left e z)⟩
    · rw [← mk_endCircles_inr W₁ e z]
      exact hw₁
    · rw [← mk_endCircles_inl W₂ e z]
      exact hw₂
  · rintro ⟨e, ⟨rfl, rfl⟩, z, rfl⟩
    exact ⟨⟨endCircles W₁ (Sum.inr e) z, mk_endCircles_inr W₁ e z,
      (h.seamCircle_apply_left e z).symm⟩,
      endCircles W₂ (Sum.inl e) z, mk_endCircles_inl W₂ e z, rfl⟩

/-- The images of two different components of the first piece are disjoint. -/
theorem disjoint_image_fibre_left (h : IsGluing W₁ W₂ X j₁ j₂)
    {u u' : ConnectedComponents W₁.carrier} (huu' : u ≠ u') :
    Disjoint (j₁ '' (ConnectedComponents.mk ⁻¹' {u}))
      (j₁ '' (ConnectedComponents.mk ⁻¹' {u'})) := by
  refine (disjoint_image_iff h.injective_left).2 (Set.disjoint_left.2 fun w hw hw' => huu' ?_)
  exact hw.symm.trans hw'

/-- The images of two different components of the second piece are disjoint. -/
theorem disjoint_image_fibre_right (h : IsGluing W₁ W₂ X j₁ j₂)
    {v v' : ConnectedComponents W₂.carrier} (hvv' : v ≠ v') :
    Disjoint (j₂ '' (ConnectedComponents.mk ⁻¹' {v}))
      (j₂ '' (ConnectedComponents.mk ⁻¹' {v'})) := by
  refine (disjoint_image_iff h.injective_right).2 (Set.disjoint_left.2 fun w hw hw' => hvv' ?_)
  exact hw.symm.trans hw'

/-- A component of a gluing is the union of the images of the components of the two pieces
that it contains. -/
theorem fibre_eq (h : IsGluing W₁ W₂ X j₁ j₂) (c : ConnectedComponents X.carrier) :
    (ConnectedComponents.mk ⁻¹' {c} : Set X.carrier) =
      (⋃ u ∈ {u : ConnectedComponents W₁.carrier | h.compMap (Sum.inl u) = c},
        j₁ '' (ConnectedComponents.mk ⁻¹' {u})) ∪
      ⋃ v ∈ {v : ConnectedComponents W₂.carrier | h.compMap (Sum.inr v) = c},
        j₂ '' (ConnectedComponents.mk ⁻¹' {v}) := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iUnion, mem_ofPred_eq, mem_image,
    exists_prop]
  constructor
  · intro hx
    have hx' : x ∈ range j₁ ∪ range j₂ := h.range_union ▸ mem_univ x
    rcases hx' with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact Or.inl ⟨ConnectedComponents.mk w, hx, w, rfl, rfl⟩
    · exact Or.inr ⟨ConnectedComponents.mk w, hx, w, rfl, rfl⟩
  · rintro (⟨u, hu, w, rfl, rfl⟩ | ⟨v, hv, w, rfl, rfl⟩)
    · exact hu
    · exact hv

/-- A component of the first piece is homeomorphic to its image in a gluing, by the restriction
of the map of the gluing. -/
def fibreHomeomorphLeft (h : IsGluing W₁ W₂ X j₁ j₂) (u : ConnectedComponents W₁.carrier) :
    ↥(ConnectedComponents.mk ⁻¹' {u} : Set W₁.carrier) ≃ₜ
      ↥(j₁ '' (ConnectedComponents.mk ⁻¹' {u})) :=
  h.isClosedEmbedding_left.isEmbedding.homeomorphImage _

/-- The homeomorphism of a component of the first piece onto its image is the map of the
gluing. -/
theorem fibreHomeomorphLeft_apply (h : IsGluing W₁ W₂ X j₁ j₂)
    (u : ConnectedComponents W₁.carrier)
    (w : ↥(ConnectedComponents.mk ⁻¹' {u} : Set W₁.carrier)) :
    (h.fibreHomeomorphLeft u w : X.carrier) = j₁ w :=
  rfl

/-- A component of the second piece is homeomorphic to its image in a gluing, by the
restriction of the map of the gluing. -/
def fibreHomeomorphRight (h : IsGluing W₁ W₂ X j₁ j₂) (v : ConnectedComponents W₂.carrier) :
    ↥(ConnectedComponents.mk ⁻¹' {v} : Set W₂.carrier) ≃ₜ
      ↥(j₂ '' (ConnectedComponents.mk ⁻¹' {v})) :=
  h.isClosedEmbedding_right.isEmbedding.homeomorphImage _

/-- The homeomorphism of a component of the second piece onto its image is the map of the
gluing. -/
theorem fibreHomeomorphRight_apply (h : IsGluing W₁ W₂ X j₁ j₂)
    (v : ConnectedComponents W₂.carrier)
    (w : ↥(ConnectedComponents.mk ⁻¹' {v} : Set W₂.carrier)) :
    (h.fibreHomeomorphRight v w : X.carrier) = j₂ w :=
  rfl

/-- The image of a component of the first piece in a gluing has the type of the component. -/
theorem isOfType_image_fibre_left_iff (h : IsGluing W₁ W₂ X j₁ j₂)
    (u : ConnectedComponents W₁.carrier) {g n : ℕ} :
    Surface.IsOfType ↥(j₁ '' (ConnectedComponents.mk ⁻¹' {u})) g n 0 ↔
      Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {u} : Set W₁.carrier) g n 0 :=
  ⟨fun hX => hX.of_homeomorph (h.fibreHomeomorphLeft u).symm,
    fun hW => hW.of_homeomorph (h.fibreHomeomorphLeft u)⟩

/-- The image of a component of the second piece in a gluing has the type of the component. -/
theorem isOfType_image_fibre_right_iff (h : IsGluing W₁ W₂ X j₁ j₂)
    (v : ConnectedComponents W₂.carrier) {g n : ℕ} :
    Surface.IsOfType ↥(j₂ '' (ConnectedComponents.mk ⁻¹' {v})) g n 0 ↔
      Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {v} : Set W₂.carrier) g n 0 :=
  ⟨fun hX => hX.of_homeomorph (h.fibreHomeomorphRight v).symm,
    fun hW => hW.of_homeomorph (h.fibreHomeomorphRight v)⟩

/-- The points of the seam circles have no planar neighbourhood in the image of a component of
the first piece. -/
theorem not_isPlanarAt_seamCircle_left (h : IsGluing W₁ W₂ X j₁ j₂)
    (u : ConnectedComponents W₁.carrier) (x : ↥(j₁ '' (ConnectedComponents.mk ⁻¹' {u})))
    (e : ConnectedComponents N.carrier) (hx : (x : X.carrier) ∈ range (h.seamCircle e)) :
    ¬ Surface.IsPlanarAt x := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨w, hw⟩ := (h.fibreHomeomorphLeft u).surjective x
  have hwz : (w : W₁.carrier) = endCircles W₁ (Sum.inr e) z := by
    refine h.injective_left ?_
    rw [← h.seamCircle_apply_left e z, hz, ← hw]
    rfl
  rw [← hw, Surface.isPlanarAt_homeomorph_iff, W₁.isPlanarAt_fibre_iff, hwz]
  exact W₁.not_isPlanarAt_endCircles _ z

/-- The points of the seam circles have no planar neighbourhood in the image of a component of
the second piece. -/
theorem not_isPlanarAt_seamCircle_right (h : IsGluing W₁ W₂ X j₁ j₂)
    (v : ConnectedComponents W₂.carrier) (x : ↥(j₂ '' (ConnectedComponents.mk ⁻¹' {v})))
    (e : ConnectedComponents N.carrier) (hx : (x : X.carrier) ∈ range (h.seamCircle e)) :
    ¬ Surface.IsPlanarAt x := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨w, hw⟩ := (h.fibreHomeomorphRight v).surjective x
  have hwz : (w : W₂.carrier) = endCircles W₂ (Sum.inl e) z := by
    refine h.injective_right ?_
    rw [← h.seamCircle_apply_right e z, hz, ← hw]
    rfl
  rw [← hw, Surface.isPlanarAt_homeomorph_iff, W₂.isPlanarAt_fibre_iff, hwz]
  exact W₂.not_isPlanarAt_endCircles _ z

end IsGluing

end BordismB
