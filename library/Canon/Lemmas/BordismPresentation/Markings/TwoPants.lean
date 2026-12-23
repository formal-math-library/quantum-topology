/-
Two standard pairs of pants side by side, and their markings.
-/
import Canon.Surface.Marking
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Surface.PantsMarkingClasses
import Canon.Lemmas.Surface.EncirclingSeams
import Canon.Lemmas.Surface.PantsType
import Canon.Lemmas.Surface.TypeCompact

/-!
# Two pairs of pants

The disjoint union of two standard pairs of pants is an e-surface with two places of moves.  A
choice of seams in each pair gives a marking without curves; for the standard seams and for those
around both holes the class of the marking remembers the choice in each pair, so a change inside
one piece changes one choice.

## Main results

* `BordismPresentation.TwoPants.marking`: the markings.
* `BordismPresentation.TwoPants.toClass_marking_ne`: their classes differ.
-/

open scoped Manifold ContDiff
open Metric Set Topology

noncomputable section

namespace BordismPresentation.TwoPants

open Surface Surface.PantsModel Surface.Planar

section Sum

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- The component of a point of the left summand lies there. -/
theorem connectedComponentIn_inl {F : Set (A ⊕ B)} {x : A} (hx : Sum.inl x ∈ F) :
    connectedComponentIn F (Sum.inl x) =
      Sum.inl '' connectedComponentIn (Sum.inl ⁻¹' F) x := by
  have hm : x ∈ Sum.inl ⁻¹' F := hx
  have hC : connectedComponentIn F (Sum.inl x) ⊆ range Sum.inl :=
    isPreconnected_connectedComponentIn.subset_isClopen
      ⟨isClosed_range_inl, isOpen_range_inl⟩
      ⟨_, mem_connectedComponentIn hx, mem_range_self x⟩
  refine subset_antisymm ?_ ((isPreconnected_connectedComponentIn.image _
    continuous_inl.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hm))
      (image_subset_iff.2 (connectedComponentIn_subset _ _)))
  rw [← image_preimage_eq_of_subset hC]
  refine image_mono (IsPreconnected.subset_connectedComponentIn ?_
    (mem_connectedComponentIn hx) (preimage_mono (connectedComponentIn_subset _ _)))
  rw [← (IsEmbedding.inl : IsEmbedding (Sum.inl : A → A ⊕ B)).isInducing.isPreconnected_image,
    image_preimage_eq_of_subset hC]
  exact isPreconnected_connectedComponentIn

/-- The component of a point of the right summand lies there. -/
theorem connectedComponentIn_inr {F : Set (A ⊕ B)} {x : B} (hx : Sum.inr x ∈ F) :
    connectedComponentIn F (Sum.inr x) =
      Sum.inr '' connectedComponentIn (Sum.inr ⁻¹' F) x := by
  have hm : x ∈ Sum.inr ⁻¹' F := hx
  have hC : connectedComponentIn F (Sum.inr x) ⊆ range Sum.inr :=
    isPreconnected_connectedComponentIn.subset_isClopen
      ⟨isClosed_range_inr, isOpen_range_inr⟩
      ⟨_, mem_connectedComponentIn hx, mem_range_self x⟩
  refine subset_antisymm ?_ ((isPreconnected_connectedComponentIn.image _
    continuous_inr.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hm))
      (image_subset_iff.2 (connectedComponentIn_subset _ _)))
  rw [← image_preimage_eq_of_subset hC]
  refine image_mono (IsPreconnected.subset_connectedComponentIn ?_
    (mem_connectedComponentIn hx) (preimage_mono (connectedComponentIn_subset _ _)))
  rw [← (IsEmbedding.inr : IsEmbedding (Sum.inr : B → A ⊕ B)).isInducing.isPreconnected_image,
    image_preimage_eq_of_subset hC]
  exact isPreconnected_connectedComponentIn

end Sum

/-- Two pairs of pants side by side. -/
abbrev Pair : Type := Pants ⊕ Pants

/-- The two inclusions: `false` is left, `true` is right. -/
def side : Bool → Pants → Pair
  | false => Sum.inl
  | true => Sum.inr

theorem isOpenEmbedding_side (b : Bool) : IsOpenEmbedding (side b) := by
  cases b
  exacts [IsOpenEmbedding.inl, IsOpenEmbedding.inr]

theorem isClopen_range_side (b : Bool) : IsClopen (range (side b)) := by
  cases b
  exacts [⟨isClosed_range_inl, isOpen_range_inl⟩, ⟨isClosed_range_inr, isOpen_range_inr⟩]

theorem exists_side (x : Pair) : ∃ b p, side b p = x := by
  rcases x with p | p
  exacts [⟨false, p, rfl⟩, ⟨true, p, rfl⟩]

theorem side_eq_side_iff {b c : Bool} {p q : Pants} : side b p = side c q ↔ b = c ∧ p = q := by
  cases b <;> cases c <;> simp [side]

theorem mem_boundary_side {b : Bool} {p : Pants} :
    side b p ∈ (𝓡∂ 2).boundary Pair ↔ p ∈ (𝓡∂ 2).boundary Pants := by
  rw [ModelWithCorners.boundary_disjointUnion]
  cases b <;> simp [side]

theorem connectedComponentIn_side {F : Set Pair} {b : Bool} {p : Pants} (hp : side b p ∈ F) :
    connectedComponentIn F (side b p) =
      side b '' connectedComponentIn (side b ⁻¹' F) p := by
  cases b
  exacts [connectedComponentIn_inl hp, connectedComponentIn_inr hp]

/-- The two pairs of pants with their marked points. -/
def eSurface : ESurface (𝓡∂ 2) Pair where
  orientation := PantsModel.eSurface.orientation.sum PantsModel.eSurface.orientation
  finrank_eq_two := finrank_euclideanSpace_fin
  t2Space := inferInstance
  compactSpace := by
    have := PantsModel.eSurface.compactSpace
    infer_instance
  markedPoints := side false '' PantsModel.eSurface.markedPoints ∪
    side true '' PantsModel.eSurface.markedPoints
  markedPoints_subset := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;>
      exact mem_boundary_side.2 (PantsModel.eSurface.markedPoints_subset hp)
  existsUnique_markedPoint x hx := by
    obtain ⟨b, p, rfl⟩ := exists_side x
    have hpre : side b ⁻¹' (𝓡∂ 2).boundary Pair = (𝓡∂ 2).boundary Pants :=
      ext fun q => mem_boundary_side
    rw [connectedComponentIn_side hx, hpre]
    obtain ⟨q, ⟨hq, hqC⟩, huniq⟩ :=
      PantsModel.eSurface.existsUnique_markedPoint p (mem_boundary_side.1 hx)
    refine ⟨side b q, ⟨?_, mem_image_of_mem _ hqC⟩, ?_⟩
    · cases b
      exacts [Or.inl (mem_image_of_mem _ hq), Or.inr (mem_image_of_mem _ hq)]
    · rintro _ ⟨hy, r, hr, rfl⟩
      congr 1
      refine huniq r ⟨?_, hr⟩
      rcases hy with ⟨t, ht, e⟩ | ⟨t, ht, e⟩ <;> exact (side_eq_side_iff.1 e).2 ▸ ht

theorem side_mem_markedPoints {b : Bool} {p : Pants} (hp : p ∈ PantsModel.eSurface.markedPoints) :
    side b p ∈ eSurface.markedPoints := by
  cases b
  exacts [Or.inl (mem_image_of_mem _ hp), Or.inr (mem_image_of_mem _ hp)]

/-- The chart of the plane onto one of the two. -/
def chart (b : Bool) : ℂ → Pair := side b ∘ lift

/-- The interior of one of the two. -/
def piece (b : Bool) : Set Pair := side b '' (lift '' pants.inner)

theorem disjoint_piece : Disjoint (piece false) (piece true) := by
  rw [disjoint_left]
  rintro _ ⟨p, -, rfl⟩ ⟨q, -, e⟩
  exact Bool.noConfusion (side_eq_side_iff.1 e).1

theorem preimage_region (b : Bool) :
    side b ⁻¹' ((𝓡∂ 2).boundary Pair ∪ ⋃₀ ∅)ᶜ = ((𝓡∂ 2).boundary Pants ∪ ⋃₀ ∅)ᶜ := by
  ext p
  simp [mem_boundary_side]

theorem component_side {b : Bool} {p : Pants}
    (hp : side b p ∈ ((𝓡∂ 2).boundary Pair ∪ ⋃₀ ∅)ᶜ) :
    connectedComponentIn ((𝓡∂ 2).boundary Pair ∪ ⋃₀ ∅)ᶜ (side b p) = piece b := by
  rw [connectedComponentIn_side hp, preimage_region]
  refine congrArg _ (eq_of_isCutComponent ⟨p, ?_, rfl⟩)
  rwa [← preimage_region b]

theorem isCutComponent_piece (b : Bool) : IsCutComponent (𝓡∂ 2) ∅ (piece b) := by
  obtain ⟨p, hp, -⟩ := isCutComponent_lift
  exact ⟨side b p, by rwa [← mem_preimage, preimage_region],
    (component_side (by rwa [← mem_preimage, preimage_region])).symm⟩

/-- There are no other pieces. -/
theorem exists_eq_piece {U : Set Pair} (hU : IsCutComponent (𝓡∂ 2) ∅ U) :
    ∃ b, U = piece b := by
  obtain ⟨x, hx, rfl⟩ := hU
  obtain ⟨b, p, rfl⟩ := exists_side x
  exact ⟨b, component_side hx⟩

theorem isOfType_piece (b : Bool) : IsOfType (piece b) 0 0 3 :=
  isOfType_pantsInterior.of_homeomorph ((isOpenEmbedding_side b).isEmbedding.homeomorphImage _)

theorem preservesOrientationAt_chart (b : Bool) {z : ℂ} (hz : z ∈ pants.inner) :
    PreservesOrientationAt eSurface.orientation (chart b) z := by
  obtain ⟨A, hA, h⟩ := preservesOrientationAt_lift hz
  cases b <;> refine ⟨A, hA, ?_⟩
  · show IsOrientationPreservingAt
      (fun w => A.symm (extChartAt (𝓡∂ 2) (Sum.inl (lift z) : Pair) (Sum.inl (lift w)))) z
    simpa only [extChartAt_inl_apply] using h
  · show IsOrientationPreservingAt
      (fun w => A.symm (extChartAt (𝓡∂ 2) (Sum.inr (lift z) : Pair) (Sum.inr (lift w)))) z
    simpa only [extChartAt_inr_apply] using h

theorem chart_image (b : Bool) (s : Set ℂ) : chart b '' s = side b '' (lift '' s) :=
  image_comp _ _ _

theorem isPieceChart_chart (b : Bool) :
    IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles (chart b) := by
  obtain ⟨h1, h2, -, -, h5, h6⟩ := isPieceChart_lift
  refine ⟨(isOpenEmbedding_side b).continuous.comp_continuousOn h1,
    fun z hz w hw e => h2 hz hw ((isOpenEmbedding_side b).injective e), ?_,
    fun z hz => preservesOrientationAt_chart b (inner_eq ▸ hz), fun C hC => ⟨?_, ?_⟩, ?_⟩
  · rw [chart_image, ← inner_eq]
    exact isCutComponent_piece b
  · exact fun z hz w hw e => (h5 C hC).1 hz hw ((isOpenEmbedding_side b).injective e)
  · obtain ⟨p, hp, he⟩ := (h5 C hC).2.resolve_left (notMem_empty _)
    refine Or.inr ⟨side b p, mem_boundary_side.2 hp, ?_⟩
    rw [connectedComponentIn_side (mem_boundary_side.2 hp), chart_image, he]
    exact congrArg (fun F => side b '' connectedComponentIn F p)
      (ext fun q => mem_boundary_side.symm)
  · exact fun z hz => Or.inr (side_mem_markedPoints ((h6 hz).resolve_left (notMem_empty _)))

/-- The seams: standard for `false`, around both holes for `true`. -/
def seamsOf : Bool → Set (Set ℂ)
  | false => standardSeams
  | true => encirclingSeams

theorem isPantsSeams_seamsOf (t : Bool) : IsPantsSeams (seamsOf t) := by
  cases t
  exacts [isPantsSeams_standardSeams, isPantsSeams_encirclingSeams]

/-- The seams `seamsOf t` laid into one of the two. -/
def seamsAt (b t : Bool) : Set (Set Pair) := (fun s => chart b '' s) '' seamsOf t

theorem seam_meets_piece {b t : Bool} {A : Set Pair} (hA : A ∈ seamsAt b t) :
    (A ∩ piece b).Nonempty := by
  obtain ⟨s, hs, rfl⟩ := hA
  obtain ⟨z, hz, hzi⟩ := (seams_subset (isPantsSeams_seamsOf t) hs).2
  exact ⟨chart b z, mem_image_of_mem _ hz, mem_image_of_mem _ (mem_image_of_mem _ hzi)⟩

theorem subset_range_of_mem_seamsAt {b t : Bool} {A : Set Pair} (hA : A ∈ seamsAt b t) :
    A ⊆ range (side b) := by
  obtain ⟨s, -, rfl⟩ := hA
  show chart b '' s ⊆ _
  rw [chart_image]
  exact image_subset_range _ _

/-- The marking with seams of the kinds `t` on the left and `u` on the right. -/
def marking (t u : Bool) : Marking eSurface where
  curves := ∅
  points := ∅
  seams := seamsAt false t ∪ seamsAt true u
  finite_curves := finite_empty
  isSimpleClosedCurve := by simp
  pairwise_disjoint := pairwise_empty _
  disjoint_boundary := by simp
  points_subset := empty_subset _
  existsUnique_point := by simp
  exists_pants x hx := by
    obtain ⟨b, p, rfl⟩ := exists_side x
    have hp : side b p ∈ piece b :=
      component_side hx ▸ mem_connectedComponentIn hx
    refine ⟨chart b, seamsOf (bif b then u else t), isPieceChart_chart b,
      by rwa [chart_image, ← inner_eq], isPantsSeams_seamsOf _, ?_⟩
    rw [chart_image, ← inner_eq]
    refine subset_antisymm ?_ fun A hA =>
      ⟨by cases b; exacts [Or.inl hA, Or.inr hA], seam_meets_piece hA⟩
    rintro A ⟨hA, y, hyA, q, -, rfl⟩
    rcases hA with hA | hA <;>
      (obtain ⟨r, e⟩ := subset_range_of_mem_seamsAt hA hyA
       obtain ⟨rfl, -⟩ := side_eq_side_iff.1 e
       exact hA)
  seam_meets := by
    rintro A (hA | hA)
    all_goals
      obtain ⟨y, hyA, hy⟩ := seam_meets_piece hA
      obtain ⟨z, hz, e⟩ := isCutComponent_piece _
      exact ⟨y, hyA, connectedComponentIn_subset _ _ (e ▸ hy)⟩

/-- A homeomorphism fixing the boundary keeps each of the two. -/
theorem mapsTo_range_side (k : Homeomorph.fixing ((𝓡∂ 2).boundary Pair)) (b : Bool) :
    MapsTo (k : Pair ≃ₜ Pair) (range (side b)) (range (side b)) := by
  have := isOfType_pantsSurface.connectedSpace
  obtain ⟨p, hp⟩ : ((𝓡∂ 2).boundary Pants).Nonempty :=
    ⟨lift outerPoint, PantsModel.eSurface.markedPoints_subset
      ((isPieceChart_lift.2.2.2.2.2 (mem_insert _ _)).resolve_left (notMem_empty _))⟩
  rw [mapsTo_iff_image_subset]
  refine ((isPreconnected_range (isOpenEmbedding_side b).continuous).image _
    (k : Pair ≃ₜ Pair).continuous.continuousOn).subset_isClopen (isClopen_range_side b)
      ⟨side b p, ⟨side b p, mem_range_self p, k.2 _ (mem_boundary_side.2 hp)⟩, mem_range_self p⟩

/-- Standard seams and seams around both holes are not carried onto each other by a
homeomorphism which fixes the boundary. -/
theorem image_seamsAt_ne (k : Homeomorph.fixing ((𝓡∂ 2).boundary Pair)) (b : Bool) :
    (fun A => (k : Pair ≃ₜ Pair) '' A) '' seamsAt b false ≠ seamsAt b true := by
  intro e
  have hm : ∀ p, ∃ q, side b q = (k : Pair ≃ₜ Pair) (side b p) := fun p =>
    mapsTo_range_side k b (mem_range_self p)
  choose f hf using hm
  have hfc : Continuous f := (isOpenEmbedding_side b).continuous_iff.2 (by
    simpa only [Function.comp_def, hf] using
      (k : Pair ≃ₜ Pair).continuous.comp (isOpenEmbedding_side b).continuous)
  obtain ⟨hinj, hb⟩ := injOn_vertices isPieceChart_lift
  have hfix : ∀ z ∈ vertices 2 pantsHoles, f (lift z) = lift z := fun z hz =>
    (isOpenEmbedding_side b).injective ((hf _).trans (k.2 _ (mem_boundary_side.2 (hb hz))))
  refine image_standardSeams_ne_encirclingSeams (χ := f ∘ lift)
    (hfc.comp_continuousOn isPieceChart_lift.1) (fun z hz w hw h => hinj hz hw ?_)
      (fun z hz => ?_) ?_
  · simpa [hfix z hz, hfix w hw] using h
  · rw [Function.comp_apply, hfix z hz]
    exact (isPieceChart_lift.2.2.2.2.2 hz).resolve_left (notMem_empty _)
  · refine (image_injective.2 (isOpenEmbedding_side b).injective).image_injective ?_
    refine Eq.trans ?_ (e.trans ?_)
    · rw [seamsAt, seamsOf, image_image, image_image]
      refine image_congr fun s _ => ?_
      rw [image_image, image_image]
      exact image_congr fun z _ => hf _
    · rw [seamsAt, seamsOf, image_image]
      exact image_congr fun s _ => chart_image b s

/-- Two homeomorphisms with the same images give one carrying a family of sets onto the other. -/
theorem image_inv_mul_image {g g' : Homeomorph.fixing ((𝓡∂ 2).boundary Pair)}
    {R R' : Set (Set Pair)}
    (hg : (fun A => (g : Pair ≃ₜ Pair) '' A) '' R = (fun A => (g' : Pair ≃ₜ Pair) '' A) '' R') :
    (fun A => ((g'⁻¹ * g : Homeomorph.fixing ((𝓡∂ 2).boundary Pair)) : Pair ≃ₜ Pair) '' A) ''
      R = R' := by
  refine (image_congr fun A _ => image_comp (g' : Pair ≃ₜ Pair).symm (g : Pair ≃ₜ Pair) A).trans ?_
  rw [← image_image (fun A => (g' : Pair ≃ₜ Pair).symm '' A), hg, image_image]
  simp [image_image]

/-- The seams of a marking of the class of `marking t u` in one of the two. -/
theorem exists_seams_eq {M : Marking eSurface} {t u : Bool}
    (h : M.toClass = (marking t u).toClass) :
    M.curves = ∅ ∧ ∃ k : Homeomorph.fixing ((𝓡∂ 2).boundary Pair), ∀ b,
      {A ∈ M.seams | A ⊆ range (side b)} =
        (fun A => (k : Pair ≃ₜ Pair) '' A) '' seamsAt b (bif b then u else t) := by
  obtain ⟨k, -, hc, -, hs⟩ := Quotient.exact h.symm
  refine ⟨hc.trans (image_empty _), k, fun b => subset_antisymm ?_ ?_⟩
  · rintro A ⟨hA, hAb⟩
    rw [hs] at hA
    obtain ⟨B, hB | hB, rfl⟩ := hA
    all_goals
      obtain ⟨y, hy, -⟩ := seam_meets_piece hB
      obtain ⟨q, hq⟩ := mapsTo_range_side k _ (subset_range_of_mem_seamsAt hB hy)
      obtain ⟨r, hr⟩ := hAb (mem_image_of_mem _ hy)
      obtain ⟨rfl, -⟩ := side_eq_side_iff.1 (hr.trans hq.symm)
      exact mem_image_of_mem _ hB
  · rintro _ ⟨B, hB, rfl⟩
    refine ⟨hs ▸ mem_image_of_mem _ (by cases b; exacts [Or.inl hB, Or.inr hB]), ?_⟩
    exact ((mapsTo_range_side k b).mono_left (subset_range_of_mem_seamsAt hB)).image_subset

/-- The classes of the markings remember the seams in each pair of pants. -/
theorem toClass_marking_ne {t u t' u' : Bool} (h : t ≠ t' ∨ u ≠ u') :
    (marking t u).toClass ≠ (marking t' u').toClass := by
  intro e
  obtain ⟨-, k, hk⟩ := exists_seams_eq (M := marking t' u') e.symm
  obtain ⟨-, k', hk'⟩ := exists_seams_eq (M := marking t' u') rfl
  have key : ∀ b, (bif b then u else t) = (bif b then u' else t') := fun b => by
    have e := (hk b).symm.trans (hk' b)
    revert e
    generalize (bif b then u else t) = x, (bif b then u' else t') = y
    cases x <;> cases y <;> intro e
    · rfl
    · exact (image_seamsAt_ne (k'⁻¹ * k) b (image_inv_mul_image e)).elim
    · exact (image_seamsAt_ne (k⁻¹ * k') b (image_inv_mul_image e.symm)).elim
    · rfl
  rcases h with h | h
  exacts [h (key false), h (key true)]

end BordismPresentation.TwoPants
