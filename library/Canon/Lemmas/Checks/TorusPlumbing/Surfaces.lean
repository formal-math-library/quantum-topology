/-
The two tori of the plumbing of two trivial disc bundles over the torus.
-/
import Canon.Lemmas.Checks.TorusPlumbing.Homology
import Canon.Lemmas.TopManifold.PlumbingSolution

/-!
# The two tori of the plumbing

The two tori of the plumbing are framed surfaces which meet transversely in one point.

## Main results

* `Checks.TorusPlumbing.isFramedDerivedSurface_firstSlice`,
  `Checks.TorusPlumbing.isFramedDerivedSurface_secondSlice`,
  `Checks.TorusPlumbing.meetOnceTransversely_slices`: the two surfaces.
-/

open Set Metric Topology AlgebraicTopology TopManifold TopManifold.Plumbing

noncomputable section

namespace Checks.TorusPlumbing

/-- A map into the plumbing is an open embedding if it is one into the ambient product. -/
theorem isOpenEmbedding_of_ambient {Y : Type} [TopologicalSpace Y] {f : Y → torusPlumbing}
    (h : IsOpenEmbedding fun y => (f y).1) : IsOpenEmbedding f := by
  refine ⟨IsEmbedding.of_comp (IsEmbedding.subtypeVal.continuous_iff.2 h.continuous)
    continuous_subtype_val h.isEmbedding, ?_⟩
  rw [show range f = Subtype.val ⁻¹' range fun y => (f y).1 by
    ext x
    exact ⟨fun ⟨y, e⟩ => ⟨y, e ▸ rfl⟩, fun ⟨y, e⟩ => ⟨y, Subtype.ext e⟩⟩]
  exact h.isOpen_range.preimage continuous_subtype_val

/-- The first slice is an embedding. -/
theorem isEmbedding_firstSlice : IsEmbedding firstSlice :=
  Function.LeftInverse.isEmbedding (f := firstProj) (fun _ => rfl) firstProj.continuous
    firstSlice.continuous

/-- The second slice is an embedding. -/
theorem isEmbedding_secondSlice : IsEmbedding secondSlice :=
  Function.LeftInverse.isEmbedding (f := secondProj) (fun _ => rfl) secondProj.continuous
    secondSlice.continuous

/-- The first torus is a framed surface. -/
theorem isFramedDerivedSurface_firstSlice : IsFramedDerivedSurface 0 (range firstSlice) := by
  let e : range firstSlice ≃ₜ Torus := isEmbedding_firstSlice.toHomeomorph.symm
  have he : ∀ s, firstSlice (e s) = s.1 := fun s =>
    congrArg Subtype.val (isEmbedding_firstSlice.toHomeomorph.apply_symm_apply s)
  refine ⟨⟨1, Surface.isOfType_of_homeomorph_standard (e.trans Surface.torusHomeomorphStandard)⟩,
    ⟨fun q => ⟨(e q.1, squareCoord q.2), le_max_of_le_right (torusHeight_squareCoord q.2).le⟩, ?_,
      fun s => ?_⟩, fun x => le_top.trans_eq (derivedSeries_zero _).symm⟩
  · exact isOpenEmbedding_of_ambient (e.isOpenEmbedding.prodMap isOpenEmbedding_squareCoord)
  · rw [← he s]
    exact Subtype.ext (Prod.ext rfl ((squareCoord_eq_corner_iff 0).2 ⟨rfl, rfl⟩))

/-- The second torus is a framed surface. -/
theorem isFramedDerivedSurface_secondSlice : IsFramedDerivedSurface 0 (range secondSlice) := by
  let e : range secondSlice ≃ₜ Torus := isEmbedding_secondSlice.toHomeomorph.symm
  have he : ∀ s, secondSlice (e s) = s.1 := fun s =>
    congrArg Subtype.val (isEmbedding_secondSlice.toHomeomorph.apply_symm_apply s)
  refine ⟨⟨1, Surface.isOfType_of_homeomorph_standard (e.trans Surface.torusHomeomorphStandard)⟩,
    ⟨fun q => ⟨(squareCoord q.2, e q.1), le_max_of_le_left (torusHeight_squareCoord q.2).le⟩, ?_,
      fun s => ?_⟩, fun x => le_top.trans_eq (derivedSeries_zero _).symm⟩
  · exact isOpenEmbedding_of_ambient ((Homeomorph.prodComm Torus Torus).isOpenEmbedding.comp
      (e.isOpenEmbedding.prodMap isOpenEmbedding_squareCoord))
  · rw [← he s]
    exact Subtype.ext (Prod.ext ((squareCoord_eq_corner_iff 0).2 ⟨rfl, rfl⟩) rfl)

/-- The coordinates around the meeting point: two along each torus. -/
def meetingCoord (y : EuclideanSpace ℝ (Fin 4)) : torusPlumbing :=
  ⟨(squareCoord (pairCoord y).1, squareCoord (pairCoord y).2),
    le_max_of_le_left (torusHeight_squareCoord _).le⟩

/-- The coordinates around the meeting point fill an open set. -/
theorem isOpenEmbedding_meetingCoord : IsOpenEmbedding meetingCoord :=
  isOpenEmbedding_of_ambient ((isOpenEmbedding_squareCoord.prodMap
    isOpenEmbedding_squareCoord).comp pairCoord.isOpenEmbedding)

/-- The two tori meet transversely in one point. -/
theorem meetOnceTransversely_slices :
    MeetOnceTransversely (range firstSlice) (range secondSlice) := by
  let Φ := (isOpenEmbedding_meetingCoord.toOpenPartialHomeomorph meetingCoord).symm
  have hs : Φ.source = range meetingCoord := by simp [Φ]
  have ht : Φ.target = univ := by simp [Φ]
  have himage : ∀ S : Set torusPlumbing, Φ '' (Φ.source ∩ S) = meetingCoord ⁻¹' S := fun S => by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
      have hx' : meetingCoord (Φ x) = x := Φ.left_inv hx
      show meetingCoord (Φ x) ∈ S
      rwa [hx']
    · intro hy
      exact ⟨meetingCoord y, ⟨hs ▸ ⟨y, rfl⟩, hy⟩, Φ.right_inv (ht ▸ mem_univ y)⟩
  have h1 : range firstSlice = {x : torusPlumbing | x.1.2 = corner} := by
    ext x
    exact ⟨fun ⟨y, e⟩ => e ▸ rfl, fun h => ⟨x.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩⟩
  have h2 : range secondSlice = {x : torusPlumbing | x.1.1 = corner} := by
    ext x
    exact ⟨fun ⟨y, e⟩ => e ▸ rfl, fun h => ⟨x.1.2, Subtype.ext (Prod.ext h.symm rfl)⟩⟩
  refine ⟨firstSlice corner, ?_, Φ, hs ▸ ⟨0, Subtype.ext (Prod.ext
    ((squareCoord_eq_corner_iff _).2 ⟨rfl, rfl⟩) ((squareCoord_eq_corner_iff _).2 ⟨rfl, rfl⟩))⟩,
    ?_, ?_⟩
  · rw [h1, h2]
    ext x
    exact ⟨fun h => Subtype.ext (Prod.ext h.2 h.1), fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  · rw [himage, ht, univ_inter, h1]
    ext y
    exact squareCoord_eq_corner_iff _
  · rw [himage, ht, univ_inter, h2]
    ext y
    exact squareCoord_eq_corner_iff _

end Checks.TorusPlumbing

end
