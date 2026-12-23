/-
The homeomorphisms of the composite of two defect cobordisms.
-/
import Canon.DefectTQFT.RTDefect.Proofs.LocalModels.RealisedPattern
import Canon.DefectTQFT.RTDefect.Proofs.Value.Laws
import Canon.DefectTQFT.RTDefect.Theory
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.CompositeCongr
import Canon.Lemmas.FieldTheoryResults.RTDefect.EndCollapse
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.GluedSpace
import Canon.Lemmas.FieldTheoryResults.RTDefect.GluingCollars
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.MarkedPieces
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.RealisedEquivalence
import Canon.Lemmas.FieldTheoryResults.RTDefect.SqueezeOrientation

/-!
# The composite of two defect cobordisms, room to room

When the decorated bordism of a defect cobordism is the composite of those of two others and its
manifold a gluing of theirs, a homeomorphism of this manifold fixes the ends, preserves
orientation at a point of every component and carries the two, with rooms at all their ends, to
the composite with rooms at its two: the rooms at the seam go to the cylinder between them.

## Main definitions and results

* `FieldTheoryResults.RTDefect.IsCompositeModel`: the properties.
* `FieldTheoryResults.RTDefect.exists_isCompositeModel`: there is such a homeomorphism.
-/

open Set Function Manifold BordismB BordismPresentation
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect DefectTQFT.Prebordism
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

variable {D : DefectData.{u} 3}

/-- The strata of the first bordism in a composite. -/
theorem labelAt_leftPoint {M N K : DefectObj D} (W : DefectBordism M N) (V : DefectBordism N K)
    (p : W.complex.Space) : (W.comp V).complex.labelAt (leftPoint W V p) = W.complex.labelAt p := by
  have h : Sub (W.complex.map (3 * ·)) (W.comp V).complex :=
    (Sub.union_left _ _).trans (Sub.union_left _ _)
  rw [show leftPoint W V p = h.point (pushPoint (injOn_three _) p) from rfl, h.labelAt_point,
    labelAt_pushPoint]

/-- The strata of the second bordism in a composite. -/
theorem labelAt_rightPoint {M N K : DefectObj D} (W : DefectBordism M N) (V : DefectBordism N K)
    (p : V.complex.Space) :
    (W.comp V).complex.labelAt (rightPoint W V p) = V.complex.labelAt p := by
  have hm := meet_right W.hasEnds V.hasEnds
  have h : Sub (V.complex.map (3 * · + 2)) (W.comp V).complex :=
    Sub.union_right hm.label_eq hm.orient_eq
  rw [show rightPoint W V p = h.point (pushPoint (injOn_three_add_two _) p) from rfl,
    h.labelAt_point, labelAt_pushPoint]

/-- The incoming end of the first bordism in a composite is that of the composite. -/
theorem leftPoint_inMap {M N K : DefectObj D} (W : DefectBordism M N) (V : DefectBordism N K)
    (z : M.complex.Space) :
    leftPoint W V (markedPoint W.injOn_in (image_inMap_mem_faces W) z) =
      markedPoint (W.comp V).injOn_in (image_inMap_mem_faces (W.comp V)) z :=
  markedPoint_markedPoint W.injOn_in (image_inMap_mem_faces W) (injOn_three _)
    (image_left_mem_comp W V) (W.comp V).injOn_in (image_inMap_mem_faces (W.comp V)) z

/-- The outgoing end of the second bordism in a composite is that of the composite. -/
theorem rightPoint_outMap {M N K : DefectObj D} (W : DefectBordism M N) (V : DefectBordism N K)
    (z : K.complex.Space) :
    rightPoint W V (markedPoint V.injOn_out (image_outMap_mem_faces V) z) =
      markedPoint (W.comp V).injOn_out (image_outMap_mem_faces (W.comp V)) z :=
  markedPoint_markedPoint V.injOn_out (image_outMap_mem_faces V) (injOn_three_add_two _)
    (image_right_mem_comp W V) (W.comp V).injOn_out (image_outMap_mem_faces (W.comp V)) z

/-- A map that is, after a squeeze along a collar and an embedding off its end, orientation
preserving on an open set has there a point at which it preserves orientation. -/
theorem exists_preservesAt_of_squeezed {P Q B : ClosedOrientedManifold 2} {P' Q' : ClosedOrientedManifold 2}
    {V : BordismB P Q} {X : BordismB P' Q'} {c : EuclideanHalfSpace 1 × B.carrier → V.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hi : Injective c)
    {j : V.carrier → X.carrier} (hjc : Continuous j)
    (hj : ∀ z, z ∉ c '' {q | q.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j z ∧
        V.orientation.PreservesAt X.orientation j z)
    {h : X.carrier → X.carrier} {w : V.carrier} {O : Set V.carrier} (hO : IsOpen O)
    (hne : O.Nonempty) (hOw : O ⊆ connectedComponent w)
    (hφ : ∀ y ∈ O, (𝓡∂ (2 + 1)).IsInteriorPoint y ∧
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (h ∘ j ∘ collarTwist c (insetProfile 1)) y ∧
        V.orientation.PreservesAt X.orientation (h ∘ j ∘ collarTwist c (insetProfile 1)) y) :
    ∃ y ∈ connectedComponent (j w), (𝓡∂ (2 + 1)).IsInteriorPoint y ∧
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) h y ∧
        X.orientation.PreservesAt X.orientation h y := by
  obtain ⟨y, hyO, h0, h2⟩ := exists_mem_off_levels hc.contMDiff.continuous hi hO hne
  obtain ⟨hyi, hyd, hyp⟩ := hφ y hyO
  obtain ⟨hs, hsp⟩ := preservesAt_collarTwist_insetProfile V.orientation hc hi h0 h2
  have hz : collarTwist c (insetProfile 1) y ∉ c '' {q | q.1.1 0 = 0} := by
    rintro ⟨q, hq, hqz⟩
    have hq' : halfLineCoord q.1 = 0 := hq
    by_cases hy : y ∈ range c
    · obtain ⟨p, rfl⟩ := hy
      rw [collarTwist_apply hi] at hqz
      have hp0 := halfLineCoord_nonneg p.1
      rw [hi hqz, halfLineCoord_map (insetProfile_nonneg hp0)] at hq'
      have h1 : 1 + halfLineCoord p.1 / 2 ≤ insetProfile 1 (halfLineCoord p.1) := le_max_left _ _
      linarith
    · rw [collarTwist_of_notMem_range hy] at hqz
      exact hy ⟨q, hqz⟩
  obtain ⟨hjd, hjp⟩ := hj _ hz
  have hf := hs.comp _ _ hjd
  have hfp : V.orientation.PreservesAt X.orientation (j ∘ collarTwist c (insetProfile 1)) y :=
    hjp.comp hsp (hjd.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  have hd : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) h
      ((j ∘ collarTwist c (insetProfile 1)) y) := by
    refine (MDifferentiableAt.comp _ ?_ (hf.localInverse_mdifferentiableAt (by simp))).congr_of_eventuallyEq
      (f := (h ∘ j ∘ collarTwist c (insetProfile 1)) ∘ hf.localInverse) ?_
    · rwa [hf.localInverse_left_inv hf.localInverse_mem_target]
    · filter_upwards [hf.localInverse_eventuallyEq_right] with z hz
      exact congrArg h hz.symm
  refine ⟨_, ?_, (hf.isInteriorPoint_iff (by simp)).1 hyi, hd,
    hfp.of_comp_right hyp hd (hf.mdifferentiableAt (by simp))⟩
  refine hjc.image_connectedComponent_subset w ⟨_, ?_, rfl⟩
  rw [connectedComponent_eq (hOw hyO)]
  exact collarTwist_mem_connectedComponent hc.contMDiff.continuous hi _ y

/-- Three homeomorphisms one after another. -/
theorem exists_homeomorph_trans {A B C Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace Z] (a : A ≃ₜ B) (b : B ≃ₜ C) (c : C ≃ₜ Z) :
    ∃ h : A ≃ₜ Z, ∀ x, h x = c (b (a x)) :=
  ⟨a.trans (b.trans c), fun _ => rfl⟩

variable {S S' S'' : DefectSurface D} {M : DefectCobordism S S'} {M' : DefectCobordism S' S''}
  {X : DefectCobordism S S''}
  {j₁ : M.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier}
  {j₂ : M'.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier}

/-- The homeomorphisms `h` and `k` of the manifold of a composite: `k` fixes the ends and carries
room to room, `h` is read by the isomorphism `e` of the collared decorated bordisms on the pieces
pushed away from the seam and puts the common surface on the seam. -/
structure IsCompositeModel
    (hj : BordismB.IsGluing M.toExtendedBordismB.toBordismB M'.toExtendedBordismB.toBordismB
      X.toExtendedBordismB.toBordismB j₁ j₂)
    (e : Iso (M.shape.collaredBordism.comp M'.shape.collaredBordism).complex
      X.shape.collaredBordism.complex)
    (h k : X.toExtendedBordismB.toBordismB.carrier ≃ₜ X.toExtendedBordismB.toBordismB.carrier) :
    Prop where
  isOrientedRelEnds : IsOrientedRelEnds k
  apply_inRoom : ∀ q, q.1.1 0 ≤ 1 → k (j₁ (M.toExtendedBordismB.toBordismB.inCollar q)) =
    X.toExtendedBordismB.toBordismB.inCollar q
  apply_outRoom : ∀ q, q.1.1 0 ≤ 1 → k (j₂ (M'.toExtendedBordismB.toBordismB.outCollar q)) =
    X.toExtendedBordismB.toBordismB.outCollar q
  endCollapse_apply : ∀ x, endCollapse _ (k x) = h (endCollapse (gluedRecollar hj) x)
  apply_inEnd : ∀ y, h (X.toExtendedBordismB.toBordismB.inEnd y) =
    X.toExtendedBordismB.toBordismB.inEnd y
  apply_outEnd : ∀ y, h (X.toExtendedBordismB.toBordismB.outEnd y) =
    X.toExtendedBordismB.toBordismB.outEnd y
  apply_left : ∀ p, h (j₁ (collarTwist M.toExtendedBordismB.toBordismB.outCollar (insetProfile 1)
    (collaredSpace M p))) = collaredSpace X (e.toHomeomorph (leftPoint _ _ p))
  apply_right : ∀ p, h (j₂ (collarTwist M'.toExtendedBordismB.toBordismB.inCollar (insetProfile 1)
    (collaredSpace M' p))) = collaredSpace X (e.toHomeomorph (rightPoint _ _ p))
  labelAt_seam_left : ∀ q, q.1.1 0 ≤ 1 → X.shape.collaredBordism.complex.labelAt
    ((collaredSpace X).symm (h (j₁ (M.toExtendedBordismB.toBordismB.outCollar q)))) =
      S'.shape.complex.labelAt ((surfaceSpace S').symm q.2)
  labelAt_seam_right : ∀ q, q.1.1 0 ≤ 1 → X.shape.collaredBordism.complex.labelAt
    ((collaredSpace X).symm (h (j₂ (M'.toExtendedBordismB.toBordismB.inCollar q)))) =
      S'.shape.complex.labelAt ((surfaceSpace S').symm q.2)

/-- **The composite, room to room.** -/
theorem exists_isCompositeModel
    (hj : BordismB.IsGluing M.toExtendedBordismB.toBordismB M'.toExtendedBordismB.toBordismB
      X.toExtendedBordismB.toBordismB j₁ j₂)
    (hX : X.shape.toPrebordism.collared.IsoRelEnds
      (M.shape.toPrebordism.comp M'.shape.toPrebordism).collared) :
    ∃ e h k, IsCompositeModel hj e h k := by
  classical
  obtain ⟨Θ, hΘl, hΘr⟩ := exists_iso_comp (W := M.shape.collaredBordism)
    (V := M'.shape.collaredBordism) (W' := M.shape) (V' := M'.shape) (collarIso M) (collarIso M')
    (DefectBordism.isoRelEnds_collared M.shape).choose_spec.2
    (DefectBordism.isoRelEnds_collared M'.shape).choose_spec.1
  obtain ⟨E, hEi, hEo⟩ :=
    ((DefectBordism.isoRelEnds_collared (M.shape.comp M'.shape)).symm.trans
      (hX.symm.trans (DefectBordism.isoRelEnds_collared X.shape)) :
      (M.shape.comp M'.shape).toPrebordism.IsoRelEnds X.shape.toPrebordism)
  set e := Θ.trans (E.trans (collarIso X).symm)
  have he : ∀ p, collaredSpace X (e.toHomeomorph p) =
      bordismSpace X (E.toHomeomorph (Θ.toHomeomorph p)) := fun p =>
    congrArg (bordismSpace X) ((collarIso X).toHomeomorph.apply_symm_apply _)
  obtain ⟨g, hgl, hgr, hgs₁, hgs₂⟩ := exists_homeomorph_comp_gluing hj
    (W := M.shape.collaredBordism) (V := M'.shape.collaredBordism) (collaredSpace M)
    (collaredSpace M') (surfaceSpace S')
    (fun z => by
      rw [← collaredSpace_outPrism_two]
      exact congrArg _ (Subtype.ext (outPrism_two M.shape z).symm))
    (fun z => by
      rw [← collaredSpace_inPrism_zero]
      exact congrArg _ (Subtype.ext (inPrism_zero M'.shape z).symm))
  obtain ⟨h, hh⟩ := exists_homeomorph_trans g.symm e.toHomeomorph (collaredSpace X)
  have hL : ∀ p, h (j₁ (collarTwist M.toExtendedBordismB.toBordismB.outCollar (insetProfile 1) (collaredSpace M p))) =
      collaredSpace X (e.toHomeomorph (leftPoint _ _ p)) := fun p => by
    rw [← hgl, hh, g.symm_apply_apply]
  have hR : ∀ p, h (j₂ (collarTwist M'.toExtendedBordismB.toBordismB.inCollar (insetProfile 1) (collaredSpace M' p))) =
      collaredSpace X (e.toHomeomorph (rightPoint _ _ p)) := fun p => by
    rw [← hgr, hh, g.symm_apply_apply]
  -- read on the pieces, the map is that of the isomorphism of the decorated bordisms
  have hL' : ∀ z, h (j₁ (collarTwist M.toExtendedBordismB.toBordismB.outCollar (insetProfile 1) (bordismSpace M z))) =
      bordismSpace X (E.toHomeomorph (leftPoint M.shape M'.shape z)) := fun z => by
    obtain ⟨p, rfl⟩ := (collarIso M).toHomeomorph.surjective z
    rw [← hΘl, ← he]
    exact hL p
  have hR' : ∀ z, h (j₂ (collarTwist M'.toExtendedBordismB.toBordismB.inCollar (insetProfile 1) (bordismSpace M' z))) =
      bordismSpace X (E.toHomeomorph (rightPoint M.shape M'.shape z)) := fun z => by
    obtain ⟨p, rfl⟩ := (collarIso M').toHomeomorph.surjective z
    rw [← hΘr, ← he]
    exact hR p
  have hin : ∀ y, h (X.toExtendedBordismB.toBordismB.inEnd y) = X.toExtendedBordismB.toBordismB.inEnd y := fun y => by
    obtain ⟨z, rfl⟩ := (surfaceSpace S).surjective y
    have h1 : j₁ (collarTwist M.toExtendedBordismB.toBordismB.outCollar (insetProfile 1) (bordismSpace M (inPoint M z))) =
        X.toExtendedBordismB.toBordismB.inEnd (surfaceSpace S z) := by
      rw [bordismSpace_inPoint, ← inEnd_gluedRecollar hj]
      exact congrArg j₁ (collarTwist_outCollar_inCollar M.toExtendedBordismB.toBordismB _ _)
    rw [← h1, hL', h1]
    refine (congrArg _ ?_).trans (bordismSpace_inPoint X z)
    exact (congrArg _ (leftPoint_inMap M.shape M'.shape z)).trans
      (iso_markedPoint E hEi _ _ _ _ z)
  have hout : ∀ y, h (X.toExtendedBordismB.toBordismB.outEnd y) = X.toExtendedBordismB.toBordismB.outEnd y := fun y => by
    obtain ⟨z, rfl⟩ := (surfaceSpace S'').surjective y
    have h1 : j₂ (collarTwist M'.toExtendedBordismB.toBordismB.inCollar (insetProfile 1) (bordismSpace M' (outPoint M' z))) =
        X.toExtendedBordismB.toBordismB.outEnd (surfaceSpace S'' z) := by
      rw [bordismSpace_outPoint, ← outEnd_gluedRecollar hj]
      exact congrArg j₂ (collarTwist_inCollar_outCollar M'.toExtendedBordismB.toBordismB _ _)
    rw [← h1, hR', h1]
    refine (congrArg _ ?_).trans (bordismSpace_outPoint X z)
    exact (congrArg _ (rightPoint_outMap M.shape M'.shape z)).trans
      (iso_markedPoint E hEo _ _ _ _ z)
  have hin' : ∀ y, h ((gluedRecollar hj).inEnd y) = X.toExtendedBordismB.toBordismB.inEnd y := fun y => by
    rw [inEnd_gluedRecollar, hin]
  have hout' : ∀ y, h ((gluedRecollar hj).outEnd y) = X.toExtendedBordismB.toBordismB.outEnd y := fun y => by
    rw [outEnd_gluedRecollar, hout]
  obtain ⟨k, hki, hko, hksq, hkc⟩ := exists_homeomorph_rooms (V := gluedRecollar hj) (V' := X.toExtendedBordismB.toBordismB) h
    hin' hout'
  have hm := meet_right M.shape.hasEnds M'.shape.hasEnds
  have ho : ∀ x, ∃ y ∈ connectedComponent x, (𝓡∂ (2 + 1)).IsInteriorPoint y ∧
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) h y ∧
        X.toExtendedBordismB.toBordismB.orientation.PreservesAt X.toExtendedBordismB.toBordismB.orientation h y := fun x => by
    rcases hj.range_union.ge (mem_univ x) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨O, hO, hne, hOw, hOp⟩ := exists_open_preservesAt_of_marked (by simp) M.isRealisation
        X.isRealisation (strictMono_mul_left_of_pos (show 0 < 3 by norm_num))
        ((Sub.union_left _ _).trans (Sub.union_left _ _))
        (image_left_mem_comp M.shape M'.shape) E
        (h ∘ j₁ ∘ collarTwist M.toExtendedBordismB.toBordismB.outCollar (insetProfile 1)) hL' w
      exact exists_preservesAt_of_squeezed M.toExtendedBordismB.toBordismB.isLocalDiffeomorph_outCollar
        M.toExtendedBordismB.toBordismB.injective_outCollar hj.continuous_left
        (fun z hz => ⟨hj.isLocalDiffeomorphAt_left z hz, hj.preservesAt_left z hz⟩) hO hne hOw hOp
    · obtain ⟨O, hO, hne, hOw, hOp⟩ := exists_open_preservesAt_of_marked (by simp) M'.isRealisation
        X.isRealisation strictMono_three_add_two
        (Sub.union_right hm.label_eq hm.orient_eq)
        (image_right_mem_comp M.shape M'.shape) E
        (h ∘ j₂ ∘ collarTwist M'.toExtendedBordismB.toBordismB.inCollar (insetProfile 1)) hR' w
      exact exists_preservesAt_of_squeezed M'.toExtendedBordismB.toBordismB.isLocalDiffeomorph_inCollar
        M'.toExtendedBordismB.toBordismB.injective_inCollar hj.continuous_right
        (fun z hz => ⟨hj.isLocalDiffeomorphAt_right z hz, hj.preservesAt_right z hz⟩) hO hne hOw hOp
  refine ⟨e, h, k,
    { isOrientedRelEnds := ⟨fun y => ?_, fun y => ?_,
        exists_preservesAt_rooms (V := gluedRecollar hj) (V' := X.toExtendedBordismB.toBordismB) h k hin' hout' hki hko hksq ho⟩
      apply_inRoom := hki
      apply_outRoom := hko
      endCollapse_apply := hkc
      apply_inEnd := hin
      apply_outEnd := hout
      apply_left := hL
      apply_right := hR
      labelAt_seam_left := fun q hq => ?_
      labelAt_seam_right := fun q hq => ?_ }⟩
  · rw [← inEnd_gluedRecollar hj]
    exact (hki (halfLineMk 0, y) (by simp [halfLineMk])).trans (inEnd_gluedRecollar hj y).symm
  · rw [← outEnd_gluedRecollar hj]
    exact (hko (halfLineMk 0, y) (by simp [halfLineMk])).trans (outEnd_gluedRecollar hj y).symm
  · rw [hh, Homeomorph.symm_apply_apply, e.labelAt_eq]
    exact hgs₁ q hq
  · rw [hh, Homeomorph.symm_apply_apply, e.labelAt_eq]
    exact hgs₂ q hq

end FieldTheoryResults.RTDefect

end
