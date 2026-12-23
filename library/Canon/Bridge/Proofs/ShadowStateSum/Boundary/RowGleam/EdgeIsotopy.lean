/-
The isotopy of the fibre of an edge that undoes the turn of a picture there.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeSymmetry.Edge
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.CircleTurn
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.PairTurns
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Meet

/-!
# The isotopy of the fibre of an edge

An isotopy of the boundary of the cone at the finger of an edge, ending at the mirrored coordinates
of the other end, read backwards in the coordinates of the picture, is an isotopy of the fibre of
the edge from the halves at one end to those at the other.  On each rim its angle is undone by the
turn of the slot.

## Main definitions

* `Canon.ShadowRow.edgeMove`: the isotopy.

## Main results

* `Canon.ShadowRow.IsCornerPictures.isEdgeIsotopy`: it carries halves to halves.
* `Canon.ShadowRow.IsCornerPictures.edgeMove_rim`: its angle on a rim.
* `Canon.ShadowRow.IsEdgeIsotopy.image_planePair`: it carries the pair of a triangle to the pair.
-/

open Set Function Geometry Geometry.SimplicialComplex
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The point of `F` whose coordinates are those of `y` moved by `H'` at the stage `τ`. -/
def edgeMove (c : E → ℂ × ℝ) (F : Set E) (H' : ℝ → ℂ × ℝ → ℂ × ℝ) (τ : ℝ) (y : E) : E :=
  invFunOn c F (H' τ (c y))

/-- The fingers mirror the halves to the halves. -/
theorem fingerMirror_image_sideHoles {S T : Finset (Fin 4)} (h : ∀ n, n ∈ T ↔ n.rev ∈ S)
    (b : Bool) : fingerMirror '' sideHoles S b = sideHoles T b := by
  have h' : ∀ n, n ∈ S ↔ n.rev ∈ T := fun n => by rw [h, Fin.rev_rev]
  have key : ∀ x : ℂ × ℝ, capCentre (3 / 40 * (fingerMirror x).1.re) (24 + (fingerMirror x).2 / 16) =
      capCentre (3 / 40 * x.1.re) (24 + x.2 / 16) := fun x => by
    simp [fingerMirror, capCentre, capHalf, capMiddle, capShare]
  refine Subset.antisymm ?_ fun x hx => ⟨fingerMirror x, ⟨fingerMirror_mem_slotHoles h hx.1, ?_⟩,
    fingerMirror_fingerMirror x⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨fingerMirror_mem_slotHoles h' hx.1, by rw [key]; simpa [fingerMirror] using hx.2⟩
  · rw [key]; simpa [fingerMirror] using hx.2

variable {K : SimplicialComplex ℝ E} {X : Set E}

/-- An isotopy of an edge carries the pair of a triangle at its start to the pair at its end. -/
theorem IsEdgeIsotopy.image_planePair {A : E → Bool → Set E} {v w : E} {Ψ : ℝ → E → E}
    (h : IsEdgeIsotopy K X A v w Ψ) {t : Finset E} (ht : t ∈ facesAt K X v 3) (hw : w ∈ t) :
    MapsTo (Ψ 1) (planePair K X A v w t) (planePair K X A w v t) := by
  intro y hy
  obtain ⟨⟨hF, ht'⟩, h1, h2⟩ := hy
  obtain ⟨s, hs⟩ := h.halves
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have a := (hs true).subset (mem_image_of_mem _ ⟨hF, h1⟩)
  have b := (hs false).subset (mem_image_of_mem _ ⟨hF, h2⟩)
  refine ⟨⟨Finset.pair_comm v w ▸ a.1, h.keeps t ht hw 1 h01 ⟨hF, ht'⟩⟩, ?_⟩
  cases s
  · exact ⟨a.2, b.2⟩
  · exact ⟨b.2, a.2⟩

variable [Nonempty (Triangle (restrict K X))]
  {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame}
  {A : E → Bool → Set E} {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2}
  {reg : RowBlock ε F → Set E} {face : RowJoint ε F → Set E}
  {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ} {rim : RowBlock ε F → Fin 10 → Set E}
  {angle : RowBlock ε F → Fin 10 → E → Circle}
  {P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)}
  (h : IsCornerPictures K X ε F A ends reg face coord rim angle P)
include h

/-- The fibre of an edge has the coordinates of the boundary less the slots. -/
theorem IsCornerPictures.exists_fibreHomeomorph {ξ : RowBlock ε F} {k : Fin 5}
    (hk : k ∈ blockFingers ε F ξ) {v y : E} (e : fingerKey ε F ξ k = .inr (v, y)) :
    ∃ a : levelFibre K X {v, y} ≃ₜ slotHoles (trueSlots K X ε F ξ k),
      ∀ z, (a z : ℂ × ℝ) = coord ξ k z := by
  rw [← h.face_eq_levelFibre hk e]
  refine (P ξ).exists_faceHomeomorph (h.isCompact_reg ξ) hk (h.face_subset ξ k hk) (fun m hm => ?_)
    (h.slotHoles_subset_image hk e)
  obtain ⟨j, up, hj⟩ := exists_band_of_mem_trueSlots hm
  exact ⟨j, (mem_blockArcSet ε F ξ).2 j.2, up, hj⟩

/-- The moved point is in the fibre and has the moved coordinates. -/
theorem IsCornerPictures.coord_edgeMove {ξ : RowBlock ε F} {k : Fin 5}
    (hk : k ∈ blockFingers ε F ξ) {v y : E} (e : fingerKey ε F ξ k = .inr (v, y))
    {H H' : ℝ → ℂ × ℝ → ℂ × ℝ} {τ : ℝ}
    (hH : IsSlotSymmetry (trueSlots K X ε F ξ k) (H τ) (H' τ)) {z : E}
    (hz : z ∈ levelFibre K X {v, y}) :
    edgeMove (coord ξ k) (levelFibre K X {v, y}) H' τ z ∈ levelFibre K X {v, y} ∧
      coord ξ k (edgeMove (coord ξ k) (levelFibre K X {v, y}) H' τ z) = H' τ (coord ξ k z) := by
  obtain ⟨a, ha⟩ := h.exists_fibreHomeomorph hk e
  refine invFunOn_pos ⟨a.symm ⟨_, hH.symm.mapsTo_holes (ha ⟨z, hz⟩ ▸ (a ⟨z, hz⟩).2)⟩, Subtype.coe_prop _, ?_⟩
  rw [← ha, a.apply_symm_apply]

/-- Moved by the inverse isotopy the coordinates are those of the point. -/
theorem IsCornerPictures.edgeMove_eq {ξ : RowBlock ε F} {k : Fin 5}
    (hk : k ∈ blockFingers ε F ξ) {v y : E} (e : fingerKey ε F ξ k = .inr (v, y))
    {H H' : ℝ → ℂ × ℝ → ℂ × ℝ} {τ : ℝ}
    (hH : IsSlotSymmetry (trueSlots K X ε F ξ k) (H τ) (H' τ)) {z z' : E}
    (hz : z ∈ levelFibre K X {v, y}) (hz' : z' ∈ levelFibre K X {v, y})
    (hc : coord ξ k z' = H' τ (coord ξ k z)) :
    edgeMove (coord ξ k) (levelFibre K X {v, y}) H' τ z = z' := by
  obtain ⟨a, ha⟩ := h.exists_fibreHomeomorph hk e
  obtain ⟨h1, h2⟩ := h.coord_edgeMove hk e hH hz
  exact congrArg Subtype.val (a.injective (a₁ := ⟨_, h1⟩) (a₂ := ⟨z', hz'⟩) (Subtype.ext (by
    rw [ha, ha, h2, hc])))

/-- **On a rim** the moved point stays, and the turn of the slot undoes its angle. -/
theorem IsCornerPictures.edgeMove_rim {ξ : RowBlock ε F} {k : Fin 5}
    (hk : k ∈ blockFingers ε F ξ) {v y : E} (e : fingerKey ε F ξ k = .inr (v, y))
    {H H' : ℝ → ℂ × ℝ → ℂ × ℝ} {τ : ℝ}
    (hH : IsSlotSymmetry (trueSlots K X ε F ξ k) (H τ) (H' τ)) {j : Fin 10}
    (hj : j ∈ blockArcSet ε F ξ) {up : Bool} (hend : ((blockPattern ε F ξ).endAt j up).1 = k)
    {z : E} (hz : z ∈ levelFibre K X {v, y}) (hr : z ∈ rim ξ j) :
    edgeMove (coord ξ k) (levelFibre K X {v, y}) H' τ z ∈ rim ξ j ∧
      angle ξ j (edgeMove (coord ξ k) (levelFibre K X {v, y}) H' τ z) =
        circleTurn (H' τ) ((blockPattern ε F ξ).endAt j up).2 up (angle ξ j z) := by
  obtain ⟨h1, h2⟩ := h.coord_edgeMove hk e hH hz
  set z' := edgeMove (coord ξ k) (levelFibre K X {v, y}) H' τ z
  have hface := h.face_eq_levelFibre hk e
  have hmem : ∀ x ∈ levelFibre K X {v, y}, x ∈ reg ξ ∩ face (blockSide ε F ξ k).1 := fun x hx =>
    ⟨h.face_subset ξ k hk (hface ▸ hx), hface ▸ hx⟩
  set m := ((blockPattern ε F ξ).endAt j up).2 with hm
  have hup : ∀ up', ((blockPattern ε F ξ).endAt j up').1 = k → up' = up := fun up' hu => by
    by_contra hne
    refine (blockPattern ε F ξ).finger_ne j ?_
    cases up <;> cases up' <;> first | exact absurd rfl hne | exact hend.trans hu.symm |
      exact hu.trans hend.symm
  have hslot : ∀ x ∈ levelFibre K X {v, y}, x ∈ rim ξ j →
      coord ξ k x = (slotPoint m (slotFlip up (angle ξ j x : ℂ)), -1) := fun x hx hxr => by
    obtain ⟨up', m', hend', hc⟩ := (P ξ).exists_slot hk hj (hmem x hx).1 hxr (hmem x hx).2
    rw [BlockPattern.arcs_endAt] at hend'
    obtain rfl := hup up' (congrArg Prod.fst hend')
    rwa [show m = m' from congrArg Prod.snd hend']
  have hkeep := (hH.keeps m (by
    have := endAt_mem_trueSlots (K := K) (X := X) hj up
    rw [BlockPattern.arcs_endAt, hend] at this
    exact this)).2
  have hc : coord ξ k z' =
      (slotPoint m (slotFlip up (circleTurn (H' τ) m up (angle ξ j z) : ℂ)), -1) := by
    rw [h2, hslot z hz hr, hkeep.apply_circleTurn]
  have hr' : z' ∈ rim ξ j := (P ξ).mem_rim_of_slotCircle hk hj (up := up) (m := m)
    (by rw [BlockPattern.arcs_endAt]; exact Prod.ext hend rfl) (hmem z' h1)
    (hc ▸ mem_slotCircle_iff.2 ⟨_, (norm_slotFlip _ _).trans (Circle.norm_coe _), rfl⟩)
  refine ⟨hr', Subtype.ext ((Function.Involutive.injective (slotFlip_slotFlip up))
    (slotPoint_injective m (Prod.ext_iff.1 ((hslot z' h1 hr').symm.trans hc)).1))⟩

/-- **The isotopy of an edge** from an isotopy of slot symmetries to the mirror of the other end. -/
theorem IsCornerPictures.isEdgeIsotopy (hK : IsSpineComplex (restrict K X))
    {ξ η : RowBlock ε F} {k l : Fin 5} (hk : k ∈ blockFingers ε F ξ)
    (hl : l ∈ blockFingers ε F η) {v y : E} (e : fingerKey ε F ξ k = .inr (v, y))
    (e' : fingerKey ε F η l = .inr (y, v))
    (hs : blockSide ε F η l = ((blockSide ε F ξ k).1, !(blockSide ε F ξ k).2))
    {H H' : ℝ → ℂ × ℝ → ℂ × ℝ}
    (hH : ∀ τ, IsSlotSymmetry (trueSlots K X ε F ξ k) (H τ) (H' τ))
    (hc' : ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false))
    (h0 : ∀ x ∈ coneBoundaryModel false, H 0 x = x)
    (hend : ∀ z ∈ face (blockSide ε F ξ k).1, H 1 (coord ξ k z) = fingerMirror (coord η l z)) :
    IsEdgeIsotopy K X A v y (edgeMove (coord ξ k) (levelFibre K X {v, y}) H') := by
  obtain ⟨a, ha⟩ := h.exists_fibreHomeomorph hk e
  obtain ⟨a', ha'⟩ := h.exists_fibreHomeomorph hl e'
  have hF : levelFibre K X {y, v} = levelFibre K X {v, y} := by rw [Finset.pair_comm]
  have hin : ∀ {z}, z ∈ levelFibre K X {v, y} → coord ξ k z ∈ coneBoundaryModel false :=
    fun {z} hz => ha ⟨z, hz⟩ ▸ (a ⟨z, hz⟩).2.1
  have hmove := fun τ z (hz : z ∈ levelFibre K X {v, y}) => h.coord_edgeMove hk e (hH τ) hz
  refine ⟨?_, fun τ _ => ⟨fun z hz => (hmove τ z hz).1, fun z hz z' hz' he => ?_, fun z hz => ?_⟩,
    fun z hz => h.edgeMove_eq hk e (hH 0) hz hz ?_, fun t ht hyt τ _ z hz => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let S := Icc (0 : ℝ) 1 ×ˢ levelFibre K X {v, y}
    have hf : Continuous fun p : S => a ⟨(p : ℝ × E).2, p.2.2⟩ :=
      a.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    let g : S → slotHoles (trueSlots K X ε F ξ k) := fun p =>
      ⟨H' (p : ℝ × E).1 (a ⟨(p : ℝ × E).2, p.2.2⟩), (hH _).symm.mapsTo_holes (Subtype.coe_prop _)⟩
    have hg : Continuous g := (hc'.comp_continuous ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_subtype_val.comp hf)) fun p => ⟨mem_univ _, (a ⟨(p : ℝ × E).2, p.2.2⟩).2.1⟩).subtype_mk _
    refine (continuous_subtype_val.comp (a.symm.continuous.comp hg)).congr fun p => ?_
    refine (h.edgeMove_eq hk e (hH _) p.2.2 (Subtype.coe_prop _) ?_).symm
    show coord ξ k (a.symm (g p) : E) = _
    rw [← ha, a.apply_symm_apply, ← ha ⟨_, p.2.2⟩]
  · have e₂ : H' τ (coord ξ k z) = H' τ (coord ξ k z') := by
      rw [← (hmove τ z hz).2, ← (hmove τ z' hz').2]
      exact congrArg (coord ξ k) he
    have e₁ := congrArg (H τ) e₂
    rw [(hH τ).rightInvOn (hin hz), (hH τ).rightInvOn (hin hz')] at e₁
    exact congrArg Subtype.val (a.injective (a₁ := ⟨z, hz⟩) (a₂ := ⟨z', hz'⟩)
      (Subtype.ext (by rw [ha, ha]; exact e₁)))
  · refine ⟨a.symm ⟨H τ (a ⟨z, hz⟩), (hH τ).mapsTo_holes (Subtype.coe_prop _)⟩, Subtype.coe_prop _,
      h.edgeMove_eq hk e (hH τ) (Subtype.coe_prop _) hz ?_⟩
    rw [← ha, a.apply_symm_apply]
    show coord ξ k z = H' τ (H τ (a ⟨z, hz⟩ : ℂ × ℝ))
    rw [(hH τ).leftInvOn (Subtype.coe_prop (a ⟨z, hz⟩)).1, ha]
  · conv_rhs => rw [← h0 _ (hin hz), (hH 0).leftInvOn (hin hz)]
  · -- on the slot circles of the triangle
    have hv : v = blockVertex ε F ξ := fst_eq_blockVertex ε F hk e
    obtain ⟨hzF, hzt⟩ := hz
    have hface : z ∈ face (blockSide ε F ξ k).1 := h.face_eq_levelFibre hk e ▸ hzF
    obtain ⟨j, hjt, hr⟩ := h.exists_rim ξ t ht.1 ht.2.2 z ⟨h.face_subset ξ k hk hface, hzt⟩
    have hj := (mem_blockArcSet ε F ξ).2 j.2
    obtain ⟨up, m, hend', -⟩ := (P ξ).exists_slot hk hj (h.face_subset ξ k hk hface) hr hface
    rw [BlockPattern.arcs_endAt] at hend'
    obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, hiff, -⟩ := h.segment ξ j ⟨t, hv ▸ ht⟩ hjt.symm
    exact ((hiff _).1 (h.edgeMove_rim hk e (hH τ) hj (congrArg Prod.fst hend') hzF hr).1).1.2
  · obtain rfl : v = blockVertex ε F ξ := fst_eq_blockVertex ε F hk e
    obtain rfl : y = blockVertex ε F η := fst_eq_blockVertex ε F hl e'
    obtain ⟨f, hf⟩ := h.halves ξ k hk _ e
    obtain ⟨f', hf'⟩ := h.halves η l hl _ e'
    rw [h.face_edge ξ k hk _ e] at hf hend
    rw [h.face_edge η l hl _ e', hF] at hf'
    refine ⟨xor f f', fun b => ?_⟩
    have hT := mem_trueSlots_rev hK hk hl hs
    have hinj : InjOn (coord η l) (levelFibre K X {blockVertex ε F ξ, blockVertex ε F η}) := by
      intro p hp q hq he
      rw [← hF] at hp hq
      exact congrArg Subtype.val (a'.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩)
        (Subtype.ext (by rw [ha', ha']; exact he)))
    refine hinj.image_eq_image_iff (fun p hp => ?_) inter_subset_left |>.1 ?_
    · obtain ⟨z, hz, rfl⟩ := hp
      exact (hmove 1 z hz.1).1
    rw [hf', show xor (xor b (xor f f')) f' = xor b f by cases b <;> cases f <;> cases f' <;> rfl,
      ← fingerMirror_image_sideHoles hT, ← hf b, image_image, image_image]
    refine image_congr fun z hz => ?_
    obtain ⟨h1, h2⟩ := hmove 1 z hz.1
    have := hend _ h1
    rw [h2, (hH 1).rightInvOn (hin hz.1)] at this
    rw [this, fingerMirror_fingerMirror]

end Canon.ShadowRow

end
