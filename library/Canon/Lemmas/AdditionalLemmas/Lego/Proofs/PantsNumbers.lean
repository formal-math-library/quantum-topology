/-
Three integers for the standard seams carried by a symmetry of the pair of pants.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.HalfTwistChart
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PantsFrames

/-!
# The three numbers of turns

A symmetry of the pair of pants carries the standard seams to three arcs.  One of them joins the two
holes and makes a number of turns; after the rotations the same holds for the other two.  The half
twist adds one turn for one of them.

## Main definitions

* `AdditionalLemmas.Lego.frame`: the rotations.
* `AdditionalLemmas.Lego.HasTurns 𝒜 v`: the three numbers of the arcs.

## Main results

* `AdditionalLemmas.Lego.IsSymmetry.hasTurns_mul_halfTurn`: the half twist.
-/

open scoped Manifold
open Metric Set Complex Surface Surface.Planar Surface.PantsModel FurtherNotions.LegoGraph ContinuousLog
open BordismPresentation BordismPresentation.SeamOrientation BordismPresentation.PantsParity

noncomputable section

namespace AdditionalLemmas.Lego

variable {R R' g : Pants ≃ₜ Pants} {n n' : ℤ}

/-- Some image of a standard seam joins the holes. -/
theorem IsSymmetry.exists_isSeamTurn (h : IsSymmetry R) :
    ∃ n, ∃ s ∈ standardSeams, IsSeamTurn (R '' (lift '' s)) n := by
  obtain ⟨π, hπ⟩ := h.corners
  have hs : edge (π.symm 1) ∈ standardSeams := range_edge ▸ mem_range_self _
  have hsub := (seams_subset isPantsSeams_standardSeams hs).1
  have hp : corner (π.symm 0) ∈ edge (π.symm 1) := corner_mem_edge_iff.2 (by simp)
  have hq : corner (π.symm 2) ∈ edge (π.symm 1) := corner_mem_edge_iff.2 (by simp)
  obtain ⟨L, hL, he⟩ : HasLogOn (fun z => ((R (lift z) : ℂ) + 1) / ((R (lift z) : ℂ) - 1))
      (edge (π.symm 1)) := by
    refine hasLogOn_of_isCompact_convex ?_ (convex_segment _ _) ?_ fun z _ =>
      div_ne_zero (ne_centre _).1 (ne_centre _).2
    · rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    · have hc : ContinuousOn (fun z => (R (lift z) : ℂ)) (edge (π.symm 1)) :=
        (continuousOn_planeMap R).mono fun z hz => mem_carrier_iff.1 (hsub hz)
      exact (hc.add continuousOn_const).div (hc.sub continuousOn_const) fun z _ => (ne_centre _).2
  have e0 : R (lift (corner (π.symm 0))) = lift leftPoint := by
    rw [hπ, π.apply_symm_apply]; rfl
  have e2 : R (lift (corner (π.symm 2))) = lift rightPoint := by
    rw [hπ, π.apply_symm_apply]; rfl
  -- the values of the logarithm at the ends
  have hv0 : exp (L (corner (π.symm 0))) = (leftPoint + 1) / (leftPoint - 1) := by
    have := he _ hp
    beta_reduce at this
    rw [← this, e0, val_lift (z := leftPoint) (corner_mem 0)]
  have hv2 : exp (L (corner (π.symm 2))) = (rightPoint + 1) / (rightPoint - 1) := by
    have := he _ hq
    beta_reduce at this
    rw [← this, e2, val_lift (z := rightPoint) (corner_mem 2)]
  have hl := mem_slitPlane_of_mem (.inl rfl) (left_mem_segment ℝ leftPoint rightPoint)
  have hr := mem_slitPlane_of_mem (.inl rfl) (right_mem_segment ℝ leftPoint rightPoint)
  rw [← exp_log (slitPlane_ne_zero hl.1), ← exp_log (slitPlane_ne_zero hl.2), ← exp_sub,
    exp_eq_exp_iff_exists_int] at hv0
  rw [← exp_log (slitPlane_ne_zero hr.1), ← exp_log (slitPlane_ne_zero hr.2), ← exp_sub,
    exp_eq_exp_iff_exists_int] at hv2
  obtain ⟨a, ha⟩ := hv0
  obtain ⟨b, hb⟩ := hv2
  have hsymm : ∀ {z : ℂ} {x}, R (lift z) = x → z ∈ edge (π.symm 1) → (R.symm x : ℂ) = z :=
    fun h hz => by rw [← h, R.symm_apply_apply, val_lift (hsub hz)]
  refine ⟨b - a, _, hs, ⟨_, mem_image_of_mem _ hp, e0⟩,
    ⟨_, mem_image_of_mem _ hq, e2⟩, fun x => L (R.symm x), ?_, ?_, ?_⟩
  · refine hL.comp (continuous_subtype_val.comp R.symm.continuous).continuousOn ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    beta_reduce
    rwa [hsymm rfl hz]
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    beta_reduce
    rw [hsymm rfl hz, ← he z hz, div_mul_cancel₀ _ (ne_centre _).2]
  · beta_reduce
    rw [hsymm e0 hp, hsymm e2 hq, ha, hb]
    have := im_log_ends
    simp only [sub_im, add_im] at this ⊢
    push_cast
    simp
    linarith

/-- Only one of the images joins the holes. -/
theorem IsSymmetry.turn_unique (h : IsSymmetry R) {s s' : Set ℂ} (hs : s ∈ standardSeams)
    (hs' : s' ∈ standardSeams) (hn : IsSeamTurn (R '' (lift '' s)) n)
    (hn' : IsSeamTurn (R '' (lift '' s')) n') : n = n' := by
  obtain ⟨π, hπ⟩ := h.corners
  rw [← range_edge] at hs hs'
  have key : ∀ {i k}, lift (corner k) ∈ R '' (lift '' edge i) → π.symm k ≠ i := by
    rintro i k ⟨_, ⟨z, hz, rfl⟩, e⟩
    rw [← π.apply_symm_apply k, ← hπ] at e
    have hsub := (seams_subset isPantsSeams_standardSeams (range_edge ▸ mem_range_self i)).1
    exact corner_mem_edge_iff.1 (injOn_lift (hsub hz) (corner_mem _) (R.injective e) ▸ hz)
  obtain ⟨i, rfl⟩ := hs
  obtain ⟨j, rfl⟩ := hs'
  have hij : i = j := by
    have h02 : π.symm 0 ≠ π.symm 2 := π.symm.injective.ne (by decide)
    have h1 := key (k := 0) hn.1
    have h2 := key (k := 2) hn.2.1
    have h3 := key (k := 0) hn'.1
    have h4 := key (k := 2) hn'.2.1
    generalize π.symm 0 = a at *
    generalize π.symm 2 = b at *
    omega
  subst hij
  refine IsSeamTurn.unique ?_ hn hn'
  exact ((convex_segment _ _).isPreconnected.image _ (continuousOn_lift.mono
    (seams_subset isPantsSeams_standardSeams (range_edge ▸ mem_range_self i)).1)).image _
      R.continuous.continuousOn

/-- The half twist of the pair of pants. -/
theorem exists_halfTurn : ∃ H : Pants ≃ₜ Pants, IsSymmetry H ∧
    ∀ z ∈ holedDisc 2 pantsHoles, H (lift z) = lift (halfTwist z) := by
  obtain ⟨H, hH, h⟩ := exists_isSymmetry
    (BordismPresentation.ArbitrarySeams.isPieceChart_comp_halfTwist isPieceChart_lift)
  exact ⟨H, hH, fun z hz => (h z hz).symm⟩

/-- The frame which brings the circle `k` to the outside. -/
def frame : Fin 3 → Pants ≃ₜ Pants :=
  exists_frames.choose

/-- Frames are symmetries. -/
theorem isSymmetry_frame (k : Fin 3) : IsSymmetry (frame k) :=
  (exists_frames.choose_spec k).1

/-- Frames rotate the lowest points. -/
theorem frame_corner (k j : Fin 3) : frame k (lift (corner j)) = lift (corner (j + 1 - k)) :=
  (exists_frames.choose_spec k).2.1 j

/-- Frames keep the standard seams. -/
theorem seamImages_frame (k : Fin 3) : seamImages (frame k) = seamImages 1 :=
  (exists_frames.choose_spec k).2.2

/-- The three numbers of turns of a system of arcs.  The number `v k` is read off from the arc which
does not end on the circle `k`. -/
def HasTurns (𝒜 : Set (Set Pants)) (v : Fin 3 → ℤ) : Prop :=
  ∀ k, ∃ A ∈ 𝒜, IsSeamTurn (frame k '' A) (v k)

variable {v v' : Fin 3 → ℤ} {𝒜 : Set (Set Pants)}

/-- The numbers of turns exist. -/
theorem IsSymmetry.exists_hasTurns (h : IsSymmetry R) : ∃ v, HasTurns (seamImages R) v := by
  choose v s hs hv using fun k => ((isSymmetry_frame k).mul h).exists_isSeamTurn
  exact ⟨v, fun k => ⟨_, mem_image_of_mem _ (hs k), by
    rw [← image_comp]
    exact hv k⟩⟩

/-- The numbers of turns are unique. -/
theorem IsSymmetry.hasTurns_unique (h : IsSymmetry R) (hv : HasTurns (seamImages R) v)
    (hv' : HasTurns (seamImages R) v') : v = v' := by
  funext k
  obtain ⟨_, ⟨s, hs, rfl⟩, hn⟩ := hv k
  obtain ⟨_, ⟨s', hs', rfl⟩, hn'⟩ := hv' k
  beta_reduce at hn hn'
  rw [← image_comp] at hn hn'
  exact ((isSymmetry_frame k).mul h).turn_unique hs hs' hn hn'

/-- **The half twist** adds a turn to one of the three numbers. -/
theorem IsSymmetry.hasTurns_mul_halfTurn (h : IsSymmetry R) {H : Pants ≃ₜ Pants} (hH : IsSymmetry H)
    (hHt : ∀ z ∈ holedDisc 2 pantsHoles, H (lift z) = lift (halfTwist z)) {k : Fin 3}
    (hk : R (lift outerPoint) = lift (corner k)) (hv : HasTurns (seamImages R) v) :
    HasTurns (seamImages (R * H)) (v + Pi.single k 1) := by
  obtain ⟨v', hv'⟩ := (h.mul hH).exists_hasTurns
  convert hv'
  funext j
  obtain ⟨_, ⟨s, hs, rfl⟩, hn⟩ := hv j
  obtain ⟨_, ⟨s', hs', rfl⟩, hn'⟩ := hv' j
  have e : frame j '' ((R * H) '' (lift '' s')) =
      ((frame j * R) ∘ lift) '' (halfTwist '' s') := by
    rw [← image_comp, ← image_comp, ← image_comp]
    refine image_congr fun z hz => congrArg (frame j ∘ R) (hHt z ?_)
    exact mem_carrier_iff.1 ((seams_subset isPantsSeams_standardSeams hs').1 hz)
  beta_reduce at hn hn'
  rw [e] at hn'
  rw [← image_comp, ← image_comp] at hn
  rw [eq_add_ite ((isSymmetry_frame j).mul h).isPantsChart hs hs' hn hn', Pi.add_apply]
  congr 1
  have e1 : ((frame j * R) ∘ lift) outerPoint = lift (corner (k + 1 - j)) := by
    rw [← frame_corner, ← hk]
    rfl
  rw [e1, Pi.single_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · subst h
    rw [add_sub_cancel_left]
    rfl
  · have := corner_injective (injOn_lift (corner_mem _) (corner_mem 1) h)
    omega

end AdditionalLemmas.Lego
