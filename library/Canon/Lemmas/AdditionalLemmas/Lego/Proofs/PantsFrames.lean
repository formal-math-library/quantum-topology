/-
The rotations of the pair of pants, which bring each boundary circle to the outside.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.PantsChange
import Canon.Lemmas.AdditionalLemmas.Lego.PantsTurns
import Canon.Lemmas.Surface.PantsModel

/-!
# The rotations of the pair of pants

The standard pair of pants has a symmetry of order three which permutes the boundary circles.  So
the turns of seams between the two holes, read after the rotations, describe all three seams.
-/

open scoped Manifold
open Metric Set Surface Surface.Planar Surface.PantsModel FurtherNotions.LegoGraph
open BordismPresentation BordismPresentation.SeamOrientation BordismPresentation.PantsParity
open BordismPresentation.GenusZero BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

/-- A chart of the pair of pants by itself. -/
abbrev IsPantsChart (φ : ℂ → Pants) : Prop :=
  IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles φ

/-- A homeomorphism of the pair of pants, read in the plane. -/
def planeMap (R : Pants ≃ₜ Pants) (z : ℂ) : ℂ :=
  R (lift z)

/-- The homeomorphism is a *symmetry* of the pair of pants: it keeps the orientation and permutes
the lowest points of the circles. -/
structure IsSymmetry (R : Pants ≃ₜ Pants) : Prop where
  /-- Interior points go to interior points. -/
  mem_open_iff : ∀ x, (R x : ℂ) ∈ openHoledDisc 2 pantsHoles ↔ (x : ℂ) ∈ openHoledDisc 2 pantsHoles
  /-- It preserves orientation. -/
  orientation : ∀ z ∈ openHoledDisc 2 pantsHoles, IsOrientationPreservingAt (planeMap R) z
  /-- It permutes the lowest points. -/
  corners : ∃ π : Equiv.Perm (Fin 3), ∀ k, R (lift (corner k)) = lift (corner (π k))

/-- Membership in the closed disc with two holes. -/
theorem mem_carrier_iff {z : ℂ} : z ∈ pants.carrier ↔ z ∈ holedDisc 2 pantsHoles := by
  rw [carrier_eq]

/-- The lowest points lie in the pair of pants. -/
theorem corner_mem (k : Fin 3) : corner k ∈ pants.carrier :=
  (vertices_subset (range_corner ▸ mem_range_self k)).1

variable {R R' : Pants ≃ₜ Pants}

/-- The plane map is continuous. -/
theorem continuousOn_planeMap (R : Pants ≃ₜ Pants) :
    ContinuousOn (planeMap R) (holedDisc 2 pantsHoles) :=
  continuous_subtype_val.comp_continuousOn
    (R.continuous.comp_continuousOn (continuousOn_lift.mono fun _ h => mem_carrier_iff.2 h))

/-- The plane map keeps the closed disc with two holes. -/
theorem mapsTo_planeMap (R : Pants ≃ₜ Pants) :
    MapsTo (planeMap R) (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) :=
  fun _ _ => mem_carrier_iff.1 (R _).2

/-- Plane maps compose. -/
theorem planeMap_planeMap (R R' : Pants ≃ₜ Pants) (z : ℂ) :
    planeMap R (planeMap R' z) = planeMap (R * R') z := by
  rw [planeMap, planeMap, lift_val]
  rfl

/-- The plane map of the identity. -/
theorem planeMap_one {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) : planeMap 1 z = z :=
  val_lift (mem_carrier_iff.2 hz)

/-- The plane map is injective. -/
theorem injOn_planeMap (R : Pants ≃ₜ Pants) : InjOn (planeMap R) (holedDisc 2 pantsHoles) :=
  fun _ hz _ hw h => injOn_lift (mem_carrier_iff.2 hz) (mem_carrier_iff.2 hw)
    (R.injective (Subtype.ext h))

/-- A symmetry keeps the open disc with two holes. -/
theorem IsSymmetry.planeMap_mem_iff (h : IsSymmetry R) {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) :
    planeMap R z ∈ openHoledDisc 2 pantsHoles ↔ z ∈ openHoledDisc 2 pantsHoles := by
  rw [planeMap, h.mem_open_iff, val_lift (mem_carrier_iff.2 hz)]

/-- The identity is a symmetry. -/
theorem isSymmetry_one : IsSymmetry 1 where
  mem_open_iff _ := Iff.rfl
  orientation z hz := (isOrientationPreservingAt_id z).congr
    (Filter.eventually_of_mem ((isOpen_openHoledDisc 2 pantsHoles).mem_nhds hz)
      fun _ hw => (planeMap_one (openHoledDisc_subset 2 pantsHoles hw)).symm)
  corners := ⟨1, fun _ => rfl⟩

/-- Composites of symmetries. -/
theorem IsSymmetry.mul (h : IsSymmetry R) (h' : IsSymmetry R') : IsSymmetry (R * R') where
  mem_open_iff x := (h.mem_open_iff _).trans (h'.mem_open_iff x)
  orientation z hz := by
    have hz' := (h'.planeMap_mem_iff (openHoledDisc_subset 2 pantsHoles hz)).2 hz
    simpa only [Function.comp_def, planeMap_planeMap] using
      (h.orientation _ hz').comp (h'.orientation z hz)
  corners := by
    obtain ⟨π, hπ⟩ := h.corners
    obtain ⟨π', hπ'⟩ := h'.corners
    exact ⟨π * π', fun k => (congrArg R (hπ' k)).trans (hπ _)⟩

/-- Inverses of symmetries. -/
theorem IsSymmetry.inv (h : IsSymmetry R) : IsSymmetry R⁻¹ where
  mem_open_iff x := by
    rw [← h.mem_open_iff]
    exact iff_of_eq (by rw [show R (R⁻¹ x) = x from R.apply_symm_apply x])
  orientation z hz := by
    have hsub := openHoledDisc_subset 2 pantsHoles
    have e : ∀ {w}, w ∈ holedDisc 2 pantsHoles → planeMap R (planeMap R⁻¹ w) = w := fun hw => by
      rw [planeMap_planeMap, mul_inv_cancel, planeMap_one hw]
    have e' : ∀ {w}, w ∈ holedDisc 2 pantsHoles → planeMap R⁻¹ (planeMap R w) = w := fun hw => by
      rw [planeMap_planeMap, inv_mul_cancel, planeMap_one hw]
    have hw := (h.planeMap_mem_iff (mapsTo_planeMap R⁻¹ (hsub hz))).1 ((e (hsub hz)).symm ▸ hz)
    have := IsOrientationPreservingAt.of_comp_right (g := planeMap R⁻¹) (f := planeMap R)
      ((isOrientationPreservingAt_id _).congr (Filter.eventually_of_mem
        ((isOpen_openHoledDisc 2 pantsHoles).mem_nhds hw) fun w hw => (e' (hsub hw)).symm))
      (h.orientation _ hw) (isOpen_openHoledDisc 2 pantsHoles)
      ((continuousOn_planeMap R).mono hsub) ((injOn_planeMap R).mono hsub) hw
    rwa [e (hsub hz)] at this
  corners := by
    obtain ⟨π, hπ⟩ := h.corners
    exact ⟨π.symm, fun k => R.symm_apply_eq.2 (by rw [hπ, π.apply_symm_apply])⟩

/-- **Symmetries are charts.** -/
theorem IsSymmetry.isPantsChart (h : IsSymmetry R) : IsPantsChart (R ∘ lift) := by
  have hsub := openHoledDisc_subset 2 pantsHoles
  have e : RightInvOn (planeMap R⁻¹) (planeMap R) (holedDisc 2 pantsHoles) := fun w hw => by
    rw [planeMap_planeMap, mul_inv_cancel, planeMap_one hw]
  have e' : LeftInvOn (planeMap R⁻¹) (planeMap R) (holedDisc 2 pantsHoles) := fun w hw => by
    rw [planeMap_planeMap, inv_mul_cancel, planeMap_one hw]
  rw [show R ∘ lift = lift ∘ planeMap R from funext fun z => (lift_val _).symm]
  refine (isPieceChart_comp_symmetry isPieceChart_lift (continuousOn_planeMap R)
    ⟨mapsTo_planeMap R, injOn_planeMap R, fun w hw => ⟨_, mapsTo_planeMap R⁻¹ hw, e hw⟩⟩
    ⟨fun z hz => (h.planeMap_mem_iff (hsub hz)).2 hz, (injOn_planeMap R).mono hsub,
      fun w hw => ⟨_, (h.inv.planeMap_mem_iff (hsub hw)).2 hw, e (hsub hw)⟩⟩ h.orientation
    (fun C hC => exists_image_circle (continuousOn_planeMap R) (continuousOn_planeMap R⁻¹)
      (mapsTo_planeMap R) (mapsTo_planeMap R⁻¹) e' e (fun z hz => h.planeMap_mem_iff hz) hC)
    fun v hv => ?_).1
  obtain ⟨π, hπ⟩ := h.corners
  obtain ⟨k, rfl⟩ := range_corner.superset hv
  rw [planeMap, hπ, val_lift (corner_mem _), ← range_corner]
  exact mem_range_self _

/-- **Charts are symmetries.** -/
theorem exists_isSymmetry {φ : ℂ → Pants} (hφ : IsPantsChart φ) :
    ∃ R : Pants ≃ₜ Pants, IsSymmetry R ∧ ∀ z ∈ holedDisc 2 pantsHoles, φ z = R (lift z) := by
  have he : lift '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles := by
    rw [eq_of_isCutComponent hφ.2.2.1, inner_eq]
  obtain ⟨g, g', hc, hc', hm, hm', hl, hr, heq, ho⟩ := exists_chartChange isPieceChart_lift hφ he
  have hsub := openHoledDisc_subset 2 pantsHoles
  have hval : ∀ z ∈ holedDisc 2 pantsHoles, (φ z : ℂ) = g z := fun z hz => by
    rw [← heq hz]
    exact val_lift (mem_carrier_iff.2 (hm hz))
  obtain ⟨-, -, hor, π, hπ⟩ := chart_plane hφ
  have hf : Function.Bijective fun x : Pants => φ x := by
    refine ⟨fun x y h => Subtype.ext (hl.injOn (mem_carrier_iff.1 x.2) (mem_carrier_iff.1 y.2) ?_),
      fun y => ⟨⟨g' y, mem_carrier_iff.2 (hm' (mem_carrier_iff.1 y.2))⟩, Subtype.ext ?_⟩⟩
    · rw [← hval _ (mem_carrier_iff.1 x.2), ← hval _ (mem_carrier_iff.1 y.2)]
      exact congrArg Subtype.val h
    · exact (hval _ (hm' (mem_carrier_iff.1 y.2))).trans (hr (mem_carrier_iff.1 y.2))
  have hfc : Continuous fun x : Pants => φ x :=
    hφ.1.comp_continuous continuous_subtype_val fun x => mem_carrier_iff.1 x.2
  have := eSurface.compactSpace
  let R : Pants ≃ₜ Pants := hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hf)
  have hR : ∀ z ∈ holedDisc 2 pantsHoles, φ z = R (lift z) := fun z hz =>
    congrArg φ (val_lift (mem_carrier_iff.2 hz)).symm
  refine ⟨R, ⟨fun x => ?_, fun z hz => (hor z hz).congr (Filter.eventually_of_mem
    ((isOpen_openHoledDisc 2 pantsHoles).mem_nhds hz) fun w hw => congrArg _ (hR w (hsub hw))),
      π, fun k => Subtype.ext ?_⟩, hR⟩
  · rw [← ho _ (mem_carrier_iff.1 x.2), ← hval _ (mem_carrier_iff.1 x.2)]
    rfl
  · rw [← hR _ (mem_carrier_iff.1 (corner_mem k)), hπ, val_lift (corner_mem _)]

/-- The images of the standard seams. -/
def seamImages (R : Pants ≃ₜ Pants) : Set (Set Pants) :=
  (fun s => R '' (lift '' s)) '' standardSeams

/-- The images under a composite. -/
theorem seamImages_mul (R R' : Pants ≃ₜ Pants) :
    seamImages (R * R') = (fun A => R '' A) '' seamImages R' := by
  rw [seamImages, seamImages, image_image]
  exact image_congr fun s _ => image_comp R R' (lift '' s)

/-- **The rotation of the pair of pants.** -/
theorem exists_rotation : ∃ R : Pants ≃ₜ Pants, IsSymmetry R ∧
    (∀ k, R (lift (corner k)) = lift (corner (k + 1))) ∧ seamImages R = seamImages 1 := by
  obtain ⟨ρ, hc, hb, hbo, ho, h0, h1, h2, v0, v1, v2, hs⟩ := exists_pantsRotation
  let f : Pants → Pants := fun x =>
    ⟨ρ x, mem_carrier_iff.2 (hb.mapsTo (mem_carrier_iff.1 x.2))⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (hb.injOn (mem_carrier_iff.1 x.2) (mem_carrier_iff.1 y.2)
      (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨x, hx, e⟩ := hb.surjOn (mem_carrier_iff.1 y.2)
    exact ⟨⟨x, mem_carrier_iff.2 hx⟩, Subtype.ext e⟩
  have hfc : Continuous f := (hc.comp_continuous continuous_subtype_val
    fun x => mem_carrier_iff.1 x.2).subtype_mk _
  have := eSurface.compactSpace
  let R : Pants ≃ₜ Pants := hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
  have hR : ∀ x, (R x : ℂ) = ρ x := fun x => rfl
  have hk : ∀ k, R (lift (corner k)) = lift (corner (k + 1)) := fun k => Subtype.ext <| by
    rw [hR, val_lift (corner_mem _), val_lift (corner_mem _)]
    fin_cases k
    exacts [v2, v0, v1]
  refine ⟨R, ⟨fun x => ⟨fun hx => ?_, fun hx => hbo.mapsTo hx⟩, fun z hz => (ho z hz).congr
    (Filter.eventually_of_mem ((isOpen_openHoledDisc 2 pantsHoles).mem_nhds hz) fun w hw => ?_),
      Equiv.addRight 1, hk⟩, hk, ?_⟩
  · obtain ⟨w, hw, e⟩ := hbo.surjOn hx
    rwa [← hb.injOn (openHoledDisc_subset 2 pantsHoles hw) (mem_carrier_iff.1 x.2) e]
  · exact (congrArg ρ (val_lift (mem_carrier_iff.2 (openHoledDisc_subset 2 pantsHoles hw)))).symm
  · have e : seamImages R = (fun s => lift '' s) '' ((fun s => ρ '' s) '' standardSeams) := by
      rw [seamImages, image_image]
      refine image_congr fun s hs => ?_
      rw [← image_comp, ← image_comp]
      refine image_congr fun z hz => Subtype.ext ?_
      have hz' := (seams_subset isPantsSeams_standardSeams hs).1 hz
      rw [Function.comp_apply, Function.comp_apply, hR, val_lift hz',
        val_lift (mem_carrier_iff.2 (hb.mapsTo (mem_carrier_iff.1 hz')))]
    rw [e, hs, seamImages]
    exact image_congr fun s _ => (image_id _).symm

/-- **Frames.**  Each circle of the pair of pants is brought to the outside by a symmetry. -/
theorem exists_frames : ∃ R : Fin 3 → Pants ≃ₜ Pants, ∀ k, IsSymmetry (R k) ∧
    (∀ j, R k (lift (corner j)) = lift (corner (j + 1 - k))) ∧ seamImages (R k) = seamImages 1 := by
  obtain ⟨R, hR, hk, hs⟩ := exists_rotation
  refine ⟨![R, 1, R⁻¹], fun k => ?_⟩
  have hk' : ∀ j, R⁻¹ (lift (corner j)) = lift (corner (j - 1)) := fun j =>
    R.symm_apply_eq.2 (by rw [hk, sub_add_cancel])
  fin_cases k
  · exact ⟨hR, fun j => by simpa using hk j, hs⟩
  · exact ⟨isSymmetry_one, fun j => by simp, rfl⟩
  · refine ⟨hR.inv, fun j => (hk' j).trans (congrArg (lift ∘ corner) ?_), ?_⟩
    · fin_cases j <;> rfl
    · have h := seamImages_mul R⁻¹ R
      rw [hs, ← seamImages_mul, inv_mul_cancel, mul_one] at h
      exact h.symm

end AdditionalLemmas.Lego
