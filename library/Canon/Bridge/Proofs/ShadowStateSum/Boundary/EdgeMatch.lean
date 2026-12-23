import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeMatch.Chart
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeMatch.Disc

/-!
# Matching the coordinates at the two ends of an edge

A homeomorphism of the boundary of a cone that keeps two or three slot discs is, up to the common
reflection of the slots, the end of an isotopy from the identity that keeps these discs at every
time, as `UsedPicture.exists_turn` takes it.

Route: off the open discs the boundary is an annulus or a pair of pants, where `HoleIsotopy`
gives the isotopy; in each disc the trace on the circle is extended by cones and the Alexander
trick.

## Main definitions

* `Canon.CraneYetter.IsSlotSymmetry`: a homeomorphism of the boundary keeping some slots.

## Main results

* `Canon.CraneYetter.exists_slotIsotopy`: the isotopy.
-/

open Set Metric Function
open scoped unitInterval
open BordismPresentation.GenusZero (holePoint holeCentre nodeRadius)

noncomputable section

namespace Canon.CraneYetter

/-- `g` and `g'` are inverse homeomorphisms of the boundary of the cone keeping the slots in
`S`. -/
structure IsSlotSymmetry (S : Finset (Fin 4)) (g g' : ℂ × ℝ → ℂ × ℝ) : Prop where
  mapsTo : MapsTo g (coneBoundaryModel false) (coneBoundaryModel false)
  mapsTo_inv : MapsTo g' (coneBoundaryModel false) (coneBoundaryModel false)
  leftInvOn : LeftInvOn g' g (coneBoundaryModel false)
  rightInvOn : LeftInvOn g g' (coneBoundaryModel false)
  continuousOn : ContinuousOn g (coneBoundaryModel false)
  continuousOn_inv : ContinuousOn g' (coneBoundaryModel false)
  keeps : ∀ m ∈ S, KeepsSlot g m ∧ KeepsSlot g' m

variable {S : Finset (Fin 4)} {g g' : ℂ × ℝ → ℂ × ℝ} {m : Fin 4} {x : ℂ × ℝ}

theorem IsSlotSymmetry.symm (h : IsSlotSymmetry S g g') : IsSlotSymmetry S g' g :=
  ⟨h.mapsTo_inv, h.mapsTo, h.rightInvOn, h.leftInvOn, h.continuousOn_inv, h.continuousOn,
    fun m hm => (h.keeps m hm).symm⟩

/-- Following the reflection, a symmetry stays one. -/
theorem IsSlotSymmetry.comp_coneFlip (h : IsSlotSymmetry S g g') :
    IsSlotSymmetry S (g ∘ coneFlip) (coneFlip ∘ g') := by
  have hf : MapsTo coneFlip (coneBoundaryModel false) (coneBoundaryModel false) :=
    fun _ hx => coneFlip_mem hx
  refine ⟨h.mapsTo.comp hf, hf.comp h.mapsTo_inv, fun x hx => ?_, fun x hx => ?_,
    h.continuousOn.comp continuousOn_coneFlip hf,
    continuousOn_coneFlip.comp h.continuousOn_inv h.mapsTo_inv, fun m hm => ⟨?_, ?_⟩⟩
  · simp [h.leftInvOn (hf hx), coneFlip_coneFlip hx]
  · simp [coneFlip_coneFlip (h.mapsTo_inv hx), h.rightInvOn hx]
  · intro e he
    obtain ⟨e₁, h1, h2, h3⟩ := keepsSlot_coneFlip m e he
    obtain ⟨e₂, h4, h5, h6⟩ := (h.keeps m hm).1 e₁ h1
    exact ⟨e₂, h4, fun h7 => h5 (h2 h7), by rw [comp_apply, h3, h6]⟩
  · intro e he
    obtain ⟨e₁, h1, h2, h3⟩ := (h.keeps m hm).2 e he
    obtain ⟨e₂, h4, h5, h6⟩ := keepsSlot_coneFlip m e₁ h1
    exact ⟨e₂, h4, fun h7 => h5 (h2 h7), by rw [comp_apply, h3, h6]⟩

/-- The identity is a symmetry. -/
theorem isSlotSymmetry_id (S : Finset (Fin 4)) : IsSlotSymmetry S id id :=
  ⟨mapsTo_id _, mapsTo_id _, fun _ _ => rfl, fun _ _ => rfl, continuousOn_id, continuousOn_id,
    fun _ _ => ⟨fun e he => ⟨e, he, id, rfl⟩, fun e he => ⟨e, he, id, rfl⟩⟩⟩

theorem isSlotSymmetry_coneFlip (S : Finset (Fin 4)) : IsSlotSymmetry S coneFlip coneFlip :=
  (isSlotSymmetry_id S).comp_coneFlip

/-- The coordinate in the disc of a slot. -/
def slotCoord (m : Fin 4) (x : ℂ × ℝ) : ℂ := (75 / 4 : ℝ) • (x.1 - slotPoint m 0)

theorem slotCoord_slotPoint (m : Fin 4) (e : ℂ) : slotCoord m (slotPoint m e, -1) = e := by
  rw [slotCoord, slotPoint_eq, add_sub_cancel_left, smul_smul,
    show (75 / 4 : ℝ) * (4 / 75) = 1 by norm_num, one_smul]

theorem slotPoint_slotCoord (hx : x ∈ slotDisc m) :
    (slotPoint m (slotCoord m x), (-1 : ℝ)) = x := by
  obtain ⟨e, -, rfl⟩ := mem_slotDisc_iff.1 hx
  rw [slotCoord_slotPoint]

theorem norm_slotCoord_le (hx : x ∈ slotDisc m) : ‖slotCoord m x‖ ≤ 1 := by
  obtain ⟨e, he, rfl⟩ := mem_slotDisc_iff.1 hx
  rwa [slotCoord_slotPoint]

theorem continuous_slotCoord (m : Fin 4) : Continuous (slotCoord m) := by
  unfold slotCoord
  fun_prop

theorem continuous_slotPoint (m : Fin 4) : Continuous fun e => (slotPoint m e, (-1 : ℝ)) := by
  have h : (slotPoint m) = fun e => slotPoint m 0 + (4 / 75 : ℝ) • e := funext (slotPoint_eq m)
  rw [h]
  fun_prop

theorem mem_slotCircle_iff :
    x ∈ slotCircle m ↔ ∃ e : ℂ, ‖e‖ = 1 ∧ x = (slotPoint m e, -1) := by
  constructor
  · intro hx
    refine ⟨slotCoord m x, ?_, (slotPoint_slotCoord ⟨hx.1, hx.2.le⟩).symm⟩
    rw [slotCoord, norm_smul, hx.2]
    norm_num
  · rintro ⟨e, he, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [slotPoint_eq, add_sub_cancel_left, norm_smul, he]
    norm_num

theorem slotCircle_subset (m : Fin 4) : slotCircle m ⊆ slotDisc m := fun _ hx => ⟨hx.1, hx.2.le⟩

theorem slotDisc_mem_cone (hx : x ∈ slotDisc m) : x ∈ coneBoundaryModel false :=
  (slotDisc_subset m hx).1

theorem slotCircle_subset_holes (m : Fin 4) : slotCircle m ⊆ slotHoles S := fun x hx =>
  ⟨slotDisc_mem_cone (slotCircle_subset m hx), fun n _ hn => by
    have hmn := eq_of_mem_slotDisc (slotCircle_subset m hx) (slotOpenDisc_subset n hn)
    subst hmn
    exact absurd hn.2 hx.2.not_lt⟩

/-- A point of the holes in a disc is on its circle. -/
theorem mem_slotCircle_of_mem_holes (hm : m ∈ S) (hx : x ∈ slotHoles S) (hd : x ∈ slotDisc m) :
    x ∈ slotCircle m :=
  ⟨hd.1, hd.2.antisymm (not_lt.1 fun h => hx.2 m hm ⟨hd.1, h⟩)⟩

theorem IsSlotSymmetry.mapsTo_slotDisc (h : IsSlotSymmetry S g g') (hm : m ∈ S) :
    MapsTo g (slotDisc m) (slotDisc m) ∧ MapsTo g (slotCircle m) (slotCircle m) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_slotDisc_iff.1 hx
    obtain ⟨e', h1, -, h3⟩ := (h.keeps m hm).1 e he
    exact mem_slotDisc_iff.2 ⟨e', h1, h3⟩
  · obtain ⟨e, he, rfl⟩ := mem_slotCircle_iff.1 hx
    obtain ⟨e', -, h2, h3⟩ := (h.keeps m hm).1 e he.le
    exact mem_slotCircle_iff.2 ⟨e', h2 he, h3⟩

theorem IsSlotSymmetry.mapsTo_holes (h : IsSlotSymmetry S g g') :
    MapsTo g (slotHoles S) (slotHoles S) := fun x hx => ⟨h.mapsTo hx.1, fun m hm hn => by
  have h1 := (h.symm.mapsTo_slotDisc hm).1 (slotOpenDisc_subset m hn)
  rw [h.leftInvOn hx.1] at h1
  exact hn.2.ne ((h.mapsTo_slotDisc hm).2 (mem_slotCircle_of_mem_holes hm hx h1)).2⟩

/-- The restriction off the open discs. -/
def IsSlotSymmetry.holesHomeo (h : IsSlotSymmetry S g g') : slotHoles S ≃ₜ slotHoles S where
  toFun := h.mapsTo_holes.restrict g _ _
  invFun := h.symm.mapsTo_holes.restrict g' _ _
  left_inv x := Subtype.ext (h.leftInvOn x.2.1)
  right_inv x := Subtype.ext (h.rightInvOn x.2.1)
  continuous_toFun := (h.continuousOn.mono fun _ hx => hx.1).mapsToRestrict _
  continuous_invFun := (h.continuousOn_inv.mono fun _ hx => hx.1).mapsToRestrict _

@[simp]
theorem IsSlotSymmetry.coe_holesHomeo (h : IsSlotSymmetry S g g') (x : slotHoles S) :
    (h.holesHomeo x : ℂ × ℝ) = g x := rfl

/-- In one disc: an isotopy of the circle to the trace of a symmetry extends over the disc. -/
theorem IsSlotSymmetry.exists_disc_family (h : IsSlotSymmetry S g g') (hm : m ∈ S)
    (ψ : I → slotHoles S ≃ₜ slotHoles S) (hψ : Continuous fun p : I × slotHoles S => ψ p.1 p.2)
    (h0 : ψ 0 = Homeomorph.refl _) (h1 : ψ 1 = h.holesHomeo)
    (hcirc : ∀ t (x : slotHoles S), (ψ t x : ℂ × ℝ) ∈ slotCircle m ↔ (x : ℂ × ℝ) ∈ slotCircle m) :
    ∃ D : I × slotDisc m → slotDisc m, Continuous D ∧ (∀ x, D (0, x) = x) ∧
      (∀ x, (D (1, x) : ℂ × ℝ) = g x) ∧ (∀ t, Bijective fun x => D (t, x)) ∧
      ∀ t (x : slotDisc m) (hx : (x : ℂ × ℝ) ∈ slotHoles S),
        (D (t, x) : ℂ × ℝ) = ψ t ⟨x, hx⟩ := by
  let pt : sphere (0 : ℂ) 1 → slotHoles S := fun u => ⟨(slotPoint m u, -1),
    slotCircle_subset_holes m (mem_slotCircle_iff.2 ⟨u, mem_sphere_zero_iff_norm.1 u.2, rfl⟩)⟩
  have hptc : Continuous pt := ((continuous_slotPoint m).comp continuous_subtype_val).subtype_mk _
  have hpt : ∀ u, (pt u : ℂ × ℝ) ∈ slotCircle m := fun u =>
    mem_slotCircle_iff.2 ⟨u, mem_sphere_zero_iff_norm.1 u.2, rfl⟩
  have hcoord : ∀ x : ℂ × ℝ, x ∈ slotCircle m → slotCoord m x ∈ sphere (0 : ℂ) 1 := fun x hx => by
    obtain ⟨e, he, rfl⟩ := mem_slotCircle_iff.1 hx
    rw [slotCoord_slotPoint, mem_sphere_zero_iff_norm, he]
  have hcc : Continuous (slotCoord m) := by
    unfold slotCoord
    fun_prop
  let Φ : I × sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun p =>
    ⟨slotCoord m (ψ p.1 (pt p.2)), hcoord _ ((hcirc _ _).2 (hpt _))⟩
  have hΦ : ∀ t u, pt (Φ (t, u)) = ψ t (pt u) := fun t u =>
    Subtype.ext (slotPoint_slotCoord (slotCircle_subset m ((hcirc _ _).2 (hpt _))))
  have hinj : Injective pt := fun u v huv =>
    Subtype.ext (slotPoint_injective m (Prod.ext_iff.1 (Subtype.ext_iff.1 huv)).1)
  have hbij : ∀ t, Bijective fun u => Φ (t, u) := fun t => by
    refine ⟨fun u v huv => hinj ((ψ t).injective ?_), fun v => ?_⟩
    · simp only [← hΦ, huv]
    · have hv : ((ψ t).symm (pt v) : ℂ × ℝ) ∈ slotCircle m :=
        (hcirc t _).1 (by rw [(ψ t).apply_symm_apply]; exact hpt v)
      refine ⟨⟨slotCoord m ((ψ t).symm (pt v) : ℂ × ℝ), hcoord _ hv⟩, hinj ?_⟩
      rw [hΦ, ← (ψ t).eq_symm_apply]
      exact Subtype.ext (slotPoint_slotCoord (slotCircle_subset m hv))
  have hd : ∀ e : closedBall (0 : ℂ) 1, (slotPoint m e, (-1 : ℝ)) ∈ slotDisc m := fun e =>
    mem_slotDisc_iff.2 ⟨e, mem_closedBall_zero_iff.1 e.2, rfl⟩
  let φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    { toFun := fun e => ⟨slotCoord m (g (slotPoint m e, -1)),
        mem_closedBall_zero_iff.2 (norm_slotCoord_le ((h.mapsTo_slotDisc hm).1 (hd e)))⟩
      invFun := fun e => ⟨slotCoord m (g' (slotPoint m e, -1)),
        mem_closedBall_zero_iff.2 (norm_slotCoord_le ((h.symm.mapsTo_slotDisc hm).1 (hd e)))⟩
      left_inv := fun e => Subtype.ext <| by
        dsimp only
        rw [slotPoint_slotCoord ((h.mapsTo_slotDisc hm).1 (hd e)),
          h.leftInvOn (slotDisc_mem_cone (hd e)), slotCoord_slotPoint]
      right_inv := fun e => Subtype.ext <| by
        dsimp only
        rw [slotPoint_slotCoord ((h.symm.mapsTo_slotDisc hm).1 (hd e)),
          h.rightInvOn (slotDisc_mem_cone (hd e)), slotCoord_slotPoint]
      continuous_toFun := (hcc.comp (h.continuousOn.comp_continuous
        ((continuous_slotPoint m).comp continuous_subtype_val)
        fun e => slotDisc_mem_cone (hd e))).subtype_mk _
      continuous_invFun := (hcc.comp (h.continuousOn_inv.comp_continuous
        ((continuous_slotPoint m).comp continuous_subtype_val)
        fun e => slotDisc_mem_cone (hd e))).subtype_mk _ }
  obtain ⟨F, hF0, hF1, hFb, hFs⟩ := φ.exists_isotopy_of_sphere_family (Φ := Φ)
    ((hcc.comp (continuous_subtype_val.comp
      (hψ.comp (continuous_fst.prodMk (hptc.comp continuous_snd))))).subtype_mk _)
    (fun u => Subtype.ext (by simp [Φ, h0, pt, slotCoord_slotPoint])) hbij
    (fun u => by simp [Φ, φ, h1, pt])
  let q : slotDisc m → closedBall (0 : ℂ) 1 := fun x =>
    ⟨slotCoord m x, mem_closedBall_zero_iff.2 (norm_slotCoord_le x.2)⟩
  let r : closedBall (0 : ℂ) 1 → slotDisc m := fun e => ⟨(slotPoint m e, -1), hd e⟩
  have hrq : ∀ x, r (q x) = x := fun x => Subtype.ext (slotPoint_slotCoord x.2)
  have hqr : ∀ e, q (r e) = e := fun e => Subtype.ext (slotCoord_slotPoint m e)
  have hq : Continuous q := (hcc.comp continuous_subtype_val).subtype_mk _
  have hrc : Continuous r :=
    ((continuous_slotPoint m).comp continuous_subtype_val).subtype_mk _
  refine ⟨fun p => r (F (p.1, q p.2)),
    hrc.comp (F.continuous.comp (continuous_fst.prodMk (hq.comp continuous_snd))),
    fun x => by simp [hF0, hrq], fun x => ?_, fun t => ?_, fun t x hx => ?_⟩
  · show (slotPoint m (F (1, q x) : ℂ), (-1 : ℝ)) = g x
    rw [hF1]
    show (slotPoint m (slotCoord m (g (slotPoint m (slotCoord m x), -1))), (-1 : ℝ)) = g x
    rw [slotPoint_slotCoord x.2, slotPoint_slotCoord ((h.mapsTo_slotDisc hm).1 x.2)]
  · exact (Bijective.comp ⟨LeftInverse.injective (g := q) hqr, RightInverse.surjective hrq⟩
      (hFb t)).comp ⟨LeftInverse.injective (g := r) hrq, RightInverse.surjective hqr⟩
  · have hc := mem_slotCircle_of_mem_holes hm hx x.2
    have := hFs t ⟨slotCoord m x, hcoord _ hc⟩
    have hp : pt ⟨slotCoord m x, hcoord _ hc⟩ = ⟨x, hx⟩ :=
      Subtype.ext (slotPoint_slotCoord x.2)
    show (slotPoint m (F (t, q x) : ℂ), (-1 : ℝ)) = _
    rw [show (F (t, q x) : ℂ) = (Φ (t, ⟨slotCoord m x, hcoord _ hc⟩) : ℂ) from this]
    exact (congrArg Subtype.val (hΦ t _)).trans (by rw [hp])

/-- A map that carries the disc of a slot and its circle into themselves keeps the slot. -/
theorem keepsSlot_of_mapsTo {f : ℂ × ℝ → ℂ × ℝ} (hd : MapsTo f (slotDisc m) (slotDisc m))
    (hc : MapsTo f (slotCircle m) (slotCircle m)) : KeepsSlot f m := by
  intro e he
  have h1 := hd (mem_slotDisc_iff.2 ⟨e, he, rfl⟩)
  refine ⟨slotCoord m (f (slotPoint m e, -1)), norm_slotCoord_le h1, fun he1 => ?_,
    (slotPoint_slotCoord h1).symm⟩
  obtain ⟨e', he', hx⟩ := mem_slotCircle_iff.1 (hc (mem_slotCircle_iff.2 ⟨e, he1, rfl⟩))
  rw [hx, slotCoord_slotPoint, he']

/-- A family of bijections of the boundary over the unit interval, run over all times. -/
theorem exists_symmetries_of_family (K : I → coneBoundaryModel false → coneBoundaryModel false)
    (hK : Continuous fun p : I × coneBoundaryModel false => K p.1 p.2)
    (hb : ∀ t, Bijective (K t))
    (hkeep : ∀ m ∈ S, ∀ t (x : coneBoundaryModel false),
      ((K t x : ℂ × ℝ) ∈ slotDisc m ↔ (x : ℂ × ℝ) ∈ slotDisc m) ∧
      ((K t x : ℂ × ℝ) ∈ slotCircle m ↔ (x : ℂ × ℝ) ∈ slotCircle m)) :
    ∃ H H' : ℝ → ℂ × ℝ → ℂ × ℝ, (∀ t, IsSlotSymmetry S (H t) (H' t)) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      ∀ t (x : coneBoundaryModel false), H t x = K (projIcc 0 1 zero_le_one t) x := by
  classical
  let E : I × coneBoundaryModel false ≃ I × coneBoundaryModel false :=
    Equiv.prodShear (Equiv.refl I) fun t => Equiv.ofBijective _ (hb t)
  have : CompactSpace (coneBoundaryModel false) :=
    isCompact_iff_compactSpace.1 isCompact_coneBoundaryModel_false
  have hE : Continuous E.symm := Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := E) (continuous_fst.prodMk hK)
  let L : I → coneBoundaryModel false → coneBoundaryModel false := fun t x => (E.symm (t, x)).2
  have hl : ∀ t x, L t (K t x) = x := fun t x => congrArg Prod.snd (E.symm_apply_apply (t, x))
  have hr : ∀ t x, K t (L t x) = x := fun t x => by
    obtain ⟨y, rfl⟩ := (hb t).2 x
    rw [hl]
  let ext : (I → coneBoundaryModel false → coneBoundaryModel false) → ℝ → ℂ × ℝ → ℂ × ℝ :=
    fun F t x => if hx : x ∈ coneBoundaryModel false then F (projIcc 0 1 zero_le_one t) ⟨x, hx⟩
      else x
  have hext : ∀ F t (x : coneBoundaryModel false),
      ext F t x = F (projIcc 0 1 zero_le_one t) x := fun F t x => dif_pos x.2
  have hjoint : ∀ F, (Continuous fun p : I × coneBoundaryModel false => F p.1 p.2) →
      ContinuousOn (fun p : ℝ × ℂ × ℝ => ext F p.1 p.2) (univ ×ˢ coneBoundaryModel false) := by
    intro F hF
    rw [continuousOn_iff_continuous_domRestrict]
    let r : ↥((univ : Set ℝ) ×ˢ coneBoundaryModel false) → I × coneBoundaryModel false :=
      fun p => (projIcc 0 1 zero_le_one p.1.1, ⟨p.1.2, p.2.2⟩)
    have hr : Continuous r :=
      ((continuous_projIcc (h := zero_le_one)).comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact ((continuous_subtype_val.comp hF).comp hr).congr fun p => (hext F p.1.1 (r p).2).symm
  have hc := hjoint K hK
  have hc' := hjoint L (continuous_snd.comp hE)
  have hone : ∀ F, ContinuousOn (fun p : ℝ × ℂ × ℝ => ext F p.1 p.2)
      (univ ×ˢ coneBoundaryModel false) →
      ∀ t, ContinuousOn (ext F t) (coneBoundaryModel false) := fun F hF t =>
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨trivial, hx⟩
  refine ⟨ext K, ext L, fun t => ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    hone K hc t, hone L hc' t, fun m hm => ⟨keepsSlot_of_mapsTo (fun x hx => ?_) (fun x hx => ?_),
      keepsSlot_of_mapsTo (fun x hx => ?_) (fun x hx => ?_)⟩⟩, hc, hc', fun t x => hext K t x⟩
  · rw [hext K t ⟨x, hx⟩]; exact Subtype.coe_prop _
  · rw [hext L t ⟨x, hx⟩]; exact Subtype.coe_prop _
  · rw [hext K t ⟨x, hx⟩, hext L, hl]
  · rw [hext L t ⟨x, hx⟩, hext K, hr]
  · rw [hext K t ⟨x, slotDisc_mem_cone hx⟩]
    exact (hkeep m hm _ _).1.2 hx
  · rw [hext K t ⟨x, slotDisc_mem_cone (slotCircle_subset m hx)⟩]
    exact (hkeep m hm _ _).2.2 hx
  · rw [hext L t ⟨x, slotDisc_mem_cone hx⟩, ← (hkeep m hm _ _).1, hr]
    exact hx
  · rw [hext L t ⟨x, slotDisc_mem_cone (slotCircle_subset m hx)⟩, ← (hkeep m hm _ _).2, hr]
    exact hx

/-- Families on the closed discs and off the open ones that agree on the circles glue. -/
theorem exists_glued_family (ψ : I → slotHoles S → slotHoles S)
    (hψ : Continuous fun p : I × slotHoles S => ψ p.1 p.2)
    (D : ∀ m : S, I × slotDisc m → slotDisc m) (hD : ∀ m, Continuous (D m))
    (hDψ : ∀ (m : S) t (x : slotDisc m) (hx : (x : ℂ × ℝ) ∈ slotHoles S),
      (D m (t, x) : ℂ × ℝ) = ψ t ⟨x, hx⟩) :
    ∃ K : I → coneBoundaryModel false → coneBoundaryModel false,
      (Continuous fun p : I × coneBoundaryModel false => K p.1 p.2) ∧
      (∀ t (x : coneBoundaryModel false) (m : S) (hx : (x : ℂ × ℝ) ∈ slotDisc m),
        (K t x : ℂ × ℝ) = D m (t, ⟨x, hx⟩)) ∧
      ∀ t (x : coneBoundaryModel false) (hx : (x : ℂ × ℝ) ∈ slotHoles S),
        (K t x : ℂ × ℝ) = ψ t ⟨x, hx⟩ := by
  classical
  let f : I × coneBoundaryModel false → ℂ × ℝ := fun p =>
    if hd : ∃ m : S, (p.2 : ℂ × ℝ) ∈ slotDisc m then D hd.choose (p.1, ⟨p.2, hd.choose_spec⟩)
    else ψ p.1 ⟨p.2, p.2.2, fun m hm hn => hd ⟨⟨m, hm⟩, slotOpenDisc_subset m hn⟩⟩
  have hfd : ∀ p (m : S) (hx : (p.2 : ℂ × ℝ) ∈ slotDisc m), f p = D m (p.1, ⟨p.2, hx⟩) := by
    intro p m hx
    have hd : ∃ m : S, (p.2 : ℂ × ℝ) ∈ slotDisc m := ⟨m, hx⟩
    obtain rfl : hd.choose = m := Subtype.ext (eq_of_mem_slotDisc hd.choose_spec hx)
    exact dif_pos hd
  have hfh : ∀ p (hx : (p.2 : ℂ × ℝ) ∈ slotHoles S), f p = ψ p.1 ⟨p.2, hx⟩ := by
    intro p hx
    by_cases hd : ∃ m : S, (p.2 : ℂ × ℝ) ∈ slotDisc m
    · obtain ⟨m, hm⟩ := hd
      rw [hfd p m hm]
      exact hDψ m p.1 ⟨p.2, hm⟩ hx
    · exact dif_neg hd
  have hmem : ∀ p, f p ∈ coneBoundaryModel false := fun p => by
    by_cases hd : ∃ m : S, (p.2 : ℂ × ℝ) ∈ slotDisc m
    · obtain ⟨m, hm⟩ := hd
      rw [hfd p m hm]
      exact slotDisc_mem_cone (D m _).2
    · rw [hfh p ⟨p.2.2, fun m hm hn => hd ⟨⟨m, hm⟩, slotOpenDisc_subset m hn⟩⟩]
      exact (ψ _ _).2.1
  have hf : Continuous f := by
    let P : Option S → Set (I × coneBoundaryModel false) := fun o => o.elim
      {p | (p.2 : ℂ × ℝ) ∈ slotHoles S} fun m => {p | (p.2 : ℂ × ℝ) ∈ slotDisc m}
    have hv : Continuous fun p : I × coneBoundaryModel false => (p.2 : ℂ × ℝ) :=
      continuous_subtype_val.comp continuous_snd
    refine (locallyFinite_of_finite P).continuous ?_ ?_ ?_
    · refine eq_univ_iff_forall.2 fun p => mem_iUnion.2 ?_
      by_cases hd : ∃ m : S, (p.2 : ℂ × ℝ) ∈ slotDisc m
      · obtain ⟨m, hm⟩ := hd
        exact ⟨some m, hm⟩
      · exact ⟨none, p.2.2, fun m hm hn => hd ⟨⟨m, hm⟩, slotOpenDisc_subset m hn⟩⟩
    · rintro (_ | m)
      · exact (isCompact_slotHoles S).isClosed.preimage hv
      · exact IsClosed.preimage hv ((isClosed_eq continuous_snd continuous_const).inter
          (isClosed_le (continuous_fst.sub continuous_const).norm continuous_const))
    · rintro (_ | m) <;> rw [continuousOn_iff_continuous_domRestrict]
      · let r : P none → I × slotHoles S := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
        have hr : Continuous r :=
          (continuous_fst.comp continuous_subtype_val).prodMk
            ((hv.comp continuous_subtype_val).subtype_mk _)
        exact ((continuous_subtype_val.comp hψ).comp hr).congr fun p => (hfh p.1 p.2).symm
      · let r : P (some m) → I × slotDisc m := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
        have hr : Continuous r :=
          (continuous_fst.comp continuous_subtype_val).prodMk
            ((hv.comp continuous_subtype_val).subtype_mk _)
        exact ((continuous_subtype_val.comp (hD m)).comp hr).congr fun p => (hfd p.1 m p.2).symm
  exact ⟨fun t x => ⟨f (t, x), hmem _⟩, hf.subtype_mk _, fun t x m hx => hfd (t, x) m hx,
    fun t x hx => hfh (t, x) hx⟩

/-- An isotopy off the open discs to a symmetry extends to the whole boundary. -/
theorem IsSlotSymmetry.exists_extension (h : IsSlotSymmetry S g g')
    (ψ : I → slotHoles S ≃ₜ slotHoles S) (hψ : Continuous fun p : I × slotHoles S => ψ p.1 p.2)
    (h0 : ψ 0 = Homeomorph.refl _) (h1 : ψ 1 = h.holesHomeo)
    (hcirc : ∀ m ∈ S, ∀ t (x : slotHoles S),
      (ψ t x : ℂ × ℝ) ∈ slotCircle m ↔ (x : ℂ × ℝ) ∈ slotCircle m) :
    ∃ H H' : ℝ → ℂ × ℝ → ℂ × ℝ, (∀ t, IsSlotSymmetry S (H t) (H' t)) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      (∀ x ∈ coneBoundaryModel false, H 0 x = x) ∧ EqOn (H 1) g (coneBoundaryModel false) := by
  choose D hDc hD0 hD1 hDb hDψ using fun m : S => h.exists_disc_family m.2 ψ hψ h0 h1 (hcirc m m.2)
  obtain ⟨K, hKc, hKd, hKh⟩ := exists_glued_family (fun t => ψ t) hψ D hDc hDψ
  have hcover : ∀ x : coneBoundaryModel false,
      (∃ m : S, (x : ℂ × ℝ) ∈ slotDisc m) ∨ (x : ℂ × ℝ) ∈ slotHoles S :=
    fun x => or_iff_not_imp_left.2 fun hd =>
      ⟨x.2, fun m hm hn => hd ⟨⟨m, hm⟩, slotOpenDisc_subset m hn⟩⟩
  have hback : ∀ t (x : coneBoundaryModel false) (m : S),
      (K t x : ℂ × ℝ) ∈ slotDisc m → (x : ℂ × ℝ) ∈ slotDisc m := by
    intro t x m hy
    rcases hcover x with ⟨n, hn⟩ | hx
    · rw [hKd t x n hn] at hy
      obtain rfl : m = n := Subtype.ext (eq_of_mem_slotDisc hy (D n _).2)
      exact hn
    · rw [hKh t x hx] at hy
      exact slotCircle_subset m ((hcirc m m.2 t ⟨x, hx⟩).1
        (mem_slotCircle_of_mem_holes m.2 (ψ t _).2 hy))
  have hforth : ∀ t (x : coneBoundaryModel false) (m : S),
      (x : ℂ × ℝ) ∈ slotDisc m → (K t x : ℂ × ℝ) ∈ slotDisc m :=
    fun t x m hx => by rw [hKd t x m hx]; exact (D m _).2
  have hKb : ∀ t, Bijective (K t) := fun t => by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · by_cases hd : ∃ m : S, (x : ℂ × ℝ) ∈ slotDisc m
      · obtain ⟨m, hm⟩ := hd
        have hy := hback t y m (hxy ▸ hforth t x m hm)
        have e1 := congrArg Subtype.val hxy
        rw [hKd t x m hm, hKd t y m hy] at e1
        have e2 := (hDb m t).1 (Subtype.ext e1)
        simpa only [Subtype.mk.injEq, SetCoe.ext_iff] using e2
      · have hx := (hcover x).resolve_left hd
        have hy := (hcover y).resolve_left fun ⟨m, hm⟩ =>
          hd ⟨m, hback t x m (hxy ▸ hforth t y m hm)⟩
        have e1 := congrArg Subtype.val hxy
        rw [hKh t x hx, hKh t y hy] at e1
        have e2 := (ψ t).injective (Subtype.ext e1)
        simpa only [Subtype.mk.injEq, SetCoe.ext_iff] using e2
    · rcases hcover y with ⟨m, hm⟩ | hy
      · obtain ⟨z, hz⟩ := (hDb m t).2 ⟨y, hm⟩
        exact ⟨⟨z, slotDisc_mem_cone z.2⟩,
          Subtype.ext ((hKd t _ m z.2).trans (congrArg Subtype.val hz))⟩
      · obtain ⟨z, hz⟩ := (ψ t).surjective ⟨y, hy⟩
        exact ⟨⟨z, z.2.1⟩, Subtype.ext ((hKh t _ z.2).trans (congrArg Subtype.val hz))⟩
  have hkeep : ∀ m ∈ S, ∀ t (x : coneBoundaryModel false),
      ((K t x : ℂ × ℝ) ∈ slotDisc m ↔ (x : ℂ × ℝ) ∈ slotDisc m) ∧
      ((K t x : ℂ × ℝ) ∈ slotCircle m ↔ (x : ℂ × ℝ) ∈ slotCircle m) := by
    intro m hm t x
    refine ⟨⟨hback t x ⟨m, hm⟩, hforth t x ⟨m, hm⟩⟩, fun hy => ?_, fun hx => ?_⟩
    · obtain ⟨z, hz⟩ := (ψ t).surjective ⟨_, slotCircle_subset_holes m hy⟩
      have hxz : x = ⟨z, z.2.1⟩ := (hKb t).1 (Subtype.ext
        ((congrArg Subtype.val hz).symm.trans (hKh t ⟨z, z.2.1⟩ z.2).symm))
      rw [hxz]
      exact (hcirc m hm t z).1 (by rw [hz]; exact hy)
    · have hx' := slotCircle_subset_holes (S := S) m hx
      rw [hKh t x hx']
      exact (hcirc m hm t ⟨x, hx'⟩).2 hx
  obtain ⟨H, H', hsym, hc, hc', hH⟩ := exists_symmetries_of_family K hKc hKb hkeep
  refine ⟨H, H', hsym, hc, hc', fun x hx => ?_, fun x hx => ?_⟩
  · rw [hH 0 ⟨x, hx⟩, projIcc_left]
    rcases hcover ⟨x, hx⟩ with ⟨m, hm⟩ | hx'
    · exact (hKd 0 ⟨x, hx⟩ m hm).trans (congrArg Subtype.val (hD0 m _))
    · exact (hKh 0 ⟨x, hx⟩ hx').trans (by rw [h0]; rfl)
  · rw [hH 1 ⟨x, hx⟩, projIcc_right]
    rcases hcover ⟨x, hx⟩ with ⟨m, hm⟩ | hx'
    · exact (hKd 1 ⟨x, hx⟩ m hm).trans (hD1 m _)
    · exact (hKh 1 ⟨x, hx⟩ hx').trans (by rw [h1]; rfl)

/-- The isotopy, given a chart of the boundary less the open discs. -/
theorem IsSlotSymmetry.exists_isotopy_of_chart (h : IsSlotSymmetry S g g') {ι : Type*} {p : ι → ℂ}
    {R : ℝ} (hp : HoleLayout p R)
    (hmain : ∀ φ ∈ circleGroup p R, Homeomorph.IsotopicThrough (circleGroup p R) φ 1 ∨
      Homeomorph.IsotopicThrough (circleGroup p R) φ hp.reflection)
    {slot : Option ι → Fin 4} (hS : ∀ m, m ∈ S ↔ ∃ q, slot q = m) (e : slotHoles S ≃ₜ holeModel p R)
    (he : ∀ q (x : slotHoles S), (e x : ℂ) ∈ rim p R q ↔ (x : ℂ × ℝ) ∈ slotCircle (slot q))
    (hflip : ∀ x y : slotHoles S, (y : ℂ × ℝ) = coneFlip x →
      (e y : ℂ) = (starRingEnd ℂ) (e x : ℂ)) :
    ∃ H H' : ℝ → ℂ × ℝ → ℂ × ℝ, (∀ t, IsSlotSymmetry S (H t) (H' t)) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      (∀ x ∈ coneBoundaryModel false, H 0 x = x) ∧
      (EqOn (H 1) g (coneBoundaryModel false) ∨
        EqOn (H 1) (g ∘ coneFlip) (coneBoundaryModel false)) := by
  have hiff : ∀ (G : slotHoles S ≃ₜ slotHoles S),
      (∀ q, G '' (e ⁻¹' (Subtype.val ⁻¹' rim p R q)) = e ⁻¹' (Subtype.val ⁻¹' rim p R q)) ↔
      ∀ q x, (G x : ℂ × ℝ) ∈ slotCircle (slot q) ↔ (x : ℂ × ℝ) ∈ slotCircle (slot q) := fun G => by
    refine forall_congr' fun q => ⟨fun hG x => ?_, fun hG => ?_⟩
    · rw [← he, ← he]
      show G x ∈ e ⁻¹' (Subtype.val ⁻¹' rim p R q) ↔ x ∈ e ⁻¹' (Subtype.val ⁻¹' rim p R q)
      conv_lhs => rw [← hG, G.injective.mem_set_image]
    · refine (G.image_eq_preimage_symm _).trans (Set.ext fun x => ?_)
      simp only [mem_preimage, he]
      conv_rhs => rw [← G.apply_symm_apply x, hG]
  have hg : ∀ q x, (h.holesHomeo x : ℂ × ℝ) ∈ slotCircle (slot q) ↔
      (x : ℂ × ℝ) ∈ slotCircle (slot q) := fun q x => by
    refine ⟨fun hx => ?_, fun hx => (h.mapsTo_slotDisc ((hS _).2 ⟨q, rfl⟩)).2 hx⟩
    have := (h.symm.mapsTo_slotDisc ((hS _).2 ⟨q, rfl⟩)).2 hx
    rwa [coe_holesHomeo, h.leftInvOn x.2.1] at this
  obtain ⟨ψ, hψ, -, h0, h1, hkeep⟩ := exists_isotopy_of_rim_image_eq hp hmain e
    (Homeomorph.refl _) h.holesHomeo ((hiff _).2 fun q x => Iff.rfl) ((hiff _).2 hg)
  have hcirc : ∀ m ∈ S, ∀ t (x : slotHoles S),
      (ψ t x : ℂ × ℝ) ∈ slotCircle m ↔ (x : ℂ × ℝ) ∈ slotCircle m := fun m hm t x => by
    obtain ⟨q, rfl⟩ := (hS m).1 hm
    exact (hiff _).1 (hkeep t) q x
  rcases h1 with h1 | h1
  · obtain ⟨H, H', h2, h3, h4, h5, h6⟩ := h.exists_extension ψ hψ h0 h1 hcirc
    exact ⟨H, H', h2, h3, h4, h5, .inl h6⟩
  · have h1' : ψ 1 = h.comp_coneFlip.holesHomeo := by
      refine h1.trans (Homeomorph.ext fun x => Subtype.ext ?_)
      have e1 : e.symm (hp.reflection (e x)) = (isSlotSymmetry_coneFlip S).holesHomeo x :=
        e.symm_apply_eq.2 (Subtype.ext ((hflip x _ rfl).symm))
      simp [e1]
    obtain ⟨H, H', h2, h3, h4, h5, h6⟩ := h.comp_coneFlip.exists_extension ψ hψ h0 h1' hcirc
    exact ⟨H, H', h2, h3, h4, h5, .inr h6⟩

/-- **Edges.**  A symmetry of the boundary of the cone keeping two or three slots is, up to the
common reflection, the end of an isotopy from the identity through such symmetries. -/
theorem exists_slotIsotopy (hS : S.card = 2 ∨ S.card = 3) (h : IsSlotSymmetry S g g') :
    ∃ H H' : ℝ → ℂ × ℝ → ℂ × ℝ, (∀ t, IsSlotSymmetry S (H t) (H' t)) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false) ∧
      (∀ x ∈ coneBoundaryModel false, H 0 x = x) ∧
      (EqOn (H 1) g (coneBoundaryModel false) ∨
        EqOn (H 1) (g ∘ coneFlip) (coneBoundaryModel false)) := by
  rcases hS with hS | hS
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hS
    let slot : Option Unit → Fin 4 := fun q => q.elim a fun _ => b
    have hslot : Injective slot := by
      rintro (_ | _) (_ | _) he <;> first | rfl | exact absurd he hab | exact absurd he hab.symm
    have hmem : ∀ m, m ∈ ({a, b} : Finset (Fin 4)) ↔ ∃ q, slot q = m := fun m => by
      simp [slot, Option.exists, eq_comm]
    obtain ⟨e, he, hflip⟩ := exists_slotChart (k := 1) finOneEquiv (p := annulusCentre) (R := 7 / 4)
      (fun i => holeLayout_annulus.real i)
      ⟨by norm_num, fun _ => one_half_pos, fun _ => by norm_num [annulusCentre],
        fun _ => by norm_num [annulusCentre],
        fun i j hij => absurd (Subsingleton.elim i j) hij.ne⟩
      slot hslot hmem fun i j hij => absurd (Subsingleton.elim i j) hij.ne
    exact h.exists_isotopy_of_chart holeLayout_annulus (fun _ => isotopicThrough_annulus) hmem e he
      hflip
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hS
    obtain ⟨slot, hslot, hmem, hle⟩ : ∃ slot : Option (Fin 2) → Fin 4, Injective slot ∧
        (∀ m, m ∈ ({a, b, c} : Finset (Fin 4)) ↔ ∃ q, slot q = m) ∧
        axisCentre (slot none) (slot (some 0)) ≤ axisCentre (slot none) (slot (some 1)) := by
      rcases le_total (axisCentre a b) (axisCentre a c) with hle | hle
      · refine ⟨fun q => q.elim a ![b, c], ?_, fun m => ?_, hle⟩
        · rintro (_ | i) (_ | j) he <;> (try fin_cases i) <;> (try fin_cases j) <;> simp_all
        · simp [Option.exists, Fin.exists_fin_two, eq_comm]
      · refine ⟨fun q => q.elim a ![c, b], ?_, fun m => ?_, hle⟩
        · rintro (_ | i) (_ | j) he <;> (try fin_cases i) <;> (try fin_cases j) <;> simp_all
        · simp [Option.exists, Fin.exists_fin_two, eq_comm, or_comm]
    obtain ⟨e, he, hflip⟩ := exists_slotChart (Equiv.refl (Fin 2)) (p := holePoint 2)
      (R := nodeRadius 2) (fun i => holeLayout_pants.real i)
      ⟨by norm_num [nodeRadius],
        fun _ => one_half_pos,
        fun i => by fin_cases i <;> norm_num [nodeRadius,
          holePoint, holeCentre],
        fun i => by fin_cases i <;> norm_num [nodeRadius,
          holePoint, holeCentre],
        fun i j hij => by
          fin_cases i <;> fin_cases j <;> first
            | exact absurd hij (by decide)
            | norm_num [holePoint,
                holeCentre]⟩
      slot hslot hmem fun i j hij => by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hle
    exact h.exists_isotopy_of_chart holeLayout_pants (fun _ => isotopicThrough_pants) hmem e he
      hflip

end Canon.CraneYetter

end
