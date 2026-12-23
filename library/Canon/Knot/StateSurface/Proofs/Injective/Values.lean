import Canon.Knot.StateSurface.Proofs.Injective.Edges
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Spine

/-!
# Values of loops of a state surface

Between frames at the discs the values of the bands are the inverses of free generators.  So only
trivial loops of the surface without the link have the value `1`, and at a band the values of the
loops lie in one conjugate of the group of these generators.

## Main results

* `SkeinStructure.StateSurface.Drawing.IsPathValue.exists_loop_value_of_cover`
* `SkeinStructure.StateSurface.Drawing.IsPathValue.eq_refl_of_cover`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  {d : Drawing L F V} {G : Type} [Group G] {R κ : Fin C.numCrossings × Fin 4 → G}
  {φ : ℝ × ℝ → G} {ι : FreeGroup (Fin C.numCrossings) →* G}
  {Φ : ∀ {a b : L.toPeriodOne.complement}, Quotient a b → G}
  {e : Fin C.numCrossings → Bool → Fin d.numDiscs}

/-- A cover of the surface without the link along its discs and bands. -/
structure IsSurfaceCover (d : Drawing L F V) (e : Fin C.numCrossings → Bool → Fin d.numDiscs)
    (𝒞 : Canon.GraphCover ↥(F \ L.carrier) (Fin d.numDiscs) (Fin C.numCrossings)) : Prop where
  src_eq : ∀ c, 𝒞.src c = e c true
  tgt_eq : ∀ c, 𝒞.tgt c = e c false
  middle_eq : ∀ c, (𝒞.middle c).1 = d.bandPoint c (0, 1 / 2)
  centre_eq : ∀ j, (𝒞.centre j).1 = d.disc j ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  disc_mem : ∀ (j) (z : Metric.closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ < 1),
    (⟨_, d.disc_mem_surface j hz⟩ : ↥(F \ L.carrier)) ∈ 𝒞.piece j
  band_mem : ∀ c σ (s u : ℝ) (y : ↥(F \ L.carrier)), s ∈ Icc (-1 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 →
    0 ≤ endCoord σ * s → y.1 = d.bandPoint c (s, u) → y ∈ 𝒞.piece (e c σ)

/-- Inverses of free generators with injective values generate freely. -/
theorem injective_lift_inv {α : Type*} {H : Type*} [Group H] {f : FreeGroup α →* H}
    (hf : Function.Injective f) :
    Function.Injective (FreeGroup.lift fun a => (f (FreeGroup.of a))⁻¹) := by
  have h : FreeGroup.lift (fun a => (f (FreeGroup.of a))⁻¹) =
      f.comp (FreeGroup.lift fun a => (FreeGroup.of a)⁻¹) :=
    FreeGroup.ext_hom _ _ fun a => by simp
  have hinv : Function.LeftInverse (FreeGroup.lift fun a : α => (FreeGroup.of a)⁻¹)
      (FreeGroup.lift fun a => (FreeGroup.of a)⁻¹) := fun w =>
    DFunLike.congr_fun (FreeGroup.ext_hom
      ((FreeGroup.lift fun a : α => (FreeGroup.of a)⁻¹).comp
        (FreeGroup.lift fun a => (FreeGroup.of a)⁻¹))
      (MonoidHom.id _) fun a => by simp) w
  rw [h]
  exact hf.comp hinv.injective

variable (h : d.IsPathValue R φ Φ) (hφ : V.IsFaceLabel R φ) (he : d.IsEndDisc e)
  (hdehn : ∀ c, R (c, 2) * (R (c, 1))⁻¹ = R (c, 3) * (R (c, 0))⁻¹)
  (hκ : ∀ x y, C.toUnorientedDiagram.circleAt x = C.toUnorientedDiagram.circleAt y → κ x = κ y)
  (hedge : ∀ c, (R (c, 0))⁻¹ * R (c, 1) = κ (c, 3) * (ι (FreeGroup.of c))⁻¹ * (κ (c, 0))⁻¹)
  (hcirc : ∀ c c' σ σ', e c σ = e c' σ' →
    C.toUnorientedDiagram.circleAt (endSlot c σ) = C.toUnorientedDiagram.circleAt (endSlot c' σ'))
  {𝒞 : Canon.GraphCover ↥(F \ L.carrier) (Fin d.numDiscs) (Fin C.numCrossings)}
  (h𝒞 : d.IsSurfaceCover e 𝒞)
include h hφ he hdehn hκ hedge hcirc h𝒞

/-- Frames of the discs, between which the values of the edges are inverse generators. -/
theorem IsPathValue.exists_edgeValues :
    ∃ k : Fin d.numDiscs → G,
      (∀ b, ∃ (p : Path (𝒞.centre (𝒞.src b)) (𝒞.middle b))
        (q : Path (𝒞.middle b) (𝒞.centre (𝒞.tgt b))), range p ⊆ 𝒞.piece (𝒞.src b) ∧
          range q ⊆ 𝒞.piece (𝒞.tgt b) ∧ Φ ((cls (p.trans q)).map surfaceInclusion) =
            k (𝒞.tgt b) * (ι (FreeGroup.of b))⁻¹ * (k (𝒞.src b))⁻¹) ∧
      ∀ c σ (s u : ℝ) (y : ↥(F \ L.carrier)), s ∈ Icc (-1 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 →
        0 < endCoord σ * s → y.1 = d.bandPoint c (s, u) →
          ∃ η : Path (𝒞.centre (e c σ)) y, Φ (cls (η.map surfaceInclusion.continuous)) *
            k (e c σ) = R (endSlot c σ) * κ (endSlot c σ) := by
  classical
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hend : ∀ c σ (y : ↥(F \ L.carrier)), y.1 = d.bandPoint c (endCoord σ, 1 / 2) →
      y ∈ 𝒞.piece (e c σ) := fun c σ y hy =>
    h𝒞.band_mem c σ _ _ y (endCoord_mem σ).1 hhalf (by cases σ <;> norm_num [endCoord]) hy
  obtain ⟨f, hf⟩ := h.exists_frame hφ he 𝒞.isSimplyConnected_piece h𝒞.centre_eq h𝒞.disc_mem hend
  let κd : Fin d.numDiscs → G := fun j =>
    if hj : ∃ x : Fin C.numCrossings × Bool, e x.1 x.2 = j then
      κ (endSlot hj.choose.1 hj.choose.2) else 1
  have hκd : ∀ c σ, κd (e c σ) = κ (endSlot c σ) := fun c σ => by
    have hj : ∃ x : Fin C.numCrossings × Bool, e x.1 x.2 = e c σ := ⟨(c, σ), rfl⟩
    simp only [κd, dif_pos hj]
    exact hκ _ _ (hcirc _ _ _ _ hj.choose_spec)
  refine ⟨fun j => (f j)⁻¹ * κd j, fun b => ?_, fun c σ s u y hs hu hpos hy => ?_⟩
  swap
  · obtain ⟨hσ, -⟩ := endCoord_mem σ
    let r : ↥(F \ L.carrier) := ⟨_, d.bandPoint_mem_surface c hσ hhalf⟩
    obtain ⟨p, hp⟩ : ∃ p : Path (𝒞.centre (e c σ)) r, range p ⊆ 𝒞.piece (e c σ) :=
      let hj := (𝒞.isSimplyConnected_piece _).isPathConnected.joinedIn _ (𝒞.centre_mem _) r
        (hend c σ r rfl)
      ⟨hj.somePath, range_subset_iff.2 hj.somePath_mem⟩
    obtain ⟨m, hm⟩ := d.exists_bandPath c hσ hs hhalf hu
    refine ⟨(p.trans m).cast rfl (Subtype.ext hy), ?_⟩
    rw [show ((p.trans m).cast rfl (Subtype.ext hy)).map surfaceInclusion.continuous =
      ((p.trans m).map surfaceInclusion.continuous).cast rfl
        (congrArg surfaceInclusion (Subtype.ext hy)) from rfl]
    have hcast : ∀ {a b b' : L.toPeriodOne.complement} (p : Path a b) (hb : b' = b),
        Φ (cls (p.cast rfl hb)) = Φ (cls p) := by
      rintro a b b' p rfl
      rfl
    rw [hcast, h.map_trans, h.eq_one_of_band hσ hs hpos hhalf hu m hm, one_mul,
      hf c σ r rfl p hp]
    simp only [hκd]
    group
  -- across a band
  obtain ⟨δ, hδ, hcross⟩ := h.exists_crossBand b
  have hδI : δ ∈ Icc (-1 : ℝ) 1 ∧ -δ ∈ Icc (-1 : ℝ) 1 :=
    ⟨⟨by linarith [hδ.1], hδ.2.le⟩, by linarith [hδ.2], by linarith [hδ.1]⟩
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hmid : 𝒞.middle b = ⟨_, d.bandPoint_mem_surface b h0I hhalf⟩ :=
    Subtype.ext (h𝒞.middle_eq b)
  have hreach : ∀ σ, ∃ p : Path (𝒞.centre (e b σ))
      ⟨_, d.bandPoint_mem_surface b (endCoord_mem σ).1 hhalf⟩,
      range p ⊆ 𝒞.piece (e b σ) := fun σ =>
    let hj := (𝒞.isSimplyConnected_piece _).isPathConnected.joinedIn _ (𝒞.centre_mem _)
      ⟨_, d.bandPoint_mem_surface b (endCoord_mem σ).1 hhalf⟩ (hend b σ _ rfl)
    ⟨hj.somePath, range_subset_iff.2 hj.somePath_mem⟩
  obtain ⟨p₁, hp₁⟩ := hreach true
  obtain ⟨p₃, hp₃⟩ := hreach false
  obtain ⟨b₁, hb₁⟩ := d.exists_bandPath b (endCoord_mem true).1 hδI.1 hhalf hhalf
  obtain ⟨m₁, hm₁⟩ := d.exists_bandPath b hδI.1 h0I hhalf hhalf
  obtain ⟨m₂, hm₂⟩ := d.exists_bandPath b h0I hδI.2 hhalf hhalf
  obtain ⟨b₃, hb₃⟩ := d.exists_bandPath b hδI.2 (endCoord_mem false).1 hhalf hhalf
  refine ⟨((p₁.trans b₁).trans m₁).cast (congrArg _ (h𝒞.src_eq b)) hmid,
    ((m₂.trans b₃).trans p₃.symm).cast hmid (congrArg _ (h𝒞.tgt_eq b)), ?_, ?_, ?_⟩
  · simp only [Path.cast_coe, Path.trans_range, h𝒞.src_eq b]
    refine union_subset (union_subset hp₁ ?_) ?_ <;> refine range_subset_iff.2 fun t => ?_
    · obtain ⟨s, hs, w, hw, ht⟩ := hb₁ t
      rw [uIcc_self, mem_singleton_iff] at hw
      subst hw
      refine h𝒞.band_mem b true s _ _ (uIcc_subset_Icc (endCoord_mem true).1 hδI.1 hs) hhalf ?_ ht
      rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [endCoord] at h1 h2 ⊢ <;>
        linarith [hδ.1]
    · obtain ⟨s, hs, w, hw, ht⟩ := hm₁ t
      rw [uIcc_self, mem_singleton_iff] at hw
      subst hw
      refine h𝒞.band_mem b true s _ _ (uIcc_subset_Icc hδI.1 h0I hs) hhalf ?_ ht
      rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [endCoord] <;> linarith [hδ.1]
  · simp only [Path.cast_coe, Path.trans_range, Path.symm_range, h𝒞.tgt_eq b]
    refine union_subset (union_subset ?_ ?_) hp₃ <;> refine range_subset_iff.2 fun t => ?_
    · obtain ⟨s, hs, w, hw, ht⟩ := hm₂ t
      rw [uIcc_self, mem_singleton_iff] at hw
      subst hw
      refine h𝒞.band_mem b false s _ _ (uIcc_subset_Icc h0I hδI.2 hs) hhalf ?_ ht
      rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [endCoord] <;> linarith [hδ.1]
    · obtain ⟨s, hs, w, hw, ht⟩ := hb₃ t
      rw [uIcc_self, mem_singleton_iff] at hw
      subst hw
      refine h𝒞.band_mem b false s _ _ (uIcc_subset_Icc hδI.2 (endCoord_mem false).1 hs) hhalf ?_
        ht
      rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [endCoord] at h1 h2 ⊢ <;>
        linarith [hδ.1]
  -- the two halves between the quarter points make one path between the arcs
  have hmid_val : Φ (cls (m₂.map surfaceInclusion.continuous)) *
      Φ (cls (m₁.map surfaceInclusion.continuous)) = R (b, 2) * (R (b, 1))⁻¹ := by
    rw [← h.map_trans]
    refine hcross _ _ _ rfl rfl fun t => ?_
    rw [Path.trans_apply]
    split_ifs with ht'
    · obtain ⟨s, hs, w, hw, ht⟩ := hm₁ ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1, ht']⟩
      rw [uIcc_self, mem_singleton_iff] at hw
      subst hw
      exact ⟨s, uIcc_subset_Icc ⟨by linarith [hδ.1], le_rfl⟩
        ⟨by linarith [hδ.1], hδ.1.le⟩ hs, ht⟩
    · obtain ⟨s, hs, w, hw, ht⟩ := hm₂ ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2, ht']⟩
      rw [uIcc_self, mem_singleton_iff] at hw
      subst hw
      exact ⟨s, uIcc_subset_Icc ⟨by linarith [hδ.1], hδ.1.le⟩
        ⟨le_rfl, by linarith [hδ.1]⟩ hs, ht⟩
  have hcast : ∀ {a a' b b' : ↥(F \ L.carrier)} (p : Path a b) (ha : a' = a) (hb : b' = b),
      Φ (cls ((p.cast ha hb).map surfaceInclusion.continuous)) =
        Φ (cls (p.map surfaceInclusion.continuous)) := by
    rintro a a' b b' p rfl rfl
    rfl
  rw [← Path.Homotopic.Quotient.mk_map, h.map_trans, hcast, hcast, h.map_trans, h.map_trans,
    h.map_trans, h.map_trans, h.map_symm, hf b true _ rfl p₁ hp₁, hf b false _ rfl p₃ hp₃,
    h.eq_one_of_band (endCoord_mem true).1 hδI.1 (by simp [endCoord, hδ.1]) hhalf hhalf b₁ hb₁,
    h.eq_one_of_band hδI.2 (endCoord_mem false).1 (by simp [endCoord, hδ.1]) hhalf hhalf b₃ hb₃]
  simp only [h𝒞.src_eq, h𝒞.tgt_eq, hκd, one_mul]
  have h01 : κ (b, 0) = κ (b, 1) := hκ _ _ (by
    simpa [Canon.UnorientedDiagram.arcPartner_false_apply] using
      (Canon.UnorientedDiagram.circleAt_arcPartner (D := C.toUnorientedDiagram) (b, 0)).symm)
  have hmer : (R (b, 3))⁻¹ * R (b, 2) = κ (b, 3) * (ι (FreeGroup.of b))⁻¹ * (κ (b, 1))⁻¹ := by
    rw [← h01, ← hedge, ← inv_inj]
    have := hdehn b
    rw [mul_inv_eq_iff_eq_mul] at this
    rw [this]
    group
  calc _ = ((f (e b false))⁻¹ * ((R (b, 3))⁻¹ *
        (Φ (cls (m₂.map surfaceInclusion.continuous)) *
          Φ (cls (m₁.map surfaceInclusion.continuous))) * R (b, 1))) * f (e b true) := by
        simp only [endSlot, Bool.false_eq_true, if_false, if_true]
        group
    _ = (f (e b false))⁻¹ * ((R (b, 3))⁻¹ * R (b, 2)) * f (e b true) := by
        rw [hmid_val]
        group
    _ = _ := by
        rw [hmer]
        simp only [endSlot, Bool.false_eq_true, if_false, if_true]
        group

variable (hι : Function.Injective ι) [PathConnectedSpace ↥(F \ L.carrier)]
include hι

/-- Only trivial loops of the surface without the link have the value `1`. -/
theorem IsPathValue.eq_refl_of_cover {x : ↥(F \ L.carrier)} (γ : Quotient x x)
    (hγ : Φ (γ.map surfaceInclusion) = 1) : γ = Quotient.refl x := by
  obtain ⟨k, hedges, -⟩ := h.exists_edgeValues hφ he hdehn hκ hedge hcirc h𝒞
  exact 𝒞.eq_refl_of_value_eq_one (Φ := fun p => Φ (p.map surfaceInclusion))
    (fun p q => (congrArg Φ (Canon.map_trans_pathClass surfaceInclusion p q)).trans (h.mul _ _))
    hedges (injective_lift_inv hι) γ hγ

omit hι in
/-- At a band the values of the loops lie in one conjugate of the words in the crossings. -/
theorem IsPathValue.exists_loop_value_of_cover {c : Fin C.numCrossings} {s u : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (hs0 : s ≠ 0) (hu : u ∈ Ioo (0 : ℝ) 1) {y : ↥(F \ L.carrier)}
    (hy : y.1 = d.bandPoint c (s, u)) (γ : Quotient y y) :
    ∃ w, Φ (γ.map surfaceInclusion) = R (c, if 0 < s then 1 else 3) *
      κ (c, if 0 < s then 1 else 3) * ι w *
      (R (c, if 0 < s then 1 else 3) * κ (c, if 0 < s then 1 else 3))⁻¹ := by
  obtain ⟨k, hedges, hpath⟩ := h.exists_edgeValues hφ he hdehn hκ hedge hcirc h𝒞
  have hσ : 0 < endCoord (decide (0 < s)) * s ∧
      endSlot c (decide (0 < s)) = (c, if 0 < s then 1 else 3) := by
    rcases lt_or_gt_of_ne hs0 with h | h
    · simp [endCoord, endSlot, h.not_gt, h]
    · simp [endCoord, endSlot, h]
  obtain ⟨η, hη⟩ := hpath c (decide (0 < s)) s u y hs hu hσ.1 hy
  rw [hσ.2] at hη
  obtain ⟨w, hw, -⟩ := 𝒞.exists_word (Φ := fun p => Φ (p.map surfaceInclusion))
    (fun p q => (congrArg Φ (Canon.map_trans_pathClass surfaceInclusion p q)).trans (h.mul _ _))
    hedges _ (((cls η).trans γ).trans (cls η).symm)
  have hlift : FreeGroup.lift (fun b => (ι (FreeGroup.of b))⁻¹) w =
      ι (FreeGroup.lift (fun b => (FreeGroup.of b)⁻¹) w) :=
    DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun b => (ι (FreeGroup.of b))⁻¹)
      (ι.comp (FreeGroup.lift fun b => (FreeGroup.of b)⁻¹)) fun b => by simp) w
  refine ⟨FreeGroup.lift (fun b => (FreeGroup.of b)⁻¹) w, ?_⟩
  rw [Canon.map_trans_pathClass, Canon.map_trans_pathClass, h.mul, h.mul,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_map, h.map_symm, hlift] at hw
  rw [← hη]
  set a := Φ (cls (η.map surfaceInclusion.continuous))
  calc Φ (γ.map surfaceInclusion) =
      a * (a⁻¹ * (Φ (γ.map surfaceInclusion) * a)) * a⁻¹ := by group
    _ = _ := by rw [hw]; group

end SkeinStructure.StateSurface.Drawing
