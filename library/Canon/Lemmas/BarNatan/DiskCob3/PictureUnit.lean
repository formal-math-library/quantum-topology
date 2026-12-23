/-
The operation of a picture with radial arcs is the identity.
-/
import Canon.Lemmas.BarNatan.ArcPicture.CollaredPicture
import Canon.Lemmas.BarNatan.DiskCob3.PictureIsotopy
import Canon.Lemmas.BarNatan.DiskCob3.RadialStretch
import Canon.Lemmas.BarNatan.RegionRadial

/-!
# The operation of a radial picture

## Main results

* `BarNatan.ArcPicture.IsCollared.nonempty_act_iso_eval`: the operation of a picture with one hole
  whose arcs run from the hole to the outer circle is the identity.
-/

open Set Metric CategoryTheory

noncomputable section

namespace BarNatan

namespace ArcPicture

variable {k : ℕ}

/-- The ring whose arcs are radial segments. -/
def spokes (k : ℕ) : ArcPicture (Fin 1) (fun _ => k) k :=
  ring (strictMono_markAngle k) (strictMono_markAngle k) markAngle_mem markAngle_mem

theorem isCollared_spokes (k : ℕ) : (spokes k).IsCollared where
  start_none := rfl
  exists_collar := ⟨1 / 8, by norm_num,
    fun _ hz hz' => mem_ring_iff_outer _ _ _ _ (by linarith) hz',
    fun i _ hw hw' => mem_ring_iff_inner _ _ _ _ i hw (by linarith)⟩

theorem coord_spokes (i : Fin 1) (w : ℂ) : (spokes k).coord i w = ((2⁻¹ : ℝ) : ℂ) * w := by
  simp [spokes, ring, HoledDisc.coord, ringDisc]

/-- A curve placed into the ring is made smaller and continued by rays. -/
theorem actCurve_spokes {S : Fin 1 → Set ℂ} (hS : Fits (fun _ => k) S) :
    (spokes k).actCurve S = taper (circlePoints k) 2⁻¹ (S 0) := by
  ext z
  rcases le_or_gt ‖z‖ 2⁻¹ with hz | hz
  · have h1 : (spokes k).coord 0 (((2⁻¹⁻¹ : ℝ) : ℂ) * z) = z := by
      rw [coord_spokes, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by norm_num),
        Complex.ofReal_one, one_mul]
    have h2 : ‖((2⁻¹⁻¹ : ℝ) : ℂ) * z‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith
    conv_lhs => rw [← h1]
    rw [coord_mem_actCurve (isCollared_spokes k) hS h2]
    exact ⟨fun h => Or.inl ⟨hz, h⟩, fun h => h.elim And.right fun h' => absurd h'.1 hz.not_gt⟩
  · have h1 (i : Fin 1) : z ∉ closedBall ((spokes k).centre i) ((spokes k).radius i) := fun h => by
      have : ‖z‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 h
      linarith
    rw [mem_actCurve_of_notMem hS h1]
    have h2 : z ∈ taper (circlePoints k) 2⁻¹ (S 0) ↔ ‖z‖ ≤ 1 ∧ z ∈ rays (circlePoints k) :=
      ⟨fun h => h.elim (fun h' => absurd h'.1 hz.not_ge) And.right, fun h => Or.inr ⟨hz, h⟩⟩
    rw [h2]
    rcases le_or_gt ‖z‖ 1 with hz' | hz'
    · rw [and_iff_right hz', mem_rays_iff (norm_pos_iff.1 (by linarith)), spokes,
        mem_sUnion_ring _ _ _ _ ⟨by linarith, hz'⟩]
      simp only [ringAngle, AffineMap.lineMap_same_apply]
      rfl
    · exact iff_of_false (fun h => hz'.not_ge (mem_closedBall_zero_iff.1
        ((spokes k).sUnion_arcs_subset h).1)) fun h => hz'.not_ge h.1

section Unit

variable {r r' : ℝ} {S S' : ∀ _ : Fin 1, DiskCob3 (circlePoints k)}

theorem carries_stretch (hr : r < 1) (h : ∀ i, ∀ w : ℂ, r < ‖w‖ → ‖w‖ ≤ 1 →
    (w ∈ (S i).curve ↔ w ∈ rays (circlePoints k))) :
    DiskCob3.Carries (stretch hr) (S 0) (place (isCollared_spokes k) S) :=
  ⟨(isTrack_stretchTrack hr).isInner_right, (image_stretch hr (S 0).subset_closedBall (h 0)).trans
    (actCurve_spokes (fits_of_radial (fun i => (S i).subset_closedBall) hr h)).symm⟩

/-- The isomorphism from a smoothing to the smoothing that is placed into the ring. -/
def stretchIso (S : ∀ _ : Fin 1, DiskCob3 (circlePoints k)) :
    S 0 ≅ place (isCollared_spokes k) S :=
  DiskCob3.traceIso
    (carries_stretch (exists_radial S).choose_spec.1 (exists_radial S).choose_spec.2)

/-- The isomorphism does not depend on the radii that are halved. -/
theorem stretchIso_hom (hr : r < 1) (h : ∀ i, ∀ w : ℂ, r < ‖w‖ → ‖w‖ ≤ 1 →
    (w ∈ (S i).curve ↔ w ∈ rays (circlePoints k))) :
    (stretchIso S).hom = (DiskCob3.traceIso (carries_stretch hr h)).hom := by
  have h' := (exists_radial S).choose_spec
  rw [stretchIso, DiskCob3.traceIso_hom, DiskCob3.traceIso_hom, DiskCob3.id_eq_homMk,
    (isTrack_stretchTrack h'.1).move_homMk, (isTrack_stretchTrack hr).move_homMk]
  exact homMk_congr ((image_stretchTrack h'.1 (S 0).subset_closedBall (h'.2 0)).trans
    (image_stretchTrack hr (S 0).subset_closedBall (h 0)).symm) _ _

/-- Stretching radii carries a surface to the surface that is placed into the ring. -/
theorem image_prodCongr_stretch (hr : r < 1) {C : Fin 1 → Set (ℂ × ℝ)}
    (hC : ∀ i, C i ⊆ CylinderCobordism.solidCylinder)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ w : ℂ, r < ‖w‖ → ‖w‖ ≤ 1 →
      ((w, t) ∈ C i ↔ w ∈ rays (circlePoints k))) :
    (stretch hr).prodCongr (Homeomorph.refl ℝ) '' C 0 = (spokes k).actSurface C := by
  have hsub (t : ℝ) (i : Fin 1) : {w | (w, t) ∈ C i} ⊆ closedBall 0 1 := fun w hw => (hC i hw).1
  ext ⟨z, t⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [mem_actSurface ht, actCurve_spokes (fits_of_radial (hsub t) hr (h t ht)),
      ← image_stretch hr (hsub t 0) (h t ht 0)]
    obtain ⟨w, rfl⟩ := (stretch hr).surjective z
    rw [(stretch hr).injective.mem_set_image]
    exact ((stretch hr).prodCongr (Homeomorph.refl ℝ)).injective.mem_set_image (a := (w, t))
  · refine iff_of_false ?_ fun h' => ht (actSurface_subset hC h').2
    rintro ⟨p, hp, h'⟩
    obtain rfl : p.2 = t := congrArg Prod.snd h'
    exact ht (hC 0 hp).2

/-- The operation of the ring with radial arcs is the identity. -/
def spokesIso (k : ℕ) :
    Pi.eval (fun _ : Fin 1 => DiskCob3 (circlePoints k)) 0 ≅ act (isCollared_spokes k) :=
  NatIso.ofComponents stretchIso fun {S S'} f => by
    choose C hC hCf using fun i => DiskCob3.exists_eq_homMk (f i)
    obtain rfl : f = fun i => DiskCob3.homMk (C i) (hC i) := funext hCf
    obtain ⟨r, hr, h⟩ := exists_radial S
    obtain ⟨r', hr', h'⟩ := exists_radial S'
    obtain ⟨r'', hr'', h''⟩ := (hC 0).exists_radial
    have hR : max r (max r' r'') < 1 := max_lt hr (max_lt hr' hr'')
    have hS : ∀ i, ∀ w : ℂ, max r (max r' r'') < ‖w‖ → ‖w‖ ≤ 1 →
        (w ∈ (S i).curve ↔ w ∈ rays (circlePoints k)) := fun i w hw =>
      h i w ((le_max_left _ _).trans_lt hw)
    have hS' : ∀ i, ∀ w : ℂ, max r (max r' r'') < ‖w‖ → ‖w‖ ≤ 1 →
        (w ∈ (S' i).curve ↔ w ∈ rays (circlePoints k)) := fun i w hw =>
      h' i w (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hw)
    have hS'' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ w : ℂ, max r (max r' r'') < ‖w‖ → ‖w‖ ≤ 1 →
        ((w, t) ∈ C i ↔ w ∈ rays (circlePoints k)) := fun t ht i w hw hw' => by
      rw [Subsingleton.elim i 0]
      exact h'' w t (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hw) hw' ht.1 ht.2
    have key := DiskCob3.traceIso_hom_comp_move (carries_stretch hR hS) (carries_stretch hR hS')
      (DiskCob3.homMk (C 0) (hC 0))
    rw [(isTrack_stretchTrack hR).isInner_right.isTrack_prod.move_homMk, ← stretchIso_hom hR hS,
      ← stretchIso_hom hR hS'] at key
    refine key.symm.trans (congrArg ((stretchIso S).hom ≫ ·) (Eq.trans
      (homMk_congr (image_prodCongr_stretch hR (fun i => (hC i).subset_solidCylinder) hS'') _ _)
      (placeMap_homMk _ hC).symm))

end Unit

/-- **The operation of a radial picture**, whose arcs run from its hole to the outer circle, is the
identity. -/
theorem IsCollared.nonempty_act_iso_eval {P : ArcPicture (Fin 1) (fun _ => k) k}
    (hP : P.IsCollared) {c : PlanarArcCode (Fin 1) (fun _ => k) k} (h : P.IsRecord c)
    (hc : c.toArcDiagram = ArcDiagram.radial k) :
    Nonempty (act hP ≅ Pi.eval (fun _ : Fin 1 => DiskCob3 (circlePoints k)) default) := by
  obtain ⟨c', h'⟩ := (spokes k).exists_isRecord
  obtain ⟨φ⟩ := (isCollared_spokes k).nonempty_act_iso hP
    (h'.of_iso (PlanarArcCode.iso_of_radial _ _ (toArcDiagram_eq_radial _ _ _ _ h') hc)) h
  exact ⟨(spokesIso k ≪≫ φ).symm⟩

end ArcPicture

end BarNatan
