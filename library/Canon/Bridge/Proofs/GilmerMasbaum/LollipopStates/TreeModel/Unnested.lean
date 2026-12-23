/-
The spine of a plan is unnested.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeModel.Spine
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Topology.Sides
import Canon.Lemmas.Jordan.PushAcross

/-!
# The spine of a plan is unnested

What is inside the outer curve of a loop is in the zone over its vertex, where nothing else is.
The middle of the square of that vertex is inside, since the stem below it is outside, and so the
middle of the inner level is inside the inner curve.  The vertical from there to the middle of the
hole misses the inner curve, as the loop crosses it only at its top.

## Main results

* `Canon.TreePlan.inside_outerCurve_subset`, `Canon.TreePlan.isUnnested_spine`.
-/

noncomputable section

open Set Complex

namespace Canon

open BHMVPlanar Standardisation

namespace TreePlan

variable {nV nE g : ℕ} {ends : Fin nE → Bool → Fin nV} {loop : Fin g → Fin nE}
  {slot : Fin nE → Bool → Fin 3} {π : Fin g ≃ Fin g} {e₀ : Fin nE} {b₀ : Bool}
  (P : TreePlan ends loop slot π e₀ b₀) (hg : 2 ≤ g) (hI : LollipopIncidence ends loop slot)

/-- The outer curve of a loop is in its zone. -/
theorem outerCurve_subset (i : Fin g) : (P.spine hg hI).outerCurve i ⊆ P.zone i := by
  obtain ⟨hu, -⟩ := unit_pos hg
  rintro _ (⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩)
  · have hz' : z ∈ bandRect := by
      rw [mem_reProdIm, mem_singleton_iff] at hz
      rw [bandRect, mem_reProdIm, hz.2, mem_Icc]
      exact ⟨hz.1, by rw [outerSide]; split_ifs <;> norm_num⟩
    have hm : P.band (loop i) z ∈ P.edgeMap (loop i) '' bandRect :=
      P.band_image (loop i) ▸ mem_image_of_mem _ hz'
    obtain ⟨y, hy, hyz⟩ := hm
    have := P.edgeMap_loop_mem hg i hy
    rwa [hyz] at this
  · obtain ⟨-, h2⟩ := outerGauge_le_one_bounds hw.2.le
    refine ⟨(P.square_mem hg _ (PlanarSpine.mem_stdSquare_of_outerGauge hw.2.le hw.1)).1, ?_⟩
    show P.height _ - 4 / 5 * unit g ≤ (P.square hg _ w).im
    rw [P.square_apply]
    simp only [PlanarSpine.leaf, spine]
    nlinarith

/-- **What is inside the outer curve of a loop is in its zone.** -/
theorem inside_outerCurve_subset (i : Fin g) :
    Jordan.inside ((P.spine hg hI).outerCurve i) ⊆ P.zone i := fun x hx => by
  by_contra hn
  have hout : ∀ v : ℂ, v ≠ 0 → (∀ t : ℝ, 0 ≤ t → x + t • v ∉ P.zone i) → False := fun v hv h =>
    disjoint_left.1 (Jordan.disjoint_inside_outside _) hx
      (Jordan.mem_outside_of_forall_add_smul_notMem hv fun t ht hm =>
        h t ht (P.outerCurve_subset hg hI i hm))
  rcases not_and_or.1 hn with h | h
  · rcases not_and_or.1 h with h | h <;> rw [not_le] at h
    · exact hout (-1) (by norm_num) fun t ht hm => by
        have := hm.1.1
        simp at this
        linarith
    · exact hout 1 one_ne_zero fun t ht hm => by
        have := hm.1.2
        simp at this
        linarith
  · rw [not_le] at h
    exact hout (-I) (by simp) fun t ht hm => by
      have := hm.2
      simp at this
      linarith

/-- The middle of the square of a loop is inside its outer curve. -/
theorem centre_mem_inside (i : Fin g) :
    (P.spine hg hI).chart ((P.spine hg hI).leaf i) 0 ∈
      Jordan.inside ((P.spine hg hI).outerCurve i) := by
  set S := P.spine hg hI
  refine (Jordan.mem_inside_or_mem_outside (S.centre_notMem_outerCurve i)).resolve_right
    fun ho => ?_
  obtain ⟨hu, -⟩ := unit_pos hg
  have hout : S.chart (S.leaf i) ⟨0, -1⟩ ∈ Jordan.outside (S.outerCurve i) := by
    have hz : S.chart (S.leaf i) ⟨0, -1⟩ ∉ P.zone i := fun h => by
      have := h.2
      rw [show S.chart (S.leaf i) = P.square hg (ends (loop i) false) from rfl,
        P.square_apply] at this
      simp only at this
      linarith
    exact (Jordan.mem_inside_or_mem_outside
      fun h => hz (P.outerCurve_subset hg hI i h)).resolve_left
        fun h => hz (P.inside_outerCurve_subset hg hI i h)
  refine S.stem_notMem_sideRegion i ?_
  rwa [PlanarSpine.sideRegion,
    ← Jordan.outside_eq_connectedComponentIn (S.isCompact_outerCurve i) ho]

/-- A loop meets the vertical through its middle only above the axis. -/
theorem edgeMap_loop_axis (i : Fin g) {z : ℂ} (hz : z ∈ bandRect)
    (h : (P.edgeMap (loop i) z).re = P.mid (ends (loop i) false)) :
    0 < (P.edgeMap (loop i) z).im := by
  classical
  have hR : 0 < 9 / 8 + z.im / 20 := by linarith [hz.2.1]
  have hne : loop i ≠ e₀ := fun e => P.root.1 ⟨i, e⟩
  rw [edgeMap, if_neg hne, if_pos (mem_range_self i)] at h ⊢
  simp only [add_re, ofReal_re, add_eq_left, add_im, ofReal_im, zero_add] at h ⊢
  rwa [archMap_apex hR h]

/-- **The spine of a plan is unnested.** -/
theorem isUnnested_spine : (P.spine hg hI).IsUnnested := by
  obtain ⟨hu, -⟩ := unit_pos hg
  set S := P.spine hg hI with hS
  have hzone := P.inside_outerCurve_subset hg hI
  refine ⟨P.centre_mem_inside hg hI, fun i => ?_, fun i v hv => ?_, fun i e he => ?_,
    fun i j hj h => ?_⟩
  · set v := ends (loop i) false with hv
    set y₀ := P.height v + 4 / 5 * unit g with hy₀
    have hy : y₀ < 0 := by linarith [(P.height_mem hg v).2]
    -- the vertical from the middle of the inner level to the middle of the hole
    have hseg : ∀ x ∈ (fun y : ℝ => (⟨P.mid v, y⟩ : ℂ)) '' Icc y₀ 0, x ∉ S.innerCurve i := by
      rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩ (⟨z, hz, hzy⟩ | ⟨w, ⟨hw1, hw2⟩, hwy⟩)
      · have hz' : z ∈ bandRect := by
          rw [mem_reProdIm, mem_singleton_iff] at hz
          rw [bandRect, mem_reProdIm, hz.2, mem_Icc]
          exact ⟨hz.1, by rw [outerSide]; split_ifs <;> norm_num⟩
        have hm : S.band (loop i) z ∈ P.edgeMap (loop i) '' bandRect :=
          P.band_image (loop i) ▸ mem_image_of_mem _ hz'
        obtain ⟨a, ha, haz⟩ := hm
        rw [show S.band (loop i) z = _ from hzy] at haz
        have := P.edgeMap_loop_axis i ha (by rw [haz])
        rw [haz] at this
        simp only at this
        linarith
      · have he : w = ⟨0, (y - P.height v) / unit g⟩ := by
          refine (P.square hg v).injective (hwy.trans ?_)
          refine Eq.trans ?_ (P.square_apply hg v _).symm
          rw [windowWarp_middle (by norm_num)]
          refine Complex.ext (by simp) ?_
          simp only
          field_simp
          ring
        have h45 : 4 / 5 ≤ w.im := by
          rw [he]
          simp only
          rw [le_div_iff₀ hu]
          linarith
        rw [innerGauge_of_le_im h45, he] at hw2
        simp at hw2
    have hin : S.chart (S.leaf i) innerCentre ∈ Jordan.inside (S.innerCurve i) :=
      (PlanarSpine.band_square_subset_hole (P.centre_mem_inside hg hI i)).2 _
        (by simp [innerCentre]; norm_num) (by simp [innerGauge, innerCentre, uGauge_zero])
    refine PlanarSpine.subset_inside (isPreconnected_Icc.image _ (Continuous.continuousOn ?_)) hseg
      ⟨y₀, ⟨le_rfl, hy.le⟩, rfl⟩ ?_ ⟨0, ⟨hy.le, le_rfl⟩, ?_⟩
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk continuous_id)
    · convert hin using 1
      rw [show S.chart (S.leaf i) = P.square hg v from rfl, P.square_apply,
        show innerCentre.re = 0 by simp [innerCentre], windowWarp_middle (by norm_num),
        show innerCentre.im = 4 / 5 by simp [innerCentre], hy₀]
      refine Complex.ext (by simp) ?_
      simp only
      ring
    · show (⟨P.mid v, 0⟩ : ℂ) = (petalCentre (π.symm i) : ℂ)
      rw [hv, (P.leaf i).2.2]
      rfl
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hin
    exact P.zone_square hg hv hz (hzone i hin)
  · refine disjoint_left.2 fun x hx hin => ?_
    obtain ⟨z, hz, rfl⟩ := (P.band_image e ▸ hx : x ∈ P.edgeMap e '' bandRect)
    exact P.zone_edgeMap hg he hz (hzone i hin)
  · obtain ⟨h1, h2⟩ := (hzone i h).1
    have hk : (π.symm j : ℕ) ≠ π.symm i := fun e => hj (π.symm.injective (Fin.ext e))
    rw [(P.leaf i).1, (P.leaf i).2.1] at h2
    rw [(P.leaf i).1] at h1
    simp [hS, spine, petalCentre] at h1 h2
    rcases Nat.lt_or_gt_of_ne hk with hlt | hlt
    · have : (π.symm j : ℝ) + 1 ≤ (π.symm i : ℕ) := by exact_mod_cast hlt
      linarith
    · have : (π.symm i : ℝ) + 1 ≤ (π.symm j : ℕ) := by exact_mod_cast hlt
      linarith

end TreePlan

end Canon

end
