/-
The faces of the layers: mates, directions and framings.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightLegs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.CoreBounds
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerMates

/-!
# The faces of the layers

A layer meets its neighbours along its side legs, on the same sheet, or itself on the other sheet
at a rim; its old leg goes on into the core and its fresh leg ends on the boundary.  At a face the
framing of the sewn chart is twice that of the straight legs on either side.  The lines over the
slots are at the straight middles of the holes, where the profile is that of the edge.

## Main results

* `FurtherProofs.Orbifold.mate_sideLeg`, `mate_oldLeg_freshLeg`, `eq_oldLeg_of_core`: the mates.
* `FurtherProofs.Orbifold.regionFactor_legs`: the directions of the strands.
* `FurtherProofs.Orbifold.exists_sewFraming_eq`: the framing at a face.
* `FurtherProofs.Orbifold.eventually_hasExcess_slot`: the excess at the lines over the slots.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.TetraSystem (faceDiffeo)
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (restPath slots)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (openHexagon restPath_mem_openHexagon)
open Canon.HandlebodyProfile (edge)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}

/-! ### The mates -/

/-- **A leg is the old one, the fresh one or one of the two side legs.** -/
theorem leg_old_fresh_or_side (x : RegionIndex g) (j : Fin 4) :
    j = oldLeg x ∨ j = freshLeg x ∨ ∃ right, j = sideLeg x right := by
  simp only [oldLeg, freshLeg, sideLeg]
  generalize regionAbove x = b
  revert b j
  decide

/-- A tetrahedron is known by its points. -/
theorem eq_layerTetrahedron {t : Fin (doubleCollar hδ hK).card} {x : RegionIndex g} {c : Bool}
    (h : ∀ y, (doubleCollar hδ hK).cell t y = (doublePattern hδ hK).layerPoint (!regionAbove x)
      (doubleIndex g (x, c), poleIdx (regionAbove x)) y) :
    t = layerTetrahedron hδ hK x c := by
  rcases (doubleCollar hδ hK).cell_injective t (layerTetrahedron hδ hK x c) TetraSystem.centre
      TetraSystem.centre (by
        simp [Finset.filter_eq_empty_iff.2 fun i (_ : i ∈ Finset.univ) =>
          show ¬ (TetraSystem.centre i : ℝ) = 0 from (one_div_pos.2 four_pos).ne'])
      ((h _).trans (cell_layerTetrahedron hδ hK x c _).symm) with ⟨e, -⟩ | ⟨j, -, -, hj, -⟩
  · exact e
  · exact absurd hj (one_div_pos.2 (four_pos (α := ℝ))).ne'

/-- A layer by its tetrahedron. -/
theorem layer_eq_of_tetrahedron_eq {x x' : RegionIndex g} {c c' : Bool}
    (h : layerTetrahedron hδ hK x c = layerTetrahedron hδ hK x' c') : x = x' ∧ c = c' :=
  Prod.mk.injEq .. ▸ injective_layerTetrahedron hδ hK (a₁ := (x, c)) (a₂ := (x', c')) h

/-- **The old leg of a layer goes on into the core and the fresh leg is free.** -/
theorem mate_oldLeg_freshLeg (x : RegionIndex g) (c : Bool) :
    (∃ b, (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, oldLeg x) = some b ∧
      IsCollarCore hδ hK b.1) ∧
    (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, freshLeg x) = none := by
  obtain ⟨x', c', hcell, hfree, hold, -⟩ :=
    doubleCollar_faces hδ hK _ (layerTetrahedron_notCore hδ hK x c)
  obtain ⟨rfl, rfl⟩ := layer_eq_of_tetrahedron_eq (eq_layerTetrahedron hcell)
  exact ⟨hold, hfree⟩

/-- The edge of a side leg. -/
theorem sideLeg_positions (b right : Bool) :
    let l := bif right then leftIdx b else rightIdx b
    l ≠ poleIdx b ∧ (poleIdx b).predAbove (liftPosition (poleIdx b) l) = l ∧
      liftPosition (poleIdx b) l ≠ freshPosition (!b) (poleIdx b) ∧
      liftPosition (poleIdx b) l ≠ oldPosition (!b) (poleIdx b) := by
  revert b right
  decide

/-- **A side leg meets that of the neighbour on its sheet, or its own on the other sheet at a
rim.** -/
theorem mate_sideLeg (x : RegionIndex g) (c right : Bool) :
    (∀ x' l, regionAcross x
        (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = some (x', l) →
      (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) =
        some (layerTetrahedron hδ hK x' c, sideLeg x' right)) ∧
    (regionAcross x (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none →
      (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) =
        some (layerTetrahedron hδ hK x (!c), sideLeg x right)) := by
  obtain ⟨hl, hpred, hnf, hno⟩ := sideLeg_positions (regionAbove x) right
  set l := bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x) with hldef
  obtain ⟨x₀, c₀, hcell, -, -, hside⟩ :=
    doubleCollar_faces hδ hK _ (layerTetrahedron_notCore hδ hK x c)
  obtain ⟨rfl, rfl⟩ := layer_eq_of_tetrahedron_eq (eq_layerTetrahedron hcell)
  obtain ⟨b, hab, hb⟩ := hside (sideLeg x right) hnf hno
  obtain ⟨x₁, c₁, p, hp, ha, hcell', hcases⟩ :=
    doubleCollar_edge_cases hδ hK hab (layerTetrahedron_notCore hδ hK x c) hb
  obtain ⟨rfl, rfl⟩ := layer_eq_of_tetrahedron_eq (eq_layerTetrahedron hcell')
  obtain rfl : p = l := by
    rw [← (liftPosition_spec false _ p hp).2.2.1, ← ha, ← hpred]
    rfl
  rw [hab]
  rcases hcases with ⟨hnone, hb2, hcb⟩ | ⟨x', p', hsome, habove, hb2, hcb⟩
  · refine ⟨fun x' l' h => absurd (hnone.symm.trans h) (Option.some_ne_none _).symm, fun _ => ?_⟩
    exact congrArg some (Prod.ext (eq_layerTetrahedron hcb) hb2)
  · refine ⟨fun x'' l'' h => ?_, fun h => absurd (hsome.symm.trans h) (Option.some_ne_none _)⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj (hsome.symm.trans h)
    refine congrArg some (Prod.ext (eq_layerTetrahedron hcb) (hb2.trans ?_))
    rw [sideLeg, habove, (regionAcross_spoke hsome hl).1, hldef]

/-- **The core is entered by an old leg alone.** -/
theorem eq_oldLeg_of_core {a b : Fin (doubleCollar hδ hK).card × Fin 4}
    (h : (doubleCollar hδ hK).mate a = some b) (ha : IsCollarCore hδ hK a.1)
    (hb : ¬ IsCollarCore hδ hK b.1) :
    ∃ x c, b = (layerTetrahedron hδ hK x c, oldLeg x) := by
  obtain ⟨x, c, e⟩ := exists_layerTetrahedron_eq hδ hK b.1 hb
  obtain ⟨t, j⟩ := b
  subst e
  have hba := (doubleCollar hδ hK).mate_symm _ _ h
  refine ⟨x, c, ?_⟩
  rcases leg_old_fresh_or_side x j with rfl | rfl | ⟨right, rfl⟩
  · rfl
  · exact absurd ((mate_oldLeg_freshLeg x c).2.symm.trans hba) (Option.some_ne_none _).symm
  · obtain ⟨hs, hn⟩ := mate_sideLeg (hδ := hδ) (hK := hK) x c right
    rcases e : regionAcross x
        (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) with _ | ⟨x', l⟩
    · rw [Option.some.inj (hba.symm.trans (hn e))] at ha
      exact absurd ha (layerTetrahedron_notCore hδ hK x (!c))
    · rw [Option.some.inj (hba.symm.trans (hs x' l e))] at ha
      exact absurd ha (layerTetrahedron_notCore hδ hK x' c)

/-- **The directions of the strands against those of the legs that continue them.** -/
theorem regionFactor_legs {C : Type*} (X : C) (sl : Fin g → C) (x : RegionIndex g) (c : Bool) :
    regionFactor X sl (.inl x) =
        (X, (layerPositive x c == DualModel.isUpper (freshLeg x)) == c) ∧
      regionFactor X sl (.inl x) =
        (X, (layerPositive x c == DualModel.isUpper (oldLeg x)) == !c) ∧
      ∀ k, regionFactor X sl (.inr k) = (sl k, false) := by
  refine ⟨?_, ?_, fun k => ?_⟩
  · rcases x with ⟨k, _ | _⟩ | ⟨k, _ | _⟩ <;> cases c <;>
      simp [regionFactor, pageFactor, regionEmb, rowTable_regionTri_snd, regionClockwise,
        layerPositive, freshLeg, regionAbove, poleIdx, freshPosition, DualModel.isUpper]
  · rcases x with ⟨k, _ | _⟩ | ⟨k, _ | _⟩ <;> cases c <;>
      simp [regionFactor, pageFactor, regionEmb, rowTable_regionTri_snd, regionClockwise,
        layerPositive, oldLeg, regionAbove, poleIdx, oldPosition, DualModel.isUpper]
  · simp [regionFactor, pageFactor, regionEmb]

/-! ### The framing at a face -/

/-- The first direction of the sewn chart at a face is twice the framing of the leg. -/
theorem fderiv_faceDiffeo_comp {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {j : Fin 4} {t σ s : ℝ}
    (ht : 9 / 10 ≤ t) (hs : σ * s = 17 / 20 * (1 - t))
    (hf : DifferentiableAt ℝ f (DualModel.leg j t)) :
    fderiv ℝ (fun w => f (faceDiffeo j (w.1, w.2.1, σ * w.2.2))) (0, 0, s) (1, 0, 0) =
      (2 : ℝ) • fderiv ℝ f (DualModel.leg j t) (DualModel.legFraming j t) := by
  set G := fun w : ℝ × ℝ × ℝ => faceDiffeo j (w.1, w.2.1, σ * w.2.2) with hG
  have hleg : G (0, 0, s) = DualModel.leg j t := by
    rw [TetraSystem.leg_eq_inward (show 4 / 5 ≤ t by linarith), hG]
    simp [TetraSystem.faceDiffeo_apply, hs]
  have hGd : DifferentiableAt ℝ G (0, 0, s) := by
    refine ContDiff.differentiable (n := ∞) ?_ (by simp) _
    exact ((faceDiffeo j).contMDiff.contDiff).comp (by fun_prop)
  have hline : fderiv ℝ G (0, 0, s) (1, 0, 0) = (2 : ℝ) • DualModel.legFraming j t := by
    have h₁ := hGd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (f := fun r : ℝ => (r, (0 : ℝ), s))
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _))
    refine h₁.unique ?_
    have hv := (show ∀ i : Fin 4, DualModel.firstVertex i = i.succAbove 0 ∧
      DualModel.lastVertex i = i.succAbove 2 by decide) j
    rw [DualModel.legFraming_eq ht, smul_inv_smul₀ (two_ne_zero' ℝ), hv.1, hv.2]
    have e : G ∘ (fun r : ℝ => (r, (0 : ℝ), s)) = fun r : ℝ => DualModel.leg j t +
        r • (DualModel.vertex (j.succAbove 0) - DualModel.vertex (j.succAbove 2)) := by
      funext r
      rw [← hleg, hG]
      simp only [comp_apply, TetraSystem.faceDiffeo_apply, TetraSystem.inward]
      module
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (DualModel.vertex (j.succAbove 0) - DualModel.vertex (j.succAbove 2))).const_add
        (DualModel.leg j t)
  rw [show (fun w => f (faceDiffeo j (w.1, w.2.1, σ * w.2.2))) = f ∘ G from rfl,
    fderiv_comp _ (hleg ▸ hf) hGd, ContinuousLinearMap.comp_apply, hline, hleg, map_smul]

variable {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ μ : ℝ} {cl : ℝ → ℝ}
  {P : LayerPosition A N Ks ε η r₀} (S : LayerSeparation P d w₁ w₂ σ)

/-- Below the upper end a tetrahedron is smooth in the frame along its legs. -/
theorem differentiableAt_frameRead_leg {R : ℝ → ℝ × ℝ → ℝ × ℝ} (hR : IsPlanePath fanDomain R)
    (hc : IsBandLevel g μ cl) (a : Fin (doubleCollar hδ hK).card × Fin 4) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (hh : S.legHeight a t < 1) :
    DifferentiableAt ℝ
      (fun p => frameRead N (R 1) hc (S.move (P.map ((doubleCollar hδ hK).chart a.1 p))))
      (DualModel.leg a.2 t) := by
  rw [LayerSeparation.legHeight, P.legPlace_of_le a ht.2.le, TetraSystem.legPoint] at hh
  have hsm := ((P.regular.chart_regular a.1 _
    (.inr (mem_iUnion.2 ⟨a.2, mem_image_of_mem _ ht⟩))).1.contMDiffAt).congr_of_eventuallyEq
      (f₁ := fun p => P.map ((doubleCollar hδ hK).chart a.1 p))
      (Eventually.of_forall fun p => (TetraSystem.chart_map _ _ _ _ _).symm)
  exact (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_frameRead hK hR hc hh).comp
    (DualModel.leg a.2 t)
    ((S.move.contMDiff.contMDiffAt).comp (DualModel.leg a.2 t) hsm))).differentiableAt (by simp)

/-- **Near a face the framing of the sewn chart is that of the leg on either side**, but for a
positive factor and a multiple of the velocity. -/
theorem exists_sewFraming_eq {R : ℝ → ℝ × ℝ → ℝ × ℝ} (hR : IsPlanePath fanDomain R)
    (hc : IsBandLevel g μ cl) {a b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hab : (doubleCollar hδ hK).mate a = some b) :
    let F := fun t p => frameRead N (R 1) hc (S.move (P.map ((doubleCollar hδ hK).chart t p)))
    (∀ t ∈ Ico (9 / 10 : ℝ) 1, S.legHeight a t < 1 → ∃ k > (0 : ℝ), ∃ m : ℝ,
      S.sewFraming (R 1) hc a b t =
        k • fderiv ℝ (F a.1) (DualModel.leg a.2 t) (DualModel.legFraming a.2 t) +
          m • deriv (S.legView (R 1) hc a) t) ∧
    (∀ t ∈ Ioc (1 : ℝ) (11 / 10), S.legHeight a t < 1 → ∃ k > (0 : ℝ), ∃ m : ℝ,
      S.sewFraming (R 1) hc a b t =
        k • fderiv ℝ (F b.1) (DualModel.leg b.2 (2 - t)) (DualModel.legFraming b.2 (2 - t)) +
          m • deriv (S.legView (R 1) hc a) t) ∧
    (S.legHeight a 1 < 1 → S.sewFraming (R 1) hc b a 1 = S.sewFraming (R 1) hc a b 1) := by
  intro F
  refine ⟨fun t ht hh => ⟨2, two_pos, 0, ?_⟩, fun t ht hh => ⟨2, two_pos, 0, ?_⟩, fun _ => ?_⟩
  · have hs : 17 / 20 * (t - 1) < 0 := by nlinarith [ht.2]
    have hev : (fun w => frameRead N (R 1) hc
        (S.move (P.map ((doubleCollar hδ hK).sew a b w)))) =ᶠ[𝓝 (0, 0, 17 / 20 * (t - 1))]
        fun w => F a.1 (faceDiffeo a.2 (w.1, w.2.1, -1 * w.2.2)) := by
      filter_upwards [(isOpen_lt continuous_snd.snd continuous_const).mem_nhds
        (show ((0 : ℝ), (0 : ℝ), 17 / 20 * (t - 1)).2.2 < 0 from hs)] with w hw
      rw [(doubleCollar hδ hK).sew_of_le a b hw.le, neg_one_mul]
      rfl
    rw [zero_smul, add_zero, LayerSeparation.sewFraming, hev.fderiv_eq,
      fderiv_faceDiffeo_comp ht.1 (by ring)
        (differentiableAt_frameRead_leg S hR hc a ⟨by linarith [ht.1], ht.2⟩ hh)]
  · have hs : 0 < 17 / 20 * (t - 1) := by nlinarith [ht.1]
    have hh' : S.legHeight b (2 - t) < 1 := by
      rwa [LayerSeparation.legHeight, P.legPlace_mate hab, sub_sub_cancel]
    have hev : (fun w => frameRead N (R 1) hc
        (S.move (P.map ((doubleCollar hδ hK).sew a b w)))) =ᶠ[𝓝 (0, 0, 17 / 20 * (t - 1))]
        fun w => F b.1 (faceDiffeo b.2 (w.1, w.2.1, 1 * w.2.2)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd.snd).mem_nhds
        (show (0 : ℝ) < ((0 : ℝ), (0 : ℝ), 17 / 20 * (t - 1)).2.2 from hs)] with w hw
      rw [(doubleCollar hδ hK).sew_of_lt a b hw, one_mul]
      rfl
    rw [zero_smul, add_zero, LayerSeparation.sewFraming, hev.fderiv_eq,
      fderiv_faceDiffeo_comp (t := 2 - t) (by linarith [ht.2]) (by ring)
        (differentiableAt_frameRead_leg S hR hc b ⟨by linarith [ht.2], by linarith [ht.1]⟩ hh')]
  · let L : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ))
    have hev : (fun w => frameRead N (R 1) hc
        (S.move (P.map ((doubleCollar hδ hK).sew b a w)))) =ᶠ[𝓝 (0 : ℝ × ℝ × ℝ)]
        (fun w => frameRead N (R 1) hc (S.move (P.map ((doubleCollar hδ hK).sew a b w)))) ∘ L := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ × ℝ) (show (0 : ℝ) < 1 / 12 by norm_num)]
        with w hw
      have hLw : L w = (w.1, w.2.1, -w.2.2) := rfl
      rw [comp_apply, hLw,
        (doubleCollar hδ hK).sew_symm ((doubleCollar hδ hK).mate_symm _ _ hab) hw]
    simp only [LayerSeparation.sewFraming, sub_self, mul_zero]
    rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, hev.fderiv_eq, L.comp_right_fderiv,
      ContinuousLinearMap.comp_apply, map_zero]
    exact congrArg _ (show L ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (1, 0, 0) by simp [L])

/-! ### The lines over the slots -/

/-- **Near the middle time the lines over the slots are deep under the surface.** -/
theorem eventually_hasExcess_slot (g : ℕ) : ∀ᶠ N in atTop, ∀ {R : ℝ → ℝ × ℝ → ℝ × ℝ},
    (∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
      ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w))) →
    ∀ (k : Fin g) (T p : ℝ), |T - 1 / 2| ≤ p →
      HasExcess (R 1) g N (1 / 2, rayPlace (.inr k), T) (edge * (1 - 4 * p ^ 2) ≤ ·) := by
  refine Eventually.of_forall fun N R hR k T p hT => ?_
  have hz : restPath (g + 2) (regionEmb (reference_le g) (.inr k)) = (k.val : ℂ) + 1 := by
    simp [restPath, regionEmb, slots, add_comm]
  obtain ⟨hin, he⟩ := discMap_sub_slot (N := N) k (z := (k.val : ℂ))
    (by norm_num [sub_self, norm_zero])
  refine ⟨k.val, hin, ?_, ?_⟩
  · have h := hR _ (restPath_mem_openHexagon (regionEmb (reference_le g) (.inr k)))
    rw [hz] at h
    rw [h, rayPlace, hz]
    simp [pagePlace]
  · have hprof : rimProfile g N (k.val : ℂ) = edge := by
      rw [sub_self, mul_zero, sub_eq_zero] at he
      rw [rimProfile, Canon.HandlebodyProfile.bump_of_nonpos, sub_zero]
      have hk : (k.val : ℝ) + 1 ≤ g := by exact_mod_cast k.isLt
      rw [he, norm_mul, Complex.norm_ofNat,
        show ((k.val : ℂ) + 1) = ((k.val + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      push_cast
      simp only [discRadius]
      nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
    have hp : (T - 1 / 2) ^ 2 ≤ p ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hT 2
    simp only [hprof, mul_pow, Real.sq_sqrt Canon.HandlebodyProfile.edge_pos.le]
    nlinarith [mul_le_mul_of_nonneg_left hp Canon.HandlebodyProfile.edge_pos.le]

end FurtherProofs.Orbifold

end
