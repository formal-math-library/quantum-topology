/-
The legs of the picture of two layers from the facts of a separated position.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LayerMates
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictures.Facts

/-!
# The legs of the picture

From the facts of a separated position the legs of the picture are turned straight legs up to the
tip, the legs to the sides are shared with the neighbours, those to the ends rise, and a figure
that reads the layers shows all of them in the band of the picture, framed to the viewer.

## Main results

* `FurtherProofs.Orbifold.LayerSeparation.LegFacts.picLeg_shows`: the legs are shown.
* `FurtherProofs.Orbifold.LayerSeparation.LegFacts.picLeg_eq`: they are turned straight legs.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {μ : ℝ} {cl : ℝ → ℝ} {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ : ℝ}
  {P : LayerPosition A N Ks ε η r₀} {S : LayerSeparation P d w₁ w₂ σ}
  {R : ℝ → ℝ × ℝ → ℝ × ℝ} {hc : IsBandLevel g μ cl} {w lev p q η' fin : ℝ} {φ : ℝ → ℝ}

namespace LayerSeparation.LegFacts

variable (hf : S.LegFacts R hc w lev p q η' fin φ)
include hf

/-- The levels are positive. -/
theorem levels_pos : 0 < lev ∧ 0 < p ∧ 0 < q ∧ 0 < fin := by
  have h := (heightTime_nonneg cl (1 / 2)).trans_lt hf.lev_gt
  exact ⟨h, h.trans hf.lev_lt, (h.trans hf.lev_lt).trans hf.p_lt,
    ((h.trans hf.lev_lt).trans hf.p_lt).trans hf.q_lt⟩

/-- The slower parameter rises inside the leg. -/
theorem slow_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    φ t ∈ Ico (0 : ℝ) 1 ∧ 0 < deriv φ t ∧ (19 / 20 ≤ t → 19 / 20 ≤ φ t) := by
  obtain ⟨hsm, hid, -, hd, h1⟩ := hf.slow
  have hmono : StrictMonoOn φ (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hsm.continuous.continuousOn fun s hs => hd s (interior_subset hs)
  refine ⟨⟨?_, ?_⟩, hd t ht, fun h => ?_⟩
  · have := hmono.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1
    rwa [hid 0 (by norm_num)] at this
  · exact (hmono.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2).trans_lt h1
  · have := hmono.monotoneOn (show (19 / 20 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) ht h
    rwa [hid _ (by norm_num)] at this

variable (x : RegionIndex g) (c : Bool)

/-- Away from the ends the picture has the separated legs. -/
theorem picLeg_eventuallyEq (j : Fin 4) {t : ℝ} (ht : t < 24 / 25) :
    S.picLeg (R 1) hc φ x c j =ᶠ[𝓝 t]
      S.legView (R 1) hc (layerTetrahedron hδ hK x c, j) := by
  by_cases hj : j = freshLeg x
  · subst hj
    rw [S.picLeg_fresh hc φ x c]
    filter_upwards [Iio_mem_nhds ht] with s hs
    rw [comp_apply, hf.slow.2.1 s (le_of_lt hs)]
  · rw [S.picLeg_of_ne hc φ c hj]

/-- **Up to the tip the legs are the turned straight legs on the screen.** -/
theorem picLeg_eq (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (19 / 20)) :
    S.picLeg (R 1) hc φ x c j =ᶠ[𝓝 t] fun s =>
      screenPoint x (layerTime (S.height (5 / 6 - d)) cl c)
        (layerScreen (regionAbove x) (P.twist x (DualModel.leg j s))) :=
  (hf.picLeg_eventuallyEq x c j (ht.2.trans_lt (by norm_num))).trans
    (hf.turned x c j t ⟨ht.1, ht.2.trans_lt (by norm_num)⟩ (.inr ht.2)).2

/-- **Up to the tip the legs are in the band of the squash.** -/
theorem picLeg_band (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (19 / 20)) :
    sheetTime c (S.picLeg (R 1) hc φ x c j t).2.2 ∈ Ioo p q := by
  rw [(hf.picLeg_eventuallyEq x c j (ht.2.trans_lt (by norm_num))).eq_of_nhds]
  exact (hf.screen x c j t ⟨ht.1, ht.2.trans (by norm_num)⟩ (.inr ht.2)).2.1

/-- A time of the band of the squash is among the described times. -/
theorem abs_le_fin {T : ℝ} (hT : sheetTime c T ∈ Ico 0 q) : |T - 1 / 2| ≤ fin := by
  rw [← abs_sheetTime c T, abs_of_nonneg hT.1]
  exact (hT.2.trans hf.q_lt).le

/-- The turned legs are seen immersed, framed to the viewer. -/
theorem turned_seen (j : Fin 4) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hj : j = oldLeg x ∨ t ≤ 19 / 20) :
    let γ := S.legView (R 1) hc (layerTetrahedron hδ hK x c, j)
    (deriv γ t).2 ≠ 0 ∧ IsToViewer (deriv γ t)
      (fderiv ℝ (fun u => frameRead N (R 1) hc
          (S.move (P.map ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) u))))
        (DualModel.leg j t) (DualModel.legFraming j t)) := by
  intro γ
  obtain ⟨hgerm, heq⟩ := hf.turned x c j t ht hj
  have hv := P.twist_viewed x (layerTime (S.height (5 / 6 - d)) cl c)
    (fun W hW => ⟨((hf.time c).1 W hW).1.differentiableAt (by simp), fun h0 => by
      simpa [h0] using ((hf.time c).1 W hW).2⟩) j t (Ico_subset_Icc_self ht)
  obtain ⟨hne, hview⟩ := hv
  have hF := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hgerm
  rw [show deriv γ t = _ from heq.deriv_eq, hF]
  refine ⟨hne, ?_⟩
  have h := hview 1 one_pos 0
  rw [one_smul, zero_smul, add_zero] at h
  exact h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F : Figure C} {T : C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **A turned leg is framed as in the model.** -/
theorem picLeg_framed (h : S.ReadsLayers (R 1) hc Φ F T fin) (j : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (19 / 20)) :
    (S.picLeg (R 1) hc φ x c j t,
      outward (layerPositive x c == DualModel.isUpper j) •
        deriv (S.picLeg (R 1) hc φ x c j) t,
      fderiv ℝ (fun u => screenPoint x (layerTime (S.height (5 / 6 - d)) cl c)
          (layerScreen (regionAbove x) (P.twist x u)))
        (DualModel.leg j t) (DualModel.legFraming j t), T) ∈ F.1 := by
  have hlt : t < 1 := ht.2.trans_lt (by norm_num)
  have hI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, hlt.le⟩
  obtain ⟨hgerm, -⟩ := hf.turned x c j t ⟨ht.1, hlt⟩ (.inr ht.2)
  obtain ⟨hlo, hband, -, -⟩ := hf.screen x c j t hI (.inr ht.2)
  have e := hf.picLeg_eventuallyEq x c j (ht.2.trans_lt (by norm_num : (19 / 20 : ℝ) < 24 / 25))
  set o := outward (layerPositive x c == DualModel.isUpper j) with hodef
  have hm := h.ribbon_mem (a := (layerTetrahedron hδ hK x c, j)) ⟨ht.1, hlt⟩ hlo.le
    (S.legHeight_lt_one _ ⟨ht.1, hlt⟩)
    (hf.abs_le_fin c ⟨(hf.levels_pos.2.1.trans hband.1).le, hband.2⟩)
    (e := layerPositive x c == DualModel.isUpper j) (s := 1) (by
      rw [positive_layerTetrahedron, ← hodef, mul_one]
      rcases Bool.eq_false_or_eq_true (layerPositive x c == DualModel.isUpper j) with h' | h' <;>
        simp [hodef, h', outward]) one_pos 0
  rw [e.eq_of_nhds, e.deriv_eq, ← Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hgerm]
  simpa using hm

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A leg to a side is shown near its face. -/
theorem side_shown (h : S.ReadsLayers (R 1) hc Φ F T fin) (right : Bool) {t : ℝ}
    (ht : t ∈ Icc (19 / 20 : ℝ) 1)
    (hfin : |(S.legView (R 1) hc (layerTetrahedron hδ hK x c, sideLeg x right) t).2.2 - 1 / 2| ≤
      fin) :
    let a := (layerTetrahedron hδ hK x c, sideLeg x right)
    let γ := S.legView (R 1) hc a
    let e := (doubleCollar hδ hK).outgoing a
    ContDiffAt ℝ ∞ γ t ∧ (deriv γ t).2 ≠ 0 ∧
      ∃ ν, IsToViewer (deriv γ t) ν ∧ (γ t, outward e • deriv γ t, ν, T) ∈ F.1 := by
  intro a γ e
  obtain ⟨b, hab⟩ : ∃ b, (doubleCollar hδ hK).mate a = some b := by
    rcases hx : regionAcross x
        (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) with _ | ⟨x', l⟩
    exacts [⟨_, (mate_sideLeg x c right).2 hx⟩, ⟨_, (mate_sideLeg x c right).1 x' l hx⟩]
  obtain ⟨⟨hlo, hhi⟩, -, hview, -, -, hin, hrim⟩ := hf.side x c right t ht
  have hτ : (deriv γ t).2 ≠ 0 := fun h0 => by
    have h₁ : (deriv γ t).2.1 = 0 := by rw [h0]; rfl
    have h₂ : (deriv γ t).2.2 = 0 := by rw [h0]; rfl
    rcases hx : regionAcross x
        (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) with _ | ⟨x', l⟩
    · simpa [γ, a, h₂] using (hrim hx).1
    · simpa [γ, a, h₁] using (hin (by rw [hx]; rfl)).1
  obtain ⟨hsew, -, hone⟩ := exists_sewFraming_eq S hf.planePath hc hab
  exact h.face_shown hf.planePath hab ⟨by linarith [ht.1], ht.2⟩ hlo.le hhi hfin
    (fun hlt => hsew t ⟨by linarith [ht.1], hlt⟩ hhi) (fun e1 => hone (e1 ▸ hhi)) hτ (hview b hab)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The old leg is shown at its face. -/
theorem old_shown (h : S.ReadsLayers (R 1) hc Φ F T fin)
    (hfin : |(S.legView (R 1) hc (layerTetrahedron hδ hK x c, oldLeg x) 1).2.2 - 1 / 2| ≤ fin) :
    let a := (layerTetrahedron hδ hK x c, oldLeg x)
    let γ := S.legView (R 1) hc a
    let e := (doubleCollar hδ hK).outgoing a
    ContDiffAt ℝ ∞ γ 1 ∧ (deriv γ 1).2 ≠ 0 ∧
      ∃ ν, IsToViewer (deriv γ 1) ν ∧ (γ 1, outward e • deriv γ 1, ν, T) ∈ F.1 := by
  intro a γ e
  obtain ⟨⟨b, hab, -⟩, -⟩ := mate_oldLeg_freshLeg (hδ := hδ) (hK := hK) x c
  obtain ⟨u₁, hu₁, -, hstem⟩ := hf.stem x c b hab
  obtain ⟨hhi, -, hd, -, -, -, hview⟩ := hstem 1 (left_mem_Icc.2 hu₁.1.le)
  exact h.face_shown hf.planePath hab (right_mem_Icc.2 zero_le_one)
    (hf.screen x c (oldLeg x) 1 (right_mem_Icc.2 zero_le_one) (.inl rfl)).1.le hhi hfin
    (fun h1 => absurd h1 (lt_irrefl 1))
    (fun _ => (exists_sewFraming_eq S hf.planePath hc hab).2.2 hhi)
    (fun h0 => by simp [h0] at hd) hview

/-- **A figure that reads the layers shows the legs of the picture.** -/
theorem picLeg_shows (h : S.ReadsLayers (R 1) hc Φ F T fin) (j : Fin 4) :
    let γ := S.picLeg (R 1) hc φ x c j
    ShowsPath F T (layerPositive x c == DualModel.isUpper j) γ
      (Icc 0 1 ∩ {t | (γ t).2.2 ∈ Icc (1 / 2 - fin) (1 / 2 + fin)}) := by
  rintro γ t ⟨ht, hband⟩
  have hfin : |(γ t).2.2 - 1 / 2| ≤ fin := abs_le.2 ⟨by linarith [hband.1], by linarith [hband.2]⟩
  rw [← outgoing_layerTetrahedron (hδ := hδ) (hK := hK) x c j]
  by_cases hj : j = freshLeg x
  · subst hj
    simp only [γ, S.picLeg_fresh hc φ x c, comp_apply] at hfin ⊢
    obtain ⟨hmem, hd, -⟩ := hf.slow_mem ht
    rcases le_or_gt (φ t) (19 / 20) with hle | hgt
    · obtain ⟨hτ, hν⟩ := hf.turned_seen x c (freshLeg x) hmem (.inr hle)
      exact h.leg_shown hf.planePath hf.slow.1.contDiffAt hd hmem
        (hf.screen x c (freshLeg x) _ (Ico_subset_Icc_self hmem) (.inr hle)).1.le hfin hτ hν
    · obtain ⟨hlo, -, -, -, hd', -, hν⟩ := hf.fresh x c (φ t) ⟨hgt.le, hmem.2⟩
      exact h.leg_shown hf.planePath hf.slow.1.contDiffAt hd hmem hlo.le hfin
        (fun h0 => by simp [h0] at hd') hν
  simp only [γ, S.picLeg_of_ne hc φ c hj] at hfin ⊢
  by_cases hold : j = oldLeg x ∨ t ≤ 19 / 20
  · rcases ht.2.lt_or_eq with hlt | rfl
    · obtain ⟨hτ, hν⟩ := hf.turned_seen x c j ⟨ht.1, hlt⟩ hold
      exact h.leg_shown (φ := id) hf.planePath contDiffAt_id (by simp) ⟨ht.1, hlt⟩
        (hf.screen x c j t ht hold).1.le hfin hτ hν
    · obtain rfl : j = oldLeg x := hold.resolve_right (by norm_num)
      exact hf.old_shown x c h hfin
  simp only [not_or, not_le] at hold
  obtain ⟨right, rfl⟩ := ((leg_old_fresh_or_side x j).resolve_left hold.1).resolve_left hj
  exact hf.side_shown x c h right ⟨hold.2.le, ht.2⟩ hfin

/-- **The legs run at the depth of their layer.** -/
theorem picLeg_depth (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    layerSide (layerOf x) * (1 / 2 - (S.picLeg (R 1) hc φ x c j t).1) ∈
      Icc (1 / 32 : ℝ) (1 / 10) := by
  by_cases hj : j = freshLeg x
  · subst hj
    rw [S.picLeg_fresh hc φ x c, comp_apply]
    obtain ⟨hmem, -, -⟩ := hf.slow_mem ht
    rcases le_or_gt (φ t) (19 / 20) with hle | hgt
    · exact (hf.screen x c (freshLeg x) _ (Ico_subset_Icc_self hmem) (.inr hle)).2.2.1
    · exact (hf.fresh x c (φ t) ⟨hgt.le, hmem.2⟩).2.2.2.2.2.1
  rw [S.picLeg_of_ne hc φ c hj]
  by_cases hold : j = oldLeg x ∨ t ≤ 19 / 20
  · exact (hf.screen x c j t ht hold).2.2.1
  simp only [not_or, not_le] at hold
  obtain ⟨right, rfl⟩ := ((leg_old_fresh_or_side x j).resolve_left hold.1).resolve_left hj
  exact (hf.side x c right t ⟨hold.2.le, ht.2⟩).2.1

/-- **The old and the fresh legs stay at the place of their triangle.** -/
theorem picLeg_place {j : Fin 4} (hj : j = oldLeg x ∨ j = freshLeg x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |(S.picLeg (R 1) hc φ x c j t).2.1 - rayPlace (.inl x)| < w := by
  rcases hj with rfl | rfl
  · rw [S.picLeg_of_ne hc φ c (sideLeg_ne x true).2.2]
    exact (hf.screen x c _ t ht (.inl rfl)).2.2.2 (.inl rfl)
  · rw [S.picLeg_fresh hc φ x c, comp_apply]
    obtain ⟨hmem, -, -⟩ := hf.slow_mem ht
    rcases le_or_gt (φ t) (19 / 20) with hle | hgt
    · exact (hf.screen x c _ _ (Ico_subset_Icc_self hmem) (.inr hle)).2.2.2 (.inr rfl)
    · rw [(hf.fresh x c (φ t) ⟨hgt.le, hmem.2⟩).2.2.2.1, sub_self, abs_zero]
      exact hf.room.1

/-- **The fresh legs rise beyond the tip.** -/
theorem picLeg_rises {t : ℝ} (ht : t ∈ Icc (19 / 20 : ℝ) 1) :
    0 < outward c * (deriv (S.picLeg (R 1) hc φ x c (freshLeg x)) t).2.2 := by
  obtain ⟨hmem, hd, hge⟩ := hf.slow_mem (⟨by linarith [ht.1], ht.2⟩ : t ∈ Icc (0 : ℝ) 1)
  rw [S.picLeg_fresh hc φ x c, deriv.scomp t
    ((S.contDiffAt_legView hf.planePath hc (.inl hmem)
      (S.legHeight_lt_one _ hmem)).differentiableAt (by simp))
    (hf.slow.1.contDiffAt.differentiableAt (by simp))]
  simp only [Prod.smul_snd, smul_eq_mul, mul_left_comm (outward c)]
  exact mul_pos hd (hf.fresh x c (φ t) ⟨hge ht.1, hmem.2⟩).2.2.2.2.1

/-- **Neighbours share the ends of their side legs**, and at a rim the two sheets do, at the middle
time. -/
theorem picLeg_join (right : Bool) :
    let l := bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)
    (∀ x' m, regionAcross x l = some (x', m) →
      S.picLeg (R 1) hc φ x c (sideLeg x right) 1 =
        S.picLeg (R 1) hc φ x' c (sideLeg x' right) 1) ∧
    (regionAcross x l = none →
      S.picLeg (R 1) hc φ x false (sideLeg x right) 1 =
        S.picLeg (R 1) hc φ x true (sideLeg x right) 1 ∧
      (S.picLeg (R 1) hc φ x true (sideLeg x right) 1).2.2 = 1 / 2) := by
  have key : ∀ {a b : Fin (doubleCollar hδ hK).card × Fin 4},
      (doubleCollar hδ hK).mate a = some b →
        S.legView (R 1) hc a 1 = S.legView (R 1) hc b 1 := fun {a b} hab => by
    simp only [legView]
    rw [P.legPlace_mate hab 1, show (2 : ℝ) - 1 = 1 by norm_num]
  intro l
  refine ⟨fun x' m hx => ?_, fun hx => ?_⟩
  · rw [S.picLeg_of_ne hc φ c (sideLeg_ne x right).2.1,
      S.picLeg_of_ne hc φ c (sideLeg_ne x' right).2.1]
    exact key ((mate_sideLeg x c right).1 x' m hx)
  · simp only [S.picLeg_of_ne hc φ _ (sideLeg_ne x right).2.1]
    exact ⟨key ((mate_sideLeg x false right).2 hx),
      ((hf.side x true right 1 (by norm_num)).2.2.2.2.2.2 hx).2.2.2.1⟩

end LayerSeparation.LegFacts

end FurtherProofs.Orbifold

end
