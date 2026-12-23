/-
The picture of two layers from a figure that reads a separated position.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictures.Covered
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictures.EndLines
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictures.LayerLegs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictures.StemLine

/-!
# The picture from the facts

A figure that reads a separated position in a frame, shows the lines over the slots and near the
ends the frame over the places of the strands, and has nothing else off the low part, is a picture
of two layers.

This file is a lemma library.

## Main results

* `FurtherProofs.Orbifold.LayerSeparation.LegFacts.exists_legPicture`: the picture.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open CategoryTheory MonoidalCategory
open DefectTQFT.SurgeryHQFT.OpenBook hiding leg
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (restPath)
open Canon.HandlebodyProfile (edge)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {μ : ℝ} {cl : ℝ → ℝ} {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ : ℝ}
  {P : LayerPosition A N Ks ε η r₀} {S : LayerSeparation P d w₁ w₂ σ}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R : ℝ → ℝ × ℝ → ℝ × ℝ} {hc : IsBandLevel g μ cl} {φ : ℝ → ℝ}
  {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F : Figure C} {T : C} {w lev p q η' fin : ℝ}

namespace LayerSeparation.LegFacts

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Beyond the tip the time of a fresh leg rises strictly. -/
theorem strictMonoOn_fresh (hf : S.LegFacts R hc w lev p q η' fin φ) (x : RegionIndex g)
    (c : Bool) :
    StrictMonoOn (fun t => sheetTime c
        (S.legView (R 1) hc (layerTetrahedron hδ hK x c, freshLeg x) t).2.2)
      (Ico (19 / 20 : ℝ) 1) := by
  set γ := S.legView (R 1) hc (layerTetrahedron hδ hK x c, freshLeg x)
  have hd : ∀ t ∈ Ico (19 / 20 : ℝ) 1, HasDerivAt (fun t => sheetTime c (γ t).2.2)
      (outward c * (deriv γ t).2.2) t := fun t ht => by
    have hγ : HasDerivAt γ (deriv γ t) t := ((S.contDiffAt_legView hf.planePath hc
      (.inl ⟨by linarith [ht.1], ht.2⟩) (hf.fresh x c t ht).2.1).differentiableAt
        (by simp)).hasDerivAt
    have hT : HasDerivAt (fun t => (γ t).2.2) (deriv γ t).2.2 t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hγ
    exact (hT.sub_const (1 / 2)).const_mul (outward c)
  exact strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => by
      rw [(hd t (interior_subset ht)).deriv]
      exact (hf.fresh x c t (interior_subset ht)).2.2.2.2.1

/-- **The picture of two layers** in a figure that reads a separated position with these facts:
the coupons of the layers are exact, over the places of the strands the frame keeps the times and
the residual framings to the front, and off the low part there is nothing else. -/
theorem exists_legPicture {P : LayerPosition A N 1 ε η r₀} {S : LayerSeparation P d w₁ w₂ σ}
    (hf : S.LegFacts R hc w lev p q η' fin φ) (hr : 0 < r₀)
    (h : S.ReadsLayers (R 1) hc Φ F T fin) (sl : Fin g → C)
    (coupon : RegionIndex g → Bool → Arrow C)
    (hmem : ∀ x c, ∃ v ∈ F.2, v.2 = coupon x c ∧ ∀ a, v.1 a = Φ (frameRead N id hc (S.move (P.map
      ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) a)))))
    (hplaque : ∀ x c, ∀ a ∈ unitSquare,
      let z := frameRead N (R 1) hc (S.move (P.map
        ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) a)))
      |z.2.2 - 1 / 2| ≤ fin → Φ (frameRead N id hc (S.move (P.map
        ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) a)))) = z)
    (hstrand : ∀ s : RegionStrand g, ∀ z ∈ Ioo (0 : ℝ) 1,
      let o := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) s))
      ContDiffAt ℝ ∞ Φ (o.1, o.2, z) ∧ (Φ (o.1, o.2, z)).2.2 = z ∧
        (∀ v, (fderiv ℝ Φ (o.1, o.2, z) v).2.2 = v.2.2) ∧
        |(Φ (o.1, o.2, z)).2.1 - rayPlace s| < rayGap g ∧
        0 < (fderiv ℝ Φ (o.1, o.2, z)
          (1, frameSlope (g + 2) (regionEmb (reference_le g) s), 0)).1)
    (hslot : ∀ k : Fin g, ∀ z ∈ Ioo (0 : ℝ) 1,
      let o := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inr k)))
      let γ := fun z => Φ (o.1, o.2, z)
      (|z - 1 / 2| ≤ fin → γ z = (1 / 2, rayPlace (.inr k), z)) ∧
        ∃ ν, IsToViewer (deriv γ z) ν ∧
          (γ z, outward (regionFactor T sl (.inr k)).2 • deriv γ z, ν,
            (regionFactor T sl (.inr k)).1) ∈ F.1)
    (hexcess : ∀ (k : Fin g) (z : ℝ), |z - 1 / 2| ≤ p →
      HasExcess (R 1) g N (1 / 2, rayPlace (.inr k), z) (edge * (1 - 4 * p ^ 2) ≤ ·))
    (hfig : ∀ z ∈ F.1, z.1.2.2 ∈ Ioo (0 : ℝ) 1 →
      (∃ k : Fin g,
        let s := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inr k)));
        z.1 = Φ (s.1, s.2, z.1.2.2)) ∨
      (|z.1.2.2 - 1 / 2| < heightTime cl (1 / 2) ∧ HasExcess (R 1) g N z.1 (cl (1 / 2) ≤ ·)) ∨
      ∃ a u, u ∈ Icc (0 : ℝ) 1 ∧ 1 / 2 ≤ S.legHeight a u ∧ S.legHeight a u < 1 ∧
        z.1 = Φ (frameRead N id hc (S.move (P.legPlace a u))) ∧
        z.1.2.2 = (S.legView (R 1) hc a u).2.2)
    (hbox : ∀ v ∈ F.2, (∀ a, |(v.1 a).2.2 - 1 / 2| < heightTime cl (1 / 2) ∧
        HasExcess (R 1) g N (v.1 a) (cl (1 / 2) ≤ ·)) ∨
      ∃ x c, v.2 = coupon x c ∧ range v.1 = (fun a => Φ (frameRead N id hc (S.move (P.map
        ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) a))))) '' unitSquare) :
    ∃ Q : LegPicture F T sl (R 1) N coupon, Q.K = 1 ∧ Q.room = w ∧ Q.r = r₀ := by
  classical
  obtain ⟨hlev0, hp0, hq0, hfin0⟩ := hf.levels_pos
  set τ := fun c => layerTime (S.height (5 / 6 - d)) cl c
  set leg := S.picLeg (R 1) hc φ with hleg
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hold : ∀ x c, leg x c (oldLeg x) = S.legView (R 1) hc
      (layerTetrahedron hδ hK x c, oldLeg x) := fun x c =>
    S.picLeg_of_ne hc φ c (sideLeg_ne x true).2.2
  have hside : ∀ x c right, leg x c (sideLeg x right) = S.legView (R 1) hc
      (layerTetrahedron hδ hK x c, sideLeg x right) := fun x c right =>
    S.picLeg_of_ne hc φ c (sideLeg_ne x right).2.1
  -- the stems
  have hstems : ∀ x c, ∃ stem : ℝ → ℝ × ℝ × ℝ,
      let γ := S.legView (R 1) hc (layerTetrahedron hδ hK x c, oldLeg x)
      ShowsThread F (regionFactor T sl (.inl x)) stem
        {z | sheetTime c z ∈ Icc lev (sheetTime c (γ 1).2.2)} ∧
      stem (γ 1).2.2 = γ 1 ∧
      (∀ z, sheetTime c z ∈ Icc lev (sheetTime c (γ 1).2.2) →
        |(stem z).2.1 - (γ 1).2.1| < w ∧
        layerSide (layerOf x) * (1 / 2 - (stem z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)) ∧
      ∀ u ∈ Icc (1 : ℝ) 2, 1 / 2 ≤ S.legHeight (layerTetrahedron hδ hK x c, oldLeg x) u →
        sheetTime c (γ u).2.2 ≤ sheetTime c (γ 1).2.2 ∧
        (lev ≤ |(γ u).2.2 - 1 / 2| →
          sheetTime c (γ u).2.2 ∈ Icc lev (sheetTime c (γ 1).2.2) ∧ γ u = stem (γ u).2.2) :=
    fun x c => by
    obtain ⟨⟨b, hb, -⟩, -⟩ := mate_oldLeg_freshLeg (hδ := hδ) (hK := hK) x c
    obtain ⟨u₁, hu₁, hbelow, hstem⟩ := hf.stem x c b hb
    obtain ⟨habove, hband, -, -⟩ := hf.screen x c (oldLeg x) 1 hI (.inl rfl)
    exact ReadsLayers.exists_stemLine S hf.planePath sl h x c hb hu₁ hbelow habove hstem
      hf.lev_gt (hf.lev_lt.trans hband.1) (hband.2.trans hf.q_lt).le
  choose stem hstemS hstemT hstemP hstemU using hstems
  -- the lines near the ends
  have hfresh : ∀ x c, ∃ t₂ ∈ Ioo (19 / 20 : ℝ) (φ 1),
      sheetTime c (S.legView (R 1) hc (layerTetrahedron hδ hK x c, freshLeg x) t₂).2.2 = fin ∧
      let o := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inl x)))
      let line := fun z => Φ (o.1, o.2, z)
      ShowsThread F (regionFactor T sl (.inl x)) line {z | sheetTime c z ∈ Ico fin (1 / 2)} ∧
        (∀ z, sheetTime c z ∈ Ico fin (1 / 2) →
          |(line z).2.1 - rayPlace (.inl x)| < rayGap g) ∧
        ∀ t ∈ Ico t₂ 1,
          let y := frameRead N id hc
            (S.move (P.legPlace (layerTetrahedron hδ hK x c, freshLeg x) t))
          sheetTime c y.2.2 ∈ Ico fin (1 / 2) ∧ Φ y = line y.2.2 := fun x c => by
    obtain ⟨hlim, t₁, t₂, ht₁, ht, ht₂, hfin, hpage⟩ := hf.fresh_end x c
    refine ⟨t₂, ⟨by linarith, ht₂⟩, hfin, h.endLine_shown sl x c (regionFactor_legs T sl x c).1
      (hstrand (.inl x)) (by linarith) ht (ht₂.trans hf.slow.2.2.2.2) (fun t htI => ?_) hlim hfin
      hfin0⟩
    obtain ⟨h₁, h₂, -, -, h₃, -, -⟩ := hf.fresh x c t ⟨by linarith [htI.1], htI.2⟩
    exact ⟨h₁.le, h₂, h₃, (hpage t htI).1, (hpage t htI).2⟩
  choose t₂ ht₂ hfin₂ hlineS hlineP hlineE using hfresh
  have hend : ∀ x c, ∀ t ∈ Ico (0 : ℝ) 1,
      let a := (layerTetrahedron hδ hK x c, freshLeg x)
      let o := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inl x)))
      fin ≤ sheetTime c (S.legView (R 1) hc a t).2.2 →
        Φ (frameRead N id hc (S.move (P.legPlace a t))) =
          Φ (o.1, o.2, (S.legView (R 1) hc a t).2.2) := fun x c t ht => by
    intro a o hle
    rcases le_or_gt t (19 / 20) with h20 | h20
    · linarith [(hf.screen x c (freshLeg x) t (Ico_subset_Icc_self ht) (.inr h20)).2.1.2,
        hf.q_lt]
    refine (hlineE x c t ⟨le_of_not_gt fun hlt => ?_, ht.2⟩).2
    have := hf.strictMonoOn_fresh x c ⟨h20.le, ht.2⟩
      ⟨(ht₂ x c).1.le, (ht₂ x c).2.trans hf.slow.2.2.2.2⟩ hlt
    simp only [hfin₂] at this
    exact absurd hle (not_le.2 this)
  have hslots := fun k => slotLine_shown (Φ := Φ) (F := F) (T := T) sl k ⟨hfin0, hf.fin_lt⟩
    fun z hz =>
    ⟨(hstrand (.inr k) z hz).1, (hstrand (.inr k) z hz).2.1, (hstrand (.inr k) z hz).2.2.2.1,
      (hslot k z hz).1, (hslot k z hz).2⟩
  obtain ⟨hcov, hcoup, hcore⟩ := hf.covered h coupon hfig hbox hplaque
    (fun k z hz => (hslot k z hz).1) hexcess stem hstemU hend
  refine ⟨{
    lev := lev
    p := p
    q := q
    η := η'
    lev_pos := hlev0
    lev_lt := hf.lev_lt
    p_lt := hf.p_lt
    q_lt := hf.q_lt.trans hf.fin_lt
    η_pos := hf.excess.1
    fin := fin
    q_lt_fin := hf.q_lt
    fin_lt := hf.fin_lt
    time := τ
    time_smooth := fun c W hW => ((hf.time c).1 W hW).1
    time_deriv := fun c W hW => ((hf.time c).1 W hW).2
    K := 1
    r := r₀
    lam := P.twistScale
    twist := fun x => P.twist x
    one_le_K := le_rfl
    r_pos := hr
    isTwist := P.isTwist
    coupon_mem := fun x c => ?_
    time_band := fun c => (hf.time c).2
    tip := 19 / 20
    tip_mem := by norm_num
    leg := leg
    leg_eq := fun x c j t ht => hf.picLeg_eq x c j ht
    leg_shows := fun x c j => hf.picLeg_shows x c h j
    leg_depth := fun x c j t ht => hf.picLeg_depth x c j ht
    gap := rayGap g
    gap_sep := fun s s' hne => rayGap_sep hne
    room := w
    room_pos := hf.room.1
    room_lt := hf.room.2
    leg_framed := fun x c j t ht => hf.picLeg_framed x c h j ht
    side_join := fun x c right x' l hx => (hf.picLeg_join x c right).1 x' l hx
    side_own := fun x c right t ht => by
      rw [hside]; exact (hf.side x c right t ht).2.2.2.1
    side_other := fun x c right x' hl hne t ht => by
      rw [hside]; exact (hf.side x c right t ht).2.2.2.2.1 x' hl hne
    side_across := fun x c right t ht hx => by
      rw [hside]
      obtain ⟨h₁, h₂⟩ := (hf.side x c right t ht).2.2.2.2.2.1 hx
      exact ⟨h₁, Ioo_subset_Icc_self h₂⟩
    side_rim := fun x c right t ht hx => by
      rw [hside]
      obtain ⟨h₁, h₂, -⟩ := (hf.side x c right t ht).2.2.2.2.2.2 hx
      exact ⟨h₁, h₂⟩
    side_meet := fun x right hx => (hf.picLeg_join x true right).2 hx
    middle_band := fun x c j t ht _ => hf.picLeg_band x c j ht
    fresh_rises := fun x c t ht => hf.picLeg_rises x c ht
    old_falls := fun x c t ht => by rw [hold]; exact hf.old_falls x c t ht
    stem := stem
    stem_shows := fun x c => by rw [hold]; exact hstemS x c
    stem_top := fun x c => by rw [hold]; exact hstemT x c
    slot := fun k z => (1 / 2, rayPlace (.inr k), z)
    slot_shows := fun k => (hslots k).1
    slot_eq := fun _ _ => rfl
    stem_place := fun x c z hz => by
      rw [hold] at hz
      simpa [hf.old_place x c] using (hstemP x c z hz).1
    lev_lt_top := fun x c => by
      rw [hold]
      exact hf.lev_lt.trans (hf.screen x c (oldLeg x) 1 hI (.inl rfl)).2.1.1
    stem_depth := fun x c z hz => by
      rw [hold] at hz
      exact (hstemP x c z hz).2
    leg_place := fun x c j hj t ht => hf.picLeg_place x c hj ht
    endLine := fun s _ z =>
      let o := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) s))
      Φ (o.1, o.2, z)
    end_shows := fun s c => by
      rcases s with x | k
      exacts [hlineS x c, ((hslots k).2 c).1]
    end_place := fun s c z hz => by
      rcases s with x | k
      exacts [hlineP x c z hz, ((hslots k).2 c).2.1 z hz]
    end_join := fun x c => ?_
    slot_join := fun k c => ((hslots k).2 c).2.2
    covered := hcov
    coupons := hcoup
    core_rim := fun x c right hx t ht _ => by
      rw [hside]
      exact ((hf.side x c right t ht).2.2.2.2.2.2 hx).2.2.2.2
    core := hcore }, rfl, rfl, rfl⟩
  · obtain ⟨v, hv, hv₂, hv₁⟩ := hmem x c
    refine ⟨v, hv, hv₂, fun a => ?_⟩
    have hq := (doubleCollar hδ hK).plaque_coord_mem (layerTetrahedron hδ hK x c) a.2
    obtain ⟨hgerm, hband⟩ := hf.coupon x c _ hq
    have hz : frameRead N (R 1) hc (S.move (P.map
        ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) a))) =
        screenPoint x (τ c) (layerScreen (regionAbove x) (P.twist x (DualModel.square (a.1.1,
          if layerPositive x c then a.1.2 else 1 - a.1.2)))) := by
      have := hgerm.self_of_nhds
      rw [positive_layerTetrahedron] at this
      rw [TetraSystem.plaque, positive_layerTetrahedron]
      exact this
    rw [positive_layerTetrahedron] at hband
    rw [hv₁ a, hplaque x c a a.2 (by
      rw [hz]
      exact hf.abs_le_fin c ⟨(hp0.trans hband.1).le, hband.2⟩), hz]
  · obtain ⟨hsm, hid, -, -, -⟩ := hf.slow
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc zero_le_one hsm.continuous.continuousOn
      (show t₂ x c ∈ Icc (φ 0) (φ 1) by
        rw [hid 0 (by norm_num)]
        exact ⟨by linarith [(ht₂ x c).1], (ht₂ x c).2.le⟩)
    have hI₂ : t₂ x c ∈ Ico (19 / 20 : ℝ) 1 :=
      ⟨(ht₂ x c).1.le, (ht₂ x c).2.trans hf.slow.2.2.2.2⟩
    obtain ⟨hlo, hhi, hband, -⟩ := hf.fresh x c (t₂ x c) hI₂
    set a := (layerTetrahedron hδ hK x c, freshLeg x)
    have habs : |(S.legView (R 1) hc a (t₂ x c)).2.2 - 1 / 2| ≤ fin := by
      rw [← abs_sheetTime c, hfin₂ x c, abs_of_pos hfin0]
    have he : leg x c (freshLeg x) t = S.legView (R 1) hc a (t₂ x c) := by
      rw [hleg, S.picLeg_fresh hc φ x c, Function.comp_apply, hφt]
    refine ⟨t, ht, by rw [he, hfin₂], ?_⟩
    rw [he]
    have hgerm := (h.germ a (t₂ x c) ⟨by linarith [hI₂.1], hI₂.2.le⟩ hlo.le hhi habs).self_of_nhds
    exact (hlineE x c (t₂ x c) ⟨le_rfl, hI₂.2⟩).2.symm.trans hgerm

end LayerSeparation.LegFacts

end FurtherProofs.Orbifold

end
