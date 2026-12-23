/-
The members of the two families of the slide along a band.
-/
import Canon.DGGPR.Proofs.Local.RowExistence
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.Halves
import Canon.DGGPR.Proofs.Spanning.Compression.SurgeryTradeData
import Canon.DGGPR.Proofs.Spanning.Finger.Pushed
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.SlideFigure
import Canon.Lemmas.DGGPR.Operations.Gluing
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The families of the slide

Beside the new core, a coupon on the core and on the vertical over the mark of the band is in one
cube family with the core cut by pairs `π : G ⟶ a`, `ι : a ⟶ G`; each of the latter is in one
cube family with the core of colour `a`, which is glued from the two halves at the middle level.

## Main results

* `DGGPR.Spanning.BandSurgery.isCubeFamilyIn_slide`.
* `DGGPR.Spanning.BandSurgery.LevelCut.exists_slideFamilies`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB

noncomputable section

universe w v u

namespace DGGPR.Spanning.BandSurgery

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The rest of the core and the verticals are outside the chart about the rest of the core. -/
theorem slideRest_notMem (B : BandSurgery S) (a : C) :
    ∀ z ∈ (B.slideRest a).1, z.1 ∉ B.slideChart '' columnSlab := by
  rintro z hz ⟨p, ⟨⟨-, hp⟩, ht⟩, e⟩
  have hd : p.2.2 ∈ slideDomain := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases hz with hz | ⟨-, θ, ⟨z₀, hz₀, rfl⟩, eθ⟩
  · obtain ⟨q, hq, t, -, a, -, b, -, c, rfl⟩ := hz
    exact B.stripMap_ne_carriedPoint (slideScale_pos hd) (cos_slideAngle_mul_lt_two hd) hp.2 hq t e
  · obtain ⟨hm, -⟩ := B.coreMap_eq_iff.1 (e.trans eθ.symm)
    have hang : (slideAngle p.2.2 : Real.Angle) = columnAngle z₀ :=
      B.coreMap_axis_eq_iff.1 (B.coreMap_eq_iff.2 ⟨hm, rfl⟩)
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    have h1 := strictMono_slideAngle ht.1
    have h2 := strictMono_slideAngle ht.2
    rw [slideAngle_low (t := -1) (by norm_num)] at h1
    rw [slideAngle_high (t := 2) (by norm_num)] at h2
    simp only [columnAngle] at h1 h2 hn
    obtain ⟨h3, h4⟩ := hz₀
    have h5 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h6 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
    norm_cast at h5 h6
    omega

/-- Cobordisms on the surgered cylinder with the figures of expressions in the chart about the
rest of the core form a cube family there. -/
theorem isCubeFamilyIn_slide (B : BandSurgery S) (a : C) {ι : Type w}
    (T : ι → CobordismGraph (S := S) (S' := S) B.manifold) (n : ℤ)
    (E : ι → RibbonDiagramB C (.of (a, true)) (.of (a, true)))
    (hT : ∀ i, (T i).figure = B.slideRest a ⊔
      Figure.image (𝓡∂ (2 + 1)) B.slideChart (columnFigure (E i))) :
    IsCubeFamilyIn (fun i => (⟨B.manifold, T i, n⟩ : DecoratedCobordism S S)) E B.manifold
      B.slideChart {p | p.2.2 ∈ slideDomain} (B.slideRest a) n where
  isOpen := isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)
  column_subset p hp := ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  contMDiffOn := B.contMDiffOn_stripMap isOpen_Ioo contDiff_slideAngle.contDiffOn
    contDiffOn_slideScale
  injOn := B.injOn_stripMap (strictMono_slideAngle.strictMonoOn _)
    (fun _ ht => (slideScale_pos ht).ne') fun _ hs _ ht => slideAngle_sub_lt hs ht
  preservesAt p hp := by
    obtain ⟨⟨d, hd, hφ⟩, hρ, hρ0⟩ := slideScale_hyp hp
    exact B.preservesAt_stripMap hφ hρ hd hρ0.ne'
  rest_ribbons := B.slideRest_notMem a
  rest_coupons _ hw := hw.elim
  member i := ⟨Diffeomorph.refl _ _ _, ⟨fun x => B.manifold.orientation.preservesAt_id x,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩, rfl,
    (BordismFigure.map_id_eq _).trans (hT i)⟩

variable {B : BandSurgery S} {γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier}
  {c : γ.CutAndCap} (K : LevelCut B c)

/-- **The surgered cylinder with the core of colour `a`** is glued from the two halves at the
middle level. -/
theorem LevelCut.exists_coreHalves (hc : c.band = B.band) (a : C)
    (T : CobordismGraph (S := S) (S' := S) B.manifold)
    (hT : T.figure = B.verticals ⊔ Spanning.coreFigure B.upTube a) (n : ℤ) :
    ∃ (lower : DecoratedCobordism S (K.middle hc a))
      (upper : DecoratedCobordism (K.middle hc a) S),
      lower.IsAdmissible ∧ upper.IsAdmissible ∧ lower.IsGluing upper ⟨B.manifold, T, n⟩ := by
  obtain ⟨T₁, T₂, h₁, h₂⟩ := K.exists_halves hc a
  obtain ⟨n₂, hg⟩ := K.exists_isGluing hc h₁ (T := T) (T₂ := T₂) (h₂.trans (by rw [hT]))
    (by rw [hT]) (fun w hw => by rw [hT, startFigure_snd] at hw; exact hw.elim) n
  exact ⟨_, _, K.isAdmissible_lower hc a T₁ 0, K.isAdmissible_upper hc a T₂ n₂, hg⟩

/-- **The families of the slide.** -/
theorem LevelCut.exists_slideFamilies (hc : c.band = B.band) {G : C}
    (f : RibbonDiagramB.obj (B.startRow G) ⟶ RibbonDiagramB.obj (B.startRow G))
    {I : Type*} (a : I → C) {J : Type w} (idx : J → I) (π : ∀ j, G ⟶ a (idx j))
    (ι : ∀ j, a (idx j) ⟶ G) :
    ∃ (V : Option J → DecoratedCobordism S S) (A : I → DecoratedCobordism S S)
      (lower : ∀ i, DecoratedCobordism S (K.middle hc (a i)))
      (upper : ∀ i, DecoratedCobordism (K.middle hc (a i)) S)
      (W : DecoratedCobordism S S) (τ : Fin 1 → Circle × ℂ → (V none).toBordismB.carrier)
      (σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier)
      (ψ : (V none).toBordismB.carrier → W.toBordismB.carrier)
      (χ : ℝ × ℝ × ℝ → (V none).toBordismB.carrier)
      (U : Set (ℝ × ℝ × ℝ)) (graph rest : BordismFigure C (V none).toBordismB.carrier),
      (∀ o, (V o).IsAdmissible) ∧
      IsCubeFamily V (fun o => o.elim (RibbonDiagramB.coupon (B.startRow G) (B.startRow G) f)
        fun j => (columnPair (π j) (ι j)).tensor
          (RibbonDiagramB.id (.of (B.mark.colour, B.mark.positive)))) ∧
      (∀ j, IsCubeFamily ![V (some j), A (idx j)]
        ![slidePair (π j) (ι j), RibbonDiagramB.id (.of (a (idx j), true))]) ∧
      (∀ i, (lower i).IsAdmissible ∧ (upper i).IsAdmissible ∧
        (lower i).IsGluing (upper i) (A i)) ∧
      W.IsAdmissible ∧ W.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) ∧
      IsSurgeryTrade (B.startRow G) f G (V none) W τ σ ψ χ U graph rest ∧
      ∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle (τ 0) ∧
        χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle (τ 0) := by
  have hrefl : CGP.IsBordismEquiv B.manifold B.manifold (Diffeomorph.refl _ _ _) :=
    ⟨fun x => B.manifold.orientation.preservesAt_id x, ⟨1, one_pos, fun _ _ => rfl⟩,
      ⟨1, one_pos, fun _ _ => rfl⟩⟩
  obtain ⟨T₀, hT₀⟩ := B.exists_startGraph G
  obtain ⟨l₀, u₀, hl₀, hu₀, hg₀⟩ := K.exists_coreHalves hc G T₀ hT₀ 0
  have hstart : IsCubeFamilyIn
      (fun _ : Unit => (⟨B.manifold, T₀, 0⟩ : DecoratedCobordism S S))
      (fun _ => RibbonDiagramB.id (FreeMonoidalCategory.tensor (.of (G, true))
        (.of (B.mark.colour, B.mark.positive))))
      B.manifold B.columnChart columnRegion (B.restFigure G) 0 :=
    ⟨isOpen_columnRegion, column_subset_columnRegion, B.contMDiffOn_columnChart,
      B.injOn_columnChart, fun _ hp => B.preservesAt_columnChart hp, fun _ hz => hz.2,
      fun _ hw => hw.elim, fun _ => ⟨Diffeomorph.refl _ _ _, hrefl, rfl,
        (BordismFigure.map_id_eq _).trans (hT₀.trans (B.verticals_sup_core_eq G))⟩⟩
  obtain ⟨V₀, hV₀, hadm⟩ := exists_isCubeFamilyIn_of_row hstart
    (fun o : Option J => o.elim (RibbonDiagramB.coupon (B.startRow G) (B.startRow G) f)
      fun j => (columnPair (π j) (ι j)).tensor
        (RibbonDiagramB.id (.of (B.mark.colour, B.mark.positive))))
  choose φ hφ hn hfig using fun o => hV₀.member (some o)
  let T : Option J → CobordismGraph (S := S) (S' := S) B.manifold :=
    fun o => (V₀ o).graph.map (φ o) (hφ o)
  have hTfig : ∀ o, (T o).figure = _ := fun o =>
    ((V₀ o).graph.figure_map (φ o) (hφ o)).trans (hfig o)
  let V : Option J → DecoratedCobordism S S := fun o => ⟨B.manifold, T o, 0⟩
  have hiso : ∀ o, (V₀ o).IsDiffeomorphic (V o) := fun o =>
    ⟨φ o, hφ o, ((V₀ o).graph.figure_map (φ o) (hφ o)).symm, hn o⟩
  have hVfam : IsCubeFamilyIn V (fun o : Option J => o.elim
      (RibbonDiagramB.coupon (B.startRow G) (B.startRow G) f)
      fun j => (columnPair (π j) (ι j)).tensor
        (RibbonDiagramB.id (.of (B.mark.colour, B.mark.positive))))
      B.manifold B.columnChart columnRegion (B.restFigure G) 0 :=
    ⟨hstart.isOpen, hstart.column_subset, hstart.contMDiffOn, hstart.injOn, hstart.preservesAt,
      hstart.rest_ribbons, hstart.rest_coupons, fun o => ⟨Diffeomorph.refl _ _ _, hrefl, rfl,
        (BordismFigure.map_id_eq _).trans (hTfig o)⟩⟩
  choose Ta hTa using fun i => B.exists_startGraph (a i)
  choose lower upper hl hu hg using fun i => K.exists_coreHalves hc (a i) (Ta i) (hTa i) 0
  obtain ⟨W, σ, ψ, hW, hcyl, htr⟩ := B.exists_isSurgeryTrade G f (T none) 0 (hTfig none)
  refine ⟨V, fun i => ⟨B.manifold, Ta i, 0⟩, lower, upper, W, fun _ => B.upTube, σ, ψ,
    B.columnChart, columnRegion, B.verticals, B.restFigure G,
    fun o => DecoratedCobordism.IsAdmissible.of_isDiffeomorphic
      (hadm o (hg₀.isAdmissible hl₀ hu₀)) (hiso o),
    ⟨_, _, _, _, _, hVfam⟩, fun j => ?_, fun j => ⟨hl j, hu j, hg j⟩, hW, hcyl, htr,
    fun t ht => B.columnLines_core ht⟩
  refine ⟨B.manifold, B.slideChart, {p | p.2.2 ∈ slideDomain}, B.slideRest (a (idx j)), 0, ?_⟩
  convert isCubeFamilyIn_slide B (a (idx j)) ![T (some j), Ta (idx j)] 0
    ![slidePair (π j) (ι j), RibbonDiagramB.id (.of (a (idx j), true))] (fun i => ?_) using 1
  · funext i
    fin_cases i <;> rfl
  · fin_cases i
    · exact (hTfig (some j)).trans (B.slideFigure_eq (π j) (ι j))
    · exact (hTa (idx j)).trans (B.verticals_sup_core_eq_slide (a (idx j)))

end DGGPR.Spanning.BandSurgery

end
