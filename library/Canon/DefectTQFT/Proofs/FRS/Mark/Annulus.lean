/-
The invariance in annuli around insertions from loops around the fragments.
-/
import Canon.DefectTQFT.Proofs.FRS.Mark.Radial
import Canon.DefectTQFT.Proofs.FRS.Mark.Upright
import Canon.DefectTQFT.Proofs.FRS.Realisation.MarkMove
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.ZoneSqueeze
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Annulus
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Rim
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Collar

/-!
# The invariance in annuli

The disc of an annulus is enlarged by a collar, both networks are framed upwards around it and the
cut is continued into the collars on both sides.  In coordinates twisted so that the cut is a radius
the fragment is still a radius inside, where loops are added, so the invariance across a radius
applies.

## Main results

* `DefectTQFT.FRS.isAnnulusInvariant`: the invariance from loops around the fragments.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set Filter Metric DGGPR
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open _root_.DefectTQFT.Net (polar IsSlitCrossing)

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- A looped network is looped in coordinates which agree inside the ring. -/
theorem IsLooped.congr_disc {N K : Network X} {Z W : Net.Disc X.carrier} {α σ r R : ℝ}
    (h : IsLooped D N K Z α σ r R) (hW : W.radius < W.centre 0) (hr : 0 ≤ r)
    (hce : W.centre = Z.centre) (hRW : R < W.radius)
    (hpt : ∀ x, ∀ S ⊆ closedBall Z.centre R, (x ∈ W.chart.source ∧ W.coord x ∈ S) ↔
      (x ∈ Z.chart.source ∧ Z.coord x ∈ S))
    (heq : ∀ x ∈ Z.chart.source, dist (Z.coord x) Z.centre ≤ R → W.coord x = Z.coord x)
    (hsymm : ∀ z, dist z Z.centre ≤ R → W.coord.symm z = Z.coord.symm z) :
    IsLooped D N K W α σ r R := by
  have hring : W.openRing r R = Z.openRing r R := Set.ext fun x => by
    rw [Net.Disc.openRing, Net.Disc.openRing, hce]
    exact hpt x _ fun z hz => mem_closedBall.2 hz.2.le
  have hslit : W.slitRegion α r R = Z.slitRegion α r R := Set.ext fun x => by
    rw [Net.Disc.slitRegion, Net.Disc.slitRegion, hce]
    exact hpt x _ fun z hz => mem_closedBall.2 hz.1.2.le
  refine ⟨h.region, ?_, fun U hU ρ hρ hsub => h.planar U hU ρ hρ fun x hx hd => ?_, ?_,
    hslit.symm ▸ h.connected⟩
  · obtain ⟨a, b, ha, hab, hb, hag⟩ := h.agree
    refine ⟨a, b, ha, hab, hb, ?_⟩
    rwa [hce, image_congr (g := Z.coord.symm) fun z hz =>
      hsymm z ((mem_closedBall.1 hz.1).trans hb.le)]
  · have hd' := heq x hx hd.le
    have := hsub x ((hpt x _ Subset.rfl).2 ⟨hx, mem_closedBall.2 hd.le⟩).1
      (by rw [hd', hce]; exact hd)
    rwa [hd', hce] at this
  · obtain ⟨d, hd, honce, harc, hσ⟩ := h.crossing
    have hp : ∀ ρ ∈ Ioo r R, W.coord.symm (polar W.centre ρ α) =
        Z.coord.symm (polar Z.centre ρ α) := fun ρ hρ => by
      rw [hce, hsymm _ (by rw [Net.dist_polar, abs_of_nonneg (hr.trans hρ.1.le)]; exact hρ.2.le)]
    set x := Z.coord.symm (polar Z.centre d α) with hx
    have hxW : x ∈ W.openPart ∧ dist (W.coord x) W.centre = d := by
      obtain ⟨h1, h2⟩ := Net.Disc.polar_point hW ⟨(hr.trans_lt hd.1).le, hd.2.le.trans hRW.le⟩ α
      rw [hp d hd] at h1 h2
      refine ⟨⟨h1.1, ?_⟩, ?_⟩
      · rw [mem_preimage, mem_ball, h2, Net.dist_polar, abs_of_pos (hr.trans_lt hd.1)]
        exact hd.2.trans hRW
      · rw [h2, Net.dist_polar, abs_of_pos (hr.trans_lt hd.1)]
    have hev : ∀ᶠ y in 𝓝 x, W.coord y = Z.coord y := by
      filter_upwards [(hring ▸ W.isOpen_openRing r R : IsOpen (Z.openRing r R)).eventually_mem
        (hring ▸ (⟨hxW.1.1, show dist (W.coord x) W.centre ∈ Ioo r R from hxW.2.symm ▸ hd⟩ :
          x ∈ W.openRing r R))] with y hy
      exact heq y hy.1 hy.2.2.le
    refine ⟨d, hd, fun ρ hρ => by rw [hp ρ hρ]; exact honce ρ hρ, ?_, ?_⟩
    · rw [hp d hd]
      exact harc.congr_disc hxW.1 hce hev
    · rw [hp d hd]
      exact hσ.congr_disc hce hev

/-- A carried network keeps being carried with other framings of the same figures. -/
theorem isCarried_congr {N N' : Network X} {M : DecoratedCobordism DecoratedSurface.empty D.surface}
    (h : IsCarried D N M) (h1 : N'.strandFigure D.height = N.strandFigure D.height)
    (h2 : N'.couponFigure = N.couponFigure) : IsCarried D N' M := by
  obtain ⟨hw, e, he, e1, e2⟩ := h
  exact ⟨hw, e, he, e1.trans h1.symm, e2.trans h2.symm⟩

/-- A part which is level in an open set, with the coupons in an annulus where it is planar, is
planar on a closed part of it with other framings of the same figures. -/
theorem exists_planar_reframed {N : Network X} (hN : N.IsInRegion D) {L K S U : Set X.carrier}
    (hL : IsOpen L) (hlev : N.IsLevelIn L) (hK : IsClosed K) (hKL : K ⊆ L) (hUK : U ⊆ K)
    (hSU : S ⊆ U) (hS : N.IsPlanarIn S)
    (hc : ∀ c, ∀ q ∈ unitSquare, N.plaque c q ∈ U → N.plaque c '' unitSquare ⊆ S) :
    ∃ N₂ : Network X, N₂.IsInRegion D ∧ N₂.IsPlanarIn U ∧ N₂.trace = N.trace ∧
      (∀ S', Network.AgreeOn D.height N₂ N S') ∧
      (∀ M, IsCarried D N M → IsCarried D N₂ M) ∧
      ∀ c, ∃ c', N₂.plaque c '' unitSquare = N.plaque c' '' unitSquare := by
  obtain ⟨ν, hcont, hind, hend, hfig, hν⟩ := hlev.exists_upright hL hK hKL
  refine ⟨N.reframed ν hcont hind hend, ⟨hN.inner, hN.free_end⟩, ⟨fun c q hq hx => ?_, ?_,
    fun r s hs hx => hlev.slice r s hs (hKL (hUK hx)),
    fun r s hs hx => hν r s hs (Or.inr (hUK hx)),
    fun r s hs hx => hlev.colour r s hs (hKL (hUK hx))⟩, rfl,
    fun S' => ⟨by rw [hfig], rfl⟩, fun M hM => isCarried_congr hM (hfig _) rfl, fun c => ⟨c, rfl⟩⟩
  · exact (hc c q hq hx).trans hSU
  · exact fun c q hq hx => hS.coupon c q hq (hc c q hq hx (mem_image_of_mem _ hq))

/-- **An annulus with its collars, framed upwards.** A part in an annulus which has the fragment
of the model inside and is level in the outer collar is planar in thinner collars, with other
framings of the same figures and the coupons between the two circles. -/
theorem exists_planar_annulus {P : Model D} {b : X.Bulk} {W Y : Net.Disc X.carrier} {r β : ℝ}
    (hexit : HasStraightExit P b r β) (hchW : W.chart = Y.chart) (hceW : W.centre = Y.centre)
    (hchz : (P.zone b).chart = Y.chart) (hcez : (P.zone b).centre = Y.centre)
    (hlt : (P.zone b).radius < W.radius) (hlW : W.radius < Y.radius)
    (hoff : Y.radius < Y.centre 0) (hpos : ∀ x ∈ Y.carrier, 0 < D.height x) {K : Network X}
    (hKr : K.IsInRegion D) (href : Network.AgreeOn D.height K P.ref (P.zone b).openPart)
    (hA : IsAnnulusPart K W (P.zone b).radius (P.zone b).radius_pos hlt.le)
    (hlev : K.IsLevelIn (Y.openRing W.radius Y.radius))
    (hdisj : ∀ c, Disjoint (K.plaque c '' unitSquare) W.carrier →
      Disjoint (K.plaque c '' unitSquare) Y.carrier)
    {rₐ R₂ : ℝ} (hra : r < rₐ) (haz : rₐ < (P.zone b).radius) (hWR : W.radius < R₂)
    (hRY : R₂ < Y.radius) :
    ∃ K₂ : Network X, K₂.IsInRegion D ∧ K₂.IsPlanarIn (Y.openRing rₐ R₂) ∧ K₂.trace = K.trace ∧
      (∀ S, Network.AgreeOn D.height K₂ K S) ∧ (∀ M, IsCarried D K M → IsCarried D K₂ M) ∧
      (∀ c, ∃ c', K₂.plaque c '' unitSquare = K.plaque c' '' unitSquare) ∧
      (∀ c, ∀ q ∈ unitSquare, K₂.plaque c q ∈ Y.openRing rₐ R₂ →
        dist (Y.coord (K₂.plaque c q)) Y.centre ∈ Ioo (P.zone b).radius W.radius) ∧
      K.IsLevelIn (Y.openRing r Y.radius) := by
  set z := P.zone b
  have hcoW : W.coord = Y.coord := by rw [Net.Disc.coord, Net.Disc.coord, hchW]
  have hcoz : z.coord = Y.coord := by rw [Net.Disc.coord, Net.Disc.coord, hchz]
  have hzW : W.shrink z.radius z.radius_pos hlt.le = z :=
    P.shrink_eq_zone (hchW.trans hchz.symm) (hceW.trans hcez.symm)
  have hApl : K.IsPlanarIn (W.carrier \ z.openPart) := by rw [← hzW]; exact hA.planar
  have hzr : z.radius < Y.radius := hlt.trans hlW
  have hLY : Y.openRing r Y.radius ⊆ Y.carrier := Y.openRing_subset_carrier le_rfl
  have hband : Y.openRing r z.radius = z.openRing r z.radius := by
    rw [Net.Disc.openRing, Net.Disc.openRing, hchz, hcoz, hcez]
  have hbandz : Y.openRing r z.radius ⊆ z.openPart := fun x hx => by
    rw [hband] at hx
    exact ⟨hx.1, mem_ball.2 hx.2.2⟩
  have hlevL : K.IsLevelIn (Y.openRing r Y.radius) := by
    refine Network.IsLevelIn.mono (Network.IsLevelIn.union (Network.IsLevelIn.union
      (?_ : K.IsLevelIn (Y.openRing r z.radius)) hApl.isLevelIn) hlev) fun x hx => ?_
    · refine hKr.isLevelIn_of_agreeOn (href.mono hbandz) (Y.isOpen_openRing _ _)
        (fun x hx => hpos x (hLY (Y.openRing_mono le_rfl hzr.le hx))) ?_
      rw [hband]
      exact hexit.level
    rcases lt_or_ge (dist (Y.coord x) Y.centre) z.radius with h | h
    · exact Or.inl (Or.inl ⟨hx.1, hx.2.1, h⟩)
    rcases le_or_gt (dist (Y.coord x) Y.centre) W.radius with h' | h'
    · refine Or.inl (Or.inr ⟨⟨hchW ▸ hx.1, ?_⟩, fun hz => h.not_gt ?_⟩)
      · rw [mem_preimage, mem_closedBall, hcoW, hceW]
        exact h'
      · have h2 := mem_ball.1 hz.2
        rwa [hcoz, hcez] at h2
    · exact Or.inr ⟨hx.1, h', hx.2.2⟩
  have hcoup : ∀ c, ∀ q ∈ unitSquare, K.plaque c q ∈ Y.openRing r Y.radius →
      K.plaque c '' unitSquare ⊆ W.openPart \ z.carrier := by
    intro c q hq hx
    rcases hA.coupon_cases c with h | h | h
    · rwa [hzW] at h
    · rw [hzW] at h
      have hm := h (mem_image_of_mem _ hq)
      obtain ⟨c₂, hsub⟩ := href.exists_plaque hq hm
      refine absurd ?_ (disjoint_left.1 (hexit.coupon c₂) (hsub (mem_image_of_mem _ hq)))
      rw [← hband]
      refine ⟨hx.1, hx.2.1, ?_⟩
      have h2 := mem_ball.1 hm.2
      rwa [hcoz, hcez] at h2
    · exact absurd (hLY hx) (disjoint_left.1 (hdisj c h) (mem_image_of_mem _ hq))
  set K₀ := Y.coord.symm '' (closedBall Y.centre R₂ \ ball Y.centre rₐ)
  have hmem : ∀ {p : Net.Plane}, dist p Y.centre ≤ Y.radius →
      p ∈ closedBall Y.centre Y.radius ∩ Net.upper := fun {p} hp => by
    have h := (abs_le.1 ((Real.dist_eq _ _).ge.trans
      (PiLp.dist_apply_le (p := 2) p Y.centre 0))).1
    exact ⟨mem_closedBall.2 hp, show (0 : ℝ) ≤ p 0 by linarith⟩
  have hK₀ : IsClosed K₀ := (((isCompact_closedBall _ R₂).diff isOpen_ball).image_of_continuousOn
    (Y.continuousOn_coord_symm.mono fun p hp =>
      hmem ((mem_closedBall.1 hp.1).trans hRY.le))).isClosed
  have hK₀L : K₀ ⊆ Y.openRing r Y.radius := by
    rintro _ ⟨p, hp, rfl⟩
    have hd := mem_closedBall.1 hp.1
    obtain ⟨h1, h2⟩ := hmem (hd.trans hRY.le)
    have ht := Y.mem_target h1 h2
    refine ⟨Y.coord_source ▸ Y.coord.map_target ht, ?_⟩
    show dist (Y.coord (Y.coord.symm p)) Y.centre ∈ Ioo r Y.radius
    rw [Y.coord.right_inv ht]
    exact ⟨hra.trans_le (not_lt.1 fun h => hp.2 (mem_ball.2 h)), hd.trans_lt hRY⟩
  have hUK₀ : Y.openRing rₐ R₂ ⊆ K₀ := fun x hx =>
    ⟨Y.coord x, ⟨mem_closedBall.2 hx.2.2.le, fun h => hx.2.1.not_gt (mem_ball.1 h)⟩,
      Y.coord.left_inv (by rw [Y.coord_source]; exact hx.1)⟩
  have hin : ∀ {x}, x ∈ W.openPart \ z.carrier →
      x ∈ Y.chart.source ∧ dist (Y.coord x) Y.centre ∈ Ioo z.radius W.radius := fun {x} hx => by
    refine ⟨hchW ▸ hx.1.1, not_le.1 fun h => hx.2 ⟨hchz ▸ hchW ▸ hx.1.1, ?_⟩, ?_⟩
    · rw [mem_preimage, mem_closedBall, hcoz, hcez]
      exact h
    · have h2 := mem_ball.1 hx.1.2
      rwa [hcoW, hceW] at h2
  have hAU : W.openPart \ z.carrier ⊆ Y.openRing rₐ R₂ := fun x hx =>
    ⟨(hin hx).1, haz.trans (hin hx).2.1, (hin hx).2.2.trans hWR⟩
  have hUL : Y.openRing rₐ R₂ ⊆ Y.openRing r Y.radius := hUK₀.trans hK₀L
  have hsub : W.openPart \ z.carrier ⊆ W.carrier \ z.openPart :=
    sdiff_subset_sdiff W.openPart_subset_carrier z.openPart_subset_carrier
  obtain ⟨K₂, h1, h2, h3, h4, h5, h6⟩ := exists_planar_reframed hKr (Y.isOpen_openRing _ _) hlevL
    hK₀ hK₀L hUK₀ hAU
    ⟨fun c q hq hx => hcoup c q hq (hUL (hAU hx)),
      fun c q hq hx => hApl.coupon c q hq (hsub hx), fun i s hs hx => hApl.slice i s hs (hsub hx),
      fun i s hs hx => hApl.framing i s hs (hsub hx), fun i s hs hx => hApl.colour i s hs (hsub hx)⟩
    fun c q hq hx => hcoup c q hq (hUL hx)
  refine ⟨K₂, h1, h2, h3, h4, h5, h6, fun c q hq hx => ?_, hlevL⟩
  obtain ⟨c', e⟩ := h6 c
  obtain ⟨q', hq', e'⟩ := e ▸ mem_image_of_mem (K₂.plaque c) hq
  rw [← e'] at hx ⊢
  exact (hin (hcoup c' q' hq' (hUL hx) (mem_image_of_mem _ hq'))).2

end

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] (hs : TensorCat.IsSymmetricAlgebra A θ ε[A])
  (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {X : WorldSheet k A} {D : Double X} {P : Model D}

include hθ hd hs hμΔ in
/-- **The invariance in annuli** around insertions whose fragments have loops. -/
theorem isAnnulusInvariant (hloops : HasLoops Z P) : IsAnnulusInvariant Z P := by
  classical
  intro b W hch hce hint hM hfix hzone hlt G V E G' V' E' disc disc' N N₀ N' hN₀ hN₀r hNr hag₀ hN'
    hN'r hA hA' t ht htN hcross hag M M' hMN hM'N
  obtain ⟨r, β, hexit, hloop⟩ := hloops b
  set z := P.zone b with hz
  have hrr : r < z.radius := hexit.lt
  have hzW : W.shrink z.radius z.radius_pos hlt.le = z := P.shrink_eq_zone hch hce
  have hoff : W.radius < W.centre 0 :=
    radius_lt_centre_of_interior (hint (W.openPart_subset_carrier W.centrePt_mem_openPart))
  -- the larger disc
  set U₀ : Set X.carrier := (((𝓡∂ 2).interior X.carrier ∩ {x | 1 < P.depth x}) ∩
    (⋃ b' ∈ {b' | b' ≠ b}, (P.zone b').carrier)ᶜ ∩ (markSet X \ {W.centrePt})ᶜ) ∩
    ((⋃ c' ∈ {c' | Disjoint (N.plaque c' '' unitSquare) W.carrier}, N.plaque c' '' unitSquare) ∪
      ⋃ c' ∈ {c' | Disjoint (N'.plaque c' '' unitSquare) W.carrier},
        N'.plaque c' '' unitSquare)ᶜ with hU₀
  have hU₀o : IsOpen U₀ := by
    refine ((((((𝓡∂ 2).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).inter
      (isOpen_lt continuous_const P.continuous_depth)).inter
      ((toFinite _).isClosed_biUnion fun b' _ => (P.zone b').isClosed_carrier).isOpen_compl).inter
        (((finite_range _).union (finite_range _)).subset sdiff_subset).isClosed.isOpen_compl).inter
          (IsClosed.union ?_ ?_).isOpen_compl)
    all_goals exact (toFinite _).isClosed_biUnion fun c' _ =>
      (Network.isCompact_image_plaque _ c').isClosed
  have hWU₀ : W.carrier ⊆ U₀ := fun x hx => by
    refine ⟨⟨⟨⟨hint hx, ?_⟩, ?_⟩, fun hm => hm.2 (hM ⟨hm.1, hx⟩)⟩, ?_⟩
    · have := P.one_lt_depth_push (hint hx)
      rwa [hfix x hx] at this
    · simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun b' hb' h => disjoint_left.1 (hzone b' hb') h hx
    · simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
      exact ⟨fun c' hc' h => disjoint_left.1 hc' h hx, fun c' hc' h => disjoint_left.1 hc' h hx⟩
  obtain ⟨Y, hle, hWY, hRY, hY, hYU⟩ := W.exists_enlarge hoff hU₀o hWU₀
  set c := Y.centre with hc
  have hchW : W.chart = Y.chart := (congrArg Net.Disc.chart hWY).trans rfl
  have hceW : W.centre = c := (congrArg Net.Disc.centre hWY).trans rfl
  have hchz : z.chart = Y.chart := hch.symm.trans hchW
  have hcez : z.centre = c := hce.symm.trans hceW
  have hcoW : W.coord = Y.coord := by rw [Net.Disc.coord, Net.Disc.coord, hchW]
  have hcoz : z.coord = Y.coord := by rw [Net.Disc.coord, Net.Disc.coord, hchz]
  have hpos : ∀ x ∈ Y.carrier, 0 < D.height x := fun x hx =>
    height_pos_of_interior D (hYU hx).1.1.1.1
  set pt : ℝ → ℝ → X.carrier := fun ρ a => Y.coord.symm (polar c ρ a) with hpt
  have hP : ∀ {ρ}, ρ ∈ Icc 0 Y.radius → ∀ a, pt ρ a ∈ Y.carrier ∧
      Y.coord (pt ρ a) = polar c ρ a ∧ dist (Y.coord (pt ρ a)) c = ρ := fun {ρ} hρ a => by
    obtain ⟨h1, h2⟩ := Net.Disc.polar_point hY hρ a
    exact ⟨h1, h2, by rw [h2, Net.dist_polar, abs_of_nonneg hρ.1]⟩
  have hI : ∀ {ρ}, ρ ∈ Icc z.radius W.radius → ρ ∈ Icc 0 Y.radius := fun h =>
    ⟨z.radius_pos.le.trans h.1, h.2.trans hRY.le⟩
  have hcut : W.cut z.radius t = (fun ρ => pt ρ (t ρ)) '' Icc z.radius W.radius := by
    rw [hpt, Net.Disc.cut, hcoW, hceW]
  have hAmem : ∀ {x}, x ∈ W.carrier \ z.openPart ↔
      x ∈ Y.chart.source ∧ dist (Y.coord x) c ∈ Icc z.radius W.radius := fun {x} => by
    rw [Net.Disc.openPart, Net.Disc.carrier, hchW, hchz, hcoW, hcoz, hceW, hcez]
    exact ⟨fun h => ⟨h.1.1, not_lt.1 fun h' => h.2 ⟨h.1.1, mem_ball.2 h'⟩, mem_closedBall.1 h.1.2⟩,
      fun h => ⟨⟨h.1, mem_closedBall.2 h.2.2⟩, fun h' => h.2.1.not_gt (mem_ball.1 h'.2)⟩⟩
  -- the cut and its continuation
  have htN' : ∀ ρ ∈ Icc z.radius W.radius, pt ρ (t ρ) ∉ N.trace := fun ρ hρ h =>
    disjoint_left.1 htN h (hcut ▸ mem_image_of_mem (fun ρ => pt ρ (t ρ)) hρ)
  have hend : ∀ ρ ∈ Icc z.radius W.radius, (N'.trace ∩
      (W.chart.source ∩ {y | dist (W.coord y) W.centre = ρ})).Finite → pt ρ (t ρ) ∉ N'.trace :=
    fun ρ hρ hfin => by
      have h := hcross.notMem_of_finite hoff hρ hfin
      rwa [hcoW, hceW] at h
  have hend₀ := hend _ (left_mem_Icc.2 hlt.le)
    (hA'.exit.finite.subset fun y hy => ⟨hy.1, hy.2.1, mem_sphere.2 hy.2.2⟩)
  have hend₁ := hend _ (right_mem_Icc.2 hlt.le)
    (hA'.cuts.finite.subset fun y hy => ⟨hy.1, hy.2.1, mem_sphere.2 hy.2.2⟩)
  obtain ⟨T, δ, hδ, hδ₂, hδY, hTs, hT₀, hTmid, hTout⟩ := Y.exists_cutExtension hY z.radius_pos
    hlt hRY ht (N.isClosed_trace.union N'.isClosed_trace)
    (fun h => h.elim (htN' _ (left_mem_Icc.2 hlt.le)) hend₀)
    (fun h => h.elim (htN' _ (right_mem_Icc.2 hlt.le)) hend₁) (one_pos : (0 : ℝ) < 1)
  set R₂ := W.radius + δ with hR₂
  have hδ0 : 0 < δ := hδ.1
  have hmissT : ∀ ρ ∈ Icc z.radius R₂, pt ρ (T ρ) ∉ N.trace := fun ρ hρ => by
    by_cases h : ρ ∈ Ioo (z.radius + δ) (W.radius - δ)
    · rw [hTmid ρ (Ioo_subset_Icc_self h)]
      exact htN' ρ ⟨hρ.1, by linarith [h.2]⟩
    · exact fun h' => (hTout ρ hρ h).1 (Or.inl h')
  have hmissT' : ∀ ρ ∈ Icc z.radius R₂, pt ρ (T ρ) ∈ N'.trace →
      ρ ∈ Ioo (z.radius + δ) (W.radius - δ) ∧ T ρ = t ρ := fun ρ hρ hm => by
    by_cases h : ρ ∈ Ioo (z.radius + δ) (W.radius - δ)
    · exact ⟨h, hTmid ρ (Ioo_subset_Icc_self h)⟩
    · exact absurd (Or.inr hm) (hTout ρ hρ h).1
  set α := t z.radius with hα
  -- both framed upwards
  set rₐ := r + ((z.radius - r) / 4) with hrₐ
  set rb := r + 2 * ((z.radius - r) / 4) with hrb
  set rm := r + 3 * ((z.radius - r) / 4) with hrm
  have h4 : 0 < ((z.radius - r) / 4) := by linarith
  have hzfix : z.openPart ⊆ P.fixedPart := fun x hx => Or.inr (mem_iUnion.2 ⟨b, hx⟩)
  have hNref : Network.AgreeOn D.height N P.ref z.openPart :=
    (hag₀.mono fun x hx h => h.2 (z.openPart_subset_carrier hx)).trans (hN₀.agree.mono hzfix)
  have hN'ref : Network.AgreeOn D.height N' P.ref z.openPart := hN'.agree.mono hzfix
  have hcollar : Y.openRing W.radius Y.radius ⊆ {x | 1 < P.depth x ∧ x ∉ P.zones} := fun x hx => by
    have hxY : x ∈ Y.carrier := Y.openRing_subset_carrier le_rfl hx
    refine ⟨(hYU hxY).1.1.1.2, fun hzo => ?_⟩
    obtain ⟨b', hb'⟩ := mem_iUnion.1 hzo
    rcases eq_or_ne b' b with rfl | hne
    · have h := mem_ball.1 hb'.2
      rw [← hz, hcoz, hcez] at h
      linarith [hx.2.1]
    · exact (hYU hxY).1.1.2 (mem_iUnion₂.2 ⟨b', hne, (P.zone b').openPart_subset_carrier hb'⟩)
  obtain ⟨N₂, hN₂r, hN₂pl, hN₂t, hN₂ag, hN₂c, hN₂p, hN₂d, hNlev⟩ := exists_planar_annulus hexit
    hchW hceW hchz hcez hlt hRY hY hpos hNr hNref hA
    (hNr.isLevelIn_of_agreeOn (hag₀.mono fun x hx h => by
        have h2 := mem_ball.1 h.1.2
        rw [hcoW, hceW] at h2
        exact hx.2.1.not_gt h2) (Y.isOpen_openRing _ _)
      (fun x hx => hpos x (Y.openRing_subset_carrier le_rfl hx))
      (hN₀.isLevelIn_deep.mono hcollar))
    (fun c' hc' => disjoint_left.2 fun x hx hxY =>
      (hYU hxY).2 (Or.inl (mem_iUnion₂.2 ⟨c', hc', hx⟩)))
    (show r < rₐ by linarith) (show rₐ < z.radius by linarith) (by linarith : W.radius < R₂) hδY
  obtain ⟨N₂', hN₂'r, hN₂'pl, hN₂'t, hN₂'ag, hN₂'c, hN₂'p, hN₂'d, hN'lev⟩ := exists_planar_annulus
    hexit hchW hceW hchz hcez hlt hRY hY hpos hN'r hN'ref hA'
    (hN'.isLevelIn_deep.mono hcollar)
    (fun c' hc' => disjoint_left.2 fun x hx hxY =>
      (hYU hxY).2 (Or.inr (mem_iUnion₂.2 ⟨c', hc', hx⟩)))
    (show r < rₐ by linarith) (show rₐ < z.radius by linarith) (by linarith : W.radius < R₂) hδY
  -- the straightened disc
  have hTr : T z.radius = α := hT₀ _ le_rfl
  obtain ⟨Wn, f, hWn, hR₂W, hfs, hf₀, hfmid⟩ := Y.exists_twisted hY z.radius_pos
    (show z.radius < R₂ by linarith) hδY hTs fun ρ hρ => (hT₀ ρ hρ).trans hTr.symm
  have hWc : Wn.centre = c := hWn.centre
  have hptT : ∀ {ρ}, ρ ∈ Icc 0 R₂ → Wn.coord.symm (polar Wn.centre ρ α) = pt ρ (T ρ) :=
    fun {ρ} hρ => by
      rw [hWn.symm_polar ⟨hρ.1, by linarith [hρ.2]⟩, hfmid ρ hρ.2, hTr, sub_sub_cancel]
  -- the crossings of a circle in the collar
  have hupper : ∀ {p : Net.Plane}, dist p c ≤ Y.radius → p ∈ Net.upper := fun {p} hp => by
    have h := (abs_le.1 ((Real.dist_eq _ _).ge.trans (PiLp.dist_apply_le (p := 2) p c 0))).1
    show (0 : ℝ) ≤ p 0
    linarith
  obtain ⟨hfin, hstar⟩ := exists_star_coord (W := W) (T := N.trace) (S := univ) (subset_univ _)
    hRY (fun p hp => by
      rw [hcoW]
      rw [hceW] at hp
      exact Y.mem_target hp.1 (hupper (mem_closedBall.1 hp.1))) hA.cuts
  rw [inter_univ, hceW, hcoW] at hfin hstar
  set Gc : Set Net.Plane := closedBall c Y.radius ∩ Y.coord.symm ⁻¹' N.trace with hGc
  have hGclosed : IsClosed Gc := ContinuousOn.preimage_isClosed_of_isClosed
    (Y.continuousOn_coord_symm.mono fun p hp => ⟨hp, hupper (mem_closedBall.1 hp)⟩)
    isClosed_closedBall N.isClosed_trace
  obtain ⟨R₁, hR₁, ρmap, -, hcrossR, -, hρmem, -, hρball⟩ :=
    exists_ring hGclosed hfin hstar (show W.radius < R₂ by linarith)
  have hR₁Y : R₁ < Y.radius := hR₁.2.trans hδY
  -- in the collar both have one trace
  have hsame : ∀ x ∈ Y.openRing r Y.radius, W.radius ≤ dist (Y.coord x) c →
      (x ∈ N'.trace ↔ x ∈ N.trace) := fun x hx h => by
    have hn : x ∈ (W.openPart \ z.carrier)ᶜ := fun h' => by
      have h2 := mem_ball.1 h'.1.2
      rw [hcoW, hceW] at h2
      exact h.not_gt h2
    have hp := hpos x (Y.openRing_subset_carrier le_rfl hx)
    exact ⟨fun h' => hag.symm.mem_trace (fun i s hs e => hN'lev.slice i s hs (e ▸ hx)) h' hn hp,
      fun h' => hag.mem_trace (fun i s hs e => hNlev.slice i s hs (e ▸ hx)) h' hn hp⟩
  have hringset : ring (closedBall c Y.radius ∩ Y.coord.symm ⁻¹' N'.trace) c W.radius R₁ =
      ring Gc c W.radius R₁ := by
    ext p
    simp only [ring, hGc, mem_inter_iff, Set.mem_sdiff, mem_closedBall, mem_ball, not_lt,
      mem_preimage]
    refine and_congr_left fun hd => and_congr_right fun hdY => ?_
    have ht := Y.mem_target (mem_closedBall.2 hdY) (hupper hdY)
    refine hsame _ ⟨Y.coord_source ▸ Y.coord.map_target ht, ?_⟩ ?_
    · show dist (Y.coord (Y.coord.symm p)) c ∈ Ioo r Y.radius
      rw [Y.coord.right_inv ht]
      exact ⟨by linarith [hd.2], hd.1.trans_lt hR₁Y⟩
    · rw [Y.coord.right_inv ht]
      exact hd.2
  -- connectedness outside the zone
  have hconn : ∀ {K : Network X}, (∀ ρ ∈ Icc z.radius W.radius,
        (pt ρ (T ρ) ∈ K.trace → T ρ = t ρ) ∧ (pt ρ (t ρ) ∈ K.trace → T ρ = t ρ)) →
      (∀ ρ ∈ Ico W.radius R₁, pt ρ (T ρ) ∉ K.trace) →
      _root_.IsPreconnected ((K.trace ∩ (W.carrier \ z.openPart)) \ W.cut z.radius t) →
      ring (closedBall c Y.radius ∩ Y.coord.symm ⁻¹' K.trace) c W.radius R₁ =
        ring Gc c W.radius R₁ →
      _root_.IsPreconnected ((K.trace ∩ Wn.slitRegion α rb R₁) \ Wn.openRing rb z.radius) := by
    intro K hT hK hKconn hKring
    have hbase : {x | x ∈ K.trace ∧ x ∈ Y.chart.source ∧
        dist (Y.coord x) c ∈ Icc z.radius W.radius ∧
        x ≠ pt (dist (Y.coord x) c) (T (dist (Y.coord x) c))} =
        (K.trace ∩ (W.carrier \ z.openPart)) \ W.cut z.radius t := by
      ext x
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff]
      rw [← Set.mem_sdiff, hAmem, hcut]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨⟨h1, h2, h3⟩, ?_⟩
        rintro ⟨ρ, hρ, e⟩
        replace e : pt ρ (t ρ) = x := e
        have hd' : dist (Y.coord x) c = ρ := e ▸ (hP (hI hρ) _).2.2
        refine h4 ?_
        rw [hd', (hT ρ hρ).2 (show pt ρ (t ρ) ∈ K.trace from e ▸ h1)]
        exact e.symm
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        refine ⟨h1, h2, h3, fun e => h4 ⟨_, h3, ?_⟩⟩
        have h5 := (hT _ h3).1 (show pt _ (T _) ∈ K.trace from e ▸ h1)
        show pt _ (t _) = x
        rw [← h5]
        exact e.symm
    have h := Net.Disc.isPreconnected_collar hY (H := K.trace) (T := T) hlt.le hR₁Y ?_ hK
      (hbase ▸ hKconn) hR₁.1
    · convert h using 1
      ext x
      simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ?_, fun ⟨h1, h2, h3, h4⟩ => ?_⟩
      · have hr := Wn.slitRegion_subset_openRing α rb R₁ h2
        have hne := (Net.Disc.mem_slitRegion_iff hWn.off (by linarith [hR₁.2])
          (by linarith [hexit.pos]) hr).1 h2
        rw [hWn.openRing_eq (by linarith [hR₁.2])] at hr h3
        refine ⟨h1, hr.1, ⟨not_lt.1 fun h => h3 ⟨hr.1, hr.2.1, h⟩, hr.2.2⟩, fun e => hne _ hr.2 ?_⟩
        rw [hptT ⟨dist_nonneg, by linarith [hr.2.2, hR₁.2]⟩]
        exact e
      · have hr : x ∈ Wn.openRing rb R₁ := by
          rw [hWn.openRing_eq (by linarith [hR₁.2])]
          exact ⟨h2, by linarith [h3.1], h3.2⟩
        refine ⟨⟨h1, (Net.Disc.mem_slitRegion_iff hWn.off (by linarith [hR₁.2])
          (by linarith [hexit.pos]) hr).2 fun u hu e => h4 ?_⟩, fun h => ?_⟩
        · have hu0 : u ∈ Icc 0 R₂ :=
            ⟨by linarith [hu.1, hexit.pos], by linarith [hu.2, hR₁.2]⟩
          rw [hptT hu0] at e
          obtain rfl : dist (Y.coord x) c = u := by
            rw [e]
            exact (hP ⟨hu0.1, hu0.2.trans hδY.le⟩ _).2.2
          exact e
        · rw [hWn.openRing_eq (by linarith [hR₁.2])] at h
          exact h3.1.not_gt h.2.2
    · intro p hp
      rw [hKring] at hp ⊢
      exact ⟨_, mem_sphere.1 (hρmem p hp.1).1.2, hρball p hp.1 (mem_ball.1 hp.2)⟩
  -- the fragment next to the circle
  have hband : ∀ {ρ}, ρ ∈ Ioo r z.radius → ∀ a, pt ρ a ∈ z.openPart ∧
      pt ρ a ∈ Y.openRing r Y.radius ∧ (pt ρ a ∈ P.ref.trace ↔ Net.dir a = Net.dir β) ∧
      (pt ρ a ∈ N.trace ↔ Net.dir a = Net.dir β) := fun {ρ} hρ a => by
    obtain ⟨h1, h2, h3⟩ := hP (ρ := ρ) ⟨by linarith [hρ.1, hexit.pos], by linarith [hρ.2]⟩ a
    have hzp : pt ρ a ∈ z.openPart := by
      refine ⟨hchz ▸ h1.1, ?_⟩
      rw [mem_preimage, mem_ball, hcoz, hcez, h3]
      exact hρ.2
    have hL : pt ρ a ∈ Y.openRing r Y.radius :=
      ⟨h1.1, show dist _ _ ∈ Ioo r Y.radius from h3.symm ▸ ⟨hρ.1, by linarith [hρ.2]⟩⟩
    have hzr : pt ρ a ∈ z.openRing r z.radius := by
      refine ⟨hzp.1, show dist (z.coord _) z.centre ∈ Ioo r z.radius from ?_⟩
      rw [hcoz, hcez, h3]
      exact hρ
    have hiff := hexit.trace_iff ρ hρ a
    rw [hcoz, hcez] at hiff
    refine ⟨hzp, hL, hiff, ?_⟩
    rw [← hiff]
    exact ⟨fun h => hNref.mem_trace (fun i s hs e => hNlev.slice i s hs (e ▸ hL)) h hzp (hpos _ h1),
      fun h => hNref.symm.mem_trace (fun i s hs e => hexit.level.slice i s hs (e ▸ hzr)) h hzp
        (hpos _ h1)⟩
  have hcl : pt z.radius β ∈ N.trace := by
    refine closure_minimal (s := (fun ρ => pt ρ β) '' Ioo r z.radius) ?_ N.isClosed_trace
      (ContinuousWithinAt.mem_closure_image (s := Ioo r z.radius) ?_ ?_)
    · rintro _ ⟨ρ, hρ, rfl⟩
      exact (hband hρ β).2.2.2.2 rfl
    · refine ((Y.continuousOn_coord_symm.comp (Continuous.continuousOn (s := Icc 0 Y.radius)
        (Net.continuous_polar c continuous_id continuous_const)) fun ρ hρ =>
          polar_mem_disc (W := Y) (r := 0) hY le_rfl le_rfl hρ β) z.radius
            ⟨z.radius_pos.le, by linarith⟩).mono
              fun ρ hρ => ⟨by linarith [hρ.1, hexit.pos], by linarith [hρ.2]⟩
    · rw [closure_Ioo hrr.ne]
      exact ⟨hrr.le, le_rfl⟩
  have hdir : Net.dir α ≠ Net.dir β := fun e => htN' z.radius (left_mem_Icc.2 hlt.le) (by
    simp only [hpt, polar, ← hα, e]
    exact hcl)
  -- the loops
  have hNz : N₂.IsPlanarIn (z.openRing rm z.radius) := by
    have hsub : z.openRing rm z.radius ⊆ Y.openRing rₐ R₂ := fun x hx => by
      rw [Net.Disc.openRing, hchz, hcoz, hcez] at hx
      exact ⟨hx.1, lt_trans (by linarith) hx.2.1, hx.2.2.trans (by linarith)⟩
    refine ⟨fun c' q hq hx => absurd hx fun hm => ?_,
      fun c' q hq hx => hN₂pl.coupon c' q hq (hsub hx),
      fun i s hs hx => hN₂pl.slice i s hs (hsub hx),
      fun i s hs hx => hN₂pl.framing i s hs (hsub hx),
      fun i s hs hx => hN₂pl.colour i s hs (hsub hx)⟩
    have h := (hN₂d c' q hq (hsub hm)).1
    have h2 := hm.2.2
    rw [hcoz, hcez] at h2
    exact h.not_gt h2
  have hNslice : ∀ w ∈ N₂.strandFigure D.height, 1 < P.depth w.1.1 → w.1.1 ∉ P.zones →
      w.1.2 = 0 := fun w hw hdeep hoffz => by
    have hwN : w ∈ N.strandFigure D.height :=
      ((Set.ext_iff.1 (hN₂ag univ).1 w).1 ⟨hw, mem_univ _⟩).1
    by_cases hwW : w.1.1 ∈ W.openPart \ z.carrier
    · obtain ⟨i, s, hs, -, a, -, b', -, e, rfl⟩ := hwN
      exact hA.planar.slice i s hs (by
        rw [hzW]
        exact ⟨W.openPart_subset_carrier hwW.1, fun h => hwW.2 (z.openPart_subset_carrier h)⟩)
    · obtain ⟨i, s, hs, -, a, -, b', -, e, rfl⟩ := ((Set.ext_iff.1 hag₀.1 w).1 ⟨hwN, hwW⟩).1
      exact hN₀.isLevelIn_deep.slice i s hs ⟨hdeep, hoffz⟩
  have hloopW : ∀ σ ∈ ({1, -1} : Set ℝ), ∃ K, HaveEqualVectors Z.map Z.unit D N₂ K ∧
      IsLooped D N₂ K Wn α σ rm z.radius := by
    intro σ hσ
    obtain ⟨K, hv, hK⟩ := hloop rm ⟨by linarith, by linarith⟩ N₂ hN₂r
      ((hN₂ag _).trans hNref) hNz hNslice α hdir σ hσ
    refine ⟨K, hv, hK.congr_disc hWn.off (by linarith [hexit.pos]) (hWc.trans hcez.symm)
      (by linarith) (fun x S hS => ?_) (fun x hx hd' => ?_) fun p hp => ?_⟩
    · rw [hchz, hcoz]
      rw [hcez] at hS
      refine (hWn.mem_preimage_iff (hS.trans (closedBall_subset_closedBall (by linarith)))).trans
        (and_congr_right fun _ => ?_)
      constructor <;> intro h
      · have hd' : dist (Y.coord x) c ≤ z.radius := by
          rw [← Net.dist_twist f]
          exact mem_closedBall.1 (hS h)
        rwa [Net.twist_of_eq_zero (hf₀ _ hd')] at h
      · rwa [Net.twist_of_eq_zero (hf₀ _ (mem_closedBall.1 (hS h)))]
    · rw [hcoz, hcez] at hd'
      rw [hWn.coord_eq x ((hWn.mem_iff x).2 ⟨hchz ▸ hx, by linarith⟩), hcoz,
        Net.twist_of_eq_zero (hf₀ _ hd')]
    · rw [hcez] at hp
      have h := hWn.symm_twist (z := p) (by linarith)
      rw [Net.twist_of_eq_zero (hf₀ _ hp)] at h
      rw [h, hcoz]
  -- the conclusion
  have hring₂ : Wn.openRing rₐ R₂ = Y.openRing rₐ R₂ := hWn.openRing_eq hR₂W.le
  have hdistW : ∀ {x}, x ∈ Y.openRing rₐ R₂ → dist (Wn.coord x) Wn.centre = dist (Y.coord x) c :=
    fun hx => hWn.dist_coord ((hWn.mem_iff _).2 ⟨hx.1, hx.2.2.le.trans hR₂W.le⟩)
  refine fillingVector_eq_of_radial Z hθ hd hs hμΔ Wn
    (fun x hx => (hYU ⟨((hWn.mem_iff x).1 hx).1, mem_closedBall.2
      (((hWn.mem_iff x).1 hx).2.trans hWn.le)⟩).1.1.1.1)
    (α := α) (β := β) (rₐ := rₐ) (rb := rb) (rm := rm) (r₀ := z.radius) (r₁ := W.radius) (R₁ := R₁)
    (R₂ := R₂) (by linarith [hexit.pos]) (by linarith) (by linarith) (by linarith) hlt hR₁.1 hR₁.2
    hR₂W.le hdir ?_ hN₂r hN₂'r (hring₂.symm ▸ hN₂pl) (hring₂.symm ▸ hN₂'pl)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hloopW (hN₂c M hMN) (hN₂'c M' hM'N)
  · -- the marks
    refine disjoint_left.2 fun x hx hxr => ?_
    rw [hWn.openRing_eq (by linarith [hR₁.2])] at hxr
    have hxY := Y.openRing_subset_carrier hR₁Y.le hxr
    obtain rfl : x = W.centrePt := by_contra fun hne => (hYU hxY).1.2 ⟨hx, hne⟩
    have h1 := hxr.2.1
    rw [← hcoW, W.coord_centrePt, hceW, dist_self] at h1
    linarith [hexit.pos]
  · intro c' q hq hx
    rw [hring₂] at hx
    rw [hdistW hx]
    exact hN₂d c' q hq hx
  · intro c' q hq hx
    rw [hring₂] at hx
    rw [hdistW hx]
    exact hN₂'d c' q hq hx
  · -- agreement
    refine ((hN₂ag _).trans (hag.mono (compl_subset_compl.2 fun x hx => ?_))).trans
      (hN₂'ag _).symm
    obtain ⟨h1, h2⟩ := hx
    have hd1 : dist (Y.coord x) c < W.radius := by
      have h := mem_ball.1 h1.2
      rwa [hcoW, hceW] at h
    have hxW : x ∈ Wn.carrier := (hWn.mem_iff x).2 ⟨hchW ▸ h1.1, by linarith⟩
    refine ⟨Wn.coord x, ⟨mem_closedBall.2 ?_, fun h => h2 ?_⟩,
      Wn.coord.left_inv (by rw [Wn.coord_source]; exact hxW.1)⟩
    · rw [hWn.dist_coord hxW]; exact hd1.le
    · refine ⟨hch ▸ h1.1, ?_⟩
      rw [mem_preimage, mem_closedBall, hcoz, hcez]
      rw [mem_ball, hWn.dist_coord hxW] at h
      exact h.le
  · -- the radius inside
    intro ρ hρ a
    have hρ0 : 0 < ρ := by linarith [hρ.1, hexit.pos]
    rw [hWn.symm_polar ⟨hρ0.le, by linarith [hρ.2]⟩, hf₀ ρ hρ.2, sub_zero, hN₂t]
    rcases hρ.2.eq_or_lt with rfl | hρlt
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · have hIz : z.radius ∈ Icc 0 Y.radius := hI (left_mem_Icc.2 hlt.le)
        have hm : ∀ a', pt z.radius a' ∈ z.rim := fun a' =>
          ⟨hchz ▸ (hP hIz a').1.1, by
            rw [mem_preimage, mem_sphere, hcoz, hcez]
            exact (hP hIz a').2.2⟩
        have e := congrArg Y.coord ((hzW ▸ hA.exit : (N.trace ∩ z.rim).Subsingleton)
          ⟨h, hm a⟩ ⟨hcl, hm β⟩)
        rw [(hP hIz a).2.1, (hP hIz β).2.1] at e
        exact smul_right_injective _ hρ0.ne' (add_left_cancel e)
      · show pt z.radius a ∈ N.trace
        simp only [hpt, polar, h]
        exact hcl
    · exact (hband ⟨by linarith [hρ.1], hρlt⟩ a).2.2.2
  · -- the outer circle
    intro p hp hpt'
    rw [hN₂t] at hpt' ⊢
    rw [hWc] at hp ⊢
    set p₀ := Net.twist c (fun ρ => -f ρ) p with hp₀
    have hd₀ : dist p₀ c = R₁ := by rw [hp₀, Net.dist_twist, hp]
    have hback : Net.twist c f p₀ = p := by
      simpa [hp₀] using Net.twist_neg_twist (c := c) (fun ρ => -f ρ) p
    have hp₀G : p₀ ∈ Gc ∩ sphere c R₁ := by
      refine ⟨⟨mem_closedBall.2 (hd₀.trans_le hR₁Y.le), ?_⟩, hd₀⟩
      rw [mem_preimage, ← hWn.symm_twist (z := p₀) (by rw [hd₀]; linarith [hR₁.2]), hback]
      exact hpt'
    obtain ⟨γc, hγ, hγs, hout, hgerm⟩ := hcrossR p₀ hp₀G
    rw [← hback]
    refine Net.isSlitCrossing_twist hfs z.radius_pos (fun ρ hρ => hf₀ ρ hρ.le)
      (by linarith [z.radius_pos, hR₁.1]) hd₀ hγ hγs hout hgerm ?_ fun e => ?_
    · filter_upwards [(isOpen_Iio.preimage (f := fun q : Net.Plane => dist q c)
        (by fun_prop)).eventually_mem (show dist p₀ c < Wn.radius by linarith [hR₁.2])] with q hq
      have hq' : dist q c < Wn.radius := hq
      rw [mem_inter_iff, mem_closedBall, Net.dist_twist, mem_preimage, hWn.symm_twist hq'.le]
      exact ⟨fun h => ⟨mem_closedBall.2 (hq'.le.trans hWn.le), h.2⟩, fun h => ⟨hq'.le, h.2⟩⟩
    · have hR₁0 : R₁ ∈ Icc 0 R₂ := ⟨by linarith [z.radius_pos, hR₁.1], hR₁.2.le⟩
      refine hmissT R₁ ⟨by linarith [hR₁.1], hR₁.2.le⟩ ?_
      have he := hptT hR₁0
      rw [hWc] at he
      rw [← he, ← e, hback]
      exact hpt'
  · -- connectedness of the first
    rw [hN₂t]
    refine hconn (fun ρ hρ => ⟨fun h => absurd h (hmissT ρ ⟨hρ.1, by linarith [hρ.2]⟩),
      fun h => absurd h (htN' ρ hρ)⟩)
      (fun ρ hρ => hmissT ρ ⟨by linarith [hρ.1], by linarith [hρ.2, hR₁.2]⟩) ?_ rfl
    have hd' := htN.mono_left (inter_subset_left (s := N.trace) (t := W.carrier \ z.openPart))
    rw [hd'.sdiff_eq_left, ← hzW]
    exact hA.connected
  · -- connectedness of the second
    rw [hN₂'t]
    refine hconn (fun ρ hρ => ⟨fun h => (hmissT' ρ ⟨hρ.1, by linarith [hρ.2]⟩ h).2, fun h => ?_⟩)
      (fun ρ hρ h => ?_) ?_ hringset
    · by_cases h' : ρ ∈ Ioo (z.radius + δ) (W.radius - δ)
      · exact hTmid ρ (Ioo_subset_Icc_self h')
      · exact absurd (Or.inr h) ((hTout ρ ⟨hρ.1, by linarith [hρ.2]⟩ h').2 hρ.2)
    · obtain ⟨h', -⟩ := hmissT' ρ ⟨by linarith [hρ.1], by linarith [hρ.2, hR₁.2]⟩ h
      linarith [h'.2, hρ.1]
    · rw [← hzW]
      exact hcross.connected
  · -- the first misses the radius
    intro ρ hρ
    rw [hptT ⟨by linarith [hρ.1, z.radius_pos], hρ.2.trans hR₁.2.le⟩, hN₂t]
    exact hmissT ρ ⟨hρ.1, hρ.2.trans hR₁.2.le⟩
  · -- the second
    have hpe : ∀ {ρ}, ρ ∈ Icc z.radius R₁ → Wn.coord.symm (polar Wn.centre ρ α) = pt ρ (T ρ) :=
      fun {ρ} hρ => hptT ⟨by linarith [hρ.1, z.radius_pos], hρ.2.trans hR₁.2.le⟩
    by_cases hne : ∀ ρ ∈ Icc z.radius R₁, pt ρ (T ρ) ∉ N'.trace
    · refine Or.inl fun ρ hρ => ?_
      rw [hpe hρ, hN₂'t]
      exact hne ρ hρ
    push Not at hne
    obtain ⟨e, he, hem⟩ := hne
    obtain ⟨heI, heT⟩ := hmissT' e ⟨he.1, he.2.trans hR₁.2.le⟩ hem
    have heIcc : e ∈ Icc z.radius W.radius := ⟨he.1, by linarith [heI.2]⟩
    have hx : pt e (t e) ∈ N'.trace ∩ W.cut z.radius t :=
      ⟨heT ▸ hem, hcut ▸ mem_image_of_mem (fun ρ => pt ρ (t ρ)) heIcc⟩
    refine Or.inr ⟨e, ⟨by linarith [heI.1], by linarith [heI.2]⟩, fun c' hm => ?_,
      fun ρ hρ => ?_, ?_⟩
    · obtain ⟨c₁, e₁⟩ := hN₂'p c'
      rw [hpe he, heT, e₁] at hm
      exact disjoint_left.1 (hcross.coupon c₁) hm hx.2
    · rw [hpe hρ, hN₂'t]
      refine ⟨fun h => ?_, fun h => h ▸ hem⟩
      obtain ⟨hI', hT'⟩ := hmissT' ρ ⟨hρ.1, hρ.2.trans hR₁.2.le⟩ h
      have hρI : ρ ∈ Icc z.radius W.radius := ⟨hρ.1, by linarith [hI'.2]⟩
      have h2 := congrArg (fun y => dist (Y.coord y) c) (hcross.subsingleton
        ⟨hT' ▸ h, hcut ▸ mem_image_of_mem (fun ρ => pt ρ (t ρ)) hρI⟩ hx)
      simpa [(hP (hI hρI) _).2.2, (hP (hI heIcc) _).2.2] using h2
    · rw [hpe he, heT, hN₂'t]
      obtain ⟨h1, -, h3⟩ := hP (hI heIcc) (t e)
      have hxW : pt e (t e) ∈ Y.openRing rₐ R₂ :=
        ⟨h1.1, show dist _ _ ∈ Ioo rₐ R₂ from h3.symm ▸ ⟨by linarith [heI.1], by linarith [heI.2]⟩⟩
      have hg := hcross.arc _ hx
      rw [hcoW, hceW, h3] at hg
      filter_upwards [hg, (Y.isOpen_openRing rₐ R₂).eventually_mem hxW] with y hy hyW
      rw [hy, hdistW hyW]

end DefectTQFT.FRS

end
