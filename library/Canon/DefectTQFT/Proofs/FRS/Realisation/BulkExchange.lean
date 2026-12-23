/-
The contents of the discs of bulk insertions may be exchanged.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.BoundaryMove
import Canon.DefectTQFT.Proofs.FRS.Realisation.MarkMove
import Canon.DefectTQFT.Proofs.FRS.Mark.FreeCut
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.RingPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.StemCut
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Subdivide.Stem

/-!
# The disc of a bulk insertion

Two drawings equal outside the disc of a bulk insertion are both compared with a third, drawn along
the stem which replaces the net next to the insertion.  Each of the first two is twisted until it
misses a cut which the stem crosses once; there the invariance in annuli applies.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.exists_stemDrawing`: the drawing along a stem.
* `DefectTQFT.FRS.IsDrawnAlong.haveEqualVectors_of_agree_mark`: drawings equal outside the disc of
  a bulk insertion have equal vectors.
-/

open CategoryTheory MonoidalCategory Set Filter Metric DGGPR
open scoped ContDiff Manifold Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS.IsDrawnAlong

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d}
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {P : Model D}
  {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K N : Network X}

/-- The one angle, up to periods, at which a network may leave a zone. -/
theorem exists_exit (hK : IsDrawnAlong P G V E disc K) (b : X.Bulk) :
    ∃ e : ℝ, ∀ a, (disc (X.bulkPt b)).coord.symm
      (Net.polar (disc (X.bulkPt b)).centre (P.zone b).radius a) ∈ K.trace →
        ∃ k : ℤ, a = e + k * (2 * π) := by
  set W := disc (X.bulkPt b)
  by_cases hex : ∃ e, W.coord.symm (Net.polar W.centre (P.zone b).radius e) ∈ K.trace
  swap
  · exact ⟨0, fun a ha => absurd ⟨a, ha⟩ hex⟩
  obtain ⟨e, he⟩ := hex
  refine ⟨e, fun a ha => ?_⟩
  obtain ⟨hch, hce⟩ := hK.zone_chart b
  have hρ : (P.zone b).radius ∈ Icc 0 W.radius :=
    ⟨(P.zone b).radius_pos.le, (hK.zone_lt_disc b).le⟩
  have hco : (P.zone b).coord = W.coord := by unfold Net.Disc.coord; rw [hch]
  have hrim : ∀ s, W.coord.symm (Net.polar W.centre (P.zone b).radius s) ∈ (P.zone b).rim :=
    fun s => by
    obtain ⟨h1, h2⟩ := Net.Disc.polar_point (hK.disc_off b) hρ s
    refine ⟨hch ▸ h1.1, ?_⟩
    rw [mem_preimage, hco, h2, ← hce, mem_sphere, Net.dist_polar,
      abs_of_pos (P.zone b).radius_pos]
  have heq := congrArg W.coord ((hK.zone_exit b).1 ⟨he, hrim e⟩ ⟨ha, hrim a⟩)
  rw [(Net.Disc.polar_point (hK.disc_off b) hρ e).2,
    (Net.Disc.polar_point (hK.disc_off b) hρ a).2] at heq
  exact Net.dir_eq_dir_iff.1
    (smul_right_injective Net.Plane (P.zone b).radius_pos.ne' (add_left_cancel heq))

/-- **The drawing along a stem** in the disc of a bulk insertion.  It agrees with the given one
outside, and two given cuts which miss the net are bent so that it crosses them once at most. -/
theorem exists_stemDrawing (Z : RTTheory k θ d) (hdraw : CanDraw P) (hG : Net.IsNet G)
    (hK : IsDrawnAlong P G V E disc K) (hKr : K.IsInRegion D) (hKc : ∃ M, IsCarried D K M)
    (b : X.Bulk) {r₁ r e η a : ℝ} (h01 : (P.zone b).radius < r₁) (h1r : r₁ < r)
    (hrR : r < (disc (X.bulkPt b)).radius) (ha : a ∈ Ioo (e - η) (e + η)) (hη : 3 * η < π)
    (haG : (disc (X.bulkPt b)).coord.symm (Net.polar (disc (X.bulkPt b)).centre r a) ∉ G)
    (haK : (disc (X.bulkPt b)).coord.symm
      (Net.polar (disc (X.bulkPt b)).centre (P.zone b).radius (a + π)) ∉ K.trace)
    (t : Bool → ℝ → ℝ)
    (ht : ∀ i, ContDiffOn ℝ ∞ (t i) (Icc (P.zone b).radius (disc (X.bulkPt b)).radius) ∧
      (∀ ρ ∈ Icc (P.zone b).radius (disc (X.bulkPt b)).radius,
        (disc (X.bulkPt b)).coord.symm (Net.polar (disc (X.bulkPt b)).centre ρ (t i ρ)) ∉ G) ∧
      ∀ ρ ∈ Icc (P.zone b).radius r, t i ρ ∈ Ioo (e + 2 * η) (e + 2 * π - 2 * η)) :
    ∃ (G₀ V₀ E₀ : Set X.carrier) (d₀ : X.carrier → Net.Disc X.carrier) (N : Network X),
      IsDrawnAlong P G₀ V₀ E₀ d₀ N ∧ N.IsInRegion D ∧ (∃ M, IsCarried D N M) ∧
      Network.AgreeOn D.height N K (P.reach (disc (X.bulkPt b)).openPart)ᶜ ∧
      IsAnnulusPart N (disc (X.bulkPt b)) (P.zone b).radius (P.zone b).radius_pos
        (hK.zone_lt_disc b).le ∧
      ∀ i, ∃ u : ℝ → ℝ,
        ContDiffOn ℝ ∞ u (Icc (P.zone b).radius (disc (X.bulkPt b)).radius) ∧
        u (P.zone b).radius = a + π ∧
        u (disc (X.bulkPt b)).radius = t i (disc (X.bulkPt b)).radius ∧
        CrossesOnceAtMost N (disc (X.bulkPt b)) (P.zone b).radius (P.zone b).radius_pos
          (hK.zone_lt_disc b).le u := by
  classical
  set W := disc (X.bulkPt b) with hWdef
  set r₀ := (P.zone b).radius with hr₀def
  have hq := hK.bulkPt_mem_union b
  have hoff : W.radius < W.centre 0 := hK.disc_off b
  obtain ⟨hch, hce⟩ := hK.zone_chart b
  have hlt : r₀ < W.radius := hK.zone_lt_disc b
  have hr₁ : 0 < r₁ := (P.zone b).radius_pos.trans h01
  have hr : 0 < r := hr₁.trans h1r
  have h1R : r₁ < W.radius := h1r.trans hrR
  have hint : W.carrier ⊆ (𝓡∂ 2).interior X.carrier := hK.inner _ hq (X.bulkPt_interior b)
  have hfix : ∀ x ∈ W.carrier, P.push x = x := hK.zone_rest b
  have hc : W.centrePt = X.bulkPt b := hK.centre _ hq
  have hcV : W.centrePt ∈ V := hc ▸ hK.division.marks (Or.inl (mem_range_self b))
  have hone : (V ∪ E) ∩ W.carrier ⊆ {W.centrePt} := hc ▸ hK.inter_subset_singleton Subset.rfl
  have hbW : X.bulkPt b ∈ W.openPart := hc ▸ W.centrePt_mem_openPart
  have honly : ∀ b', X.bulkPt b' ∈ W.carrier → b' = b := fun b' h =>
    X.bulkPt_injective (hK.marks_centre _ hq ⟨Or.inl (mem_range_self b'), h⟩)
  have hzone : ∀ b', b' ≠ b → Disjoint (P.zone b').carrier W.carrier := fun b' h =>
    hK.disjoint_zone_disc hq fun e => h (X.bulkPt_injective e)
  have hapart : ∀ p ∈ V ∪ E, p ≠ X.bulkPt b → Disjoint (disc p).carrier W.carrier :=
    fun p hp h => hK.apart p hp _ hq h
  obtain ⟨m, φ, hs⟩ := hK.star _ hq
  set U := W.shrink r hr hrR.le with hU
  set Ub := W.shrink r₁ hr₁ h1R.le with hUb
  have hUoff : U.radius < U.centre 0 := hrR.trans hoff
  have hUW : U.carrier ⊆ W.openPart := fun x hx =>
    ⟨hx.1, mem_ball.2 ((mem_closedBall.1 hx.2).trans_lt hrR)⟩
  have hUbW : Ub.carrier ⊆ W.openPart := fun x hx =>
    ⟨hx.1, mem_ball.2 ((mem_closedBall.1 hx.2).trans_lt h1R)⟩
  have hcutU : Net.CutsCleanly ∅ G U := hs.cutsCleanly_shrink hG.isClosed (by simp) hr hrR
  set G₀ := U.stem a G with hG₀
  have hnet : Net.IsNet G₀ := Net.isNet_stem hG hUoff hcutU haG
  obtain ⟨V₀, E₀, hdiv, hsame, hone₀, -⟩ :=
    hK.division.exists_stem hG hone hcV hoff hr₁ h1r hrR hcutU haG
  have hsameW : ∀ q ∉ W.carrier, (q ∈ V ↔ q ∈ V₀) ∧ (q ∈ E ↔ q ∈ E₀) := fun q h =>
    ⟨(hsame q fun h' => h (W.openPart_subset_carrier h')).1.symm,
      (hsame q fun h' => h (W.openPart_subset_carrier h')).2.symm⟩
  have hmem : ∀ q ∈ V₀ ∪ E₀, q ∉ W.carrier → q ∈ V ∪ E := fun q hq h =>
    hq.imp (hsameW q h).1.2 (hsameW q h).2.2
  have hins : ∀ q ∈ V₀ ∪ E₀, q ∈ W.carrier → q ∈ W.openPart := fun q hq hqW => by
    by_contra ho
    have hq' : q ∈ V ∪ E := hq.imp (hsame q ho).1.1 (hsame q ho).2.1
    exact ho ((hone ⟨hq', hqW⟩ : q ∈ ({W.centrePt} : Set X.carrier)) ▸ W.centrePt_mem_openPart)
  have hGG' : ∀ x ∉ W.openPart, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G₀ := fun x hx => by
    filter_upwards [U.isClosed_carrier.isOpen_compl.mem_nhds fun h => hx (hUW h)] with z hz
    exact ⟨fun h => Or.inl (Or.inl ⟨h, fun h' => hz (U.openPart_subset_carrier h')⟩),
      fun h => ((Net.Disc.stem_sdiff hUoff).le ⟨h, hz⟩).1⟩
  have hcutW : Net.CutsCleanly ∅ G₀ W :=
    (hK.cuts _ hq).congr U.isClosed_carrier.isOpen_compl
      (fun x hx h => (mem_ball.1 (hUW h).2).ne (mem_sphere.1 hx.2))
      (Set.ext fun x => ⟨fun h => ((Net.Disc.stem_sdiff hUoff).ge ⟨h.1, h.2⟩).imp id fun _ => h.2,
        fun h => ((Net.Disc.stem_sdiff hUoff).le ⟨h.1, h.2⟩).imp id fun _ => h.2⟩)
  -- the bent cuts and closed sets around their crossings
  choose u hu hu₀ huR huQ hux huG using fun i => Net.Disc.exists_stemCut hoff hr hrR hG.isClosed
    (P.zone b).radius_pos h01 h1r (ht i).1 (ht i).2.1 (ht i).2.2 ha hη
    (hdiv.finite.union hdiv.finite')
  set x₀ : Bool → X.carrier := fun i => W.coord.symm (Net.polar W.centre r (u i r))
  have hx₀ : ∀ i, dist (W.coord (x₀ i)) W.centre = r := fun i => by
    rw [(Net.Disc.polar_point hoff ⟨hr.le, hrR.le⟩ (u i r)).2, Net.dist_polar, abs_of_pos hr]
  have hLex : ∀ i, ∃ L ∈ 𝓝 (x₀ i), IsClosed L ∧ Disjoint L (V₀ ∪ E₀ ∪ Ub.carrier) := fun i => by
    obtain ⟨L, hLn, hL, hsub⟩ := exists_mem_nhds_isClosed_subset
      (((hdiv.finite.union hdiv.finite').isClosed.union
        Ub.isClosed_carrier).isOpen_compl.mem_nhds fun h => h.elim (huQ i) fun h =>
          (h1r.trans_eq (hx₀ i).symm).not_ge (mem_closedBall.1 h.2))
    exact ⟨L, hLn, hL, disjoint_left.2 fun x hx h => hsub hx h⟩
  choose Ln hLn hLc hLd using hLex
  set pt : Bool → ℝ → X.carrier := fun i ρ => W.coord.symm (Net.polar W.centre ρ (u i ρ)) with hpt
  set L : Set X.carrier := ⋃ i, (pt i '' Icc r₁ W.radius ∪ Ln i) with hLdef
  have hIcc : Icc r₁ W.radius ⊆ Icc r₀ W.radius := Icc_subset_Icc_left h01.le
  have hL : IsClosed L := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image_of_continuousOn (W.continuousOn_coord_symm.comp
      (continuousOn_const.add (continuousOn_id.smul (Net.continuous_dir.comp_continuousOn
        ((hu i).continuousOn.mono hIcc))))
      fun ρ hρ => polar_mem_disc (r := 0) hoff le_rfl le_rfl
        ⟨hr₁.le.trans hρ.1, hρ.2⟩ _)).isClosed.union (hLc i)
  have hLV : Disjoint (V₀ ∪ E₀) L := disjoint_iUnion_right.2 fun i => by
    refine disjoint_union_right.2 ⟨disjoint_left.2 ?_, ((hLd i).mono_right subset_union_left).symm⟩
    rintro _ hq ⟨ρ, hρ, rfl⟩
    obtain rfl := huG i ρ (hIcc hρ) (hq.elim (fun h => hdiv.subset h) fun h => hdiv.subset' h)
    exact huQ i hq
  -- the drawing
  have hcond : ∀ b', b' ≠ b → _ := fun b' hne => disc_conditions_of_disjoint hsameW hGG'
    (hapart _ (hK.bulkPt_mem_union b') fun e => hne (X.bulkPt_injective e))
    (hK.inter_subset_singleton (b := b') Subset.rfl) (hK.cuts _ (hK.bulkPt_mem_union b'))
    (hK.star _ (hK.bulkPt_mem_union b'))
  choose F hF hexit using fun b' => hK.exists_exitAngles b'
  choose n' φ' hφ' using fun b' => hK.star _ (hK.bulkPt_mem_union b')
  choose τ hτ hτG hτK using fun b' => (hφ' b').exists_cut (r := (P.zone b').radius)
    ⟨(P.zone b').radius_pos.le, (hK.zone_lt_disc b').le⟩ (hF b')
  set Us : X.Bulk → Net.Disc X.carrier := fun b' =>
    if b' = b then Ub else disc (X.bulkPt b')
  set ts : X.Bulk → ℝ → ℝ := fun b' => if b' = b then fun _ => a + π else τ b'
  have hUsb : Us b = Ub := if_pos rfl
  have htsb : ts b = fun _ => a + π := if_pos rfl
  have hUsn : ∀ b', b' ≠ b → Us b' = disc (X.bulkPt b') ∧ ts b' = τ b' := fun b' h =>
    ⟨if_neg h, if_neg h⟩
  have hUsub : ∀ b', (Us b').carrier ⊆ (disc (X.bulkPt b')).carrier := fun b' => by
    rcases eq_or_ne b' b with rfl | h
    · rw [hUsb]; exact hUbW.trans W.openPart_subset_carrier
    · rw [(hUsn b' h).1]
  have hra : ∀ ρ ∈ Ioc 0 r₁, W.coord.symm (Net.polar W.centre ρ (a + π)) ∉ G₀ := fun ρ hρ h => by
    have hρW : ρ ∈ Ioc 0 W.radius := ⟨hρ.1, hρ.2.trans h1R.le⟩
    obtain ⟨h1, h2⟩ := Net.Disc.polar_point hoff (Ioc_subset_Icc_self hρW) (a + π)
    have ho : W.coord.symm (Net.polar W.centre ρ (a + π)) ∈ U.openPart := ⟨h1.1, mem_ball.2 (by
      show dist (W.coord (W.coord.symm (Net.polar W.centre ρ (a + π)))) W.centre < r
      rw [h2, Net.dist_polar, abs_of_pos hρ.1]
      exact hρ.2.trans_lt h1r)⟩
    obtain ⟨j, hj⟩ := Net.Disc.eq_lift_of_mem_spoke hoff hr hrR hρW
      (Net.Disc.stem_inter_openPart.le ⟨h, ho⟩).1
    rcases le_or_gt j 0 with hj0 | hj0
    · have : (j : ℝ) ≤ 0 := by exact_mod_cast hj0
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ j := by exact_mod_cast hj0
      nlinarith [Real.pi_pos]
  obtain ⟨dN, N₁, hN₁, hN₁r, hN₁c, hO, hdU, havoid⟩ := hdraw hK hKr hKc hnet hdiv
    (fun q => if q ∈ W.carrier then W.openPart \ L else (disc q).openPart)
    (fun q hq => by
      split_ifs with h
      exacts [(W.isOpen_openPart.sdiff hL).mem_nhds ⟨hins q hq h, disjoint_left.1 hLV hq⟩,
        (disc q).isOpen_openPart.mem_nhds (hK.mem_openPart (hmem q hq h))])
    Us ts
    (fun b' => by
      rcases eq_or_ne b' b with rfl | hne
      · rw [hUsb]
        exact ⟨hch, hce, h01, (hUbW.trans W.openPart_subset_carrier).trans hint,
          hc ▸ hone₀, fun x hx => hfix x (W.openPart_subset_carrier (hUbW hx)),
          ((Net.Disc.isStar_stem (u := a) (G := G) hUoff (r := (r₁ + r) / 2) (by linarith)
            (show (r₁ + r) / 2 < r by linarith)).cutsCleanly_shrink hnet.isClosed (by simp) hr₁
              (show r₁ < (r₁ + r) / 2 by linarith)),
          1, _, Net.Disc.isStar_stem (u := a) (G := G) hUoff hr₁ h1r⟩
      · rw [(hUsn b' hne).1]
        exact ⟨(hK.zone_chart b').1, (hK.zone_chart b').2, hK.zone_lt_disc b',
          hK.inner _ (hK.bulkPt_mem_union b') (X.bulkPt_interior b'), (hcond b' hne).1.1,
          hK.zone_rest b', (hcond b' hne).1.2⟩)
    (fun b' b'' hne => (hK.apart _ (hK.bulkPt_mem_union b') _ (hK.bulkPt_mem_union b'')
      fun e => hne (X.bulkPt_injective e)).mono (hUsub b') (hUsub b''))
    (fun b' => by
      rcases eq_or_ne b' b with rfl | hne
      · rw [hUsb, htsb]
        exact ⟨contDiffOn_const, hra, haK⟩
      · rw [(hUsn b' hne).1, (hUsn b' hne).2]
        refine ⟨hτ b', fun ρ hρ h => ?_, ?_⟩
        · have hm := Net.Disc.polar_point (hK.disc_off b') (Ioc_subset_Icc_self hρ) (τ b' ρ)
          exact (hφ' b').polar_notMem hρ (polar_mem_disc (r := 0) (hK.disc_off b') le_rfl le_rfl
            ⟨hρ.1.le, hρ.2⟩ _) (hτG b' ρ ⟨hρ.1.le, hρ.2⟩) (((hcond b' hne).2 _ hm.1).2 h)
        · obtain ⟨e1, e2⟩ := hK.zone_chart b'
          rw [show (disc (X.bulkPt b')).coord = (P.zone b').coord by
            unfold Net.Disc.coord; rw [e1], e2]
          exact hexit b' _ (hτK b'))
  -- the discs of the given drawing outside
  have hN₁in : ∀ q ∈ V₀ ∪ E₀, q ∈ W.carrier → (dN q).carrier ⊆ W.openPart ∧
      (q ∉ range X.bulkPt → Disjoint (dN q).carrier L) := fun q hq hqW => by
    by_cases hb : q ∈ range X.bulkPt
    · obtain ⟨b', rfl⟩ := hb
      obtain rfl := honly b' hqW
      rw [hdU, hUsb]
      exact ⟨hUbW, fun h => absurd (mem_range_self _) h⟩
    · have h' := hO q hq hb
      rw [if_pos hqW] at h'
      exact ⟨h'.trans sdiff_subset, fun _ => disjoint_left.2 fun x hx => (h' hx).2⟩
  have hbout : ∀ b', X.bulkPt b' ∉ W.carrier → disc (X.bulkPt b') = dN (X.bulkPt b') :=
    fun b' h => by
    have hne : b' ≠ b := fun e => h (e ▸ W.openPart_subset_carrier hbW)
    rw [hdU, (hUsn b' hne).1]
  have hdout : ∀ q ∈ V₀ ∪ E₀, q ∉ W.carrier → Disjoint (disc q).carrier W.carrier :=
    fun q hq h => hapart q (hmem q hq h) fun e => h (e ▸ W.openPart_subset_carrier hbW)
  have hN₂ := hN₁.resize_outside hK hGG' hmem (fun q hq h => (hN₁in q hq h).1)
    (fun q hq h => ⟨hdout q hq h, by
      by_cases hb : q ∈ range X.bulkPt
      · obtain ⟨b', rfl⟩ := hb
        exact Or.inr (hbout b' h)
      · have h' := hO q hq hb
        rw [if_neg h] at h'
        exact Or.inl h'⟩) hbout
  set dd := fun q => if q ∈ W.carrier then dN q else disc q with hdd
  have hddin : ∀ q ∈ W.carrier, dd q = dN q := fun q h => if_pos h
  have hddout : ∀ q ∉ W.carrier, dd q = disc q := fun q h => if_neg h
  -- made equal to the given drawing outside
  obtain ⟨N, hN, hNr, hNc, -, hag, hout⟩ := hK.exists_agreeOn_outside (Z := Z) hKr hKc hN₂ hN₁r
    hN₁c hsameW hGG' (fun x hx hxW _ => hK.division.exists_reach_star hG hone hcV hoff hs hx hxW)
    hddout
    (fun q hq' => ⟨fun h => by
        obtain rfl : q = X.bulkPt b := (mem_singleton_iff.1 (hone ⟨hq', h⟩)).trans hc
        exact Subset.rfl,
      fun h => hapart q hq' fun e => h (e ▸ W.openPart_subset_carrier hbW)⟩)
    fun q hq h => by
      rw [hddin q h]
      exact (dN q).openPart_subset_carrier.trans (hN₁in q hq h).1
  have hsep : ∀ q ∈ V₀ ∪ E₀, (dd q).carrier ⊆ W.openPart ∨ Disjoint (dd q).carrier W.carrier :=
    fun q hq => (em (q ∈ W.carrier)).imp (fun h => hddin q h ▸ (hN₁in q hq h).1)
      fun h => hddout q h ▸ hdout q hq h
  have hA := hN.isAnnulusPart hoff hfix hzone hsep hch hce hlt honly hcutW
    (Net.Disc.isPreconnected_stem_inter hoff hr hrR hs a)
  refine ⟨G₀, V₀, E₀, dd, N, hN, hNr, hNc, hag, hA, fun i => ⟨u i, hu i,
    hu₀ i r₀ ⟨le_rfl, h01.le⟩, huR i, ?_⟩⟩
  obtain ⟨hcirc, hev⟩ := Net.Disc.stem_crossing hoff hr hrR hG.isClosed hs (hux i)
  obtain ⟨η', ⟨⟨hη'1, harc, hpre⟩, hsub⟩, hη'⟩ := ((hev.and
    (Net.Disc.eventually_sector_subset hoff ⟨hr, hrR⟩ (u i r) (hLn i))).and
      self_mem_nhdsWithin).exists
  have hptW : ∀ ρ ∈ Icc r₀ W.radius, pt i ρ ∈ W.carrier ∧ dist (W.coord (pt i ρ)) W.centre = ρ :=
    fun ρ hρ => by
    obtain ⟨h1, h2⟩ := Net.Disc.polar_point hoff
      ⟨(P.zone b).radius_pos.le.trans hρ.1, hρ.2⟩ (u i ρ)
    exact ⟨h1, by rw [hpt, h2, Net.dist_polar,
      abs_of_pos ((P.zone b).radius_pos.trans_le hρ.1)]⟩
  refine hN.crossesOnceAtMost hoff hfix hzone hsep hch hce hlt ⟨h01.trans h1r, hrR⟩ hη' hη'1
    (fun q hq => ?_) harc hpre hcirc fun ρ hρ hx => ?_
  · by_cases hqW : q ∈ W.carrier
    · rw [hddin q hqW]
      by_cases hb : q ∈ range X.bulkPt
      · obtain ⟨b', rfl⟩ := hb
        obtain rfl := honly b' hqW
        rw [hdU, hUsb]
        exact ((hLd i).mono_right subset_union_right).symm.mono_right hsub
      · exact ((hN₁in q hq hqW).2 hb).mono_right
          (hsub.trans fun y hy => mem_iUnion.2 ⟨i, Or.inr hy⟩)
    · rw [hddout q hqW]
      exact (hdout q hq hqW).mono_right fun y hy => W.openPart_subset_carrier hy.1
  · obtain ⟨hxW, hxd⟩ := hptW ρ hρ
    rcases le_or_gt ρ r₁ with h | h
    · have hxN : pt i ρ ∈ N₁.trace := by
        refine hout.mem_trace (fun j s hs e => hA.planar.slice j s hs (e ▸ ⟨hxW, fun hz =>
          hρ.1.not_gt (hxd ▸ mem_ball.1 hz.2)⟩)) hx (fun hr' => ?_) ?_
        · rw [← hfix _ hxW, P.push_mem_reach_iff] at hr'
          obtain ⟨q, hq, hm⟩ := mem_iUnion₂.1 hr'
          exact disjoint_left.1 (hapart q hq.1 fun e => hq.2 (e ▸ W.openPart_subset_carrier hbW))
            ((disc q).openPart_subset_carrier hm) hxW
        · exact lt_of_le_of_ne (D.isBoundaryDefining.nonneg _) fun e =>
            (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hint hxW)
              ((D.isBoundaryDefining.eq_zero_iff _).1 e.symm)
      have := havoid b ρ (by rw [hUsb]; exact ⟨hρ.1, h⟩)
      rw [hUsb, htsb, ← hu₀ i ρ ⟨hρ.1, h⟩, show Ub.coord.symm
        (Net.polar Ub.centre ρ (u i ρ)) = pt i ρ from rfl, hfix _ hxW] at this
      exact absurd hxN this
    · have hfar : ∀ q ∈ V₀ ∪ E₀, pt i ρ ∉ (dd q).openPart := fun q hq hm => by
        have hm' := (dd q).openPart_subset_carrier hm
        by_cases hqW : q ∈ W.carrier
        · rw [hddin q hqW] at hm'
          by_cases hb : q ∈ range X.bulkPt
          · obtain ⟨b', rfl⟩ := hb
            obtain rfl := honly b' hqW
            rw [hdU, hUsb] at hm'
            exact h.not_ge (hxd.symm.trans_le (mem_closedBall.1 hm'.2))
          · exact disjoint_left.1 ((hN₁in q hq hqW).2 hb) hm'
              (mem_iUnion.2 ⟨i, Or.inl (mem_image_of_mem _ ⟨h.le, hρ.2⟩)⟩)
        · exact disjoint_left.1 (hdout q hq hqW) (hddout q hqW ▸ hm') hxW
      have := (hN.eventually_trace_iff hfar).self_of_nhds
      rw [hfix _ hxW] at this
      exact huG i ρ hρ (this.1 hx)

/-- **Drawings which agree outside the disc of a bulk insertion have equal vectors**, given the
invariance in annuli. -/
theorem haveEqualVectors_of_agree_mark (hann : IsAnnulusInvariant Z P) (hdraw : CanDraw P)
    (hG : Net.IsNet G) (hK : IsDrawnAlong P G V E disc K) (hKr : K.IsInRegion D)
    (hKc : ∃ M, IsCarried D K M) (hN : IsDrawnAlong P G V E disc N) (hNr : N.IsInRegion D)
    (hNc : ∃ M, IsCarried D N M) (b : X.Bulk)
    (hag : Network.AgreeOn D.height N K (P.reach (disc (X.bulkPt b)).openPart)ᶜ) :
    HaveEqualVectors Z.map Z.unit D N K := by
  classical
  set W := disc (X.bulkPt b) with hWdef
  set r₀ := (P.zone b).radius with hr₀def
  have hq := hK.bulkPt_mem_union b
  have hoff : W.radius < W.centre 0 := hK.disc_off b
  obtain ⟨hch, hce⟩ := hK.zone_chart b
  have hlt : r₀ < W.radius := hK.zone_lt_disc b
  have hint : W.carrier ⊆ (𝓡∂ 2).interior X.carrier := hK.inner _ hq (X.bulkPt_interior b)
  have hfix : ∀ x ∈ W.carrier, P.push x = x := hK.zone_rest b
  have hM : markSet X ∩ W.carrier ⊆ {W.centrePt} := (hK.centre _ hq).symm ▸ hK.marks_centre _ hq
  have hzone : ∀ b', b' ≠ b → Disjoint (P.zone b').carrier W.carrier := fun b' h =>
    hK.disjoint_zone_disc hq fun e => h (X.bulkPt_injective e)
  have hsep : ∀ q ∈ V ∪ E, (disc q).openPart ⊆ W.openPart ∨
      Disjoint (disc q).openPart W.carrier := fun q hq' => by
    rcases eq_or_ne q (X.bulkPt b) with rfl | h
    · exact Or.inl Subset.rfl
    · exact Or.inr ((hK.apart q hq' _ hq h).mono_left (disc q).openPart_subset_carrier)
  have hpart : ∀ {N : Network X}, IsDrawnAlong P G V E disc N →
      IsAnnulusPart N W r₀ (P.zone b).radius_pos hlt.le := fun {N} hN => by
    refine hN.isAnnulusPart_of_connected hoff hfix hzone hsep hch hce hlt (hK.cuts _ hq) ?_
    convert hN.isPreconnected_preimage_disc hq using 1
    ext x
    refine ⟨fun h => ⟨h.1.1, h.1.2, fun hz => ?_⟩,
      fun h => ⟨⟨h.1, h.2.1⟩, fun hz => h.2.2 (mem_iUnion.2 ⟨b, hz⟩)⟩⟩
    obtain ⟨b', hb'⟩ := mem_iUnion.1 hz
    rcases eq_or_ne b' b with rfl | hne
    exacts [h.2 hb', disjoint_left.1 (hzone b' hne)
      ((P.zone b').openPart_subset_carrier hb') h.1.2]
  have hco : (P.zone b).coord = W.coord := by unfold Net.Disc.coord; rw [hch]
  set p : ℝ → ℝ → X.carrier := fun ρ α => W.coord.symm (Net.polar W.centre ρ α) with hp
  have hpW : ∀ ρ ∈ Icc r₀ W.radius, ∀ α, p ρ α ∈ W.carrier := fun ρ hρ α =>
    (Net.Disc.polar_point hoff ⟨(P.zone b).radius_pos.le.trans hρ.1, hρ.2⟩ α).1
  -- the cuts of the two drawings
  set M : Bool → Network X := fun i => if i then N else K with hMdef
  have hMd : ∀ i, IsDrawnAlong P G V E disc (M i) := fun i => by cases i <;> assumption
  have hMr : ∀ i, (M i).IsInRegion D := fun i => by cases i <;> assumption
  have hMc : ∀ i, ∃ M', IsCarried D (M i) M' := fun i => by cases i <;> assumption
  have hMa : ∀ i, Network.AgreeOn D.height (M i) K (P.reach W.openPart)ᶜ := fun i => by
    cases i
    exacts [⟨rfl, rfl⟩, hag]
  choose t ht htM using fun i => (hMd i).zone_cut b
  have htM' : ∀ i, ∀ ρ ∈ Icc r₀ W.radius, p ρ (t i ρ) ∉ (M i).trace ∧ p ρ (t i ρ) ∉ G :=
    fun i ρ hρ => by
    have := htM i ρ hρ
    rw [hco, ← hce] at this
    rwa [hfix _ (hpW ρ hρ _)] at this
  have hr₀W : r₀ ∈ Icc r₀ W.radius := left_mem_Icc.2 hlt.le
  -- the exit is common
  have hsame : ∀ i α, p r₀ α ∈ (M i).trace ↔ p r₀ α ∈ K.trace := fun i α => by
    have hcar := hpW r₀ hr₀W α
    have hd : dist (W.coord (p r₀ α)) W.centre = r₀ := by
      rw [hp, (Net.Disc.polar_point hoff ⟨(P.zone b).radius_pos.le, hlt.le⟩ α).2, Net.dist_polar,
        abs_of_pos (P.zone b).radius_pos]
    refine Network.AgreeOn.mem_trace_iff ((hMd i).agreeOn_zone_carrier (hMr i) hK hKr b)
      (hpart (hMd i)).planar (hpart hK).planar ⟨hcar, fun h => ?_⟩ ⟨hch ▸ hcar.1, ?_⟩ ?_
    · rw [P.shrink_eq_zone hch hce] at h
      have := mem_ball.1 h.2
      rw [hco, ← hce] at this
      exact this.ne hd
    · rw [mem_preimage, hco, ← hce]
      exact mem_closedBall.2 hd.le
    · exact lt_of_le_of_ne (D.isBoundaryDefining.nonneg _) fun e =>
        (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hint hcar)
          ((D.isBoundaryDefining.eq_zero_iff _).1 e.symm)
  obtain ⟨e, he, het⟩ : ∃ e, (∀ α, p r₀ α ∈ K.trace → ∃ j : ℤ, α = e + j * (2 * π)) ∧
      ∀ i, ∀ j : ℤ, t i r₀ ≠ e + j * (2 * π) := by
    by_cases hex : ∃ α, p r₀ α ∈ K.trace
    · obtain ⟨α, hα⟩ := hex
      obtain ⟨e, he⟩ := hK.exists_exit b
      refine ⟨e, he, fun i j h => (htM' i r₀ hr₀W).1 ((hsame i _).2 ?_)⟩
      obtain ⟨j', rfl⟩ := he α hα
      rw [hp] at hα ⊢
      simp only [Net.polar_add_int_mul] at hα
      simp only [h, Net.polar_add_int_mul]
      exact hα
    · obtain ⟨e, he⟩ := ((countable_range fun q : Bool × ℤ =>
        t q.1 r₀ - q.2 * (2 * π)).dense_compl ℝ).nonempty
      exact ⟨e, fun α hα => absurd ⟨α, hα⟩ hex, fun i j h => he ⟨(i, j), by linarith⟩⟩
  choose j hj using fun i => Net.exists_lift_mem_Ioo (het i)
  set s : Bool → ℝ → ℝ := fun i ρ => t i ρ + j i * (2 * π) with hs
  have hps : ∀ i ρ, p ρ (s i ρ) = p ρ (t i ρ) := fun i ρ => by
    rw [hp, hs]
    simp only [Net.polar_add_int_mul]
  have hsd : ∀ i, ContDiffOn ℝ ∞ (s i) (Icc r₀ W.radius) := fun i => (ht i).add contDiffOn_const
  obtain ⟨η, hη0, hη1, hwin⟩ : ∃ η, 0 < η ∧ 3 * η < π ∧
      ∀ i, s i r₀ ∈ Ioo (e + 2 * η) (e + 2 * π - 2 * η) := by
    have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), 3 * η < π ∧
        ∀ i, s i r₀ ∈ Ioo (e + 2 * η) (e + 2 * π - 2 * η) := by
      refine Eventually.filter_mono nhdsWithin_le_nhds (Eventually.and ?_
        (eventually_all.2 fun i => Eventually.and ?_ ?_))
      · exact (continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)
          |>.eventually (eventually_lt_nhds Real.pi_pos)
      · exact ((continuous_const.add (continuous_const.mul continuous_id)).tendsto' (0 : ℝ) e
          (by simp)).eventually (eventually_lt_nhds (hj i).1)
      · exact ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto' (0 : ℝ)
          (e + 2 * π) (by simp)).eventually (eventually_gt_nhds (hj i).2)
    obtain ⟨η, ⟨h1, h2⟩, h0⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨η, h0, h1, h2⟩
  obtain ⟨r, hr0, hrR, hwin'⟩ : ∃ r, r₀ < r ∧ r < W.radius ∧
      ∀ i, ∀ ρ ∈ Icc r₀ r, s i ρ ∈ Ioo (e + 2 * η) (e + 2 * π - 2 * η) := by
    have hev : ∀ᶠ ρ in 𝓝[Icc r₀ W.radius] r₀, ∀ i,
        s i ρ ∈ Ioo (e + 2 * η) (e + 2 * π - 2 * η) := eventually_all.2 fun i =>
      ((hsd i).continuousOn r₀ hr₀W).eventually_mem (Ioo_mem_nhds (hwin i).1 (hwin i).2)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    have hm : 0 < min ε (W.radius - r₀) := lt_min hε (sub_pos.2 hlt)
    refine ⟨r₀ + min ε (W.radius - r₀) / 2, by linarith,
      by linarith [min_le_right ε (W.radius - r₀)], fun i ρ hρ => hball ⟨?_, ?_⟩ i⟩
    · rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hρ.1, hρ.2, min_le_left ε (W.radius - r₀)]
    · exact ⟨hρ.1, by linarith [hρ.2, min_le_right ε (W.radius - r₀)]⟩
  have hr : 0 < r := (P.zone b).radius_pos.trans hr0
  obtain ⟨m, φ, hstar⟩ := hK.star _ hq
  obtain ⟨a, ha, haG⟩ : ∃ a ∈ Ioo (e - η) (e + η), p r a ∉ G := by
    by_contra hcon
    push Not at hcon
    refine ((Ioo_infinite (by linarith : e - η < e + η)).image
      ((Net.Disc.injOn_circlePoint hoff ⟨hr, hrR.le⟩ (p := e - η) (q := e + η)
        (by linarith)).mono Ioo_subset_Icc_self)).not_finite
      ((hstar.cutsCleanly_shrink (M := ∅) hG.isClosed (by simp) hr hrR).finite.subset ?_)
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨h1, h2⟩ := Net.Disc.polar_point hoff ⟨hr.le, hrR.le⟩ α
    refine ⟨hcon α hα, h1.1, mem_sphere.2 ?_⟩
    show dist (W.coord (W.coord.symm (Net.polar W.centre r α))) W.centre = r
    rw [h2, Net.dist_polar, abs_of_pos hr]
  -- between a cut and the angle opposite to the radius there is no exit
  have hfree : ∀ α ∈ Ioo e (e + 2 * π), p r₀ α ∉ K.trace := fun α hα h => by
    obtain ⟨i, rfl⟩ := he α h
    rcases le_or_gt i 0 with hi | hi
    · have : (i : ℝ) ≤ 0 := by exact_mod_cast hi
      nlinarith [hα.1, Real.pi_pos]
    · have : (1 : ℝ) ≤ i := by exact_mod_cast hi
      nlinarith [hα.2, Real.pi_pos]
  have haπ : a + π ∈ Ioo e (e + 2 * π) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  obtain ⟨G₀, V₀, E₀, d₀, N₀, hN₀, hN₀r, hN₀c, hag₀, hA₀, hu⟩ := hK.exists_stemDrawing Z hdraw hG
    hKr hKc b (r₁ := (r₀ + r) / 2) (by linarith) (by linarith) hrR ha hη1 haG
    (hfree _ haπ) s fun i => ⟨hsd i, fun ρ hρ => (congrArg (· ∉ G) (hps i ρ)).mpr (htM' i ρ hρ).2, hwin' i⟩
  have hreachW : P.reach W.openPart ⊆ W.openPart := by
    rintro x (⟨y, hy, rfl⟩ | ⟨-, h1, h2⟩)
    · rwa [hfix y (W.openPart_subset_carrier hy)]
    · have := hint (W.openPart_subset_carrier h2)
      rw [← ModelWithCorners.compl_boundary] at this
      exact absurd (P.proj_mem_boundary h1.le) this
  suffices h : ∀ i, HaveEqualVectors Z.map Z.unit D (M i) N₀ from (h true).trans (h false).symm
  intro i
  obtain ⟨u, hud, hu₀, huR, hcross⟩ := hu i
  have hmiss : Disjoint (M i).trace (W.cut r₀ (s i)) := disjoint_right.2 fun x hx h => by
    obtain ⟨ρ, hρ, rfl⟩ := hx
    exact (htM' i ρ hρ).1 ((congrArg (· ∈ (M i).trace) (hps i ρ)).mp h)
  obtain ⟨N₂, hA₂, hag₂, hv, hmiss₂, hreg₂⟩ := exists_freeCut Z (D := D) W hint r₀ (P.zone b).radius_pos
    hlt (hpart (hMd i)) (s i) u (hsd i) hud hmiss huR fun α hα h => by
      rw [hu₀, uIcc] at hα
      exact hfree α ⟨(lt_min (hj i).1 haπ.1).trans_le hα.1,
        hα.2.trans_lt (max_lt (hj i).2 haπ.2)⟩ ((hsame i α).1 h)
  rw [P.shrink_eq_zone hch hce] at hag₂
  refine hv.trans ⟨iff_of_true (hv.carried_iff.1 (hMc i)) hN₀c, fun M₁ M₂ h₁ h₂ =>
    hann b W hch hce hint hM hfix hzone hlt (hMd i) (hMr i) (hreg₂ (hMr i)) hag₂ hN₀ hN₀r hA₂ hA₀
      u hud hmiss₂ hcross (hag₂.trans ?_) M₁ M₂ h₁ h₂⟩
  exact Network.AgreeOn.of_inter_of_sdiff (O := (P.zone b).carrier)
    (((hMd i).agreeOn_zone_carrier (hMr i) hN₀ hN₀r b).mono inter_subset_right)
    (((hMa i).trans hag₀.symm).mono fun x hx hr => hx.1 ⟨hreachW hr, hx.2⟩)

end DefectTQFT.FRS.IsDrawnAlong

end
