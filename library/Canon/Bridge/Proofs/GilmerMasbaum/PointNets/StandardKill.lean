/-
The standard tests kill turnbacks.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.BoxField
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.LegBox
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.LegChart
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.LegTurns
import Canon.Bridge.Proofs.GilmerMasbaum.TurnbackKills

/-!
# The standard tests kill turnbacks

At two neighbouring strands of a banded point the lower tangles of pictures with legs differ only
inside the box of the chart along the plane, where they are the cut bottoms with straight tails.
So a combination of them over a morphism that the idempotent of the legs fixes is zero on every
filling with a turnback.

## Main results

* `GilmerMasbaum.sum_testValue_lowerPart_eq_zero`
-/

noncomputable section

open Set Function Filter Topology Real CategoryTheory
open Canon.PlanarMatching (petalSize bundleSize capAt)
open scoped Manifold ContDiff

namespace GilmerMasbaum

open Canon (PlanarMatching standardHandlebodyUnion)
open Canon.BHMVPlanar
open Canon.Skein (IsPlanarTangle vertical)
open Canon.Skein.BoxAlgebra (flatPt besideCap)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails)
open Canon.Skein.LineKink (Space)
open _root_.Skein (coreLines cableStrand cableCentre productEnd)
open _root_.Skein.KRel (coreDom)
open WRT (PointFilling)

variable {g : ℕ} {S : BordismB.ExtendedSurface} {P : WRT.BandedPoints S}
  {e : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g}
  {he : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
    (Canon.StandardCollar.orientation g) e}
  {p₀ : standardHandlebodyUnion [g]} {w ε : ℝ} {a : Fin g → ℕ}

/-- A combination of tangles from no points over a row read over a row of equal length. -/
theorem exists_cast_row {δ : ℂ} {ι : Type*} [Fintype ι] {M N : ℕ} (h : M = N)
    (f : ι → PlanarMatching 0 M) (x : Fin M → ℝ) (T : ι → Set (ℝ × ℝ)) (r : ι → ℂ)
    (hT : ∀ j, IsPlanarTangle Fin.elim0 x (-1) 1 (T j) (f j) 0) :
    ∃ f' : ι → PlanarMatching 0 N,
      (∀ j, IsPlanarTangle Fin.elim0 (x ∘ Fin.cast h.symm) (-1) 1 (T j) (f' j) 0) ∧
      (∑ j, r j • Canon.TL.diagram δ (f j)) ≫ eqToHom (congrArg (Canon.TLCat.of δ) h) =
        ∑ j, r j • Canon.TL.diagram δ (f' j) := by
  subst h
  exact ⟨f, hT, by simp⟩

/-- **The standard tests kill turnbacks.** -/
theorem sum_testValue_lowerPart_eq_zero {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {δ : ℂ}
    (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ : δ ≠ 0)
    (hε : IsThin g P.colour ε)
    (hpos : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      e (P.interval i t) = rimPoint g (rimSlope g P.colour ε i t))
    (hw : ∀ d ≤ w + 1, (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g d ^ 2)
    (hbands : ∀ D : PlanarMatching 0 (petalSize a + bundleSize P.colour),
      ∃ (nb nm : ℕ) (bs : Fin nb → ℝ × ℝ →
          (innerPiece (isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.carrier)
        (rs : Fin nm → ℝ × ℝ →
          (innerPiece (isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.carrier),
        IsLowerBands he p₀ w D ε bs rs)
    (hK : ∀ D : PlanarMatching 0 (petalSize a + bundleSize P.colour),
      P.IsTangle (innerPiece (isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.inCollar
        (innerMap (isBoundaryCollar_rimCollar e he) w ⁻¹'
          (lowerPart D ε ∩ collarCore (rimCollar e) w)))
    {N : ℕ} (hu : ∀ j : ℕ, 1 ≤ j → j < N + 1 → (Polynomial.Chebyshev.S ℂ j).eval δ ≠ 0)
    (hc : ∀ i, P.colour i ≤ N) {q : Canon.TLCat.of δ (petalSize a) ⟶ Canon.TLCat.of δ (petalSize a)}
    (r : PlanarMatching 0 (petalSize a + bundleSize P.colour) → ℂ)
    (hr : (∑ D, r D • Canon.TL.diagram δ D) ≫
        Canon.TL.tensorHom δ q (Canon.TL.bundleIdem δ P.colour) =
      ∑ D, r D • Canon.TL.diagram δ D)
    (F : PointFilling P) (hF : F.HasTurnback) :
    ∑ D, r D * PointFilling.testValue p A ⟨⟨BordismB.ExtendedSurface.empty, inferInstance⟩,
      innerPiece (isBoundaryCollar_rimCollar e he) p₀ w, ⟨_, hK D⟩⟩ F = 0 := by
  classical
  obtain ⟨i, k, k', ρ, hk, hρ, hconn, hU⟩ := hF
  have : Nonempty S.surface.carrier := ⟨P.interval i 0⟩
  set hcol := isBoundaryCollar_rimCollar e he
  obtain ⟨L⟩ := exists_legCoordinates (g := g) hε hk
  obtain ⟨χ, ψ, κ₀, hχ, hχi, hκ₀, hline, hψ, hψi, hint, hpos', hwin, hflat, hdet, hplane,
    hvert⟩ := exists_legChart P (p₀ := p₀) he hε hpos hw hk L
  have hww := hw w (by linarith)
  have hy := crossHeight_pos g
  have hfc := L.continuous_place
  have hfi := L.strictMono_place.injective
  -- the window
  obtain ⟨h1, h2, h3⟩ := capWindow_mem (g := g) hε hk
  set lo := capLow g P.colour ε i k'
  set hi := capHigh g P.colour ε i k
  have hε0 := hε.1
  have hrange : ∀ s ∈ Icc lo hi, s * crossHeight g ∈
      Icc 0 ((slopeBase g + slopeSpan g) * crossHeight g) := fun s hs =>
    ⟨mul_nonneg (by linarith [hs.1, slopeBase_pos g]) hy.le,
      mul_le_mul_of_nonneg_right (by linarith [hs.2]) hy.le⟩
  have hplace : ∀ s ∈ Icc lo hi, L.slope (L.place (s * crossHeight g)) = s ∧
      |L.place (s * crossHeight g)| < 1 := fun s hs => by
    obtain ⟨e1, e2⟩ := L.slope_place _ (hrange s hs)
    exact ⟨by rw [e1, mul_div_cancel_right₀ _ hy.ne'], e2⟩
  obtain ⟨hu0, hu1⟩ := hplace lo ⟨le_rfl, h2.le⟩
  obtain ⟨hv0, hv1⟩ := hplace hi ⟨h2.le, le_rfl⟩
  set u := L.place (lo * crossHeight g)
  set v := L.place (hi * crossHeight g)
  have huv : ∀ X, X ∈ Ioo u v ↔ L.slope X ∈ Ioo lo hi := fun X => by
    rw [mem_Ioo, mem_Ioo, ← hu0, ← hv0, L.strictMono_slope.lt_iff_lt,
      L.strictMono_slope.lt_iff_lt]
  -- the two strands
  have hcentre : ∀ l : Fin (P.colour i), L.place (legRowOf a P.colour
      (Fin.natAdd _ (legPlace P.colour i l))) = -1 / L.scale * cableCentre _ l + 0 := fun l => by
    refine (L.eq_place (legRowOf_mem _) ?_).symm
    have hm : cableStrand (P.colour i) l 0 ∈ Icc (-1 : ℝ) 1 :=
      Skein.cableStrand_mem_Icc l (by norm_num)
    rw [show -1 / L.scale * cableCentre _ l + 0 = -(cableStrand (P.colour i) l 0 / L.scale) by
        simp [cableStrand]; ring,
      L.slope_eq _ hm, rimSlope_cableStrand ε i l (by norm_num), legRowOf, Fin.append_right,
      mul_div_cancel_right₀ _ hy.ne', legSlope_legPlace, mul_zero, sub_zero]
  -- the ends
  have hsucc : (legPlace P.colour i k' : ℕ) + 1 = legPlace P.colour i k := by
    simp only [legPlace, Fin.val_cast, finSigmaFinEquiv_apply, Fin.val_rev]
    omega
  obtain ⟨n, hn⟩ : ∃ n, petalSize a + bundleSize P.colour = n + 2 :=
    ⟨petalSize a + bundleSize P.colour - 2, by
      have := (legPlace P.colour i k).isLt
      omega⟩
  set row : Fin (petalSize a + bundleSize P.colour) → ℝ := L.place ∘ legRowOf a P.colour with hrow
  obtain ⟨D', hT, hsum⟩ := exists_cast_row (δ := δ) hn (fun D => D) row
    (fun D => cutBottom L.place a P.colour D) r fun D => isPlanarTangle_cutBottom hfc hfi
  set x : Fin (n + 2) → ℝ := row ∘ Fin.cast hn.symm with hxdef
  let j₀ : Fin (n + 1) := ⟨petalSize a + legPlace P.colour i k', by
    have := (legPlace P.colour i k).isLt
    omega⟩
  have hj₀ : Fin.cast hn.symm j₀.castSucc = Fin.natAdd _ (legPlace P.colour i k') ∧
      Fin.cast hn.symm j₀.succ = Fin.natAdd _ (legPlace P.colour i k) :=
    ⟨Fin.ext rfl, Fin.ext (show petalSize a + (legPlace P.colour i k' : ℕ) + 1 =
      petalSize a + (legPlace P.colour i k : ℕ) by omega)⟩
  have hrel : (∑ D, r D • Canon.TL.diagram δ (D' D)) ≫ Canon.TL.diagram δ (capAt j₀) = 0 := by
    rw [← hsum]
    exact comp_capAt_eq_zero_of_legs hu hc hδ hr hk hn j₀ rfl
  have htails : stripTails Fin.elim0 x = stripTails Fin.elim0 row := by
    ext z
    simp only [stripTails, mem_union, mem_ofPred_eq, hxdef, comp_apply]
    exact or_congr_right (and_congr_right fun _ => (finCongr hn).symm.exists_congr_left.trans
      (exists_congr fun l => by simp))
  -- the middle lines
  choose nb nm bs rs hbs using hbands
  have hcl : ∀ (D) (z : (innerPiece hcol p₀ w).toBordismB.carrier),
      z ∈ coreLines (bs D) (rs D) ↔ innerMap hcol w z ∈ planePoint '' lowerLines D := by
    intro D z
    constructor
    · exact fun h => ((hbs D).lines.le (mem_image_of_mem _ h)).1
    · intro h
      obtain ⟨z', hz', e'⟩ := (hbs D).lines.ge
        ⟨h, (range_innerMap hcol w).le (mem_range_self z)⟩
      exact injective_innerMap hcol w e' ▸ hz'
  have hflatq : ∀ (D) (z : Space), z 1 < 2 → ψ z ∈ coreLines (bs D) (rs D) →
      z = flatPt (z 0, z 1) ∧ legPlane g w (L.slope (z 0)) (L.time (z 0) (z 1)) ∈ lowerLines D := by
    intro D z hz h
    obtain ⟨y, hy', e'⟩ := (hcl D _).1 h
    have h2 : z 2 = 0 := hflat z hz.le (by rw [← e']; simp [planePoint])
    have ez : z = flatPt (z 0, z 1) := by
      ext l
      fin_cases l <;> simp [flatPt_eq, slabPoint, h2]
    refine ⟨ez, ?_⟩
    rw [ez, hplane _ _ hz.le] at e'
    have h0 := congrArg (fun v : Space => v 0) e'
    have h1 := congrArg (fun v : Space => v 1) e'
    simp [planePoint] at h0 h1
    exact (Prod.ext h0 h1 : y = legPlane g w (L.slope (z 0)) (L.time (z 0) (z 1))) ▸ hy'
  have hflat1 : ∀ z : ℝ × ℝ, (flatPt z : Space) 1 = z.2 := fun z => by
    rw [← Prod.mk.eta (p := z), flatPt_eq]
    simp [slabPoint]
  have hflatmem : ∀ (D) (z : ℝ × ℝ), z.2 < 2 →
      z ∈ cutBottom L.place a P.colour D ∪ stripTails Fin.elim0 x →
      ψ (flatPt z) ∈ coreLines (bs D) (rs D) := fun D z hz h => by
    rw [htails] at h
    exact (hcl D _).2 ⟨_, (L.mem_lowerLines_iff hε hk hww hz).2 h, (hplane z.1 z.2 hz.le).symm⟩
  -- the field
  obtain ⟨Z, hZbox, hZout, hZsm⟩ := exists_boxField hcol hψ hψi hdet κ₀
  have hbox : ∀ (D) (z : Space), z 1 < 2 → ψ z ∈ coreLines (bs D) (rs D) →
      0 < (show Space from mfderiv (𝓡∂ (2 + 1)) (𝓡 3) (innerMap hcol w) (ψ z) (Z (ψ z))) 2 := by
    intro D z hz h
    rw [(hflatq D z hz h).1] at hz ⊢
    rw [hflat1] at hz
    rw [(hZbox _ (by rwa [hflat1])).2]
    exact (hvert _ _ hz).1
  have hsmooth : ∀ (D) (y) (σ : ℝ), σ ∈ interior (coreDom y) →
      ContMDiffAt 𝓘(ℝ) (𝓡∂ (2 + 1)).tangent ∞
        (fun s => (⟨Sum.elim (bs D) (rs D) y (s, 0), Z (Sum.elim (bs D) (rs D) y (s, 0))⟩ :
          TangentBundle (𝓡∂ (2 + 1)) _)) σ := by
    intro D y σ hσ
    obtain ⟨hsm, -, hi'⟩ := (hbs D).param.piece_smooth y hσ
    have hγ : ContMDiffAt 𝓘(ℝ) (𝓡∂ (2 + 1)) ∞ (fun s => Sum.elim (bs D) (rs D) y (s, 0)) σ :=
      hsm.comp σ (g := Sum.elim (bs D) (rs D) y) (f := fun s : ℝ => ((s, 0) : ℝ × ℝ))
        (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
    refine hZsm _ σ hγ hi' (or_iff_not_imp_left.2 fun hn => ?_)
    -- away from the tails of the two strands the vertical is the fixed one
    set X₀ : Set ℝ := {L.place (legRowOf a P.colour (Fin.natAdd _ (legPlace P.colour i k))),
      L.place (legRowOf a P.colour (Fin.natAdd _ (legPlace P.colour i k')))}
    set K₀ := (fun z => ψ (flatPt z)) '' (X₀ ×ˢ Icc (1 : ℝ) 2)
    have hK₀ : IsClosed K₀ := by
      refine (((Set.toFinite X₀).isCompact.prod isCompact_Icc).image_of_continuousOn
        (hψ.continuousOn.comp ?_ fun z hz => ?_)).isClosed
      · exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => by
          fin_cases l <;> simp <;> fun_prop) : Continuous fun z : ℝ × ℝ =>
            (!₂[z.1, z.2, 0] : Space)).continuousOn.congr fun z _ => by
          rw [← Prod.mk.eta (p := z), flatPt_eq]; rfl
      · show (flatPt z : Space) 1 ≤ 2
        rw [hflat1]
        exact hz.2.2
    have hσK : Sum.elim (bs D) (rs D) y (σ, 0) ∉ K₀ := by
      rintro ⟨z, ⟨hz0, -, hz2⟩, e'⟩
      rcases hz2.lt_or_eq with h | h
      · exact hn ⟨flatPt z, by rw [mem_ofPred_eq, hflat1]; exact h, e'⟩
      · have hm := innerMap_mem_openCore hcol hi'
        have hs : L.slope z.1 ∈ Icc lo hi := by
          have hs : ∀ l, L.slope (L.place (legRowOf a P.colour
              (Fin.natAdd _ (legPlace P.colour i l)))) = strandSlope g P.colour i l := fun l => by
            rw [(L.slope_place _ (legRowOf_mem _)).1, legRowOf, Fin.append_right,
              mul_div_cancel_right₀ _ hy.ne', legSlope_legPlace]
          have e0 := strandSlope_sub (g := g) hk
          have hs' := slotStep_pos (g := g) P.colour i
          rcases hz0 with e1 | e1
          · rw [e1, hs]
            simp only [lo, hi, capLow, capHigh, mem_Icc]
            constructor <;> linarith
          · rw [mem_singleton_iff.1 e1, hs]
            simp only [lo, hi, capLow, capHigh, mem_Icc]
            constructor <;> linarith
        have h0 : (flatPt z : Space) 0 = z.1 := by
          rw [← Prod.mk.eta (p := z), flatPt_eq]; simp [slabPoint]
        dsimp only at e'
        rw [← e', hwin (flatPt z) (by rwa [h0]) (by rw [hflat1, h]; norm_num)
          (by rw [hflat1, h]), innerMap_inCollar, lineCollar_mem_openCore_iff hcol,
          hflat1, h, sub_self, _root_.Manifold.halfLineCoord_mk_of_nonneg le_rfl,
          add_zero] at hm
        exact lt_irrefl w hm
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (hK₀.isOpen_compl.mem_nhds hσK),
      mem_interior_iff_mem_nhds.1 hσ] with s hs hsd z hz hzs
    have hcore : ψ z ∈ coreLines (bs D) (rs D) := by
      rw [hzs]
      exact mem_iUnion.2 ⟨y, s, hsd, rfl⟩
    obtain ⟨ez, hlow⟩ := hflatq D z hz hcore
    rw [ez]
    refine (hvert _ _ hz).2 (not_le.1 fun ht => ?_)
    obtain ⟨q', hq', -, hX, hY⟩ := L.exists_cap_leg hε hk hz (by linarith) hlow
    refine hs ⟨(z 0, z 1), ⟨?_, hY.le, hz.le⟩, by dsimp only; rw [← ez, hzs]⟩
    rw [hX]
    rcases hq' with rfl | rfl
    exacts [mem_insert _ _, mem_insert_of_mem _ rfl]
  -- beside the two strands the strips at the seam miss the box
  have hmiss : ∀ l, ¬ P.IsCapped i k k' l → ∀ σ ∈ Ioo (0 : ℝ) (1 / 3),
      productEnd (innerPiece hcol p₀ w).toBordismB.inCollar (P.cable l) 1 (σ, 0) ∉
        ψ '' {q | q 1 < 2} := by
    rintro l hl σ hσ ⟨z, hz, e'⟩
    have hhgt := congrArg (innerMap hcol w) e'
    rw [productEnd, innerMap_inCollar, one_mul,
      _root_.Manifold.halfLineCoord_mk_of_nonneg hσ.1.le,
      lineCollar_cable hpos (w + σ) l (by norm_num), mul_zero, sub_zero] at hhgt
    have h2 : z 2 = 0 := hflat z (le_of_lt hz) (by rw [hhgt]; simp [sectorPoint])
    have ez : z = flatPt (z 0, z 1) := by
      ext m
      fin_cases m <;> simp [flatPt_eq, slabPoint, h2]
    rw [ez, hplane _ _ (le_of_lt hz)] at hhgt
    set i' := (finSigmaFinEquiv.symm l).1
    set k₁ := (finSigmaFinEquiv.symm l).2
    set s := strandSlope g P.colour i' k₁
    have hsl : s = legSlope g P.colour (legPlace P.colour i' k₁) :=
      (legSlope_legPlace (g := g) (c := P.colour) i' k₁).symm
    have hsmem : s ∈ Icc (slopeBase g) (slopeBase g + slopeSpan g) :=
      hsl ▸ Ioo_subset_Icc_self (legSlope_mem _ _)
    have habs := (abs_sectorHeight_sub_lt hsmem (hw (w + σ) (by linarith [hσ.2]))).le
    have h0 := congrArg (fun v : Space => v 0) hhgt
    have h1 := congrArg (fun v : Space => v 1) hhgt
    simp [planePoint, sectorPoint, legPlane] at h0 h1
    rw [h1, legLevel_of_abs_le habs] at h0
    have hslope : L.slope (z 0) = s :=
      mul_right_cancel₀ (sectorHeight_pos g _ s).ne' h0
    rcases le_or_gt (L.time (z 0) (z 1)) (-(49 / 50)) with ht | ht
    · rw [planeHeight_of_le (by linarith)] at h1
      linarith [sectorHeight_pos g (w + σ) s]
    · obtain ⟨-, hmem, -⟩ := L.of_lt_time (w := w) hε hk hz ht
      rw [hslope, hsl] at hmem
      refine legSlope_notMem_capWindow hε hk (fun e'' => hl (.inl ?_))
        (fun e'' => hl (.inr ?_)) (Ioo_subset_Icc_self hmem) <;>
      · obtain rfl : i' = i := by
          have := congrArg (fun q => (finSigmaFinEquiv.symm
            (Fin.cast (Canon.PlanarMatching.bundleSize_eq_sum P.colour) q)).1) e''
          simpa [legPlace] using this
        have := congrArg (fun q => (finSigmaFinEquiv.symm
            (Fin.cast (Canon.PlanarMatching.bundleSize_eq_sum P.colour) q))) e''
        simp [legPlace] at this
        rw [← this]
        exact (finSigmaFinEquiv.apply_symm_apply l).symm
  -- the box
  let B : WRT.TurnbackBox P (innerPiece hcol p₀ w).toBordismB i k k' Finset.univ
      (fun D : PlanarMatching 0 (petalSize a + bundleSize P.colour) =>
        innerMap hcol w ⁻¹' (lowerPart D ε ∩ collarCore (rimCollar e) w)) D' (fun _ => 0) j₀ :=
    { χ := χ
      chart := hχ
      chart_injective := hχi
      u := u
      v := v
      depth := 1 / 2
      neg_one_le_u := (abs_lt.1 hu1).1.le
      v_le_one := (abs_lt.1 hv1).2.le
      depth_pos := by norm_num
      α := -1 / L.scale
      β := 0
      α_ne_zero := div_ne_zero (by norm_num) (by linarith [L.one_le_scale])
      line := fun t ht => by
        have hm : t ∈ Icc (-1 : ℝ) 1 :=
          ⟨(Skein.cableStrand_mem_Icc k (by norm_num)).1.trans ht.1,
            ht.2.trans (Skein.cableStrand_mem_Icc k' (by norm_num)).2⟩
        rw [show -1 / L.scale * t + 0 = -(t / L.scale) by ring]
        refine ⟨hline t hm, (huv _).2 ?_⟩
        rw [L.slope_eq t hm]
        have hanti := (strictAnti_rimSlope (g := g) hε i).antitone
        have hlow := hanti ht.2
        have hhigh := hanti ht.1
        rw [rimSlope_cableStrand ε i k' (by norm_num)] at hlow
        rw [rimSlope_cableStrand ε i k (by norm_num)] at hhigh
        simp only [lo, hi, capLow, capHigh, mem_Ioo]
        constructor <;> linarith
      x₀ := Fin.elim0
      x := x
      abs_x₀ := fun l => l.elim0
      abs_x := fun l => (L.slope_place _ (legRowOf_mem _)).2
      x₀_injective := fun l => l.elim0
      x_injective := (hfi.comp (strictMono_legRowOf a P.colour).injective).comp
        (Fin.cast_injective _)
      window_ends := by
        rw [← hcentre k, ← hcentre k', pair_comm, hxdef]
        simp only [comp_apply, hrow, hj₀]
      outside := fun j => by
        rw [huv]
        set l := Fin.cast hn.symm (PlanarMatching.skipEquiv j₀ (.inr j))
        have hl : l ≠ Fin.natAdd _ (legPlace P.colour i k') ∧
            l ≠ Fin.natAdd _ (legPlace P.colour i k) := by
          rw [← hj₀.1, ← hj₀.2]
          constructor <;> intro h <;>
            have h := congrArg Fin.val h <;>
            simp [l, PlanarMatching.skipEquiv] at h <;> split_ifs at h <;> simp at h <;> omega
        show L.slope (L.place (legRowOf a P.colour l)) ∉ Ioo lo hi
        rw [(L.slope_place _ (legRowOf_mem _)).1]
        induction hl' : l using Fin.addCases with
        | left r' =>
          intro hmem
          have hb := slopeBase_mul_crossHeight g
          simp only [crossPosition] at hb
          rw [legRowOf, Fin.append_left, mem_Ioo, lt_div_iff₀ hy] at hmem
          nlinarith [hmem.1, (petalRow_clear a r').2.1,
            mul_le_mul_of_nonneg_right (show slopeBase g ≤ lo by linarith) hy.le]
        | right r' =>
          rw [legRowOf, Fin.append_right, mul_div_cancel_right₀ _ hy.ne']
          intro hmem
          refine legSlope_notMem_capWindow hε hk (fun e' => hl.2 ?_) (fun e' => hl.1 ?_)
            ⟨by linarith [hmem.1], by linarith [hmem.2]⟩ <;> rw [hl', e']
      ψ := ψ
      contMDiffOn := hψ
      injOn := hψi
      interior_point := hint
      positive := hpos'
      window := fun z hz1 hz2 hz3 hz4 => hwin z
        (Ioo_subset_Icc_self ((huv _).1 ⟨hz1, hz2⟩)) (by linarith) hz4
      κ := 1
      δ₂ := 1 / 3
      κ_pos := one_pos
      δ₂_pos := by norm_num
      T := fun D => cutBottom L.place a P.colour D
      tangle := fun D _ => hT D
      abs_fst_lt := fun D _ z hz => abs_fst_lt_of_mem_cutBottom L.strictMono_place.monotone
        (fun l => (L.slope_place _ (legRowOf_mem _)).2) hz
      nb := nb
      nm := nm
      b := bs
      a := rs
      param := fun D _ => (hbs D).param
      set_eq := fun D _ => (hbs D).set_eq
      product := fun D _ => (hbs D).product
      flat := fun D _ => by
        ext z
        constructor
        · rintro ⟨hz, q', hq', rfl⟩
          obtain ⟨ez, hlow⟩ := hflatq D q' hq' hz
          refine ⟨(q' 0, q' 1), ⟨?_, hq'⟩, (congrArg ψ ez).symm⟩
          rw [htails]
          exact (L.mem_lowerLines_iff hε hk hww (p := (q' 0, q' 1)) hq').1 hlow
        · rintro ⟨z', ⟨hz', hlt⟩, rfl⟩
          exact ⟨hflatmem D z' hlt hz', flatPt z', by rw [mem_ofPred_eq, hflat1]; exact hlt, rfl⟩
      agree := fun D _ D₂ _ => by
        have hsub : ∀ D D₂, coreLines (bs D) (rs D) \ ψ '' {q | q 1 < 2} ⊆
            coreLines (bs D₂) (rs D₂) \ ψ '' {q | q 1 < 2} := by
          rintro D D₂ z ⟨hz, hn⟩
          refine ⟨(hcl D₂ z).2 ?_, hn⟩
          obtain ⟨y, hy', e'⟩ := (hcl D z).1 hz
          rcases L.mem_lowerLines_or_exists_cutBottom (w := w) D₂ hy' with h | ⟨p', hp', hlt, ep⟩
          · exact ⟨y, h, e'⟩
          · refine absurd ⟨flatPt p', by rw [mem_ofPred_eq, hflat1]; exact hlt, ?_⟩ hn
            refine injective_innerMap hcol w ?_
            rw [← e', ← ep]
            exact hplane p'.1 p'.2 hlt.le
        exact (hsub D D₂).antisymm (hsub D₂ D)
      Z := Z
      field := fun D _ y σ hσ => by
        refine (hbs D).isFieldAlong y hσ (hsmooth D y σ hσ) ?_
        obtain ⟨-, -, hi'⟩ := (hbs D).param.piece_smooth y hσ
        have hcore : Sum.elim (bs D) (rs D) y (σ, 0) ∈ coreLines (bs D) (rs D) :=
          mem_iUnion.2 ⟨y, σ, interior_subset hσ, rfl⟩
        by_cases hn : Sum.elim (bs D) (rs D) y (σ, 0) ∈ ψ '' {q | q 1 < 2}
        · obtain ⟨q', hq', e'⟩ := hn
          rw [← e'] at hcore ⊢
          exact (hbox D q' hq' hcore).ne'
        · rw [hZout _ hi' hn]
          simp [Canon.Skein.vertical, hκ₀.ne']
      field_vertical := fun D _ z _ hz => (hZbox _ (by rwa [hflat1])).1
      ε := -1
      sign_sq := by norm_num
      field_side := fun l hl σ hσ => ?_
      miss := fun l hl σ hσ => ?_ }
  · have h := B.sum_testValue_eq_zero (E' := ⟨BordismB.ExtendedSurface.empty, inferInstance⟩)
      (N := innerPiece hcol p₀ w) (K := fun D => ⟨_, hK D⟩) hp hA hδA hδ hk r hrel F hρ hconn hU
    simpa using h
  · refine isPositiveFrame_productEnd (he := he) hpos hε0 one_pos l hσ.1 ?_ ?_
    · exact ((BordismB.isCollarMap_inCollar
        (innerPiece hcol p₀ w).toBordismB).contMDiffOn_productEnd (P.contMDiffOn_cable l)
        zero_le_one).contMDiffAt (prod_mem_nhds
          (Icc_mem_nhds hσ.1 (by linarith [hσ.2])) (Icc_mem_nhds (by norm_num) (by norm_num)))
    · have hi' : (𝓡∂ (2 + 1)).IsInteriorPoint
          (productEnd (innerPiece hcol p₀ w).toBordismB.inCollar (P.cable l) 1 (σ, 0)) := by
        refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
        have := ((BordismB.isCollarMap_inCollar
          (innerPiece hcol p₀ w).toBordismB).productEnd_mem_boundary_iff (P.cable l) one_pos
          (show ((σ, 0) : ℝ × ℝ) ∈ _ from ⟨⟨hσ.1.le, by linarith [hσ.2]⟩, by norm_num⟩)).1 hb
        exact hσ.1.ne' this
      rw [hZout _ hi' (hmiss l hl σ hσ)]
      simp [Canon.Skein.vertical, hκ₀]
  · exact hmiss l hl σ hσ

end GilmerMasbaum

end
