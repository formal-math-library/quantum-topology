/-
The charts of the regions, from the chart of the reference.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneRounding

/-!
# The charts of a region along the way from the reference

A chart of the reference, followed by the rounded motion, is a family of charts: at time zero the
chart of the reference, at time one a chart of the region from the slot `a`, and on the surface
the straight points move on straight lines.  So the lens of every region is that of the reference
moved by a smooth isotopy over every height.

## Main results

* `FieldTheoryResults.Orbifold.exists_regionChartFamily`: the family.
-/

open Set Filter Topology Function
open scoped ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)
open Canon.HandlebodyProfile (edge edge_pos)

noncomputable section

namespace FieldTheoryResults.Orbifold

open FieldTheoryResults.Orbifold.Fan (IsFan)

variable {n g a : ℕ}

theorem continuous_regionPoint (h : a + g ≤ n) (x : RegionIndex g) :
    Continuous (regionPoint h x) := by
  unfold regionPoint Model.point
  exact continuous_finsetSum _ fun l _ =>
    ((continuous_apply l).comp continuous_subtype_val).smul continuous_const

/-- The cross product of two images. -/
theorem cross_apply (L : ℂ →L[ℝ] ℂ) (u v : ℂ) :
    (L u).re * (L v).im - (L u).im * (L v).re = L.det * (u.re * v.im - u.im * v.re) := by
  have e : ∀ w : ℂ, L w = w.re • L 1 + w.im • L Complex.I := fun w => by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by simp [Complex.re_add_im]]
    rw [map_add, map_smul, map_smul]
  rw [DefectTQFT.SurgeryHQFT.OpenBook.Model.det_eq, e u, e v]
  simp
  ring

/-- The straight points on the way are those of the motion of the reference. -/
theorem planeMap_segment (h₀ : 1 + g ≤ g + 2) (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) :
    s • shift a + planeMap g (refTop g) ((1 - s) • refTop g + s • apexAt n a true) (refTop g)
        ((1 - s) • refTop g + s • refl g (apexAt n a false)) (regionPoint h₀ x q) =
      (1 - s) • regionPoint h₀ x q + s • regionPoint h x q := by
  obtain ⟨e, he, hfan⟩ := exists_isFan_segment isFan_refTop (isFan_corner ha hn)
  rw [planeMap_regionPoint h₀ (hfan s ⟨by linarith [hs.1], by linarith [hs.2]⟩),
    regionPoint_eq h ha hn, regionPoint_eq h₀ le_rfl (by omega), shift_one, zero_add,
    apexAt_ref_eq]
  cases triUp x
  · simp only [Bool.false_eq_true, if_false, refl, Complex.real_smul, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring
  · simp only [if_true, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring

/-- A point of an inner slit of the reference is a point of the triangle above it, without
weight at the apex. -/
theorem exists_regionPoint_slit (h₀ : 1 + g ≤ g + 2) (k : Fin g) {z : ℂ}
    (hz : z ∈ segment ℝ (position (slots (g + 2)) (.leftEnd ⟨k + 1, by omega⟩))
      (position (slots (g + 2)) (.rightEnd ⟨k + 1, by omega⟩))) :
    ∃ (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)),
      regionPoint h₀ x q = z ∧ q (triOrder x 0) = 0 := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  refine ⟨.inl (k, true), ⟨![u, v, 0], fun l => ?_, by simp [Fin.sum_univ_three, huv]⟩, ?_, rfl⟩
  · fin_cases l <;> simp [hu, hv]
  rw [regionPoint_eq h₀ le_rfl (by omega), shift_one, zero_add]
  simp only [triPiece, show 2 * k.val + 1 + 1 = 2 * (k.val + 1) by ring, corner_two_mul,
    corner_two_mul_add_one]
  show (0 : ℝ) • apexAt (g + 2) 1 true + u • _ + v • _ = _
  simp [position, slots]

/-- The motion fixes what has no weight at the apex. -/
theorem planeMap_of_apex_zero (h₀ : 1 + g ≤ g + 2) {T T' : ℂ}
    (hT : IsFan T corner (2 * g + 1)) (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3))
    (hq : q (triOrder x 0) = 0) :
    planeMap g (refTop g) T (refTop g) T' (regionPoint h₀ x q) = regionPoint h₀ x q := by
  rw [planeMap_regionPoint h₀ hT, regionPoint_eq h₀ le_rfl (by omega), shift_one, zero_add, hq,
    zero_smul, zero_smul]

/-- The motion is injective on the reference region. -/
theorem planeMap_injOn (h₀ : 1 + g ≤ g + 2) {T T' : ℂ} (hT : IsFan T corner (2 * g + 1))
    (hT' : IsFan T' corner (2 * g + 1)) :
    InjOn (planeMap g (refTop g) T (refTop g) T') (regionSet h₀) := by
  refine LeftInvOn.injOn (f₁' := planeMap g T (refTop g) T' (refTop g)) fun p hp => ?_
  obtain ⟨x, q, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨hα, hβ, hγ⟩ := triWeight_mem x q
  rw [planeMap_regionPoint h₀ hT, planeMap_triangle hT isFan_refTop hT' _ (triPiece_lt x) hα hβ hγ
    (sum_triOrder x q), regionPoint_eq h₀ le_rfl (by omega), shift_one, zero_add, apexAt_ref_eq]

/-- **The charts of the regions.**  From a chart of the reference a family of maps of the points
under its lens, smooth and at every height injective and positive, that moves the straight points
of the reference on straight lines to those of the region, about the middles at every height, and
keeps off the moved inner slits.  At time one it makes the chart of the reference one of the
region. -/
theorem exists_regionChartFamily {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
    {K₀ : ℝ × ℝ × ℝ → ℂ} {h₀ : 1 + g ≤ g + 2} (hδ : IsRegionPattern g δ)
    (hK : IsRegionChart h₀ δ K₀) (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) :
    ∃ W : ℝ → ℂ × ℝ → ℂ, IsRegionChart h δ (fun p => W 1 (K₀ p, p.2.2)) ∧ (∀ r, W 0 r = r.1) ∧
      (∃ e > (0 : ℝ), ContDiffOn ℝ ∞ (uncurry W)
        (Ioo (-e) (1 + e) ×ˢ ((fun p => (K₀ p, p.2.2)) '' openRounded g))) ∧
      (∀ x, ∀ᶠ q in 𝓝 (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)), ∀ z, ∀ s ∈ Icc (0 : ℝ) 1,
        W s (regionPoint h₀ x q, z) = (1 - s) • regionPoint h₀ x q + s • regionPoint h x q) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        (∀ z, InjOn (fun w => W s (w, z))
          {w | (w, z) ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g}) ∧
        ∀ r ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g,
          0 < (fderiv ℝ (fun w => W s (w, r.2)) r.1).det ∧
          (∃ x q, W s r = (1 - s) • regionPoint h₀ x q + s • regionPoint h x q ∧
            r.2 ^ 2 < planeProfile g (δ x q)) ∧
          ∀ k : Fin g, W s r - ((s * ((a : ℝ) - 1) : ℝ) : ℂ) ∉
            segment ℝ (position (slots (g + 2)) (.leftEnd ⟨k + 1, by omega⟩))
              (position (slots (g + 2)) (.rightEnd ⟨k + 1, by omega⟩)) := by
  set I : Set (ℂ × ℝ) := (fun p => (K₀ p, p.2.2)) '' openRounded g with hI
  have hsub : openRounded g ⊆ closedRounded g := fun p hp =>
    (show p.2.2 ^ 2 < planeProfile g (p.1, p.2.1) from hp).le
  have hIo : IsOpen I := Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp)
    (isOpen_openRounded g) (((hK.continuousOn.mono hsub)).prodMk (by fun_prop)) hK.injOn
  have hIb : Bornology.IsBounded I := by
    choose B hB using fun x => (isCompact_range (X := stdSimplex ℝ (Fin 3))
      (f := fun q => planeProfile g (δ x q))
      ((Canon.HandlebodyProfile.contDiff_profile g).continuous.comp (by fun_prop))).bddAbove
    refine (Bornology.isBounded_iUnion.2 fun x => (isCompact_range
      (continuous_regionPoint h₀ x)).isBounded.prod
      (Metric.isBounded_Icc (-(|B x| + 1)) (|B x| + 1))).subset fun r hr => ?_
    rw [hI, hK.image_inside] at hr
    obtain ⟨x, q, e, hlt⟩ := hr
    have hb : r.2 ^ 2 < |B x| + 1 := by
      linarith [hB x ⟨q, rfl⟩, le_abs_self (B x)]
    refine mem_iUnion.2 ⟨x, ⟨q, e⟩, abs_le.1 ?_⟩
    nlinarith [abs_nonneg r.2, sq_abs r.2, abs_nonneg (B x)]
  obtain ⟨H, hHc, hH0, hHoff, hHmid, ⟨e, he, hHs⟩, hHJ⟩ := exists_regionMoves h₀
    (isFan_corner ha hn) (isFan_refl_apexAt ha hn) hIo hIb fun r hr => by
      rw [hI, hK.image_inside] at hr
      obtain ⟨x, q, e, hlt⟩ := hr
      rw [← e]
      exact ((hK.profile_pos_iff x q).1 ((sq_nonneg _).trans_lt hlt)).1
  set K : ℝ → ℝ × ℝ × ℝ → ℂ := fun s p => s • shift a + H (K₀ p, p.2.2, s)
  have hmem : ∀ {p}, p ∈ openRounded g → (K₀ p, p.2.2) ∈ I := fun hp => mem_image_of_mem _ hp
  have hKc : ContinuousOn (uncurry K) (Icc (0 : ℝ) 1 ×ˢ closedRounded g) :=
    (continuousOn_fst.smul continuousOn_const).add (hHc.comp_continuousOn
      ((hK.continuousOn.comp continuousOn_snd fun r hr => hr.2).prodMk
        ((by fun_prop : Continuous fun r : ℝ × ℝ × ℝ × ℝ => r.2.2.2).continuousOn.prodMk
          continuousOn_fst)))
  have hKs : ContDiffOn ℝ ∞ (uncurry K) (Ioo (-e) (1 + e) ×ˢ openRounded g) :=
    (contDiffOn_fst.smul contDiffOn_const).add (hHs.comp
      ((hK.contDiffOn.comp contDiffOn_snd fun r hr => hr.2).prodMk
        ((by fun_prop : ContDiff ℝ ∞ fun r : ℝ × ℝ × ℝ × ℝ => r.2.2.2).contDiffOn.prodMk
          contDiffOn_fst)) fun r hr => ⟨hmem hr.2, hr.1⟩)
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x q t, t ^ 2 = planeProfile g (δ x q) →
      K s ((δ x q).1, (δ x q).2, t) = (1 - s) • regionPoint h₀ x q + s • regionPoint h x q := by
    intro s hs x q t ht
    have hnot : (regionPoint h₀ x q, t) ∉ I := fun hr => by
      rw [hI, hK.image_inside] at hr
      obtain ⟨x', q', e', hlt⟩ := hr
      exact (hlt.trans_eq (hK.profile_eq x' x q' q e')).ne ht
    show s • shift a + H (K₀ _, t, s) = _
    rw [hK.boundary x q t ht, hHoff s hs _ t (mem_iUnion.2 ⟨x, q, rfl⟩) hnot,
      planeMap_segment h₀ h ha hn hs]
  have himg : ∀ s ∈ Icc (0 : ℝ) 1, (fun p => (K s p, p.2.2)) '' openRounded g =
      {z | ∃ x q, (1 - s) • regionPoint h₀ x q + s • regionPoint h x q = z.1 ∧
        z.2 ^ 2 < planeProfile g (δ x q)} := by
    intro s hs
    ext ⟨y, z⟩
    obtain ⟨-, him, -⟩ := hHJ s hs z
    constructor
    · rintro ⟨p, hp, e'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      obtain ⟨w, hw, ew⟩ := him ▸ mem_image_of_mem (fun w => H (w, p.2.2, s))
        (show K₀ p ∈ {w | (w, p.2.2) ∈ I} from hmem hp)
      rw [mem_ofPred_eq, hI, hK.image_inside] at hw
      obtain ⟨x, q, rfl, hlt⟩ := hw
      refine ⟨x, q, ?_, hlt⟩
      rw [← planeMap_segment h₀ h ha hn hs, ew]
    · rintro ⟨x, q, rfl, hlt⟩
      have hw : (regionPoint h₀ x q, z) ∈ I := by
        rw [hI, hK.image_inside]
        exact ⟨x, q, rfl, hlt⟩
      obtain ⟨w, ⟨p, hp, ep⟩, ew⟩ := him.symm ▸ mem_image_of_mem _
        (show regionPoint h₀ x q ∈ {w | (w, z) ∈ I} from hw)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ep
      refine ⟨p, hp, Prod.ext ?_ rfl⟩
      show s • shift a + H (K₀ p, p.2.2, s) = _
      rw [← planeMap_segment h₀ h ha hn hs, ← ew]
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun p => (K s p, p.2.2)) (openRounded g) :=
    fun s hs p hp p' hp' e' => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e'
      refine hK.injOn hp hp' (Prod.ext ?_ e₂)
      refine (hHJ s hs p.2.2).1 (hmem hp) (show (K₀ p', p.2.2) ∈ I by rw [e₂]; exact hmem hp') ?_
      show H (K₀ p, p.2.2, s) = H (K₀ p', p.2.2, s)
      conv_rhs => rw [e₂]
      exact add_left_cancel e₁
  have hcross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ openRounded g,
      0 < (fderiv ℝ (K s) p (1, 0, 0)).re * (fderiv ℝ (K s) p (0, 1, 0)).im -
        (fderiv ℝ (K s) p (1, 0, 0)).im * (fderiv ℝ (K s) p (0, 1, 0)).re := by
    intro s hs p hp
    have hU : IsOpen {q : ℂ × ℝ × ℝ | (q.1, q.2.1) ∈ I ∧ q.2.2 ∈ Ioo (-e) (1 + e)} :=
      (hIo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
    have hD := ((hHs.contDiffAt (hU.mem_nhds (show (K₀ p, p.2.2, s) ∈ _ from
      ⟨hmem hp, by linarith [hs.1], by linarith [hs.2]⟩))).differentiableAt (by simp)).hasFDerivAt
    have hd := ((hK.contDiffOn.contDiffAt ((isOpen_openRounded g).mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt
    have hslice := (hD.comp (f := fun w : ℂ => (w, (p.2.2, s))) (K₀ p)
      (hasFDerivAt_prodMk_left (K₀ p) (p.2.2, s))).fderiv
    have hzs : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.2.2, s))
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod 0) p :=
      (hasFDerivAt_snd.comp p hasFDerivAt_snd).prodMk (hasFDerivAt_const s p)
    have hKd := ((hD.comp p (hd.prodMk hzs)).const_add (s • shift a)).fderiv
    have hpos := mul_pos ((hHJ s hs p.2.2).2.2 _ (hmem hp)) (hK.cross_pos p hp)
    rw [← cross_apply] at hpos
    rw [show K s = fun p => s • shift a + (H ∘ fun p => (K₀ p, p.2.2, s)) p from rfl, hKd]
    rw [show (fun w => H (w, p.2.2, s)) = H ∘ fun w => (w, (p.2.2, s)) from rfl, hslice] at hpos
    simpa [Prod.mk_zero_zero] using hpos
  have hslit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ openRounded g, ∀ k : Fin g,
      K s p - ((s * ((a : ℝ) - 1) : ℝ) : ℂ) ∉
        segment ℝ (position (slots (g + 2)) (.leftEnd ⟨k + 1, by omega⟩))
          (position (slots (g + 2)) (.rightEnd ⟨k + 1, by omega⟩)) := by
    intro s hs p hp k hk
    obtain ⟨x, q, ex, hlt⟩ := himg s hs ▸ mem_image_of_mem (fun p => (K s p, p.2.2)) hp
    obtain ⟨x', q', eq', hslit⟩ := exists_regionPoint_slit h₀ k hk
    have e₁ := planeMap_segment h₀ h ha hn hs x q
    rw [show (1 - s) • regionPoint h₀ x q + s • regionPoint h x q = K s p from ex] at e₁
    obtain ⟨e', he', hfan⟩ := exists_isFan_segment isFan_refTop (isFan_corner ha hn)
    obtain ⟨e'', he'', hfan'⟩ := exists_isFan_segment isFan_refTop (isFan_refl_apexAt ha hn)
    have hs' : ∀ ε : ℝ, 0 < ε → s ∈ Icc (-ε) (1 + ε) := fun ε hε =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hfix := fun T' : ℂ => planeMap_of_apex_zero h₀ (T' := T') (hfan s (hs' e' he')) x' q' hslit
    have hsame := planeMap_injOn h₀ (hfan s (hs' e' he')) (hfan' s (hs' e'' he''))
      (mem_iUnion.2 ⟨x, q, rfl⟩) (mem_iUnion.2 ⟨x', q', rfl⟩) (by
        rw [hfix, eq', ← e₁]
        simp only [shift, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub,
          Complex.ofReal_natCast, Complex.ofReal_one]
        ring)
    have hin := ((hK.profile_pos_iff x' q').1 ((hK.profile_eq x x' q q' hsame) ▸
      (sq_nonneg _).trans_lt hlt)).2.2 ⟨k + 1, by omega⟩
    rw [eq'] at hin
    exact hin hk
  refine ⟨fun s r => s • shift a + H (r.1, r.2, s), ?_,
    fun r => by simp [hH0], ⟨e, he, ?_⟩, fun x => ?_, fun s hs => ⟨fun z => ?_,
      fun r hr => ⟨?_, ?_, ?_⟩⟩⟩
  rotate_left
  · refine (contDiffOn_fst.smul contDiffOn_const).add (hHs.comp
      ((contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk contDiff_fst)).contDiffOn)
      fun r hr => ⟨hr.2, hr.1⟩)
  · filter_upwards [(continuous_regionPoint h₀ x).continuousAt.eventually (hHmid x)] with q hq
    intro z s hs
    show s • shift a + H (_, z, s) = _
    rw [hq z s hs, planeMap_segment h₀ h ha hn hs]
  · exact fun v hv v' hv' e' => (hHJ s hs z).1 hv hv' (add_left_cancel e')
  · show 0 < (fderiv ℝ (fun w => s • shift a + H (w, r.2, s)) r.1).det
    rw [fderiv_const_add]
    exact (hHJ s hs r.2).2.2 _ hr
  · obtain ⟨p, hp, rfl⟩ := hr
    obtain ⟨x, q, ex, hlt⟩ := himg s hs ▸ mem_image_of_mem (fun p => (K s p, p.2.2)) hp
    exact ⟨x, q, ex.symm, hlt⟩
  · obtain ⟨p, hp, rfl⟩ := hr
    exact hslit s hs p hp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  exact {
    continuousOn := hKc.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨h1, hp⟩
    contDiffOn := hKs.comp (contDiffOn_const.prodMk contDiffOn_id) fun p hp =>
      ⟨⟨by linarith, by linarith⟩, hp⟩
    cross_pos := hcross 1 h1
    injOn := hinj 1 h1
    boundary := fun x q t ht => by
      show K 1 _ = _
      rw [hbd 1 h1 x q t ht, sub_self, zero_smul, zero_add, one_smul]
    profile_eq := fun x x' q q' e' => hK.profile_eq x x' q q' (by
      rw [← planeMap_backward h₀ h ha hn, e', planeMap_backward h₀ h ha hn])
    profile_pos_iff := fun x q =>
      (hK.profile_pos_iff x q).trans (mem_regionInside_iff h₀ h ha hn x q).symm
    image_inside := by
      show (fun p => (K 1 p, p.2.2)) '' openRounded g = _
      simpa using himg 1 h1
    middle := fun x => by
      set b : stdSimplex ℝ (Fin 3) := stdSimplex.barycenter
      set u₀ := δ x b
      set top : ℝ × ℝ → ℝ × ℝ × ℝ := fun u => (u.1, u.2, √edge)
      have hedge : √edge ^ 2 = edge := Real.sq_sqrt edge_pos.le
      have hmem' : ∀ᶠ u in 𝓝 u₀, top u ∈ closedRounded g := (hδ.flat x).mono fun u hu =>
        (show √edge ^ 2 ≤ planeProfile g u by rw [hu, hedge])
      have hlim : Tendsto (fun u => K₀ (top u)) (𝓝 u₀) (𝓝 (regionPoint h₀ x b)) := by
        rw [← hK.boundary x b √edge (by rw [hedge, (hδ.flat x).self_of_nhds])]
        exact (hK.continuousOn (top u₀) hmem'.self_of_nhds).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨(by fun_prop : Continuous top).continuousAt, hmem'⟩)
      filter_upwards [hlim.eventually (hHmid x), hK.middle x] with u hu hu' t ht
      show (1 : ℝ) • shift a + H (K₀ _, t, 1) = (1 : ℝ) • shift a + H (K₀ (top u), √edge, 1)
      rw [hu' t ht, hu t 1 h1, hu √edge 1 h1] }

end FieldTheoryResults.Orbifold

end
