/-
Ends cut out by a gap.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.Orbits

/-!
# One end from a slab of zeros

Let a slab, a graph over a parameter and one further variable, be carried injectively to an invariant set of maps of the disc, with an invariant gap
that is its parameter, and let it hold all maps of the set near its corner.  A small translate of
a map of the slab is then on the slab with the same gap, so each orbit is open in its segment and
a segment is one orbit: the orbits near the corner are one end, with the gap as coordinate.

## Main results

* `FloerAnalysis.Orbits.exists_end_of_slab`: one end.
-/

open Set Filter Metric Topology

noncomputable section

namespace FloerAnalysis.Orbits

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  {M : Set C(closedBall (0 : ℂ) 1, X)} (hinv : ∀ τ, ∀ u ∈ M, translate τ u ∈ M)
  (hne : ∀ u ∈ M, ∃ z z', u z ≠ u z')
include hinv hne

/-- **One end from a slab.**  The slab `G` over `[0, η] × [-a, a]` leaves its corner `w₀`, off
the set, into the set, with the invariant `gap` as its first parameter, and holds all maps of the
set near `w₀`.  Then the orbits near `w₀` are one end: their logarithms of the gap are
continuous, each large value is taken near `w₀`, only once, and no orbit is a limit of them. -/
theorem exists_end_of_slab [SecondCountableTopology X] {gap : C(closedBall (0 : ℂ) 1, X) → ℝ}
    (hgap : ∀ τ, ∀ w ∈ M, gap (translate τ w) = gap w) {w₀ : C(closedBall (0 : ℂ) 1, X)}
    (hw₀ : ∃ z z', w₀ z ≠ w₀ z') (hw₀M : ∀ τ, translate τ w₀ ∉ M) {η a : ℝ} (hη : 0 < η)
    (ha : 0 < a) {G : ℝ × ℝ → C(closedBall (0 : ℂ) 1, X)}
    (hG : ContinuousOn G (Icc 0 η ×ˢ Icc (-a) a)) (hG0 : G (0, 0) = w₀)
    (hinj : InjOn G (Icc 0 η ×ˢ Icc (-a) a))
    (hmem : ∀ δ ∈ Ioc 0 η, ∀ τ ∈ Icc (-a) a, G (δ, τ) ∈ M ∧ gap (G (δ, τ)) = δ)
    (hnear : ∀ᶠ w in 𝓝 w₀, w ∈ M → ∃ z ∈ Ioc 0 η ×ˢ Icc (-a) a, G z = w) :
    ∃ (U : ℝ → Set C(closedBall (0 : ℂ) 1, X)) (L : Space M → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      (∀ ε, IsOpen (U ε) ∧ w₀ ∈ U ε) ∧ (∀ ⦃ε ε'⦄, 0 < ε → ε ≤ ε' → U ε ⊆ U ε') ∧
      (∀ s ∈ 𝓝 w₀, ∃ ε > 0, U ε ⊆ s) ∧ (∀ w, L (mk M w) = -Real.log (gap w.1)) ∧
      ContinuousOn L (mk M '' (Subtype.val ⁻¹' U ε₀)) ∧
      (∀ T, ∃ ε > 0, ∀ p ∈ mk M '' (Subtype.val ⁻¹' U ε), T < L p) ∧
      (∀ ε > 0, ∃ T, ∀ g > T, ∃ p ∈ mk M '' (Subtype.val ⁻¹' U ε), L p = g) ∧
      (∃ ε > 0, InjOn L (mk M '' (Subtype.val ⁻¹' U ε))) ∧
      ∀ p : Space M, ∃ ε > 0, ∀ᶠ q in 𝓝 p, q ∉ mk M '' (Subtype.val ⁻¹' U ε) := by
  -- shrinking neighbourhoods of the corner
  obtain ⟨O, hO, hOb⟩ := (nhds_basis_opens w₀).exists_antitone_subbasis
  set U : ℝ → Set C(closedBall (0 : ℂ) 1, X) := fun ε => O ⌊ε⁻¹⌋₊ with hUdef
  have hU : ∀ ε, IsOpen (U ε) ∧ w₀ ∈ U ε := fun ε => ⟨(hO _).2, (hO _).1⟩
  have hbasis : ∀ s ∈ 𝓝 w₀, ∃ ε > 0, U ε ⊆ s := fun s hs => by
    obtain ⟨n, -, hn⟩ := hOb.toHasBasis.mem_iff.1 hs
    refine ⟨((n : ℝ) + 1)⁻¹, by positivity, (hOb.antitone ?_).trans hn⟩
    rw [inv_inv, ← Nat.cast_succ, Nat.floor_natCast]
    exact n.le_succ
  have hmono : ∀ ⦃ε ε'⦄, (0 : ℝ) < ε → ε ≤ ε' → U ε ⊆ U ε' := fun ε ε' hε hle =>
    hOb.antitone (Nat.floor_le_floor (inv_anti₀ hε hle))
  -- the coordinate
  let L : Space M → ℝ := Quotient.lift (fun w => -Real.log (gap w.1)) fun w w' h => by
    obtain ⟨τ, hτ⟩ := h
    rw [← hτ, hgap τ _ w.2]
  set box := fun b : ℝ × ℝ => Icc 0 b.1 ×ˢ Icc (-b.2) b.2 with hbox
  set K := box (η, a)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ K := ⟨left_mem_Icc.2 hη.le, by simp [ha.le]⟩
  have hsmall : ∀ s ∈ 𝓝 ((0 : ℝ), (0 : ℝ)), ∃ ε > 0, ∀ w ∈ M, w ∈ U ε →
      ∃ z ∈ K ∩ s, 0 < z.1 ∧ G z = w ∧ gap w = z.1 := by
    intro s hs
    obtain ⟨O', hO's, hO', h0O'⟩ := _root_.mem_nhds_iff.1 hs
    have hcl : IsClosed (G '' (K \ O')) :=
      ((hK.diff hO').image_of_continuousOn (hG.mono sdiff_subset)).isClosed
    have hnot : w₀ ∉ G '' (K \ O') := fun ⟨z, hz, he⟩ =>
      hz.2 ((hinj hz.1 h00 (he.trans hG0.symm)).symm ▸ h0O')
    obtain ⟨ε, hε, hsub⟩ := hbasis _ (inter_mem (hcl.isOpen_compl.mem_nhds hnot) hnear)
    refine ⟨ε, hε, fun w hw hwU => ?_⟩
    obtain ⟨h1, h2⟩ := hsub hwU
    obtain ⟨z, ⟨hz1, hz2⟩, hz⟩ := h2 hw
    have hzK : z ∈ K := ⟨Ioc_subset_Icc_self hz1, hz2⟩
    refine ⟨z, ⟨hzK, hO's (by_contra fun h => h1 ⟨z, ⟨hzK, h⟩, hz⟩)⟩, hz1.1, hz, ?_⟩
    rw [← hz]
    exact (hmem _ hz1 _ hz2).2
  obtain ⟨ε₁, hε₁, h₁⟩ := hsmall univ univ_mem
  refine ⟨U, L, ε₁, hε₁, hU, hmono, hbasis, fun w => rfl, ?_, fun T => ?_, fun ε hε => ?_, ?_,
    fun p => ?_⟩
  · -- the gap is the inverse of the slab
    have hcont : ContinuousOn (fun w : M => L (mk M w)) (Subtype.val ⁻¹' U ε₁) := by
      intro w hw
      obtain ⟨z, ⟨hz, -⟩, hz0, hzw, hgz⟩ := h₁ w.1 w.2 hw
      have hlog : ContinuousAt (fun w : M => gap w.1) w := by
        refine Metric.tendsto_nhds.2 fun e he => ?_
        have hcl : IsClosed (G '' (K \ ball z e)) :=
          ((hK.diff isOpen_ball).image_of_continuousOn (hG.mono sdiff_subset)).isClosed
        have hnot : w.1 ∉ G '' (K \ ball z e) := fun ⟨z', hz', he'⟩ =>
          hz'.2 ((hinj hz'.1 hz (he'.trans hzw.symm)).symm ▸ mem_ball_self he)
        filter_upwards [((hcl.isOpen_compl.inter (hU ε₁).1).preimage
          continuous_subtype_val).mem_nhds ⟨hnot, hw⟩] with w' hw'
        obtain ⟨z', ⟨hz', -⟩, -, hzw', hgz'⟩ := h₁ w'.1 w'.2 hw'.2
        rw [hgz', hgz]
        exact ((le_max_left _ _).trans_eq (Prod.dist_eq).symm).trans_lt
          (mem_ball.1 (by_contra fun h => hw'.1 ⟨z', ⟨hz', h⟩, hzw'⟩))
      exact ((Real.continuousAt_log (hgz ▸ hz0.ne')).comp (f := fun w : M => gap w.1)
        hlog).neg.continuousWithinAt
    rintro _ ⟨w, hw, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hat := hcont.continuousAt (((hU ε₁).1.preimage continuous_subtype_val).mem_nhds hw)
    intro s hs
    refine Filter.mem_map.2 (mem_of_superset
      ((isOpenQuotientMap_mk hinv).isOpenMap.image_mem_nhds (hat hs)) ?_)
    exact image_subset_iff.2 fun v hv => hv
  · obtain ⟨ε, hε, h⟩ := hsmall (Iio (Real.exp (-T)) ×ˢ univ)
      (prod_mem_nhds (Iio_mem_nhds (Real.exp_pos _)) univ_mem)
    refine ⟨ε, hε, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, ⟨-, hz⟩, hz0, -, hgz⟩ := h w.1 w.2 hw
    show T < -Real.log (gap w.1)
    rw [hgz]
    linarith [(Real.log_lt_iff_lt_exp hz0).2 hz.1]
  · have hc := (hG (0, 0) h00).tendsto
    rw [hG0] at hc
    obtain ⟨d, hd, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hc ((hU ε).1.mem_nhds (hU ε).2))
    refine ⟨max (-Real.log d) (-Real.log η), fun g hg => ?_⟩
    obtain ⟨hgd, hgη⟩ := max_lt_iff.1 hg
    have h1 : Real.exp (-g) < d := by rw [← Real.exp_log hd]; exact Real.exp_lt_exp.2 (by linarith)
    have h2 : Real.exp (-g) ≤ η := by
      rw [← Real.exp_log hη]; exact Real.exp_le_exp.2 (by linarith)
    have h3 := hmem _ ⟨Real.exp_pos _, h2⟩ 0 (by simp [ha.le])
    have hin : (Real.exp (-g), (0 : ℝ)) ∈ ball ((0 : ℝ), (0 : ℝ)) d ∩ K :=
      ⟨by rw [← ball_prod_same]; exact ⟨by simpa [abs_of_pos (Real.exp_pos _)] using h1,
        mem_ball_self hd⟩,
        ⟨(Real.exp_pos _).le, h2⟩, by simp [ha.le]⟩
    refine ⟨mk M ⟨_, h3.1⟩, ⟨⟨_, h3.1⟩, hsub hin, rfl⟩, ?_⟩
    · show -Real.log (gap (G (Real.exp (-g), 0))) = g
      rw [h3.2, Real.log_exp, neg_neg]
  · -- a segment of the slab is one orbit
    have hnb : ∀ᶠ z in 𝓝[K] ((0 : ℝ), (0 : ℝ)), G z ∈ U ε₁ := by
      have := (hG (0, 0) h00).tendsto
      rw [hG0] at this
      exact this.eventually ((hU ε₁).1.mem_nhds (hU ε₁).2)
    obtain ⟨d, hd, hdsub⟩ := Metric.mem_nhdsWithin_iff.1 hnb
    set d' := min (d / 2) (min η (a / 2))
    have hd' : 0 < d' := lt_min (half_pos hd) (lt_min hη (half_pos ha))
    obtain ⟨ε, hε, h⟩ := hsmall (Iio d' ×ˢ Ioo (-d') d')
      (prod_mem_nhds (Iio_mem_nhds hd') (Ioo_mem_nhds (neg_lt_zero.2 hd') hd'))
    refine ⟨ε, hε, ?_⟩
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ he
    obtain ⟨⟨δ, τ⟩, ⟨hzK, hzd⟩, hδ, hzw, hgz⟩ := h w.1 w.2 hw
    obtain ⟨⟨δ', τ'⟩, ⟨-, hzd'⟩, hδ', hzw', hgz'⟩ := h w'.1 w'.2 hw'
    obtain rfl : δ = δ' := by
      have := Real.log_injOn_pos (x₁ := gap w.1) (x₂ := gap w'.1) (by simpa [hgz] using hδ)
        (by simpa [hgz'] using hδ') (neg_injective he)
      simpa [hgz, hgz'] using this
    have hδη : δ ∈ Ioc 0 η := ⟨hδ, hzK.1.2⟩
    have hseg : ∀ s ∈ Ioo (-d') d', (δ, s) ∈ K ∧ G (δ, s) ∈ U ε₁ ∧ G (δ, s) ∈ M := fun s hs => by
      have h1 : d' ≤ a / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : d' ≤ d / 2 := min_le_left _ _
      have hsK : (δ, s) ∈ K :=
        ⟨Ioc_subset_Icc_self hδη, by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨hsK, hdsub ⟨?_, hsK⟩, (hmem δ hδη s hsK.2).1⟩
      rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hδ]
      exact max_lt (by linarith [(show δ < d' from hzd.1)])
        (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    let cls : Ioo (-d') d' → Space M := fun s => mk M ⟨_, (hseg s s.2).2.2⟩
    have hcont' : ∀ w : C(closedBall (0 : ℂ) 1, X), Continuous fun r => translate r w := fun w =>
      ((ContinuousMap.continuous_postcomp w).comp continuous_diskShift).congr fun r =>
        (translate_eq_comp_diskShift r w).symm
    have hloc : IsLocallyConstant cls := by
      refine (IsLocallyConstant.iff_eventually_eq cls).2 fun s => ?_
      obtain ⟨hsK, hsU, hsM⟩ := hseg s s.2
      -- the slab coordinate of small translates
      have hlift : ∀ᶠ r in 𝓝 (0 : ℝ), ∃ σ ∈ Icc (-a) a, G (δ, σ) = translate r (G (δ, s)) := by
        have hc : Continuous fun r => translate r (G (δ, s)) := (hcont' (G (δ, s)))
        have h0 : translate 0 (G (δ, s)) ∈ U ε₁ := by rw [translate_zero]; exact hsU
        filter_upwards [hc.continuousAt.preimage_mem_nhds ((hU ε₁).1.mem_nhds h0)] with r hr
        obtain ⟨⟨δ₁, σ₁⟩, ⟨hzK', -⟩, -, hz, hgz''⟩ := h₁ _ (hinv r _ hsM) hr
        rw [hgap r _ hsM, (hmem δ hδη s hsK.2).2] at hgz''
        obtain rfl : δ = δ₁ := hgz''
        exact ⟨σ₁, hzK'.2, hz⟩
      obtain ⟨r₀, hr₀, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hlift
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hsub
      choose! σ hσ hσG using fun r (hr : r ∈ Icc (-r₀) r₀) => hsub hr
      have hline : InjOn (fun σ => G (δ, σ)) (Icc (-a) a) := fun x hx y hy hxy =>
        congrArg Prod.snd (hinj ⟨Ioc_subset_Icc_self hδη, hx⟩ ⟨Ioc_subset_Icc_self hδη, hy⟩ hxy)
      have hσc : ContinuousOn σ (Icc (-r₀) r₀) := by
        have : CompactSpace (Icc (-a) a) := isCompact_iff_compactSpace.1 isCompact_Icc
        let q : Icc (-a) a → C(closedBall (0 : ℂ) 1, X) := fun x => G (δ, x)
        have hq : IsEmbedding q :=
          ((hG.comp_continuous (continuous_const.prodMk continuous_subtype_val)
            fun x => ⟨Ioc_subset_Icc_self hδη, x.2⟩).isClosedEmbedding
            fun x y hxy => Subtype.ext (hline x.2 y.2 hxy)).isEmbedding
        rw [continuousOn_iff_continuous_domRestrict]
        have : Continuous fun r : Icc (-r₀) r₀ => (⟨σ r, hσ r r.2⟩ : Icc (-a) a) :=
          hq.isInducing.continuous_iff.2 <|
            ((hcont' (G (δ, s))).comp continuous_subtype_val).congr fun r => (hσG r r.2).symm
        exact continuous_subtype_val.comp this
      have hσi : InjOn σ (Icc (-r₀) r₀) := fun r hr r' hr' hrr => by
        have h' := (hσG r hr).symm.trans ((by rw [hrr] : G (δ, σ r) = G (δ, σ r')).trans (hσG r'
            hr'))
        have h'' := congrArg (translate (-r')) h'
        rw [translate_translate, translate_translate, add_neg_cancel, translate_zero] at h''
        linarith [translate_free (hne _ hsM) h'']
      have hσ0 : σ 0 = s := by
        have h0 : (0 : ℝ) ∈ Icc (-r₀) r₀ := ⟨neg_nonpos.2 hr₀.le, hr₀.le⟩
        exact hline (hσ 0 h0) hsK.2 ((hσG 0 h0).trans (translate_zero _))
      have himg : σ '' Icc (-r₀) r₀ ∈ 𝓝 (s : ℝ) := by
        rcases hσc.strictMonoOn_of_injOn_Icc' (by linarith) hσi with hm | hm
        · refine mem_of_superset (Icc_mem_nhds ?_ ?_) (intermediate_value_Icc (by linarith) hσc) <;>
            rw [← hσ0] <;> apply hm <;>
            first | exact left_mem_Icc.2 (by linarith) | exact right_mem_Icc.2 (by linarith) |
              exact ⟨by linarith, by linarith⟩ | linarith
        · refine mem_of_superset (Icc_mem_nhds ?_ ?_) (intermediate_value_Icc' (by linarith) hσc)
          <;>
            rw [← hσ0] <;> apply hm <;>
            first | exact left_mem_Icc.2 (by linarith) | exact right_mem_Icc.2 (by linarith) |
              exact ⟨by linarith, by linarith⟩ | linarith
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds himg] with s' hs'
      obtain ⟨r, hr, hrs⟩ := hs'
      refine (mk_eq_mk_iff.2 ⟨r, ?_⟩).symm
      show translate r (G (δ, s)) = G (δ, (s' : ℝ))
      rw [← hrs, hσG r hr]
    have : PreconnectedSpace (Ioo (-d') d') := isPreconnected_iff_preconnectedSpace.1
        isPreconnected_Ioo
    have hconst := hloc.apply_eq_of_preconnectedSpace ⟨τ, hzd.2⟩ ⟨τ', hzd'.2⟩
    simp only [cls] at hconst
    have e1 : (⟨_, (hseg τ hzd.2).2.2⟩ : M) = w := Subtype.ext hzw
    have e2 : (⟨_, (hseg τ' hzd'.2).2.2⟩ : M) = w' := Subtype.ext hzw'
    rwa [e1, e2] at hconst
  · -- the corner's orbit is apart from those of the set
    set M' := M ∪ range fun τ => translate τ w₀
    have hinv' : ∀ τ, ∀ u ∈ M', translate τ u ∈ M' := by
      rintro τ u (hu | ⟨σ, rfl⟩)
      · exact .inl (hinv τ u hu)
      · exact .inr ⟨σ + τ, (translate_translate τ σ w₀).symm⟩
    have hne' : ∀ u ∈ M', ∃ z z', u z ≠ u z' := by
      rintro u (hu | ⟨σ, rfl⟩)
      · exact hne u hu
      · by_contra! hc
        obtain ⟨z, z', hz⟩ := hw₀
        refine hz ?_
        have h := congrArg (fun f : C(closedBall (0 : ℂ) 1, X) => (f z, f z'))
          (show translate (-σ) (translate σ w₀) = w₀ by
            rw [translate_translate, add_neg_cancel, translate_zero])
        simp only [translate_eq_comp_diskShift, ContinuousMap.comp_apply, Prod.mk_inj] at h hc
        rw [← h.1, ← h.2]
        exact hc _ _
    have := t2Space hinv' hne'
    obtain ⟨w, rfl⟩ := Quotient.mk_surjective p
    let i : M → M' := fun v => ⟨v.1, .inl v.2⟩
    have hi : Continuous i := continuous_subtype_val.subtype_mk _
    let i' : Space M → Space M' := Quotient.map i fun v v' h => h
    have hi' : Continuous i' := continuous_quot_lift _ (continuous_quotient_mk'.comp hi)
    let p₀ : M' := ⟨w₀, .inr ⟨0, translate_zero w₀⟩⟩
    have hne₀ : i' (mk M w) ≠ mk M' p₀ := fun he => by
      obtain ⟨τ, hτ⟩ := mk_eq_mk_iff.1 he
      exact hw₀M 0 (by rw [translate_zero, ← show translate τ w.1 = w₀ from hτ]; exact hinv τ _ w.2)
    obtain ⟨S, S', hS, hS', hpS, hpS', hdis⟩ := t2_separation hne₀
    obtain ⟨S₀, hS₀, hS₀e⟩ := isOpen_induced_iff.1 (hS'.preimage
      (show Continuous (mk M') from continuous_quotient_mk'))
    have hw₀S : w₀ ∈ S₀ := (Set.ext_iff.1 hS₀e p₀).2 hpS'
    obtain ⟨ε, hε, hsub⟩ := hbasis _ (hS₀.mem_nhds hw₀S)
    refine ⟨ε, hε, ?_⟩
    filter_upwards [(hS.preimage hi').mem_nhds hpS] with q hq
    rintro ⟨v, hv, rfl⟩
    exact disjoint_left.1 hdis hq ((Set.ext_iff.1 hS₀e (i v)).1 (hsub hv))

end FloerAnalysis.Orbits
