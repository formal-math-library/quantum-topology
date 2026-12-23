/-
The defects of the intervals of the right half circle and of their squares.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LevelUnit

/-!
# Cells on the right half circle

Where the incidence at two points has no zero, a square of two arcs contributes nothing, and
neither does an arc to the difference of the diagonal and two sides.  An arc round a height
contributes the defects of the pairs of sheets through the puncture there, a square of two such
arcs those of the pairs of sheets of the two heights.

## Main results

* `BorderedFloer.Strips.Adjunction.eventually_diag_ne_zero`: the diagonal away from the zeros.
* `BorderedFloer.Strips.Adjunction.gap_diagonal`, `BorderedFloer.Strips.Adjunction.level_diagonal`:
  the two kinds of arcs.
* `BorderedFloer.Strips.Adjunction.cell_square`, `BorderedFloer.Strips.Adjunction.level_square`:
  the squares.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer SymmetricProductSpace ContinuousLog FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.TransverseField

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {f : ℂ → SymmetricProductSpace H.Surface H.genus} {V : H.Surface → ℂ} {G : ℂ × ℂ → ℂ}

/-- **The diagonal away from the zeros.**  Where the self-incidence has no zero, neither has, for
small nonzero times, the incidence at two equal points. -/
theorem eventually_diag_ne_zero {Φ : ℝ → H.Surface → H.Surface} (hΦ : IsPush Φ V)
    (hf : ContinuousOn f (closedBall 0 1)) {FR : ℂ → ℂ}
    (hFR : IsGlued (closedBall 0 1) f f (fun φ z => selfIncidence V φ.1 (f z)) FR)
    {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ closedBall 0 1) (h0 : ∀ z ∈ K, FR z ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ G, IsTwoPoint f Φ s G → ∀ z ∈ K, G (z, z) ≠ 0 := by
  have key : ∀ z ∈ K, ∀ᶠ p : ℝ × ℂ in 𝓝 (0, z), p.2 ∈ K → p.1 ≠ 0 →
      ∀ a ∈ points (f p.2), ∀ b ∈ points (f p.2), a ≠ Φ p.1 b := by
    intro z hz
    obtain ⟨φ, hφ, hφz, -⟩ := exists_chart_two (f z) (f z)
    have hne : pushIncidence Φ V φ 0 (f z) ≠ 0 := by
      rw [pushIncidence_zero hΦ]
      exact fun e => h0 z hz ((hFR.eq_zero_iff (φ := ⟨φ, hφ⟩) (hKd hz) ⟨hφz, hφz⟩).2 e)
    have hU := isOpen_setOf_forall_mem_param (d := H.genus)
      (W := {x : ℝ × H.Surface | x.2 ∈ φ.source ∧ Φ x.1 x.2 ∈ φ.source})
      ((φ.open_source.preimage continuous_snd).inter (φ.open_source.preimage hΦ.continuous))
    have hmem : ((0 : ℝ), f z) ∈ {x : ℝ × SymmetricProductSpace H.Surface H.genus |
        ∀ p ∈ points x.2, p ∈ φ.source ∧ Φ x.1 p ∈ φ.source} := fun p hp => by
      simpa [hΦ.apply_zero] using hφz p hp
    have hev := ((continuousOn_pushIncidence hΦ hφ).continuousAt (hU.mem_nhds hmem)
      ).eventually_ne hne |>.and (hU.mem_nhds hmem)
    have ht : Tendsto (fun p : ℝ × ℂ => (p.1, f p.2)) (𝓝[{p | p.2 ∈ K}] (0, z))
        (𝓝 ((0 : ℝ), f z)) :=
      ((continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds).prodMk_nhds ((hf z (hKd hz)
        ).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).mono_left
          nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun p hp => hKd hp⟩))
    filter_upwards [eventually_nhdsWithin_iff.1 (ht.eventually hev)] with p hp hpK hp0 a ha b hb e
    obtain ⟨hne', hdom⟩ := hp hpK
    refine mul_ne_zero (pow_ne_zero H.genus (Complex.ofReal_ne_zero.2 hp0)) hne' ?_
    rw [pushIncidence_mul_pow hΦ, resultant_eq_zero_iff (fun x hx => (hdom x hx).1) fun x hx => ?_]
    · refine ⟨a, ha, ?_⟩
      rw [points_map, Multiset.mem_map]
      exact ⟨b, hb, e.symm⟩
    · rw [points_map, Multiset.mem_map] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact (hdom c hc).2
  filter_upwards [(hK.eventually_forall_of_forall_eventually (P := fun (s : ℝ) (z : ℂ) => z ∈ K →
      s ≠ 0 → ∀ a ∈ points (f z), ∀ b ∈ points (f z), a ≠ Φ s b) key).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0) G hG z hz
  have hn := mem_closedBall_zero_iff.1 (hKd hz)
  exact hG.ne_zero hn hn (hs z hz hz hs0)

variable {A B : Set ℂ} {u u' v v' : ℝ}

/-- **A square without zeros.** -/
theorem cell_square (hG : ContinuousOn G (A ×ˢ B)) (huv : u ≤ u') (hvv : v ≤ v')
    (hA : MapsTo circlePoint (Icc u u') A) (hB : MapsTo circlePoint (Icc v v') B)
    (h0 : ∀ a ∈ Icc u u', ∀ b ∈ Icc v v', G (circlePoint a, circlePoint b) ≠ 0) :
    ∃ h₀ h₁ v₀ v₁, HasArgChange (fun t => G (circlePoint t, circlePoint v)) u u' h₀ ∧
      HasArgChange (fun t => G (circlePoint t, circlePoint v')) u u' h₁ ∧
      HasArgChange (fun t => G (circlePoint u, circlePoint t)) v v' v₀ ∧
      HasArgChange (fun t => G (circlePoint u', circlePoint t)) v v' v₁ ∧
      h₀ + v₁ - v₀ - h₁ = 0 := by
  obtain ⟨M, hM, he⟩ := hasLogOn_of_isCompact_convex
    (f := fun p : ℝ × ℝ => G (circlePoint p.1, circlePoint p.2))
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc u u').prod (convex_Icc v v'))
    (hG.comp ((continuous_circlePoint.comp continuous_fst).prodMk
      (continuous_circlePoint.comp continuous_snd)).continuousOn fun p hp => ⟨hA hp.1, hB hp.2⟩)
    fun p hp => h0 _ hp.1 _ hp.2
  refine ⟨_, _, _, _, argChange_of_log hM he (γ := fun t => (t, v)) (by fun_prop)
      fun t ht => ⟨ht, left_mem_Icc.2 hvv⟩,
    argChange_of_log hM he (γ := fun t => (t, v')) (by fun_prop)
      fun t ht => ⟨ht, right_mem_Icc.2 hvv⟩,
    argChange_of_log hM he (γ := fun t => (u, t)) (by fun_prop)
      fun t ht => ⟨left_mem_Icc.2 huv, ht⟩,
    argChange_of_log hM he (γ := fun t => (u', t)) (by fun_prop)
      fun t ht => ⟨right_mem_Icc.2 huv, ht⟩, ?_⟩
  ring

/-- Without zeros the diagonal of a square changes as two sides do. -/
theorem square_diagonal (hG : ContinuousOn G (A ×ˢ A)) (huv : u ≤ u')
    (hA : MapsTo circlePoint (Icc u u') A)
    (h0 : ∀ a ∈ Icc u u', ∀ b ∈ Icc u u', G (circlePoint a, circlePoint b) ≠ 0) :
    ∃ h w, HasArgChange (fun t => G (circlePoint t, circlePoint u)) u u' h ∧
      HasArgChange (fun t => G (circlePoint u', circlePoint t)) u u' w ∧
      HasArgChange (fun t => G (circlePoint t, circlePoint t)) u u' (h + w) := by
  obtain ⟨M, hM, he⟩ := hasLogOn_of_isCompact_convex
    (f := fun p : ℝ × ℝ => G (circlePoint p.1, circlePoint p.2))
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc u u').prod (convex_Icc u u'))
    (hG.comp ((continuous_circlePoint.comp continuous_fst).prodMk
      (continuous_circlePoint.comp continuous_snd)).continuousOn fun p hp => ⟨hA hp.1, hA hp.2⟩)
    fun p hp => h0 _ hp.1 _ hp.2
  refine ⟨_, _, argChange_of_log hM he (γ := fun t => (t, u)) (by fun_prop)
      fun t ht => ⟨ht, left_mem_Icc.2 huv⟩,
    argChange_of_log hM he (γ := fun t => (u', t)) (by fun_prop)
      fun t ht => ⟨right_mem_Icc.2 huv, ht⟩, ?_⟩
  have hd := argChange_of_log hM he (γ := fun t => (t, t)) (a := u) (b := u') (by fun_prop)
    fun t ht => ⟨ht, ht⟩
  convert hd using 1
  ring

/-- The sector over an arc between two radii. -/
def sector (ρ u u' : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => (p.2 : ℂ) * circlePoint p.1) '' (Icc u u' ×ˢ Icc ρ 1)

/-- **An arc without zeros.** -/
theorem gap_diagonal {ρ : ℝ} (hρ : 0 < ρ ∧ ρ ≤ 1) (hu : -(π / 2) ≤ u) (huv : u ≤ u')
    (hu' : u' ≤ π / 2) (hG : ContinuousOn G (closedBall 0 1 ×ˢ closedBall 0 1))
    (h0 : ∀ z ∈ sector ρ u u', G (z, z) ≠ 0)
    (hsq : ∀ a ∈ Icc u u', ∀ b ∈ Icc u u', G (circlePoint a, circlePoint b) ≠ 0) :
    ∃ (L : ℂ → ℂ) (h w : ℝ), ContinuousOn L (sector ρ u u') ∧
      (∀ z ∈ sector ρ u u', G (z, z) = Complex.exp (L z)) ∧
      HasArgChange (fun t => G (circlePoint t, circlePoint u)) u u' h ∧
      HasArgChange (fun t => G (circlePoint u', circlePoint t)) u u' w ∧
      (L (circlePoint u')).im - (L (circlePoint u)).im = h + w := by
  have hball : ∀ p ∈ Icc u u' ×ˢ Icc ρ 1, (p.2 : ℂ) * circlePoint p.1 ∈ closedBall (0 : ℂ) 1 := by
    intro p hp
    rw [mem_closedBall_zero_iff, norm_mul, norm_circlePoint, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hρ.1.le.trans hp.2.1)]
    exact hp.2.2
  obtain ⟨N, hN, he⟩ := hasLogOn_of_isCompact_convex
    (f := fun p : ℝ × ℝ => G (p.2 * circlePoint p.1, p.2 * circlePoint p.1))
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc u u').prod (convex_Icc ρ 1))
    (hG.comp (((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_circlePoint.comp
      continuous_fst)).prodMk ((Complex.continuous_ofReal.comp continuous_snd).mul
        (continuous_circlePoint.comp continuous_fst))).continuousOn
      fun p hp => ⟨hball p hp, hball p hp⟩) fun p hp => h0 _ (mem_image_of_mem _ hp)
  have hinv : ∀ p ∈ Icc u u' ×ˢ Icc ρ 1,
      ((p.2 : ℂ) * circlePoint p.1).arg = p.1 ∧ ‖(p.2 : ℂ) * circlePoint p.1‖ = p.2 := by
    intro p hp
    have hp2 : 0 < p.2 := hρ.1.trans_le hp.2.1
    refine ⟨?_, by rw [norm_mul, norm_circlePoint, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp2]⟩
    rw [Complex.arg_real_mul _ hp2, circlePoint, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self _).2 ⟨by linarith [hu, hp.1.1, Real.pi_pos],
      by linarith [hu', hp.1.2, Real.pi_pos]⟩
  have hdiag : ContinuousOn (fun z : ℂ => N (z.arg, ‖z‖)) (sector ρ u u') := by
    refine hN.comp (ContinuousOn.prodMk ?_ continuous_norm.continuousOn) ?_
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨ha, hn⟩ := hinv p hp
      refine (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2
        ⟨?_, ?_⟩)).continuousWithinAt
      · rw [ha]
        linarith [hu', hp.1.2, Real.pi_pos]
      · exact norm_ne_zero_iff.1 (hn.trans_ne (hρ.1.trans_le hp.2.1).ne')
    · rintro _ ⟨p, hp, rfl⟩
      show (((p.2 : ℂ) * circlePoint p.1).arg, ‖(p.2 : ℂ) * circlePoint p.1‖) ∈ _
      rw [(hinv p hp).1, (hinv p hp).2]
      exact hp
  have heq : ∀ z ∈ sector ρ u u', G (z, z) = Complex.exp (N (z.arg, ‖z‖)) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [(hinv p hp).1, (hinv p hp).2]
    exact he p hp
  have hmem : MapsTo circlePoint (Icc u u') (sector ρ u u') := fun t ht =>
    ⟨(t, 1), ⟨ht, right_mem_Icc.2 hρ.2⟩, by simp⟩
  obtain ⟨h, w, hh, hw, hd⟩ := square_diagonal hG huv
    (fun t _ => by simp [norm_circlePoint]) hsq
  exact ⟨_, h, w, hdiag, heq, hh, hw, ((argChange_of_log (F := fun z => G (z, z)) hdiag heq
    (γ := circlePoint) continuous_circlePoint.continuousOn hmem).unique huv hd)⟩

variable {T R δ : ℝ} {P : Fin H.genus → ℂ → H.Surface} {C : Finset (Fin H.genus)}
  {ch : Fin H.genus → Fin (4 * k) × Fin (4 * k)} {g : Fin H.genus → ℂ → ℂ} {s a b : ℝ}

/-- The differences of the sheets through the puncture at two heights. -/
def sheetProduct (H : AnalyticBorderedDiagram Z) (φ : ℂ → ℝ) (s T T' : ℝ)
    (P Q : Fin H.genus → ℂ → H.Surface) (C C' : Finset (Fin H.genus)) (x : ℂ × ℂ) : ℂ :=
  ∏ p ∈ C ×ˢ C', (sheetValue H T P p.1 x.1 -
    spun φ s (sheetValue H T' Q p.2 x.2))

open Classical in
/-- **The arc round a height.** -/
theorem level_diagonal (h : IsLevel H f T R P C ch g) {φ : ℂ → ℝ} (hφ : IsEndProfile H φ) {r : ℝ}
    (hr : r ≤ R) (hdom : IsDominated H φ C ch g r s) (hsm : IsSmallShift H.angle s)
    (hA : ∀ p q, Apart (H.angle p) (H.angle q + s * endSign Z q))
    (hδ : ∀ z ∈ levelDisc T δ, z ∈ closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I} ∧
      levelCoord T z ∈ halfDisc r)
    {U : ℂ × ℂ → ℂ} (hU : ContinuousOn U (levelDisc T δ ×ˢ levelDisc T δ))
    (hfac : ∀ z ∈ levelDisc T δ, ∀ z' ∈ levelDisc T δ,
      G (z, z') = U (z, z') * sheetProduct H φ s T T P P C C (z, z'))
    (hU0 : ∀ z ∈ levelDisc T δ, ∀ z' ∈ levelDisc T δ, ‖z‖ = 1 → ‖z'‖ = 1 → U (z, z') ≠ 0)
    (hUd : ∀ z ∈ levelDisc T δ, U (z, z) ≠ 0)
    (ha : a ∈ Ioo (-(π / 2)) (edgeAngle T)) (hb : b ∈ Ioo (edgeAngle T) (π / 2))
    (hab : MapsTo circlePoint (Icc a b) (levelDisc T δ)) :
    ∃ (L : ℂ → ℂ) (h₀ v₁ : ℝ),
      ContinuousOn L (levelDisc T δ \ {circlePoint (edgeAngle T)}) ∧
      (∀ z ∈ levelDisc T δ \ {circlePoint (edgeAngle T)}, G (z, z) = Complex.exp (L z)) ∧
      HasArgChange (fun t => G (circlePoint t, circlePoint a)) a b h₀ ∧
      HasArgChange (fun t => G (circlePoint b, circlePoint t)) a b v₁ ∧
      (L (circlePoint b)).im - (L (circlePoint a)).im = h₀ + v₁ +
        π * (∑ i ∈ C, ∑ j ∈ C,
          levelDefect H.angle (endSign Z) (Narrower H.angle (ch i) (ch j)) (ch i) (ch j) s :
            ℤ) := by
  have hle : a ≤ b := ha.2.le.trans hb.1.le
  have hI : ∀ θ ∈ Icc a b, θ ∈ Ioo (-(π / 2)) (π / 2) := fun θ hθ =>
    ⟨ha.1.trans_le hθ.1, hθ.2.trans_lt hb.2⟩
  have hab' : ∀ θ ∈ Icc a b, levelCoord T (circlePoint θ) ∈ halfDisc R := fun θ hθ =>
    ⟨ball_subset_ball hr (hδ _ (hab hθ)).2.1, (hδ _ (hab hθ)).2.2⟩
  set K := levelDisc T δ \ {circlePoint (edgeAngle T)}
  have hK : ∀ z ∈ K, z ∈ closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I} ∧
      levelCoord T z ∈ halfDisc r \ {0} := fun z hz =>
    ⟨(hδ z hz.1).1, (hδ z hz.1).2, fun e => hz.2 (levelCoord_eq_zero (hδ z hz.1).1 e)⟩
  have hnot : ∀ θ ∈ Icc a b, θ ≠ edgeAngle T → circlePoint θ ∈ K := fun θ hθ hne => by
    refine ⟨hab hθ, fun e => hne ?_⟩
    obtain ⟨t', rfl⟩ := exists_edgeAngle_eq (hI θ hθ)
    have := congrArg (levelCoord T) (show circlePoint (edgeAngle t') = _ from e)
    rw [levelCoord_circlePoint, levelCoord_circlePoint, sub_self, Complex.ofReal_inj,
      sub_eq_zero] at this
    rw [this]
  have haK := hnot a (left_mem_Icc.2 hle) ha.2.ne
  have hbK := hnot b (right_mem_Icc.2 hle) hb.1.ne'
  have hpair := fun (p : Fin H.genus × Fin H.genus) (hp : p ∈ C ×ˢ C) =>
    h.diagonal hφ (Finset.mem_product.1 hp).1 (Finset.mem_product.1 hp).2 hr hdom hsm hA ha hb
      hab' hK
      haK hbK
  choose! Lp hp vp hLp hep hhp hvp hdp using hpair
  obtain ⟨LU, hLU, heU⟩ := hasLogOn_of_isCompact_convex (f := fun z => U (z, z))
    ((isCompact_closedBall _ δ).inter_right isClosed_closedBall)
    ((convex_closedBall _ δ).inter (convex_closedBall (0 : ℂ) 1))
    (hU.comp (continuous_id.prodMk continuous_id).continuousOn fun z hz => ⟨hz, hz⟩) hUd
  obtain ⟨hu, wu, hhu, hwu, hdu⟩ := square_diagonal hU hle hab fun x hx y hy =>
    hU0 _ (hab hx) _ (hab hy) (norm_circlePoint x) (norm_circlePoint y)
  have edu := (argChange_of_log (F := fun z => U (z, z)) hLU heU (γ := circlePoint)
    continuous_circlePoint.continuousOn hab).unique hle hdu
  refine ⟨fun z => LU z + ∑ p ∈ C ×ˢ C, Lp p z, hu + ∑ p ∈ C ×ˢ C, hp p,
    wu + ∑ p ∈ C ×ˢ C, vp p, (hLU.mono sdiff_subset).add (continuousOn_finsetSum _ hLp),
    fun z hz => ?_, ?_, ?_, ?_⟩
  · rw [hfac z hz.1 z hz.1, Complex.exp_add, Complex.exp_sum, ← heU z hz.1]
    congr 1
    exact Finset.prod_congr rfl fun p hp' => hep p hp' z hz
  · exact (hhu.mul (argChange_prod _ hhp)).congr fun t ht =>
      hfac _ (hab ht) _ (hab (left_mem_Icc.2 hle))
  · exact (hwu.mul (argChange_prod _ hvp)).congr fun t ht =>
      hfac _ (hab (right_mem_Icc.2 hle)) _ (hab ht)
  · simp only [Complex.add_im, Complex.im_sum]
    have hsum : ∑ p ∈ C ×ˢ C, ((Lp p (circlePoint b)).im - (Lp p (circlePoint a)).im) =
        ∑ p ∈ C ×ˢ C, (hp p + vp p + π *
          levelDefect H.angle (endSign Z) (Narrower H.angle (ch p.1) (ch p.2)) (ch p.1) (ch p.2)
            s) :=
      Finset.sum_congr rfl hdp
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    rw [← Finset.sum_product' (s := C) (t := C)]
    push_cast
    linarith

variable {T' R' δ' : ℝ} {Q : Fin H.genus → ℂ → H.Surface} {C' : Finset (Fin H.genus)}
  {ch' : Fin H.genus → Fin (4 * k) × Fin (4 * k)} {g' : Fin H.genus → ℂ → ℂ} {a' b' : ℝ}

/-- **The square of two heights.** -/
theorem level_square (h : IsLevel H f T R P C ch g) (h' : IsLevel H f T' R' Q C' ch' g')
    {φ : ℂ → ℝ} (hφ : IsEndProfile H φ)
    (hA : ∀ p q, Apart (H.angle p) (H.angle q + s * endSign Z q))
    {U : ℂ × ℂ → ℂ} (hU : ContinuousOn U (levelDisc T δ ×ˢ levelDisc T' δ'))
    (hfac : ∀ z ∈ levelDisc T δ, ∀ z' ∈ levelDisc T' δ',
      G (z, z') = U (z, z') * sheetProduct H φ s T T' P Q C C' (z, z'))
    (hU0 : ∀ z ∈ levelDisc T δ, ∀ z' ∈ levelDisc T' δ', ‖z‖ = 1 → ‖z'‖ = 1 → U (z, z') ≠ 0)
    (ha : a ∈ Ioo (-(π / 2)) (edgeAngle T)) (hb : b ∈ Ioo (edgeAngle T) (π / 2))
    (hab : MapsTo circlePoint (Icc a b) (levelDisc T δ))
    (habR : ∀ θ ∈ Icc a b, levelCoord T (circlePoint θ) ∈ halfDisc R)
    (ha' : a' ∈ Ioo (-(π / 2)) (edgeAngle T')) (hb' : b' ∈ Ioo (edgeAngle T') (π / 2))
    (hab' : MapsTo circlePoint (Icc a' b') (levelDisc T' δ'))
    (habR' : ∀ θ ∈ Icc a' b', levelCoord T' (circlePoint θ) ∈ halfDisc R') :
    ∃ h₀ h₁ v₀ v₁, HasArgChange (fun t => G (circlePoint t, circlePoint a')) a b h₀ ∧
      HasArgChange (fun t => G (circlePoint t, circlePoint b')) a b h₁ ∧
      HasArgChange (fun t => G (circlePoint a, circlePoint t)) a' b' v₀ ∧
      HasArgChange (fun t => G (circlePoint b, circlePoint t)) a' b' v₁ ∧
      h₀ + v₁ - v₀ - h₁ =
        π * (∑ i ∈ C, ∑ j ∈ C', squareDefect H.angle (endSign Z) (ch i) (ch' j) s : ℤ) := by
  have hle : a ≤ b := ha.2.le.trans hb.1.le
  have hle' : a' ≤ b' := ha'.2.le.trans hb'.1.le
  have hpair := fun (p : Fin H.genus × Fin H.genus) (hp : p ∈ C ×ˢ C') =>
    (h.isRayPath (Finset.mem_product.1 hp).1 ha hb habR).square
      ((h'.isRayPath (Finset.mem_product.1 hp).2 ha' hb' habR').spun hφ s)
      (hA _ _) (hA _ _) (hA _ _) (hA _ _)
  choose! p₀ p₁ q₀ q₁ hp₀ hp₁ hq₀ hq₁ hsum using hpair
  obtain ⟨u₀, u₁, w₀, w₁, hu₀, hu₁, hw₀, hw₁, hu⟩ := cell_square hU hle hle' hab hab'
    fun x hx y hy => hU0 _ (hab hx) _ (hab' hy) (norm_circlePoint x) (norm_circlePoint y)
  refine ⟨u₀ + ∑ p ∈ C ×ˢ C', p₀ p, u₁ + ∑ p ∈ C ×ˢ C', p₁ p, w₀ + ∑ p ∈ C ×ˢ C', q₀ p,
    w₁ + ∑ p ∈ C ×ˢ C', q₁ p, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hu₀.mul (argChange_prod _ hp₀)).congr fun t ht =>
      hfac _ (hab ht) _ (hab' (left_mem_Icc.2 hle'))
  · exact (hu₁.mul (argChange_prod _ hp₁)).congr fun t ht =>
      hfac _ (hab ht) _ (hab' (right_mem_Icc.2 hle'))
  · exact (hw₀.mul (argChange_prod _ hq₀)).congr fun t ht =>
      hfac _ (hab (left_mem_Icc.2 hle)) _ (hab' ht)
  · exact (hw₁.mul (argChange_prod _ hq₁)).congr fun t ht =>
      hfac _ (hab (right_mem_Icc.2 hle)) _ (hab' ht)
  · have hs := Finset.sum_congr rfl hsum
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
    rw [← Finset.sum_product' (s := C) (t := C')]
    simp only [squareDefect]
    push_cast
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith

end BorderedFloer.Strips.Adjunction
