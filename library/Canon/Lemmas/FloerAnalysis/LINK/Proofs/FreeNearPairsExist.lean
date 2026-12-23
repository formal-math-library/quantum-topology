/-
Discs of small free pairs become near pairs.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeCrossingTimes
import Canon.Lemmas.FloerAnalysis.LINK.FreeQuadrant
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeConfinement

/-!
# Discs of small free pairs are near pairs

Translated by the times of the windows and read on the closed quadrant, the discs of a subsequence
are eventually near pairs at the crossings of a translate of the limit with its functions, for
every small radius.

## Main results

* `FloerAnalysis.Link.IsFreeLimit.eventually_isNearPairs`: near a limit.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Link

/-- A translated disc read on the quadrant, off the origin. -/
theorem diskExtension_translate_quadrantDisc {X : Type*} [TopologicalSpace X]
    (u : C(closedBall (0 : ℂ) 1, X)) (σ : ℝ) {z : ℂ} (hz : z ∈ closedQuadrant) (h0 : z ≠ 0) :
    diskExtension (FloerAnalysis.translate σ u) (quadrantDisc z) =
      stripForm u ((stripTime z).1, (stripTime z).2 + σ) := by
  rw [diskExtension_quadrantDisc_eq _ hz h0,
    Continuation.stripForm_translate σ u (quadrantTime_stripTime hz h0).1]

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η : ℝ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {x y : P.D.Generator} {a b : Bool}
  {f : P.D.Surface → ℤ} {v : Fin 3 → ℤ} {N : ℕ}

open Classical

/-- At the origin a translated disc has one point inside `t ^ 6`, and that inside `t ^ 26`. -/
theorem FreeNeckDisc.inner_origin {t : ℝ} (D : FreeNeckDisc S τ η O O' x y a b f v N t) (σ : ℝ) :
    (points (diskExtension (FloerAnalysis.translate σ D.disc) (quadrantDisc 0))).countP
        (· ∈ coordDisc S.coord (t ^ 6)) = 1 ∧
      ∀ e ∈ points (diskExtension (FloerAnalysis.translate σ D.disc) (quadrantDisc 0)),
        e ∈ coordDisc S.coord (t ^ 6) → ‖S.coord.coord 0 e‖ ≤ t ^ 26 := by
  have hpos := D.isModel.pos
  have ht1 : t < 1 := D.isModel.lt_half.trans (by norm_num)
  rw [(diskExtension_quadrantDisc_mem (translate_mem_moduliSpace D.mem_moduliSpace σ).2.1).2.2,
    coe_freeGenerators']
  set e₀ := freePoint S.coord (t ^ 40) (thetaSign a) with he₀
  have hn : ‖((t ^ 40 : ℝ) : ℂ) * (thetaSign a : ℂ)‖ = t ^ 40 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hpos.le _)]
    cases a <;> simp [thetaSign]
  obtain ⟨hs, hc⟩ := coord_freePoint (c := S.coord) (l := t ^ 40) (e := (thetaSign a : ℂ)) (by
    rw [S.target, mem_ball_zero_iff, hn]
    exact (pow_le_one₀ hpos.le ht1.le).trans_lt (by norm_num))
  have hpts : points (appendPoint ((x : SymmetricProductSpace P.D.Surface P.D.d), e₀)) =
      e₀ ::ₘ points x.1 := points_appendPoint _
  rw [hpts]
  refine ⟨?_, fun e he hed => ?_⟩
  · have hd6 : e₀ ∈ coordDisc S.coord (t ^ 6) := ⟨hs, by
      rw [mem_preimage, mem_ball_zero_iff, hc, hn]
      exact pow_lt_pow_right_of_lt_one₀ hpos ht1 (by norm_num)⟩
    rw [Multiset.countP_cons_of_pos _ hd6, Multiset.countP_eq_zero.2 fun e he hed =>
      S.notMem_source_of_generator x he hed.1]
  · rcases Multiset.mem_cons.1 he with rfl | he
    · rw [hc, hn]
      exact pow_le_pow_of_le_one hpos.le ht1.le (by norm_num)
    · exact absurd hed.1 (S.notMem_source_of_generator x he)

/-- **Near a limit.**  For the crossings `p` on the quadrant and the functions `g` of a translate
of the limit, the discs translated by the times of the windows and as much are eventually near
pairs there, for every small radius. -/
theorem IsFreeLimit.eventually_isNearPairs {t : ℕ → ℝ}
    {D : ∀ n, FreeNeckDisc S τ η O O' x y a b f v N (t n)} {Z : ℕ → Fin (5 * N) → ℝ × ℝ}
    {δ c : ℕ → ℝ} {B : Set (ℝ × ℝ)}
    {φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
    (hL : IsFreeLimit D Z δ c B φ u) (hτ : τ ∈ Ioc (0 : ℝ) 1) (hO : IsOpen O)
    (hSO : ∀ ξ ∈ S.crossings, ξ ∈ O)
    (hO' : ∀ x ∈ O', (points x).countP (· ∈ coordDisc S.coord 3) = 1) (σ : ℝ) {m : ℕ}
    {p : Fin m → ℂ} {g : Fin m → ℂ → ℂ} (hpq : ∀ i, p i ∈ quadrant)
    (hiff : ∀ z ∈ closedQuadrant, S.coord.point 0 ∈
      points (diskExtension (FloerAnalysis.translate σ u) (quadrantDisc z)) ↔ ∃ i, p i = z)
    (hg : ∀ i, ∀ᶠ z in 𝓝 (p i), ∃ e,
      (points (diskExtension (FloerAnalysis.translate σ u) (quadrantDisc z))).filter
          (· ∈ coordDisc S.coord 3) = {e} ∧ S.coord.coord 0 e = g i z) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ r > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      IsNearPairs S O (t n)
        (fun z => diskExtension (FloerAnalysis.translate (c n + σ) (D n).disc) (quadrantDisc z))
        p g ρ r ε := by
  have hcq : ∀ i, p i ∈ closedQuadrant := fun i => ⟨(hpq i).1.le, (hpq i).2.le⟩
  have h0 : ∀ i, p i ≠ 0 := fun i h => by simpa [h, quadrant] using hpq i
  -- the time of the limit of a point
  set T : ℂ → ℝ × ℝ := fun z => ((stripTime z).1, (stripTime z).2 + σ) with hT
  set back : ℝ × ℝ → ℂ := fun w => quadrantTime (w.1, w.2 - σ) with hback
  have hTback : ∀ z ∈ closedQuadrant, z ≠ 0 → back (T z) = z := fun z hz hz0 => by
    simp only [hback, hT, add_sub_cancel_right, Prod.mk.eta]
    exact (quadrantTime_stripTime hz hz0).2
  have hu : ∀ z ∈ closedQuadrant, z ≠ 0 →
      diskExtension (FloerAnalysis.translate σ u) (quadrantDisc z) = stripForm u (T z) :=
    fun z hz hz0 => diskExtension_translate_quadrantDisc u σ hz hz0
  have hint : interior strip = Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    rw [strip, interior_prod_eq, interior_Icc, interior_univ]
  set q : Fin m → ℝ × ℝ := fun i => T (p i) with hq
  have hqc : ∀ i, q i ∈ crossingSet S u := fun i =>
    ⟨⟨(hint ▸ stripTime_mem_interior (hpq i)).1, mem_univ _⟩, by
      rw [← hu _ (hcq i) (h0 i)]
      exact (hiff _ (hcq i)).2 ⟨i, rfl⟩⟩
  have hqs : ∀ w ∈ crossingSet S u, ∃ i, q i = w := fun w hw => by
    have hws : (w.1, w.2 - σ) ∈ strip := ⟨Ioo_subset_Icc_self hw.1.1, mem_univ _⟩
    obtain ⟨hm', hne⟩ := quadrantTime_mem hws
    have hTw : T (back w) = w := by
      simp only [hT, hback, stripTime_quadrantTime hws, sub_add_cancel, Prod.mk.eta]
    obtain ⟨i, hi⟩ := (hiff _ hm').1 (by rw [hu _ hm' hne, hTw]; exact hw.2)
    exact ⟨i, by show T (p i) = w; rw [hi]; exact hTw⟩
  choose ρs hρs using fun i => ((hL.eventually_near_crossing hτ hO hSO hO' (hqc i)).and
    (self_mem_nhdsWithin : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ)).exists
  have hG : ∀ i, {z | z ∈ quadrant ∧ T z ∈ closedBall (q i) (ρs i) ∧ ∃ e,
      (points (diskExtension (FloerAnalysis.translate σ u) (quadrantDisc z))).filter
          (· ∈ coordDisc S.coord 3) = {e} ∧ S.coord.coord 0 e = g i z} ∈ 𝓝 (p i) := fun i => by
    have hQn := ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds (hpq i)
    refine inter_mem hQn (inter_mem ?_ (hg i))
    have hs : ContinuousAt stripTime (p i) :=
      (continuousOn_stripTime.mono fun z (hz : z ∈ quadrant) => ⟨⟨hz.1.le, hz.2.le⟩, fun h => by
        simp [mem_singleton_iff.1 h, quadrant] at hz⟩).continuousAt hQn
    exact (hs.fst.prodMk (hs.snd.add continuousAt_const)) (closedBall_mem_nhds _ (hρs i).2)
  filter_upwards [eventually_all.2 fun i =>
    eventually_nhdsWithin_of_eventually_nhds (_root_.eventually_closedBall_subset (hG i))]
    with ρ hρ r hr ε hε
  have hev : ∀ᶠ r' : ℝ in 𝓝[>] 0, ∀ i, closedBall (q i) r' ⊆ back ⁻¹' ball (p i) r :=
    eventually_all.2 fun i => eventually_nhdsWithin_of_eventually_nhds
      (_root_.eventually_closedBall_subset ((continuous_quadrantTime.comp (continuous_fst.prodMk
        (continuous_snd.sub continuous_const))).continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by
            show back (T (p i)) ∈ ball (p i) r
            rw [hTback _ (hcq i) (h0 i)]
            exact mem_ball_self hr))))
  obtain ⟨r', hr', hr'0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hfar : ∀ z ∈ closedQuadrant, z ≠ 0 → ∀ i, r ≤ dist z (p i) →
      r' ≤ dist (T z) (q i) := fun z hz hz0 i hd => by
    refine le_of_not_gt fun h => ?_
    have := hr' i (mem_closedBall.2 h.le)
    rw [mem_preimage, hTback z hz hz0, mem_ball] at this
    linarith
  filter_upwards [hL.eventually_off_crossings hτ hO' hr'0,
    eventually_all.2 fun i => (hρs i).1.2 r' hr'0 ε hε] with n hoff hnear
  set V : ℂ → SymmetricProductSpace P.D.Surface (P.D.d + 1) := fun z =>
    diskExtension (FloerAnalysis.translate (c n + σ) (D n).disc) (quadrantDisc z) with hV
  have hval : ∀ z ∈ closedQuadrant, z ≠ 0 →
      V z = stripForm (D n).disc ((T z).1, (T z).2 + c n) := fun z hz hz0 => by
    rw [hV]
    simp only [hT]
    rw [diskExtension_translate_quadrantDisc _ _ hz hz0, add_assoc, add_comm σ]
  have hone : ∀ z ∈ closedQuadrant \ ⋃ i, ball (p i) r,
      (points (V z)).countP (· ∈ coordDisc S.coord (t n ^ 6)) = 1 ∧
        ∀ e ∈ points (V z), e ∈ coordDisc S.coord (t n ^ 6) →
          ‖S.coord.coord 0 e‖ ≤ t n ^ 26 := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0]
      exact (D n).inner_origin _
    rw [hval z hz.1 hz0]
    refine hoff _ ⟨(quadrantTime_stripTime hz.1 hz0).1.1, mem_univ _⟩ fun z' hz' => ?_
    obtain ⟨i, rfl⟩ := hqs z' hz'
    rw [add_sub_cancel_right]
    exact hfar z hz.1 hz0 i (le_of_not_gt fun h => hz.2 (mem_iUnion.2 ⟨i, mem_ball.2 h⟩))
  have hball : ∀ i, ∀ z ∈ closedBall (p i) ρ, z ∈ closedQuadrant ∧ z ≠ 0 ∧
      T z ∈ closedBall (q i) (ρs i) := fun i z hz => by
    obtain ⟨hzq, hzs, -⟩ := hρ i hz
    exact ⟨⟨hzq.1.le, hzq.2.le⟩, fun h => by simp [h, quadrant] at hzq, hzs⟩
  refine ⟨fun z hz => (hone z hz).1, fun z hz => (hone z hz).2, fun i z hz => ?_,
    fun i z hz => ?_, fun i z hz => ?_, fun i z hd hz e he hed hed6 => ?_⟩
  · obtain ⟨hzc, hz0, hzs⟩ := hball i z hz
    change (points (V z)).countP (· ∈ coordDisc S.coord 1) = 2
    rw [hval z hzc hz0]
    exact (hnear i _ hzs).1
  · obtain ⟨hzc, hz0, hzs⟩ := hball i z hz
    change ∀ e ∈ points (V z), _
    rw [hval z hzc hz0]
    exact (hnear i _ hzs).2.1
  · obtain ⟨hzc, hz0, hzs⟩ := hball i z hz
    intro w hw
    refine (hnear i _ hzs).2.2.1 w ?_
    rw [← hval z hzc hz0]
    exact hw
  · obtain ⟨hzc, hz0, hzs⟩ := hball i z hz
    change e ∈ points (V z) at he
    rw [hval z hzc hz0] at he
    obtain ⟨-, -, e', hfe, hge⟩ := hρ i hz
    have he' := Multiset.mem_filter.1 (hfe.symm ▸ Multiset.mem_singleton_self e')
    rw [hu z hzc hz0] at he'
    rw [← hge]
    exact (hnear i _ hzs).2.2.2 (hfar z hzc hz0 i hd) e he hed hed6 e' he'.1 he'.2

end FloerAnalysis.Link

end
