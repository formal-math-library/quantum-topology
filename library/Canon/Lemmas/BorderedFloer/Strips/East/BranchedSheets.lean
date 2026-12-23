/-
The entries of a limit over a half disc into the centre of which one branch value runs.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSequence
import Canon.Lemmas.BorderedFloer.Strips.East.LimitSheets
import Canon.Lemmas.SymmetricProduct.OrderingLimit

/-!
# The entries of a limit of branched sheets

Let late curves consist over a half disc of sheets and of one double sheet whose two branches,
read at the puncture, converge.  Along a subsequence the sheets converge jointly up to the centre,
and off it their limits and those of the two branches make up the tuples of the limit.

## Main results

* `BorderedFloer.Strips.East.exists_branched_entries`: the entries.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer SectorPuncture FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A sequence in a compact set of the domain of a chart converges where its readings do. -/
theorem tendsto_symm_of_tendsto {S : Type*} [TopologicalSpace S] {φ : OpenPartialHomeomorph S ℂ}
    {C : Set S} (hC : IsCompact C) (hCs : C ⊆ φ.source) {ι : Type*} {l : Filter ι} [l.NeBot]
    {x : ι → S} (hx : ∀ᶠ i in l, x i ∈ C) {L : ℂ} (h : Tendsto (fun i => φ (x i)) l (𝓝 L)) :
    L ∈ φ.target ∧ φ.symm L ∈ C ∧ Tendsto x l (𝓝 (φ.symm L)) := by
  obtain ⟨a, haC, rfl⟩ := ((hC.image_of_continuousOn (φ.continuousOn.mono hCs)).isClosed
    ).mem_of_tendsto h (hx.mono fun i hi => mem_image_of_mem φ hi)
  rw [φ.left_inv (hCs haC)]
  refine ⟨φ.map_source (hCs haC), haC, ?_⟩
  have := ((φ.continuousAt_symm (φ.map_source (hCs haC))).tendsto.comp h)
  rw [φ.left_inv (hCs haC)] at this
  exact this.congr' (hx.mono fun i hi => φ.left_inv (hCs hi))

variable {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (X n)] {J : H.StructureFamily}
  {x y : ℕ → H.Generator} {ρs : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : ∀ n, Set (X n)} {u : ∀ n, X n → H.Surface} {v : ∀ n, X n → ℂ}

/-- **The entries.** -/
theorem exists_branched_entries {M : ℕ}
    {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}
    (h : IsLimitMap H J M w W B)
    (hc : ∀ n, IsSimpleCurve H J (x n) (y n) (ρs n) (Pm n) (Pp n) (E n) (u n) (v n))
    (hT : ∀ n, IsTautological H (Pm n) (Pp n) (u n) (v n) (w n)) {t R r : ℝ}
    (hR : R ≤ 1) (hr : 0 < r) (hrR : 6 * r ≤ R) {p q : ℕ → ℝ} {τ : ∀ n, ℂ → X n}
    {σ : ∀ n, Fin (H.genus - 2) → ℂ → X n} (hpq : ∀ n, p n < r ∧ q n < r)
    (hp : Tendsto p atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    (hτ : ∀ n, IsDoubleSheet (Pm n) (Pp n) (v n) t R (p n) (q n) (τ n))
    (hσ : ∀ n i, IsSheet (Pm n) (Pp n) (v n) t R (σ n i))
    (hinj : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => σ n i ζ)
    (hsep : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ z ∈ doubleDomain (p n) (q n) R,
      ∀ i, σ n i ζ ≠ τ n z)
    (hall : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ a, a ∉ Pm n ∪ Pp n →
      v n a = eastPoint t ζ → (∃ z ∈ doubleDomain (p n) (q n) R,
        doubleCover (p n) (q n) z = ζ ∧ τ n z = a) ∨ ∃ i, σ n i ζ = a)
    {C : Set H.Surface} (hC : IsClosed C) (hCs : C ⊆ H.endChart.source)
    (hnear : ∀ n, ∀ z ∈ annulus (p n * q n / (2 * r)) (2 * r) ∩ {z : ℂ | 0 ≤ z.im},
      u n (τ n z) ∈ C)
    (e : Fin (H.genus - 2) ⊕ Fin 2 ≃ Fin H.genus) {F₁ F₂ : ℂ → ℂ}
    (hF₁ : ContinuousOn F₁ (annulus 0 r ∩ {z | 0 ≤ z.im}))
    (hF₂ : ContinuousOn F₂ (annulus 0 r ∩ {z | 0 ≤ z.im}))
    (hlim : ∀ z ∈ annulus 0 r ∩ {z : ℂ | 0 ≤ z.im},
      Tendsto (fun n => H.endChart (u n (τ n z))) atTop (𝓝 (F₁ z)) ∧
        Tendsto (fun n => H.endChart (u n (τ n (-((p n * q n : ℝ) : ℂ) / z)))) atTop
          (𝓝 (F₂ z))) :
    ∃ (φ : ℕ → ℕ) (T : ℂ → Fin (H.genus - 2) → H.Surface) (U₁ U₂ : ℂ → H.Surface),
      StrictMono φ ∧ ContinuousOn T (ball (0 : ℂ) r ∩ {z | 0 ≤ z.im}) ∧
      (∀ i, ∀ ζ ∈ ball (0 : ℂ) r ∩ {ζ : ℂ | 0 ≤ ζ.im}, Tendsto
        (fun a : ℕ × ℂ => u (φ a.1) (σ (φ a.1) i a.2))
        (atTop ×ˢ 𝓝[ball (0 : ℂ) r ∩ {ζ | 0 ≤ ζ.im}] ζ) (𝓝 (T ζ i))) ∧
      ContinuousOn U₁ (annulus 0 r ∩ {z | 0 ≤ z.im}) ∧
      ContinuousOn U₂ (annulus 0 r ∩ {z | 0 ≤ z.im}) ∧
      ∀ z ∈ annulus 0 r ∩ {z : ℂ | 0 ≤ z.im}, (U₁ z ∈ C ∧ H.endChart (U₁ z) = F₁ z) ∧
        (U₂ z ∈ C ∧ H.endChart (U₂ z) = F₂ z) ∧
        SymmetricProductSpace.mk (fun i => Sum.elim (T z) ![U₁ z, U₂ z] (e.symm i)) =
          W ((eastPoint t z).re, (eastPoint t z).im) := by
  classical
  set D : Set ℂ := ball (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  set D' : Set ℂ := annulus 0 r ∩ {z | 0 ≤ z.im}
  have hD'D : ∀ z ∈ D', z ∈ D ∧ z ≠ 0 := fun z hz =>
    ⟨⟨mem_ball_zero_iff.2 hz.1.2, hz.2⟩, norm_pos_iff.1 hz.1.1⟩
  have hre : ∀ ζ ∈ D, (eastPoint t ζ).re ∈ Icc (0 : ℝ) 1 := fun ζ hζ =>
    eastPoint_mem_strip t (by linarith [mem_ball_zero_iff.1 hζ.1]) hζ.2
  have hDR : D ⊆ ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im} :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  -- the sheets converge
  obtain ⟨N, eN, -, hemb, -⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := H.Surface)
  let : MetricSpace H.Surface := (hemb.isEmbedding).comapMetricSpace eN
  have hDc : Convex ℝ D := (convex_ball _ _).inter (convex_halfSpace_im_ge 0)
  have : LocallyPathConnectedSpace D := hDc.locallyPathConnectedSpace
  obtain ⟨φ, T₀, hφ, hT₀, -, hjoint⟩ := SymmetricProductSpace.exists_subseq_tendsto_of_points
    (T := fun n (ζ : D) i => u n (σ n i ζ))
    (fun n => continuous_pi fun i =>
      (hc n).continuous.1.comp ((hσ n i).continuousOn.mono hDR).domRestrict)
    (F := fun ζ : D => {a | a ∈ SymmetricProductSpace.points
      (W ((eastPoint t ζ).re, (eastPoint t ζ).im))})
    (fun ζ => Multiset.finite_toSet _) fun ζ O hO hsub => by
      have h1 : Tendsto (fun a : ℕ × D => (a.1, eastPoint t a.2)) (atTop ×ˢ 𝓝 ζ)
          (atTop ×ˢ 𝓝[{z | z.re ∈ Icc (0 : ℝ) 1}] (eastPoint t ζ)) :=
        tendsto_fst.prodMk ((tendsto_nhdsWithin_iff.2 ⟨((continuous_eastPoint t).comp
          continuous_subtype_val).tendsto ζ, Eventually.of_forall fun a : D => hre a a.2⟩).comp
            tendsto_snd)
      refine (((h.tendsto_atPoint (hre ζ ζ.2)).comp h1).eventually
        ((SymmetricProductSpace.isOpen_setOf_forall_mem hO).mem_nhds fun a ha => hsub ha)).mono
        fun a ha i => ha _ ?_
      obtain ⟨w', hw', hpts, -⟩ := (hc a.1).exists_isTautological
      obtain rfl := (hT a.1).unique hw'
      show _ ∈ SymmetricProductSpace.points (atPoint H (w a.1) (eastPoint t a.2))
      rw [atPoint, hpts _ (hre a.2 a.2.2) _, Complex.re_add_im]
      exact ⟨_, ((hσ a.1 i).lifts _ (hDR a.2.2)).1, ((hσ a.1 i).lifts _ (hDR a.2.2)).2, rfl⟩
  have : Nonempty D := ⟨⟨0, mem_ball_self hr, le_refl (0 : ℝ)⟩⟩
  set T : ℂ → Fin (H.genus - 2) → H.Surface :=
    fun ζ => T₀ (if hζ : ζ ∈ D then ⟨ζ, hζ⟩ else Classical.arbitrary D) with hTdef
  have hTc : ContinuousOn T D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hT₀.congr fun ζ => by
      simp only [hTdef, Set.domRestrict_apply, dif_pos ζ.2, Subtype.coe_eta]
  have hTlim : ∀ i, ∀ ζ ∈ D, Tendsto (fun a : ℕ × ℂ => u (φ a.1) (σ (φ a.1) i a.2))
      (atTop ×ˢ 𝓝[D] ζ) (𝓝 (T ζ i)) := fun i ζ hζ => by
    rw [← map_nhds_subtype_val ⟨ζ, hζ⟩, ← Filter.map_id (f := (atTop : Filter ℕ)),
      Filter.prod_map_map_eq, tendsto_map'_iff]
    simp only [hTdef, dif_pos hζ]
    exact tendsto_pi_nhds.1 (hjoint ⟨ζ, hζ⟩) i
  -- the parameters
  have hpq0 : Tendsto (fun n => p n * q n) atTop (𝓝 0) := by simpa using hp.mul hq
  have hann : ∀ z ∈ D', ∀ᶠ n in atTop,
      z ∈ annulus (p n * q n / (2 * r)) (2 * r) ∩ {z : ℂ | 0 ≤ z.im} ∧
      -((p n * q n : ℝ) : ℂ) / z ∈ annulus (p n * q n / (2 * r)) (2 * r) ∩ {z : ℂ | 0 ≤ z.im} :=
    fun z hz => by
    have hz0 : 0 < ‖z‖ := hz.1.1
    filter_upwards [hpq0.eventually (gt_mem_nhds (show 0 < ‖z‖ * (2 * r) by positivity))] with n hn
    have hpos := mul_pos (hτ n).pos.1 (hτ n).pos.2
    refine ⟨⟨⟨(div_lt_iff₀ (by linarith)).2 hn, by linarith [hz.1.2]⟩, hz.2⟩,
      ⟨?_, ?_⟩, neg_div_im_nonneg hpos.le hz.2⟩ <;>
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    · exact div_lt_div_of_pos_left hpos hz0 (by linarith [hz.1.2])
    · rw [div_lt_iff₀ hz0]
      linarith
  have hsymm : ∀ (G : ℕ → H.Surface) (L : ℂ), (∀ᶠ n in atTop, G n ∈ C) →
      Tendsto (fun n => H.endChart (G n)) atTop (𝓝 L) → L ∈ H.endChart.target ∧
        H.endChart.symm L ∈ C ∧ Tendsto G atTop (𝓝 (H.endChart.symm L)) :=
    fun G L hG hL => tendsto_symm_of_tendsto hC.isCompact hCs hG hL
  have hU₁ := fun z hz => hsymm _ _ ((hann z hz).mono fun n hn => hnear n _ hn.1) (hlim z hz).1
  have hU₂ := fun z hz => hsymm _ _ ((hann z hz).mono fun n hn => hnear n _ hn.2) (hlim z hz).2
  refine ⟨φ, T, fun z => H.endChart.symm (F₁ z), fun z => H.endChart.symm (F₂ z), hφ, hTc, hTlim,
    H.endChart.continuousOn_symm.comp hF₁ fun z hz => (hU₁ z hz).1,
    H.endChart.continuousOn_symm.comp hF₂ fun z hz => (hU₂ z hz).1,
    fun z hz => ⟨⟨(hU₁ z hz).2.1, H.endChart.right_inv (hU₁ z hz).1⟩,
      ⟨(hU₂ z hz).2.1, H.endChart.right_inv (hU₂ z hz).1⟩, ?_⟩⟩
  obtain ⟨hzD, hz0⟩ := hD'D z hz
  set a : ℕ → ℂ := fun n => doubleCover (p (φ n)) (q (φ n)) z
  have hdom : ∀ᶠ n in atTop, z ∈ doubleDomain (p (φ n)) (q (φ n)) R := by
    refine (hφ.tendsto_atTop.eventually (hann z hz)).mono fun n hn => ?_
    refine annulus_subset_doubleDomain (hτ _).pos.1 (hτ _).pos.2 (by linarith) ?_ hn.1
    have := abs_sub_lt_iff.2 (show q (φ n) - p (φ n) < r ∧ p (φ n) - q (φ n) < r from
      ⟨by linarith [(hτ (φ n)).pos.1, (hpq (φ n)).2],
        by linarith [(hτ (φ n)).pos.2, (hpq (φ n)).1]⟩)
    linarith
  have haz : Tendsto a atTop (𝓝 z) := by
    have h1 := ((Complex.continuous_ofReal.tendsto 0).comp
      ((hpq0.comp hφ.tendsto_atTop))).div_const z
    have h2 : Tendsto (fun n => ((q (φ n) - p (φ n) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Complex.continuous_ofReal.tendsto _).comp ((hq.sub hp).comp hφ.tendsto_atTop)
    simpa [a, doubleCover] using (h2.const_add z).sub h1
  have haD : Tendsto (fun n => (n, a n)) atTop (atTop ×ˢ 𝓝[D] z) := by
    refine tendsto_id.prodMk (tendsto_nhdsWithin_iff.2 ⟨haz, ?_⟩)
    filter_upwards [haz.eventually (isOpen_ball.mem_nhds hzD.1)] with n hn
    exact ⟨hn, doubleCover_im_nonneg (hτ _).pos.1.le (hτ _).pos.2.le hz.2⟩
  have hentries : Tendsto (fun n i => Sum.elim (fun j => u (φ n) (σ (φ n) j (a n)))
      ![u (φ n) (τ (φ n) z), u (φ n) (τ (φ n) (-((p (φ n) * q (φ n) : ℝ) : ℂ) / z))] (e.symm i))
      atTop (𝓝 fun i => Sum.elim (T z) ![H.endChart.symm (F₁ z), H.endChart.symm (F₂ z)]
        (e.symm i)) := tendsto_pi_nhds.2 fun i => by
    rcases e.symm i with j | b
    · exact (hTlim j z hzD).comp haD
    · fin_cases b
      · exact (hU₁ z hz).2.2.comp hφ.tendsto_atTop
      · exact (hU₂ z hz).2.2.comp hφ.tendsto_atTop
  refine tendsto_nhds_unique ((SymmetricProductSpace.mk.continuous.tendsto _).comp hentries) ?_
  have hat : Tendsto (fun n => (φ n, eastPoint t (a n))) atTop
      (atTop ×ˢ 𝓝[{z | z.re ∈ Icc (0 : ℝ) 1}] (eastPoint t z)) := by
    refine hφ.tendsto_atTop.prodMk (tendsto_nhdsWithin_iff.2
      ⟨((continuous_eastPoint t).tendsto z).comp haz, ?_⟩)
    filter_upwards [hdom] with n hn
    exact eastPoint_mem_strip t ((mem_ball_zero_iff.1 hn.2.2).le.trans hR)
      (doubleCover_im_nonneg (hτ _).pos.1.le (hτ _).pos.2.le hn.2.1)
  refine ((h.tendsto_atPoint (hre z hzD)).comp hat).congr' ?_
  filter_upwards [hdom] with n hn
  exact ((hτ (φ n)).mk_tuple (hc _) (hT _) hR (hσ _) (hinj _) (hsep _) (hall _) e hn).symm

end BorderedFloer.Strips.East
