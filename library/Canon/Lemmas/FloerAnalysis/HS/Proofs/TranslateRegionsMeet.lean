/-
The points outside the regions of a small translate meet every region of its pairs of families.
-/
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Lemmas.FloerAnalysis.HS.Proofs.BandTranslateRegions

/-!
# The regions of the pairs at a small translate

Let a family `a` cross the cores `b` of disjoint bands and let `c` be the graphs of `η sin (s - ψ)`
in them.  Near a core `a` is a graph over the height, with one Lipschitz bound for all angles.  So
for small `η` a region of `(a, b)` or of `(a, c)` reaches an edge of the thin bands.  A region of
`(b, c)` does so or holds a lune, and a triangle with one side on `a` holds no whole lune, since its
side on `b` and `c` is one arc.  Hence the points outside small triangular regions, one in each
band, meet every region of the three pairs.

## Main results

* `FloerAnalysis.HS.eventually_hasStrands`: the graphs near the core, uniformly in the angle.
* `FloerAnalysis.IsTriangleRegion.mem_image_of_arcs`: two arcs of the other sides with common
  ends coincide.
* `FloerAnalysis.HS.eventually_meetsEveryRegion`: the three pairs.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Real ComplexConjugate

namespace FloerAnalysis.HS

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- In the boxes of half side `r` about the core the set is one graph over the height, Lipschitz
with bound `L`, or empty. -/
def HasStrands (G : ℝ × ℝ → S) (A : Set S) (r L s : ℝ) : Prop :=
  ∃ σ : ℝ → ℝ, (∀ t t', |t| < r → |t'| < r → |σ t - σ t'| ≤ L * |t - t'|) ∧
    ∀ p : ℝ × ℝ, |p.1 - s| < r → |p.2| < r → (G p ∈ A ↔ p.1 = σ p.2)

/-- **Strands near a core.**  A family that crosses the core of a band is near it, uniformly in
the angle, a graph over the height. -/
theorem eventually_hasStrands {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) {a : Fin d → Circle → S}
    (ha : IsCurveFamily a) {b : Circle → S}
    (hb1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b (Circle.exp θ))
    (hb : ∀ s : ℝ, b (Circle.exp s) = G (s, 0))
    (hab : ∀ k u v, a k u = b v → (conj (velocity (a k) u) * velocity b v).im ≠ 0) :
    ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, ∀ s, HasStrands G (circleSet a) q.1 q.2 s := by
  have hclosed : ∀ j, IsClosed (range (a j)) := fun j =>
    (isCompact_range (ha.continuous j)).isClosed
  have hlocal : ∀ s₀, ∃ U ∈ 𝓝 s₀, ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop,
      ∀ s ∈ U, HasStrands G (circleSet a) q.1 q.2 s := by
    intro s₀
    by_cases h0 : G (s₀, 0) ∈ circleSet a
    · obtain ⟨k, u₀, hu⟩ := mem_iUnion.1 h0
      obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective u₀
      obtain ⟨σ, ε, ⟨hε, -⟩, r, ⟨hr, -⟩, Ls, -, hσ, -, huniq, -⟩ :=
        exists_strand hG (ha.injective k) (ha.contMDiff k) hb1 hb hu
          (hab k _ _ (hu.trans (hb s₀).symm)) one_pos
      set Z := ⋃ j ∈ ({k}ᶜ : Set (Fin d)), range (a j)
      have hZ : IsClosed Z := (toFinite _).isClosed_biUnion fun j _ => hclosed j
      have hpZ : G (s₀, 0) ∉ Z := by
        intro hm
        obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
        exact disjoint_left.1 (ha.disjoint hj) hm ⟨_, hu⟩
      obtain ⟨ρ, hρ, hρZ⟩ := Metric.eventually_nhds_iff.1
        (hG.contMDiff.continuous.continuousAt.preimage_mem_nhds (x := (s₀, (0 : ℝ)))
          (hZ.isOpen_compl.mem_nhds hpZ))
      set m := min (min ε r) ρ / 2
      have hm : 0 < m := half_pos (lt_min (lt_min hε hr) hρ)
      have hmle : m + m ≤ ε ∧ m + m ≤ r ∧ m + m ≤ ρ := by
        refine ⟨?_, ?_, ?_⟩ <;>
          linarith [min_le_left (min ε r) ρ, min_le_right (min ε r) ρ, min_le_left ε r,
            min_le_right ε r, show m + m = min (min ε r) ρ by simp [m]]
      refine ⟨Metric.ball s₀ m, Metric.ball_mem_nhds _ hm, ?_⟩
      filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hm) (eventually_ge_atTop Ls)]
        with q ⟨hq, hL⟩ s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hdom : ∀ {t : ℝ}, |t| < q.1 → t ∈ Ioo (-r) r := fun ht =>
        abs_lt.1 ((lt_add_of_lt_of_nonneg (ht.le.trans_lt hq.2) hm.le).trans_le hmle.2.1)
      refine ⟨σ, fun t t' ht ht' => ?_, fun p hp₁ hp₂ => ⟨fun hp => ?_, fun hp => ?_⟩⟩
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right hL (abs_nonneg _))
        exact (convex_Ioo (-r) r).norm_image_sub_le_of_norm_deriv_le
          (fun x hx => (hσ x hx).2.1) (fun x hx => (hσ x hx).2.2.1) (hdom ht') (hdom ht)
      · have h1 : |p.1 - s₀| < m + m :=
          (abs_sub_le p.1 s s₀).trans_lt (add_lt_add (hp₁.le.trans_lt hq.2) hs)
        refine huniq p (h1.trans_le hmle.1) (abs_lt.2 (hdom hp₂)) ?_
        obtain ⟨j, hj⟩ := mem_iUnion.1 hp
        by_contra hne
        refine hρZ (y := p) ?_ (mem_iUnion₂.2 ⟨j, fun he => hne ?_, hj⟩)
        · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
          exact max_lt (h1.trans_le hmle.2.2)
              ((lt_add_of_lt_of_nonneg (hp₂.le.trans_lt hq.2) hm.le).trans_le hmle.2.2)
        · rwa [mem_singleton_iff.1 he] at hj
      · exact mem_iUnion.2 ⟨k, by rw [show p = (σ p.2, p.2) from Prod.ext hp rfl]; exact
          (hσ _ (hdom hp₂)).2.2.2⟩
    · obtain ⟨ρ, hρ, hρA⟩ := Metric.eventually_nhds_iff.1
        (hG.contMDiff.continuous.continuousAt.preimage_mem_nhds (x := (s₀, (0 : ℝ)))
          ((isClosed_iUnion_of_finite hclosed).isOpen_compl.mem_nhds h0))
      refine ⟨Metric.ball s₀ (ρ / 2), Metric.ball_mem_nhds _ (half_pos hρ), ?_⟩
      filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (half_pos hρ)) (eventually_ge_atTop 0)]
        with q ⟨hq, hL⟩ s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      refine ⟨fun _ => s + 2 * q.1, fun t t' _ _ => ?_, fun p hp₁ hp₂ => ?_⟩
      · simpa using mul_nonneg (show (0 : ℝ) ≤ q.2 from hL) (abs_nonneg (t - t'))
      · refine iff_of_false (hρA ?_) fun he => ?_
        · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
          exact max_lt ((abs_sub_le p.1 s s₀).trans_lt (by linarith [hq.2]))
            (hp₂.trans_le (hq.2.le.trans (half_le_self hρ.le)))
        · rw [he, add_sub_cancel_left] at hp₁
          linarith [le_abs_self (2 * q.1), hq.1]
  choose U hU hUev using hlocal
  obtain ⟨F, -, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).elim_nhds_subcover U
    fun s _ => hU s
  filter_upwards [F.eventually_all.2 fun s _ => hUev s] with q hq s
  obtain ⟨m, hm⟩ : ∃ m : ℤ, toIcoMod Real.two_pi_pos 0 s = s + (m : ℝ) * (2 * π) := by
    refine ⟨-toIcoDiv Real.two_pi_pos 0 s, ?_⟩
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 s
  rw [hm, zero_add] at hmem
  obtain ⟨x, hx, hsx⟩ := mem_iUnion₂.1 (hF (Ico_subset_Icc_self hmem))
  obtain ⟨σ, hσ, hgr⟩ := hq x hx _ hsx
  refine ⟨fun t => σ t - (m : ℝ) * (2 * π), fun t t' ht ht' => by
    simpa using hσ t t' ht ht', fun p hp₁ hp₂ => ?_⟩
  rw [← hG.periodic_int m p.1 p.2, eq_sub_iff_add_eq]
  exact hgr (p.1 + (m : ℝ) * (2 * π), p.2) (by simpa using hp₁) hp₂

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A point next to an axis, off the strands and off a graph of small slope, is joined to a point
above the given height; only the coordinates in a box about it enter. -/
theorem exists_edge {G : ℝ × ℝ → S} {A C : Set S} {r L η : ℝ} {p : ℝ × ℝ}
    (hG : ContinuousOn G {q | |q.1 - p.1| < r ∧ |q.2| < r})
    (hA : HasStrands G A r L p.1) {h : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, |x - p.1| < r → |h x - h p.1| ≤ M * |x - p.1|) (hML : M * L < 1)
    (hC : ∀ q : ℝ × ℝ, |q.1 - p.1| < r → |q.2| < r → (G q ∈ C ↔ q.2 = h q.1))
    (hη : 0 < η) (hηr : 3 * η < r) (hηL : L * (3 * η) < r) (hL : 0 ≤ L)
    (hp : |p.2| ≤ η) (hoff : G p ∈ (A ∪ C)ᶜ) :
    ∃ q : ℝ × ℝ, η < |q.2| ∧ |q.2| ≤ 2 * η ∧ |q.1 - p.1| < r ∧
      G q ∈ connectedComponentIn (A ∪ C)ᶜ (G p) := by
  obtain ⟨σ, hσ, hgr⟩ := hA
  obtain ⟨hp₁, hp₂⟩ := abs_le.1 hp
  have hr : 0 < r := lt_trans (by positivity) hηr
  have hpr : |p.2| < r := by linarith
  set g : ℝ → ℝ := fun t => p.1 + (σ t - σ p.2)
  have hgp : g p.2 = p.1 := by simp [g]
  have hg : ∀ t ∈ Icc (-(2 * η)) (2 * η), |t| < r ∧
      |g t - p.1| ≤ L * |t - p.2| ∧ |g t - p.1| < r := by
    intro t ht
    have ht' : |t| ≤ 2 * η := abs_le.2 ht
    have h1 : |g t - p.1| ≤ L * |t - p.2| := by simpa [g] using hσ t p.2 (by linarith) hpr
    refine ⟨by linarith, h1, h1.trans_lt (lt_of_le_of_lt ?_ hηL)⟩
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hL
  have hcont : ∀ {t₁ t₂ : ℝ}, Icc t₁ t₂ ⊆ Icc (-(2 * η)) (2 * η) →
      ContinuousOn (fun t => G (g t, t)) (Icc t₁ t₂) := fun {t₁ t₂} hsub => by
    refine hG.comp (ContinuousOn.prodMk ?_ continuousOn_id)
      fun t ht => ⟨(hg t (hsub ht)).2.2, (hg t (hsub ht)).1⟩
    refine continuousOn_const.add (ContinuousOn.sub ?_ continuousOn_const)
    refine LipschitzOnWith.continuousOn (K := L.toNNReal)
      (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL]
    exact hσ x y (hg x (hsub hx)).1 (hg y (hsub hy)).1
  have key : ∀ t₁ t₂ : ℝ, Icc t₁ t₂ ⊆ Icc (-(2 * η)) (2 * η) → p.2 ∈ Icc t₁ t₂ →
      (∀ t ∈ Icc t₁ t₂, t ≠ h (g t)) → ∀ t ∈ Icc t₁ t₂,
      G (g t, t) ∈ connectedComponentIn (A ∪ C)ᶜ (G p) := by
    intro t₁ t₂ hsub hpm hne t ht
    refine (isPreconnected_Icc.image _ (hcont hsub)).subset_connectedComponentIn
      ⟨p.2, hpm, by simp [hgp]⟩ ?_ ⟨t, ht, rfl⟩
    rintro _ ⟨u, hu, rfl⟩ (hu' | hu')
    · have he : g u = σ u := (hgr (g u, u) (hg u (hsub hu)).2.2 (hg u (hsub hu)).1).1 hu'
      exact hoff (Or.inl ((hgr p (by simpa using hr) hpr).2 (by simp [g] at he; linarith)))
    · exact hne u hu ((hC (g u, u) (hg u (hsub hu)).2.2 (hg u (hsub hu)).1).1 hu')
  have hne : p.2 ≠ h p.1 := fun he =>
    hoff (Or.inr ((hC p (by simpa using hr) hpr).2 he))
  have hdiff : ∀ t ∈ Icc (-(2 * η)) (2 * η), t ≠ p.2 → |h (g t) - h p.1| < |t - p.2| :=
    fun t ht htp => ((hM _ (hg t ht).2.2).trans
      (mul_le_mul_of_nonneg_left (hg t ht).2.1 hM0)).trans_lt (by
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left (abs_pos.2 (sub_ne_zero.2 htp)) hML)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨(g (-(2 * η)), -(2 * η)), by simp [abs_of_pos hη]; linarith,
      by simp [abs_of_pos hη], (hg _ ⟨le_rfl, by linarith⟩).2.2,
      key (-(2 * η)) p.2 (Icc_subset_Icc_right (by linarith)) ⟨by linarith, le_rfl⟩
        (fun t ht => ?_) _ ⟨le_rfl, by linarith⟩⟩
    rcases eq_or_lt_of_le ht.2 with rfl | h'
    · rw [hgp]; exact hlt.ne
    · have := (abs_lt.1 (hdiff t ⟨ht.1, by linarith⟩ h'.ne)).1
      rw [abs_of_neg (sub_neg.2 h')] at this
      intro he
      linarith
  · refine ⟨(g (2 * η), 2 * η), by simp [abs_of_pos hη]; linarith,
      by simp [abs_of_pos hη], (hg _ ⟨by linarith, le_rfl⟩).2.2,
      key p.2 (2 * η) (Icc_subset_Icc_left (by linarith)) ⟨le_rfl, by linarith⟩
        (fun t ht => ?_) _ ⟨by linarith, le_rfl⟩⟩
    rcases eq_or_lt_of_le ht.1 with rfl | h'
    · rw [hgp]; exact hgt.ne'
    · have := (abs_lt.1 (hdiff t ⟨by linarith, ht.2⟩ h'.ne')).2
      rw [abs_of_pos (sub_pos.2 h')] at this
      intro he
      linarith

omit [RiemannSurface S] in
/-- **One arc of the other sides.**  In a triangular region an injective path and a path on the
sides off `A`, with the same ends, have the first contained in the second. -/
theorem _root_.FloerAnalysis.IsTriangleRegion.mem_image_of_arcs {K A B : Set S} {Φ : S → ℂ} {Ψ : ℂ → S}
    (hR : IsTriangleRegion K A B Φ Ψ) {f g : ℝ → S} (hfc : ContinuousOn f (Icc 0 1))
    (hgc : ContinuousOn g (Icc 0 1)) (hfi : InjOn f (Icc 0 1))
    (hf : MapsTo f (Icc 0 1) (K ∩ B)) (hg : MapsTo g (Icc 0 1) (K ∩ B))
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    f u ∈ g '' Icc 0 1 := by
  set y : S → ℝ := fun p => (Φ p).im
  have hy : InjOn y (K ∩ B) := fun p hp q hq (he : (Φ p).im = (Φ q).im) => by
    obtain ⟨hp1, hp2⟩ := hR.side_left p hp.1 hp.2
    obtain ⟨hq1, hq2⟩ := hR.side_left q hq.1 hq.2
    have hn : (Φ p).re * (Φ p).re + (Φ p).im * (Φ p).im =
        (Φ q).re * (Φ q).re + (Φ q).im * (Φ q).im := by
      rw [← Complex.normSq_apply, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, hp1, hq1]
    rw [he, add_left_inj] at hn
    rw [← hR.left_inv p hp.1, ← hR.left_inv q hq.1]
    refine congrArg Ψ (Complex.ext ?_ he)
    rcases mul_self_eq_mul_self_iff.1 hn with h | h <;> linarith
  have hyc : ContinuousOn y K := Complex.continuous_im.comp_continuousOn hR.continuousOn
  have hF := hyc.comp hfc (fun x hx => (hf hx).1)
  have hH := hyc.comp hgc (fun x hx => (hg hx).1)
  obtain ⟨v, hv, hve⟩ : (y ∘ f) u ∈ (y ∘ g) '' uIcc 0 1 := by
    refine intermediate_value_uIcc (by rwa [uIcc_of_le zero_le_one]) ?_
    simp only [comp_apply, ← h0, ← h1]
    rcases hF.strictMonoOn_of_injOn_Icc' zero_le_one (hy.comp hfi hf) with hm | hm
    · exact Icc_subset_uIcc ⟨hm.monotoneOn (left_mem_Icc.2 zero_le_one) hu hu.1,
        hm.monotoneOn hu (right_mem_Icc.2 zero_le_one) hu.2⟩
    · exact Icc_subset_uIcc' ⟨hm.antitoneOn hu (right_mem_Icc.2 zero_le_one) hu.2,
        hm.antitoneOn (left_mem_Icc.2 zero_le_one) hu hu.1⟩
  rw [uIcc_of_le zero_le_one] at hv
  exact ⟨v, hv, hy (hg hv) (hf hu) hve⟩

/-- **The pairs at a small translate.**  For small `η` the limits of points outside triangular
regions, one in each band and no higher than `η`, meet every region of the pairs `(a, b)`,
`(b, c)` and `(a, c)`. -/
theorem eventually_meetsEveryRegion [CompactSpace S]
    {G : Fin d → ℝ × ℝ → S} (hG : ∀ i, Isotopy.IsBand (G i))
    (hGd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j)
    {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (hGb : ∀ i s, b i (Circle.exp s) = G i (s, 0)) (ψ : ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c : Fin d → Circle → S,
      (∀ i s, c i (Circle.exp s) = G i (s, η * Real.sin (s - ψ))) →
      ∀ (τ : Equiv.Perm (Fin d)) (R : Fin d → Set S),
      (∀ k, R k ⊆ G (τ k) '' {q | |q.2| ≤ η ∧ |q.2| < 1}) →
      (∀ k, ∃ E Φ Ψ, IsTriangleRegion (R k) E (range (b (τ k)) ∪ range (c (τ k))) Φ Ψ) →
      ∀ P : Set S, (⋃ k, R k)ᶜ ⊆ closure P →
        MeetsEveryRegion (range ∘ a) (range ∘ b) P ∧ MeetsEveryRegion (range ∘ b) (range ∘ c) P ∧
          MeetsEveryRegion (range ∘ a) (range ∘ c) P := by
  obtain ⟨⟨r, L⟩, hstr, hr, hL⟩ := ((eventually_all.2 fun i => eventually_hasStrands (hG i) ha
    (hb.contMDiff i) (hGb i) (fun k u v h => hab k i u v h)).and
    (prod_mem_prod (Ioo_mem_nhdsGT one_pos) (eventually_ge_atTop (1 : ℝ)))).exists
  simp only [mem_Ioo, mem_ofPred_eq] at hstr hr hL
  obtain ⟨hr, hr1⟩ := hr
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min (1 / (3 * L)) (r / (3 * L)) by positivity)]
    with η hη c hc τ R hRb hR P hP
  have h3L : 0 < 3 * L := mul_pos zero_lt_three (zero_lt_one.trans_le hL)
  have hη1 : η * (3 * L) < 1 := (lt_div_iff₀ h3L).1 (hη.2.trans_le (min_le_left _ _))
  have hηr : η * (3 * L) < r := (lt_div_iff₀ h3L).1 (hη.2.trans_le (min_le_right _ _))
  have h3 : 3 * η ≤ η * (3 * L) := by nlinarith [hη.1]
  set h : ℝ → ℝ := fun s => η * Real.sin (s - ψ)
  have hh1 : ∀ s, |h s| < 1 := fun s => by
    rw [abs_mul, abs_of_pos hη.1]
    nlinarith [Real.abs_sin_le_one (s - ψ), hη.1]
  have hlip : ∀ x y, |h x - h y| ≤ η * |x - y| := fun x y => by
    rw [← mul_sub, abs_mul, abs_of_pos hη.1]
    exact mul_le_mul_of_nonneg_left (by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (x - ψ) (y - ψ)) hη.1.le
  -- the traces of the cores and of the translate in the bands
  have hgraph : ∀ (e : Fin d → Circle → S) (f : ℝ → ℝ), Periodic f (2 * π) → (∀ s, |f s| < 1) →
      (∀ i s, e i (Circle.exp s) = G i (s, f s)) →
      ∀ i (q : ℝ × ℝ), |q.2| < 1 → (G i q ∈ circleSet e ↔ q.2 = f q.1) ∧
        (q.2 = f q.1 → G i q ∈ range (e i)) := by
    intro e f hper hf he i q hq
    have hback : q.2 = f q.1 → G i q ∈ range (e i) := fun h' =>
      ⟨_, (he i q.1).trans (by rw [← h'])⟩
    refine ⟨⟨fun hm => ?_, fun h' => mem_iUnion.2 ⟨i, hback h'⟩⟩, hback⟩
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 hm
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    rw [he] at hw
    obtain rfl := hGd j i (s, f s) q (hf s) hq hw
    obtain ⟨h2, m, hm'⟩ := (hG j).injective (s, f s) q (hf s) hq hw
    simp only at h2 hm'
    rw [← h2, show s = q.1 + m * (2 * π) by linarith, hper.int_mul m]
  have hbmem := hgraph b (fun _ => 0) (fun _ => rfl) (fun _ => by simp) hGb
  have hcmem := hgraph c h (fun s => by simp [h, add_sub_right_comm, Real.sin_add_two_pi]) hh1 hc
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hRc : IsClosed (⋃ k, R k) := isClosed_iUnion_of_finite fun k => by
    obtain ⟨E, Φ, Ψ, hk⟩ := hR k
    exact (hk.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      hk.inv_continuousOn).isClosed
  -- a point of a region outside the triangles suffices
  have hclosed : ∀ e : Fin d → Circle → S, (∀ i, Continuous (e i)) → IsClosed (circleSet e) :=
    fun e he => isClosed_iUnion_of_finite fun i => (isCompact_range (he i)).isClosed
  have hmeet : ∀ e e' : Fin d → Circle → S, IsClosed (circleSet e ∪ circleSet e') →
      (∀ i (p : ℝ × ℝ), |p.2| ≤ η → |p.2| < 1 → G i p ∈ (circleSet e ∪ circleSet e')ᶜ →
        ∃ x, x ∈ connectedComponentIn (circleSet e ∪ circleSet e')ᶜ (G i p) ∧ x ∉ ⋃ k, R k) →
      MeetsEveryRegion (range ∘ e) (range ∘ e') P := by
    intro e e' hcl hexit x hx
    have hU : (⋃ k, (range ∘ e) k ∪ (range ∘ e') k) = circleSet e ∪ circleSet e' :=
      iUnion_union_distrib _ _
    rw [hU] at hx ⊢
    obtain ⟨y, hy, hyR⟩ : ∃ y ∈ connectedComponentIn (circleSet e ∪ circleSet e')ᶜ x,
        y ∉ ⋃ k, R k := by
      by_cases hxR : x ∈ ⋃ k, R k
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hxR
        obtain ⟨p, hp, rfl⟩ := hRb k hk
        exact hexit _ p hp.1 hp.2 hx
      · exact ⟨x, mem_connectedComponentIn hx, hxR⟩
    obtain ⟨z, ⟨hz, -⟩, hzP⟩ := mem_closure_iff.1 (hP hyR) _
      (hcl.isOpen_compl.connectedComponentIn.inter hRc.isOpen_compl) ⟨hy, hyR⟩
    exact ⟨z, hzP, hz⟩
  have hout : ∀ i (q : ℝ × ℝ), η < |q.2| → |q.2| < 1 → G i q ∉ ⋃ k, R k := by
    intro i q hq hq1 hm
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    obtain ⟨p, hp, he⟩ := hRb k hk
    rw [← hGd _ _ p q hp.2 hq1 he] at he
    rw [← ((hG _).injective p q hp.2 hq1 he).1] at hq
    exact hp.1.not_gt hq
  have hcc : ∀ i, Continuous (c i) := fun i => by
    refine Topology.IsQuotientMap.continuous_iff
      (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
        Circle.exp_surjective) |>.2 ?_
    simp only [comp_def, hc]
    exact (hG i).contMDiff.continuous.comp (by fun_prop)
  have hAc := hclosed a ha.continuous
  have hBc := hclosed b hb.continuous
  have hCc := hclosed c hcc
  have hηL : L * (3 * η) < r := by linarith
  refine ⟨hmeet a b (hAc.union hBc) fun i p hp hp1 hoff => ?_,
    hmeet b c (hBc.union hCc) fun i p hp hp1 hoff => ?_,
    hmeet a c (hAc.union hCc) fun i p hp hp1 hoff => ?_⟩
  · obtain ⟨q, h1, h2, -, h3'⟩ := exists_edge (p := p) (hG i).contMDiff.continuous.continuousOn
      (hstr i p.1) (h := fun _ => 0) le_rfl (fun _ _ => by simp) (by simp)
      (fun q _ hq => (hbmem i q (hq.trans hr1)).1) hη.1 (h3.trans_lt hηr) hηL (zero_le_one.trans hL)
          hp
          hoff
    exact ⟨_, h3', hout i q h1 (by linarith)⟩
  swap
  · obtain ⟨q, h1, h2, -, h3'⟩ := exists_edge (p := p) (hG i).contMDiff.continuous.continuousOn
      (hstr i p.1) (h := h) hη.1.le (fun x _ => hlip x p.1)
      (by linarith [mul_pos hη.1 (show 0 < L from zero_lt_one.trans_le hL)])
      (fun q _ hq => (hcmem i q (hq.trans hr1)).1) hη.1 (h3.trans_lt hηr) hηL (zero_le_one.trans hL)
          hp
          hoff
    exact ⟨_, h3', hout i q h1 (by linarith)⟩
  -- outside the lune the vertical segment reaches an edge, inside the lune is one piece
  have hseg : ∀ e, η < |e| → |e| < 1 → (∀ t ∈ uIcc p.2 e, t ≠ 0 ∧ t ≠ h p.1) →
      ∃ x, x ∈ connectedComponentIn (circleSet b ∪ circleSet c)ᶜ (G i p) ∧ x ∉ ⋃ k, R k := by
    intro e he he1 hne
    refine ⟨G i (p.1, e), (isPreconnected_uIcc.image (fun t => G i (p.1, t))
      ((hG i).contMDiff.continuous.comp (by fun_prop)).continuousOn).subset_connectedComponentIn
      ⟨p.2, left_mem_uIcc, rfl⟩ ?_ ⟨e, right_mem_uIcc, rfl⟩, hout i (p.1, e) he he1⟩
    rintro _ ⟨t, ht, rfl⟩ hm
    have ht1 : |t| < 1 := by
      rcases le_total p.2 e with hle | hle
      · rw [uIcc_of_le hle] at ht
        exact abs_lt.2 ⟨(abs_lt.1 hp1).1.trans_le ht.1, ht.2.trans_lt (abs_lt.1 he1).2⟩
      · rw [uIcc_of_ge hle] at ht
        exact abs_lt.2 ⟨(abs_lt.1 he1).1.trans_le ht.1, ht.2.trans_lt (abs_lt.1 hp1).2⟩
    rcases hm with hm | hm
    · exact (hne t ht).1 (((hbmem i (p.1, t) ht1).1).1 hm)
    · exact (hne t ht).2 (((hcmem i (p.1, t) ht1).1).1 hm)
  have hp0 : p.2 ≠ 0 := fun he => hoff (Or.inl ((hbmem i p hp1).1.2 he))
  have hph : p.2 ≠ h p.1 := fun he => hoff (Or.inr ((hcmem i p hp1).1.2 he))
  have he2 : η < 2 * η ∧ 2 * η < 1 := ⟨lt_mul_of_one_lt_left hη.1 one_lt_two, by linarith [hη.1]⟩
  by_cases hup : max 0 (h p.1) < p.2
  · refine hseg (2 * η) (by rw [abs_of_pos (by linarith [hη.1])]; exact he2.1)
      (by rw [abs_of_pos (by linarith [hη.1])]; exact he2.2) fun t ht => ?_
    rw [uIcc_of_le ((abs_le.1 hp).2.trans he2.1.le)] at ht
    obtain ⟨u1, u2⟩ := max_lt_iff.1 (hup.trans_le ht.1)
    exact ⟨u1.ne', u2.ne'⟩
  by_cases hdown : p.2 < min 0 (h p.1)
  · refine hseg (-(2 * η)) (by rw [abs_neg, abs_of_pos (by linarith [hη.1])]; exact he2.1)
      (by rw [abs_neg, abs_of_pos (by linarith [hη.1])]; exact he2.2) fun t ht => ?_
    rw [uIcc_of_ge ((neg_le_neg he2.1.le).trans (abs_le.1 hp).1)] at ht
    obtain ⟨u1, u2⟩ := lt_min_iff.1 (ht.2.trans_lt hdown)
    exact ⟨u1.ne, u2.ne⟩
  by_contra hall
  push Not at hall
  obtain ⟨l, hl0, hl1, hlp⟩ : ∃ l : ℝ, 0 < l ∧ l < 1 ∧ p.2 = l * h p.1 := by
    have hh0 : h p.1 ≠ 0 := fun he => by
      simp only [he, max_self, min_self] at hup hdown
      exact hp0 (le_antisymm (not_lt.1 hup) (not_lt.1 hdown))
    refine ⟨p.2 / h p.1, ?_, ?_, (div_mul_cancel₀ _ hh0).symm⟩
    · rcases lt_or_gt_of_ne hh0 with hn | hn
      · rw [max_eq_left hn.le] at hup
        exact div_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 hup) hp0) hn
      · rw [min_eq_left hn.le] at hdown
        exact div_pos (lt_of_le_of_ne (not_lt.1 hdown) hp0.symm) hn
    · rcases lt_or_gt_of_ne hh0 with hn | hn
      · rw [min_eq_right hn.le] at hdown
        exact (div_lt_one_of_neg hn).2 (lt_of_le_of_ne (not_lt.1 hdown) hph.symm)
      · rw [max_eq_right hn.le] at hup
        exact (div_lt_one hn).2 (lt_of_le_of_ne (not_lt.1 hup) hph)
  set n : ℤ := ⌊(p.1 - ψ) / π⌋
  set ang : ℝ → ℝ := fun u => ψ + (u + n) * π
  have hzero : ∀ u, h (ang u) = 0 ↔ ∃ m : ℤ, u = m := fun u => by
    simp only [h, ang, add_sub_cancel_left, mul_eq_zero, hη.1.ne', false_or,
      Real.sin_eq_zero_iff]
    refine ⟨fun ⟨m, hm⟩ => ⟨m - n, ?_⟩, fun ⟨m, hm⟩ => ⟨m + n, by rw [hm]; push_cast; exact rfl⟩⟩
    push_cast
    exact eq_sub_iff_add_eq.2 (mul_right_cancel₀ Real.pi_ne_zero hm).symm
  have hne0 : ∀ u ∈ Ioo (0 : ℝ) 1, h (ang u) ≠ 0 := fun u hu he => by
    obtain ⟨m, rfl⟩ := (hzero u).1 he
    have h1 : (0 : ℤ) < m := by exact_mod_cast hu.1
    have h2 : m < (1 : ℤ) := by exact_mod_cast hu.2
    omega
  set u₀ := Int.fract ((p.1 - ψ) / π)
  have hang : ang u₀ = p.1 := by
    simp only [ang, u₀, n, Int.fract, sub_add_cancel, div_mul_cancel₀ _ Real.pi_ne_zero,
      add_sub_cancel]
  have hu₀ : u₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) fun he => ?_, Int.fract_lt_one _⟩
    have h0 : h (ang u₀) = 0 := (hzero u₀).2 ⟨0, by rw [Int.cast_zero, he]⟩
    rw [hang] at h0
    rw [h0, mul_zero] at hlp
    exact hp0 hlp
  set Q : ℝ × ℝ → ℝ × ℝ := fun v => (ang v.1, v.2 * h (ang v.1))
  have hQc : Continuous fun v => G i (Q v) := (hG i).contMDiff.continuous.comp (by fun_prop)
  have hQ1 : ∀ v : ℝ × ℝ, v.2 ∈ Icc (0 : ℝ) 1 → |(Q v).2| < 1 := fun v hv => by
    simp only [Q, abs_mul, abs_of_nonneg hv.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv.2).trans_lt (hh1 _)
  have hlune : ∀ v ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      G i (Q v) ∈ connectedComponentIn (circleSet b ∪ circleSet c)ᶜ (G i p) := fun v hv => by
    refine ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      hQc.continuousOn).subset_connectedComponentIn ⟨(u₀, l), ⟨hu₀, hl0, hl1⟩, ?_⟩ ?_
      ⟨v, hv, rfl⟩
    · simp [Q, hang, ← hlp]
    · rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩ hm
      have hw := hQ1 w (Ioo_subset_Icc_self hw2)
      rcases hm with hm | hm
      · exact mul_ne_zero hw2.1.ne' (hne0 _ hw1) ((hbmem i _ hw).1.1 hm)
      · have := mul_left_eq_self₀.1 ((hcmem i _ hw).1.1 hm)
        exact this.elim hw2.2.ne (hne0 _ hw1)
  set k := τ.symm i
  have hown : ∀ v ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, G i (Q v) ∈ R k := fun v hv => by
    obtain ⟨k', hk'⟩ := mem_iUnion.1 (hall _ (hlune v hv))
    obtain ⟨q, hq, he⟩ := hRb k' hk'
    have := hGd _ _ q _ hq.2 (hQ1 v (Ioo_subset_Icc_self hv.2)) he
    rwa [show k = k' by simp [k, ← this]]
  obtain ⟨E, Φ, Ψ, hk⟩ := hR k
  have hkc : IsClosed (R k) := (hk.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    hk.inv_continuousOn).isClosed
  have hall' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, G i (Q (u, v)) ∈ R k := fun u hu v hv =>
    (MapsTo.closure hown hQc).mono_right hkc.closure_subset (by
      rw [closure_prod_eq, closure_Ioo zero_ne_one]
      exact ⟨hu, hv⟩)
  have hτk : τ k = i := τ.apply_symm_apply i
  rw [hτk] at hk
  have hend : ∀ u : ℝ, (u = 0 ∨ u = 1) → h (ang u) = 0 := fun u hu =>
    (hzero u).2 (hu.elim (fun e => ⟨0, by simp [e]⟩) fun e => ⟨1, by simp [e]⟩)
  obtain ⟨v, hv, hve⟩ := hk.mem_image_of_arcs (f := fun u => G i (Q (u, 0)))
    (g := fun u => G i (Q (u, 1))) (hQc.comp (by fun_prop)).continuousOn
    (hQc.comp (by fun_prop)).continuousOn
    (fun x hx y hy he => by
      have hq := (hG i).eq_of_abs_lt (hQ1 (x, 0) (by simp)) (hQ1 (y, 0) (by simp)) he (by
        have : |x - y| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hy.2], sub_le_iff_le_add.2
            (le_add_of_le_of_nonneg hx.2 hy.1)⟩
        calc |(Q (x, 0)).1 - (Q (y, 0)).1| = |x - y| * π := by
              simp only [Q, ang, add_sub_add_left_eq_sub, ← sub_mul, add_sub_add_right_eq_sub,
                abs_mul, abs_of_pos Real.pi_pos]
          _ < 2 * π := mul_lt_mul_of_pos_right (this.trans_lt one_lt_two) Real.pi_pos)
      simpa [Q, ang, Real.pi_ne_zero] using congrArg Prod.fst hq)
    (fun u hu => ⟨hall' u hu 0 (by simp), Or.inl ((hbmem i _ (hQ1 _ (by simp))).2 (by simp [Q]))⟩)
    (fun u hu => ⟨hall' u hu 1 (by simp), Or.inr ((hcmem i _ (hQ1 _ (by simp))).2 (by simp [Q]))⟩)
    (by simp [Q, hend 0 (Or.inl rfl)]) (by simp [Q, hend 1 (Or.inr rfl)])
    (u := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hq := (hG i).eq_of_abs_lt (hQ1 (v, 1) (by simp)) (hQ1 (1 / 2, 0) (by simp)) hve (by
    have : |v - 1 / 2| ≤ 1 := abs_le.2
        ⟨le_sub_iff_add_le.2 (le_trans (by norm_num) hv.1), sub_le_iff_le_add.2
        (le_add_of_le_of_nonneg hv.2 (by norm_num))⟩
    calc |(Q (v, 1)).1 - (Q (1 / 2, 0)).1| = |v - 1 / 2| * π := by
          simp only [Q, ang, add_sub_add_left_eq_sub, ← sub_mul, add_sub_add_right_eq_sub,
            abs_mul, abs_of_pos Real.pi_pos]
      _ < 2 * π := mul_lt_mul_of_pos_right (this.trans_lt one_lt_two) Real.pi_pos)
  simp only [Q, one_mul, zero_mul, Prod.mk.injEq] at hq
  exact hne0 (1 / 2) ⟨by norm_num, by norm_num⟩ (by rw [← hq.1]; exact hq.2)

end FloerAnalysis.HS
