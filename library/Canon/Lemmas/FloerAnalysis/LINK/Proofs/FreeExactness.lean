/-
Discs near pairs have the shape and project to discs of the diagram.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeEdgeTimes
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeExactCurve
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeInnerPreimages
import Canon.Lemmas.FloerAnalysis.NICE.VariationTranslate
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace

/-!
# Exactness

For small parameters a disc of a model of a small free pair that is, up to translation, near
pairs at the crossings of a disc of the diagram starts at the point at which it ends, stays in
the two regions, has in the zone a product of the order of the factor, and where one point is
near the centre either the cut-off is one or the path of the diagram is the complex structure at
the projection; so it projects to a disc of the diagram, and it has the shape over that disc,
with distinct poles at times at which that disc passes through the centre.

## Main results

* `FloerAnalysis.Link.exists_marks_bound`: the quotient is near the marks only near the axes.
* `FloerAnalysis.Link.IsFreeNeckModel.tuple_facts`: the regions, from the two kinds of times.
* `FloerAnalysis.Link.FreeSetup.exists_free_exactness`: exactness.
-/

open Set Filter Metric Topology Complex SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Link

open GLUB (flatPath)

/-- **Near the marks only near the axes**, for both points and poles near given ones. -/
theorem exists_marks_bound {c : ℕ} {p : Fin c → ℂ} (hp : Function.Injective p)
    (hq : ∀ i, p i ∈ quadrant) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ a : Bool, ∀ δ > 0, ∃ η₀ > 0, ∃ ρ > 0, ∀ᶠ q in 𝓝 p,
      ∀ X : Fin (2 * c) → ℝ,
        (∀ z ∈ closedQuadrant,
          freePoly (innerWeight a τ) X z = 0 ↔ z ∈ Finset.univ.image q) →
        ∀ η ∈ Icc 0 η₀, ∀ z ∈ closedQuadrant, freePoly (innerWeight a τ) X z ≠ 0 →
          ρ ≤ ‖innerQuotient a τ X z‖ ∧
          (δ * ‖z‖ ≤ z.re → δ * ‖z‖ ≤ z.im →
            ∀ m, ρ ≤ dist (innerQuotient a τ X z) (freeMark τ η m)) := by
  obtain ⟨X, -, hX⟩ := exists_freeQuotient_edgeTimes hp hq
  have ht : ∀ a : Bool, Tendsto (fun τ : ℝ => if a then -τ else τ) (𝓝[>] 0) (𝓝[≠] 0) := fun a => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun τ (hτ : 0 < τ) => ?_⟩
    · cases a
      · exact nhdsWithin_le_nhds
      · exact ((continuous_neg (G := ℝ)).tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
    · cases a <;> simp [hτ.ne']
  filter_upwards [eventually_all.2 fun a => (ht a).eventually hX, self_mem_nhdsWithin]
    with τ hτX (hτ : 0 < τ)
  intro a δ hδ
  obtain ⟨-, hiff, -, hzero, hsector⟩ := hτX a
  have hγ : (1 : ℂ) - ((if a then -τ else τ : ℝ) : ℂ) * I = innerWeight a τ := by
    cases a <;> simp [innerWeight, sub_eq_add_neg]
  rw [hγ] at hiff hzero hsector
  obtain ⟨ρ₀, hρ₀, h0⟩ := hzero
  -- the two points on the axis
  have hbase : ∀ w ∈ ({-((Real.sqrt (1 + τ ^ 2) - τ : ℝ) * I),
      ((Real.sqrt (1 + τ ^ 2) - 1) / τ : ℝ) * I} : Set ℂ),
      ∃ ρ > 0, ∀ᶠ q in 𝓝 p, ∀ z, δ * ‖z‖ ≤ z.re → δ * ‖z‖ ≤ z.im →
        freePoly (innerWeight a τ) (X (innerWeight a τ, q)) z ≠ 0 →
        ρ ≤ dist (innerQuotient a τ (X (innerWeight a τ, q)) z) w := fun w hw => by
    obtain ⟨hwm, hw1⟩ := edgePoints_mem_closedLens hτ w hw
    have hre : w.re = 0 := by rcases hw with rfl | rfl <;> simp
    obtain ⟨ρ, hρ, h⟩ := hsector δ hδ (innerSign a * w) (by
      cases a
      · simpa [innerSign] using hwm
      · simpa [innerSign] using (neg_mem_closedLens_iff τ w).2 hwm) fun h1 => by
        have := congrArg re h1
        cases a <;> simp [innerSign, hre] at this
    refine ⟨ρ, hρ, h.mono fun q hq' z h1 h2 hne => ?_⟩
    refine (hq' z h1 h2 hne).trans (le_of_eq ?_)
    rw [innerQuotient_eq]
    cases a
    · simp [innerSign]
    · simp only [innerSign, if_true, neg_one_mul]
      rw [← dist_neg_neg, neg_neg]
  obtain ⟨ρ₁, hρ₁, h1⟩ := hbase _ (mem_insert _ _)
  obtain ⟨ρ₂, hρ₂, h2⟩ := hbase _ (mem_insert_of_mem _ rfl)
  set ρ := min ρ₀ (min ρ₁ ρ₂ / 2) with hρ
  refine ⟨min ρ₁ ρ₂ / 2, by positivity, ρ, lt_min hρ₀ (by positivity), ?_⟩
  filter_upwards [hiff, h0, h1, h2, eventually_all.2 fun i =>
    (continuous_apply i).continuousAt.eventually (isOpen_quadrant.mem_nhds (hq i))]
    with q hqi hq0 hq1 hq2 hqq Y hY η hη z hz hne
  have hYX : Y = X (innerWeight a τ, q) := (hqi Y).1 fun i =>
    (hY _ ⟨(hqq i).1.le, (hqq i).2.le⟩).2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [hYX] at hne ⊢
  have hnorm : ρ₀ ≤ ‖innerQuotient a τ (X (innerWeight a τ, q)) z‖ := by
    refine (hq0 z hz hne).trans (le_of_eq ?_)
    rw [innerQuotient_eq, norm_mul]
    cases a <;> simp [innerSign]
  refine ⟨(min_le_left _ _).trans hnorm, fun hre him m => ?_⟩
  have htri : ∀ a b e : ℂ, ∀ r : ℝ, r ≤ dist e a → dist b a ≤ min ρ₁ ρ₂ / 2 →
      min ρ₁ ρ₂ ≤ r → min ρ₁ ρ₂ / 2 ≤ dist e b := fun a b e r h1 h2 h3 => by
    linarith [dist_triangle e b a]
  fin_cases m
  · exact (min_le_left _ _).trans (hnorm.trans (le_of_eq (by simp [freeMark])))
  · refine (min_le_right _ _).trans
      (htri _ _ _ _ (hq1 z hre him hne) ?_ (min_le_left _ _))
    simp only [freeMark, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [dist_neg_neg, dist_eq_norm, ← sub_mul, ← ofReal_sub, norm_mul, norm_I, mul_one,
      norm_real, add_sub_cancel_left, Real.norm_of_nonneg hη.1]
    exact hη.2
  · refine (min_le_right _ _).trans
      (htri _ _ _ _ (hq2 z hre him hne) ?_ (min_le_right _ _))
    simp only [freeMark, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [dist_eq_norm, ← sub_mul, ← ofReal_sub, norm_mul, norm_I, mul_one, norm_real,
      add_sub_cancel_left, Real.norm_of_nonneg hη.1]
    exact hη.2

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η t : ℝ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {h : IsFreeScale τ (t ^ 40)}
  {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}

open Classical in
/-- **A tuple of either kind of times** at the point `z` of the quadrant. -/
theorem IsFreeNeckModel.tuple_facts (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
    (hO' : ∀ x ∈ O', (points x).Nodup ∧ (points x).countP (· ∈ coordDisc S.coord 3) = 1)
    (hOO' : O ⊆ O') {a : Bool} {c : ℕ} {X : Fin (2 * c) → ℝ} {z : ℂ} {C : ℝ}
    (hC : C * t ^ 40 < t ^ 20) {y : SymmetricProductSpace P.D.Surface (P.D.d + 1)}
    (hy : ((points y).countP (· ∈ coordDisc S.coord (t ^ 6)) = 1 ∧
        (∀ e ∈ points y, e ∈ coordDisc S.coord (t ^ 6) → ‖S.coord.coord 0 e‖ ≤ t ^ 26) ∧
        freePoly (innerWeight a τ) X z ≠ 0 ∧
        scaledInnerValue S.coord t y = innerQuotient a τ X z) ∨
      ((points y).countP (· ∈ coordDisc S.coord 1) = 2 ∧
        (∀ x : SymmetricProductSpace P.D.Surface P.D.d,
          points x = S.coord.point 0 ::ₘ (points y).filter (· ∉ coordDisc S.coord 1) → x ∈ O) ∧
        (C⁻¹ * t ^ 40 ≤ ‖(discValues S.coord 1 y).prod‖ ∧
          ‖(discValues S.coord 1 y).prod‖ ≤ C * t ^ 40) ∧
        (freePoly (innerWeight a τ) X z = 0 → pairSum β (discValues S.coord 1 y) = 0) ∧
        (discValues S.coord 1 y).prod * freePoly (innerWeight a τ) X z =
          (t ^ 40 : ℝ) * innerSign a * pairSum β (discValues S.coord 1 y) *
            freePoly (innerWeight a τ) X (-z))) :
    y ∈ pairRegion S.coord β (t ^ 10) ∪ innerRegion S.coord (t ^ 10) ∧
      (y ∉ innerRegion S.coord (t ^ 10) →
        (∀ x : SymmetricProductSpace P.D.Surface P.D.d,
          points x = S.coord.point 0 ::ₘ (points y).filter (· ∉ coordDisc S.coord 1) → x ∈ O) ∧
        C⁻¹ * t ^ 40 ≤ ‖(discValues S.coord 1 y).prod‖ ∧
          ‖(discValues S.coord 1 y).prod‖ ≤ C * t ^ 40) ∧
      (y ∈ innerRegion S.coord (t ^ 10) → ∀ w ∈ points y, w ∈ coordDisc S.coord (t ^ 10) →
        freePoly (innerWeight a τ) X z ≠ 0 ∧
        S.coord.coord 0 w = (t ^ 40 : ℝ) * innerQuotient a τ X z ∧
        (‖S.coord.coord 0 w‖ ≤ t ^ 26 ∨
          ∃ e ∈ points (freeProjection S.coord β (t ^ 10) y), e ∈ (S.coord.coord 0).source)) ∧
      (y ∈ pairRegion S.coord β (t ^ 10) →
        (discValues S.coord 1 y).prod * freePoly (innerWeight a τ) X z =
          (t ^ 40 : ℝ) * innerSign a * pairSum β (discValues S.coord 1 y) *
            freePoly (innerWeight a τ) X (-z)) := by
  have ht := hM.pos
  have hl0 : ((t ^ 40 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (pow_pos ht _).ne'
  rcases hy with ⟨h1, hle, hP, hE⟩ | ⟨h2, hO, hb, h0, hrel⟩
  · obtain ⟨hin, hval⟩ := hM.mem_innerRegion_of_countP h1 hle
    refine ⟨Or.inr hin, fun h => absurd hin h, fun _ w hw hw10 => ⟨hP, by rw [hval w hw hw10, hE],
      Or.inl (hle w hw (coordDisc_mono S.coord
        (pow_le_pow_of_le_one ht.le (by linarith [hM.lt_half]) (by norm_num)) hw10))⟩, fun hp => ?_⟩
    have h2 : (points y).countP (· ∈ coordDisc S.coord 1) = 2 := by
      obtain ⟨x, r, hyr, hr, hx, -, -⟩ := hp
      rw [hyr, Multiset.countP_add, Multiset.countP_eq_zero.2 fun e he he1 =>
        hr e he (subset_closure (coordDisc_mono S.coord one_le_two he1)),
        Multiset.countP_eq_card.2 hx, card_points]
    obtain ⟨e, -, -, -, -, hZ, hprod⟩ := hM.pair_values h1 hle h2
    rw [hE, innerQuotient_eq, freeQuotient, div_eq_iff hl0] at hprod
    rw [hprod, hZ]
    field_simp
  · have hp := hM.mem_pairRegion_of_countP hO' hOO' h2 hO (hb.2.trans_lt hC)
    refine ⟨Or.inl hp, fun _ => ⟨hO, hb⟩, fun hin w hw hw10 => ?_, fun _ => hrel⟩
    obtain ⟨e, hes, hep, he0, hZ, hprod⟩ := hM.pair_values_of_innerRegion hin h2 hw hw10
    have hP : freePoly (innerWeight a τ) X z ≠ 0 := fun h => he0 (hZ ▸ h0 h)
    refine ⟨hP, ?_, Or.inr ⟨e, hep, hes⟩⟩
    rw [hprod, hZ] at hrel
    rw [innerQuotient_eq, freeQuotient, mul_div_assoc', mul_div_assoc', eq_div_iff hP]
    exact mul_left_cancel₀ he0 (by linear_combination hrel)

open Classical in
/-- **Exactness.** -/
theorem FreeSetup.exists_free_exactness (S : FreeSetup P A J j₀)
    (hO' : ∀ x ∈ O', (points x).Nodup ∧ (points x).countP (· ∈ coordDisc S.coord 3) = 1)
    (hOO' : O ⊆ O') {c : ℕ} {p : Fin c → ℂ} (hp : Function.Injective p)
    (hq : ∀ i, p i ∈ quadrant) {g : Fin c → ℂ → ℂ} (hg : ∀ i, AnalyticAt ℂ (g i) (p i))
    (hg0 : ∀ i, g i (p i) = 0) (hg1 : ∀ i, deriv (g i) (p i) ≠ 0) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀,
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ (h : IsFreeScale τ (t ^ 40)) (χ : P.D.Surface → ℝ) (β : ℝ → ℝ)
        (A' : AnalyticData (freePairData S.target S.disjoint h).addPair)
        (J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
          (SymmetricProductSpace P.D.Surface (P.D.d + 1))),
        IsFreeNeckModel S τ η O O' t h χ β A' J' →
        ∀ (x y : P.D.Generator) (a' a : Bool)
          (φ : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
            (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
            (freeGenerators S.target S.disjoint h (x, a')).1
            (freeGenerators S.target S.disjoint h (y, a)).1),
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
          (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
          (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
          (freeGenerators S.target S.disjoint h (x, a')).1
          (freeGenerators S.target S.disjoint h (y, a)).1 φ,
        ∀ nA nB : ℕ, nA + nB ≤ c →
        IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
          (range ∘ (freePairData S.target S.disjoint h).addPair.upper) (S.coord.point 0) φ 0 →
        IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
          (range ∘ (freePairData S.target S.disjoint h).addPair.upper)
          (freePoint S.coord (t ^ 40) (-I / (τ : ℂ))) φ nA →
        IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
          (range ∘ (freePairData S.target S.disjoint h).addPair.upper)
          (freePoint S.coord (t ^ 40) ((τ : ℂ) * I)) φ nB →
        ∀ σ : ℝ, IsNearPairs S O t
          (fun z => diskExtension (translate σ u) (quadrantDisc z)) p g ρ r ε →
        a' = a ∧ ∃ C₁ C₂ : ℝ, 2 * t ≤ C₁ ∧ t * C₂ ≤ 1 ∧
          (∀ q ∈ strip,
            stripForm u q ∈ pairRegion S.coord β (t ^ 10) ∪ innerRegion S.coord (t ^ 10)) ∧
          (∀ q ∈ strip, stripForm u q ∈ pairRegion S.coord β (t ^ 10) →
            stripForm u q ∉ innerRegion S.coord (t ^ 10) →
            (∀ z : SymmetricProductSpace P.D.Surface P.D.d,
              points z = S.coord.point 0 ::ₘ
                (points (stripForm u q)).filter (· ∉ coordDisc S.coord 1) → z ∈ O) ∧
            C₁ * t ^ 40 ≤ ‖(discValues S.coord 1 (stripForm u q)).prod‖ ∧
            ‖(discValues S.coord 1 (stripForm u q)).prod‖ ≤ C₂ * t ^ 40) ∧
          (∀ q ∈ strip, stripForm u q ∈ innerRegion S.coord (t ^ 10) →
            (∀ e ∈ points (stripForm u q), e ∈ coordDisc S.coord (t ^ 10) → χ e = 1) ∨
              ∀ v, flatPath J q.1 (freeProjection S.coord β (t ^ 10) (stripForm u q)) v =
                Complex.I • v) ∧
          ∃ (qs : Fin c → ℂ) (X : Fin (2 * c) → ℝ), (∀ i, dist (qs i) (p i) < r) ∧
            Function.Injective qs ∧
            (∀ w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d),
              (∀ q ∈ strip,
                stripForm w q = freeProjection S.coord β (t ^ 10) (stripForm u q)) →
              ∀ i, S.coord.point 0 ∈ points (diskExtension (translate σ w) (quadrantDisc (qs i)))) ∧
            (∀ z ∈ closedQuadrant,
              freePoly (innerWeight a τ) X z = 0 ↔ z ∈ Finset.univ.image qs) ∧
            ∀ w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d),
              (∀ q ∈ strip,
                stripForm w q = freeProjection S.coord β (t ^ 10) (stripForm u q)) →
              IsFreeShape S.coord β (t ^ 10) (t ^ 40) a τ X (translate σ w) (translate σ u) := by
  obtain ⟨δs, hδs, hedge⟩ : ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, s < δ ∨ 1 - δ < s →
      ∀ (x : SymmetricProductSpace P.D.Surface P.D.d) (v : Fin P.D.d → ℂ),
        J s x v = Complex.I • v := by
    obtain ⟨h0, h1⟩ := eventually_sup.1 S.eq_I_edge
    obtain ⟨d₀, hd₀, h0⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h0)
    obtain ⟨d₁, hd₁, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
    refine ⟨min 1 (min d₀ d₁), ⟨lt_min one_pos (lt_min hd₀ hd₁), min_le_left _ _⟩,
      fun s hs hse => ?_⟩
    rcases hse with hse | hse
    · refine h0 ?_ hs
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hse.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · refine h1 ?_ hs
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      linarith [(min_le_right (1 : ℝ) (min d₀ d₁)).trans (min_le_right d₀ d₁)]
  set δ := Real.sin (π / 2 * δs) with hδdef
  have hδ : 0 < δ := Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hδs.1) (by nlinarith [Real.pi_pos, hδs.2])
  filter_upwards [exists_marks_bound hp hq,
    S.exists_quotient_of_near_pairs (O := O) (O' := O') hp hq hg hg0 hg1,
    Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with τ hmk hquot hτ
  choose ηa hηa ρa hρa hma using fun a => hmk a δ hδ
  refine ⟨min (ηa true) (ηa false), lt_min (hηa _) (hηa _), fun η hη => ?_⟩
  have hball : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, closedBall (p i) ρ ⊆ quadrant := eventually_all.2
    fun i => eventually_nhdsWithin_of_eventually_nhds
      (eventually_closedBall_subset (isOpen_quadrant.mem_nhds (hq i)))
  have hinj : ∀ᶠ q in 𝓝 p, ∀ i j, i ≠ j → q i ≠ q j := eventually_all.2 fun i =>
    eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      · exact ((isOpen_ne_fun (continuous_apply i) (continuous_apply j)).eventually_mem
          (show p i ≠ p j from hp.ne hij)).mono fun _ h _ => h
  filter_upwards [hquot _ ((eventually_all.2 hma).and hinj), hball] with ρ hquotρ hρq
  filter_upwards [hquotρ] with r ⟨hrρ, ε, hε, hev⟩
  refine ⟨ε, hε, ?_⟩
  have htk : ∀ᶠ t : ℝ in 𝓝[>] 0, (τ⁻¹ + τ) * t ^ 7 < 1 :=
    (((continuous_const.mul (continuous_id.pow 7)).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const one_pos
  filter_upwards [hev, htk, Ioo_mem_nhdsGT (lt_min (hρa true) (hρa false))] with t hevt htk htρ
  intro h χ β A' J' hM x y a' a φ u hu nA nB hn hm0 hmA hmB σ hnear'
  set u' := translate σ u with hu'def
  have hu' := translate_mem_moduliSpace hu σ
  have hstrip : ∀ q ∈ strip, stripForm u' q = stripForm u (q.1, q.2 + σ) := fun q hq =>
    NICE.stripForm_translate σ u hq
  have hsub : ∀ i, closedBall (p i) ρ ⊆ closedQuadrant := fun i z hz =>
    ⟨(hρq i hz).1.le, (hρq i hz).2.le⟩
  have ht7 := pow_pos hM.pos 7
  have hA := (hM.eventually_preimages_freePoint hτ hO' hu'
    (forms_ne_zero_centres hτ.1 _ (by simp)) (lt_of_le_of_lt (by
      rw [norm_div, norm_neg, norm_I, norm_real, Real.norm_of_nonneg hτ.1.le, one_div]
      nlinarith [hτ.1]) htk) hmA).mono fun w hw => And.intro hw.2.1 (Int.ofNat_le.1 hw.2.2)
  have hB := (hM.eventually_preimages_freePoint hτ hO' hu'
    (forms_ne_zero_centres hτ.1 _ (by simp)) (lt_of_le_of_lt (by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hτ.1.le]
      nlinarith [inv_pos.2 hτ.1]) htk) hmB).mono fun w hw =>
        And.intro hw.2.1 (Int.ofNat_le.1 hw.2.2)
  have h00 : ∀ z ∈ closedQuadrant, S.coord.point 0 ∉ points (diskExtension u' (quadrantDisc z)) :=
    fun z hz => hM.centre_notMem_points hτ hO' hu' hm0 hz
  obtain ⟨haa, qs, X, C, ⟨hqU, hqi⟩, hqr, hX, hout, ⟨hC1, hC2, hC3⟩, hin⟩ :=
    hevt η h χ β A' J' hM x y a' a φ u' hu' nA nB hn hA hB h00 hnear'
  -- the facts at every time of the translate
  have hfacts : ∀ q ∈ strip, _ := fun q hq =>
    have hz := quadrantTime_mem hq
    hM.tuple_facts hO' hOO' (a := a) (X := X) (z := quadrantTime q) hC3 (y := stripForm u' q)
      (by
        have hy : stripForm u' q = diskExtension u' (quadrantDisc (quadrantTime q)) := by
          rw [diskExtension_quadrantDisc_eq u' hz.1 hz.2, stripTime_quadrantTime hq]
        rw [hy]
        by_cases hm : quadrantTime q ∈ ⋃ i, ball (p i) r
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
          have hiρ := ball_subset_ball hrρ.le hi
          exact Or.inr ⟨hnear'.countP_pair i _ (ball_subset_closedBall hiρ),
            hnear'.others_mem i _ (ball_subset_closedBall hiρ), hin i _ hiρ⟩
        · exact Or.inl ⟨hnear'.countP_inner _ ⟨hz.1, hm⟩, hnear'.norm_inner_le _ ⟨hz.1, hm⟩,
            hout _ ⟨hz.1, hm⟩⟩)
  have hback : ∀ q ∈ strip, (q.1, q.2 - σ) ∈ strip ∧
      stripForm u' (q.1, q.2 - σ) = stripForm u q := fun q hq =>
    ⟨⟨hq.1, mem_univ _⟩, by
      rw [hstrip (q.1, q.2 - σ) ⟨hq.1, mem_univ _⟩, sub_add_cancel]⟩
  refine ⟨haa, C⁻¹, C, hC1, hC2, fun q hq => ?_, fun q hq hqp hqi => ?_, fun q hq hqi => ?_,
    qs, X, hqr, fun i j e => by_contra fun hne => hqi i j hne e, fun w hw i => ?_, hX,
    fun w hw => ?_⟩
  · obtain ⟨hq', he⟩ := hback q hq
    exact he ▸ (hfacts _ hq').1
  · obtain ⟨hq', he⟩ := hback q hq
    exact he ▸ (hfacts _ hq').2.1 (he.symm ▸ hqi)
  · obtain ⟨hq', he⟩ := hback q hq
    rw [← he] at hqi ⊢
    obtain ⟨-, -, hval, -⟩ := hfacts _ hq'
    set z := quadrantTime (q.1, q.2 - σ) with hz
    by_cases hsec : δ * ‖z‖ ≤ z.re ∧ δ * ‖z‖ ≤ z.im
    · by_cases hall : ∀ e ∈ points (stripForm u' (q.1, q.2 - σ)),
          e ∈ coordDisc S.coord (t ^ 10) → ‖S.coord.coord 0 e‖ ≤ t ^ 26
      · refine Or.inl fun e he he10 => ?_
        obtain ⟨hP, hev, -⟩ := hval hqi e he he10
        obtain ⟨-, hm⟩ := hqU a X hX η
          ⟨hη.1.le, hη.2.le.trans (by cases a <;> simp)⟩ z (quadrantTime_mem hq').1 hP
        refine hM.cutoff_one e he10.1 (hall e he he10) fun m => ?_
        rw [hev, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (pow_pos hM.pos _).ne'), ← dist_eq_norm]
        exact (htρ.2.le.trans (by cases a <;> simp)).trans (hm hsec.1 hsec.2 m)
      · push Not at hall
        obtain ⟨e, he, he10, hlt⟩ := hall
        obtain ⟨-, -, h26 | ⟨e', he', hes⟩⟩ := hval hqi e he he10
        · exact absurd h26 hlt.not_ge
        · exact Or.inr fun v => S.apply_eq_I hq.1 ⟨e', he', hes⟩ v
    · refine Or.inr fun v => hedge q.1 hq.1 ?_ _ v
      obtain ⟨hre, him⟩ := quadrantTime_re_im (q.1, q.2 - σ)
      rw [hz, norm_quadrantTime, hre, him] at hsec
      have hpos := Real.exp_pos (π / 2 * (q.2 - σ))
      have hπ := Real.pi_pos
      rcases not_and_or.1 hsec with hs | hs <;> rw [not_le, mul_comm δ] at hs
      · refine Or.inl (lt_of_not_ge fun hge => ?_)
        have hlt : Real.sin (π / 2 * q.1) < δ := lt_of_mul_lt_mul_left hs hpos.le
        refine hlt.not_ge (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ (by gcongr))
        · nlinarith [hδs.1]
        · nlinarith [hq.1.2]
      · refine Or.inr (lt_of_not_ge fun hge => ?_)
        have hlt : Real.cos (π / 2 * q.1) < δ := lt_of_mul_lt_mul_left hs hpos.le
        refine hlt.not_ge ?_
        rw [hδdef, ← Real.sin_pi_div_two_sub]
        refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
        · nlinarith [hδs.1]
        · nlinarith [hq.1.1]
        · nlinarith
  · have hzρ : qs i ∈ ball (p i) ρ := mem_ball.2 ((hqr i).trans hrρ)
    have hzc := hsub i (ball_subset_closedBall hzρ)
    have hz0 : qs i ≠ 0 := fun e => by
      have := (hρq i (ball_subset_closedBall hzρ)).1
      simp [e] at this
    have hq := (quadrantTime_stripTime hzc hz0).1
    have h2 := hnear'.countP_pair i _ (ball_subset_closedBall hzρ)
    have h0 := (hin i _ hzρ).2.1 ((hX _ hzc).2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simp only [diskExtension_quadrantDisc_eq _ hzc hz0] at h2 h0 ⊢
    rw [Multiset.countP_eq_card_filter] at h2
    obtain ⟨e₁, e₂, he⟩ := Multiset.card_eq_two.1 h2
    have he' : ∀ e ∈ ({e₁, e₂} : Multiset P.D.Surface), e ∈ coordDisc S.coord 1 := fun e hm =>
      (Multiset.mem_filter.1 (he.symm ▸ hm)).2
    obtain ⟨hpts, hv⟩ := points_freeProjection_of_pair (β := β) (ρ := t ^ 10)
      (r := (points (stripForm u' (stripTime (qs i)))).filter (· ∉ coordDisc S.coord 1))
      (by rw [← he, Multiset.filter_add_not]) (he' e₁ (by simp)) (he' e₂ (by simp))
      fun e hm => (Multiset.mem_filter.1 hm).2
    rw [NICE.stripForm_translate σ w hq,
      hw ((stripTime (qs i)).1, (stripTime (qs i)).2 + σ) ⟨hq.1, mem_univ _⟩, ← hstrip _ hq, hpts,
      ← hv, h0, ← S.coord.coord_point 0, (S.coord.coord 0).left_inv (S.coord.point_mem 0)]
    exact Multiset.mem_cons_self _ _
  · refine ⟨fun q hq => (hfacts q hq).1, fun q hq => ?_, fun q hq hqi e he he10 =>
      ((hfacts q hq).2.2.1 hqi e he he10).2.1, fun q hq hqp => (hfacts q hq).2.2.2 hqp⟩
    rw [hstrip q hq, NICE.stripForm_translate σ w hq]
    exact (hw (q.1, q.2 + σ) ⟨hq.1, mem_univ _⟩).symm

end FloerAnalysis.Link

end
