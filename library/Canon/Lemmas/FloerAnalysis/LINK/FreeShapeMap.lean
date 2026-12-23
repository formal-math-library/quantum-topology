/-
The disc of a small free pair over a disc of the diagram.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FloerAnalysis.BP.PairClass
import Canon.Lemmas.FloerAnalysis.LINK.FreeConfined
import Canon.Lemmas.FloerAnalysis.LINK.FreeLift
import Canon.Lemmas.FloerAnalysis.LINK.FreeTori
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The disc of the shape

Let `v` be a disc of index at most one of a good path, with bounds `C`, and `t` small.  Where a
point of `v` is within `1 / C` of the centre it is alone there, and the pairs over it with the
product `± t ^ 40` times its coordinate times the quotient are unique; the product is smooth also
at the crossings, the poles of the quotient being simple.  Elsewhere the point of coordinate
`t ^ 40` times the inner quotient is appended.  The two agree where both apply and fit together
to a Whitney disc of the pair, smooth inside, of the shape of `v`.

## Main results

* `FloerAnalysis.Link.FreeSetup.contDiffAt_crossing_product`: the product at the crossings.
* `FloerAnalysis.Link.IsFreeNeckModel.exists_shape_map`: the map of the strip.
* `FloerAnalysis.Link.IsFreeNeckModel.exists_shape_disc`: the disc of the shape.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Link

/-! ### Tuples -/

section Coordinates

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c : BoundaryCoordinates X 1} {d : ℕ} {β : ℝ → ℝ} {ρ : ℝ}

omit [RiemannSurface X] in
open Classical in
/-- A tuple with one point inside `‖ζ‖ < ρ` appended to one outside `‖ζ‖ ≤ 2 ρ` is in the second
region, over the latter and with the coordinate of the point as inner coordinate. -/
theorem inner_appendPoint (hρ' : 2 * ρ ≤ 1) (h1 : ∀ r ≤ ρ, β r = 1)
    (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) {x : SymmetricProductSpace X d} {e : X}
    (hx : ∀ a ∈ points x, a ∈ (coordOuter c (2 * ρ)).target) (he : e ∈ coordDisc c ρ) :
    appendPoint (x, e) ∈ innerRegion c ρ ∧ freeProjection c β ρ (appendPoint (x, e)) = x ∧
      innerValue c ρ (appendPoint (x, e)) = c.coord 0 e := by
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 he.2)
  set Θ := Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
    (disjoint_coordOuter_coordDisc c _)
  have hsrc : (x, e) ∈ Θ.source := (Stab.mem_splitChart_source _ _ _).2
    ⟨hx, coordDisc_mono c (by linarith) he⟩
  have hΘ : Θ (x, e) = appendPoint (x, e) :=
    SymmetricProductSpace.ext (by rw [points_splitChart_coordOuter, points_appendPoint])
  have hs : Θ.symm (appendPoint (x, e)) = (x, e) := by rw [← hΘ]; exact Θ.left_inv hsrc
  have hy : appendPoint (x, e) ∈ innerRegion c ρ := ⟨hΘ ▸ Θ.map_source hsrc, by
    rw [mem_preimage, hs]; exact ⟨mem_univ _, he⟩⟩
  refine ⟨hy, ?_, ?_⟩
  · rw [freeProjection_of_inner hρ' h1 h0 hy, hs]
  · rw [innerValue, hs]

omit [Nonempty X] in
open Classical in
/-- A point alone in the disc of radius three: the others avoid the closed disc of radius two. -/
theorem exists_cons_of_single (hc : (c.coord 0).target = ball 0 4) {z : SymmetricProductSpace X d}
    (h : (points z).countP (· ∈ coordDisc c 3) = 1) {w : X} (hw : w ∈ points z)
    (hw1 : w ∈ coordDisc c 1) :
    ∃ r, points z = w ::ₘ r ∧ (∀ a ∈ r, a ∈ (closure (coordDisc c 2))ᶜ) ∧
      discValues c 1 z = {c.coord 0 w} := by
  obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem hw
  have hw3 : w ∈ coordDisc c 3 := coordDisc_mono c (by norm_num) hw1
  rw [hr, Multiset.countP_cons_of_pos _ hw3, Nat.add_eq_right, Multiset.countP_eq_zero] at h
  refine ⟨r, hr, fun a ha => mem_coordOuter hc (by norm_num) fun hs => lt_of_not_ge fun hle =>
    h a ha ⟨hs, mem_ball_zero_iff.2 (by linarith)⟩, ?_⟩
  have hr1 : r.filter (· ∈ coordDisc c 1) = 0 :=
    Multiset.filter_eq_nil.2 fun a ha hd => h a ha (coordDisc_mono c (by norm_num) hd)
  rw [discValues, hr, Multiset.filter_cons_of_pos _ hw1, hr1]
  simp

open Classical in
/-- Near a tuple with a point alone in the disc the coordinate of that point is smooth. -/
theorem contMDiffAt_discSum_single (hc : (c.coord 0).target = ball 0 4)
    {z : SymmetricProductSpace X d} (h : (points z).countP (· ∈ coordDisc c 3) = 1) {w : X}
    (hw : w ∈ points z) (hw1 : w ∈ coordDisc c 1) :
    ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => (discValues c 1 y).sum) z := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := by
    have := congrArg Multiset.card (Multiset.exists_cons_of_mem hw).choose_spec
    rw [card_points, Multiset.card_cons] at this
    exact ⟨_, this⟩
  obtain ⟨r, hr, hrout, -⟩ := exists_cons_of_single hc h hw hw1
  set Θ := Stab.splitChart (d := m) (coordOuter c (2 * 1)) (isOpen_coordDisc c (2 * 1))
    (disjoint_coordOuter_coordDisc c _)
  have hw2 : w ∈ coordDisc c (2 * 1) := coordDisc_mono c (by norm_num) hw1
  have hT : z ∈ Θ.target := (Stab.mem_splitChart_target_iff _ _ _).2 ⟨fun a ha => by
    rw [hr, Multiset.mem_cons] at ha
    rcases ha with rfl | ha
    · exact Or.inr hw2
    · exact Or.inl (by rw [mul_one]; exact hrout a ha),
    by
      rw [hr, Multiset.countP_cons_of_pos _ hw2, Multiset.countP_eq_zero.2 fun a ha hd =>
        hrout a ha (subset_closure (by rwa [mul_one] at hd))]⟩
  have hin : z ∈ innerRegion c 1 := by
    refine ⟨hT, mem_univ _, ?_⟩
    rw [← (Stab.snd_splitChart_symm_spec _ _ _ hT).2.2 w hw hw2]
    exact hw1
  refine (contMDiffOn_innerValue.contMDiffAt
    (isOpen_innerRegion.mem_nhds hin)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_innerRegion.mem_nhds hin] with y hy
  have hpts : points y = (Θ.symm y).2 ::ₘ points (Θ.symm y).1 := by
    conv_lhs => rw [← Θ.right_inv hy.1, ← Prod.mk.eta (p := Θ.symm y)]
    exact points_splitChart_coordOuter _ _
  have hout : (points (Θ.symm y).1).filter (· ∈ coordDisc c 1) = 0 :=
    Multiset.filter_eq_nil.2 fun a ha hd => disjoint_left.1 (disjoint_coordOuter_coordDisc c _)
      (((Stab.mem_splitChart_source _ _ _).1 (Θ.map_target hy.1)).1 a ha)
      (coordDisc_mono c (by norm_num) hd)
  rw [discValues, hpts, Multiset.filter_cons_of_pos _ (mem_prod.1 hy.2).2, hout]
  simp [innerValue]

end Coordinates

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η η₀ δ t C : ℝ} {a : Bool} {F : Finset ℂ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {h : IsFreeScale τ (t ^ 40)}
  {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  {x : Fin (2 * F.card) → ℝ}
  {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
  {x₀ y₀ : P.D.Generator}
  {ψ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x₀.1 y₀.1} {μ n : ℤ}

/-! ### The product at the crossings -/

/-- **The product at a crossing.**  The coordinate of the crossing point times the quotient,
continued to the pole by its limit, is smooth there. -/
theorem FreeSetup.contDiffAt_crossing_product (S : FreeSetup P A J j₀)
    (hμ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) ψ μ) (hμ1 : μ ≤ 1)
    (hn : IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (S.coord.point 0) ψ n)
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
      (torus (range ∘ P.D.upper)) x₀.1 y₀.1 ψ) (hne : ∃ z z', v z ≠ v z')
    (hB : IsDiscBound S O a τ η F x v C) (hQ : IsCrossingQuotient a τ δ η₀ F x)
    {Q : ℂ → ℂ}
    (hQd : ∀ z ∉ F, Q z = crossingValue S.coord v z * freeQuotient (innerWeight a τ) x z)
    (hQF : ∀ p ∈ F, Q p = limUnder (𝓝[≠] p)
      fun z => crossingValue S.coord v z * freeQuotient (innerWeight a τ) x z)
    {p : ℂ} (hp : p ∈ F) : ContDiffAt ℝ ∞ Q p := by
  classical
  obtain ⟨m, p', g, -, -, hp'q, hiff, hg⟩ := S.exists_crossing_times hμ hμ1 hn hv hne
  set γ := innerWeight a τ
  have hpq : p ∈ quadrant := hQ.subset hp
  have hpcl : p ∈ closedQuadrant := ⟨hpq.1.le, hpq.2.le⟩
  have hp0 : p ≠ 0 := fun h => by simp [h, quadrant] at hpq
  obtain ⟨hqs, hqe⟩ := quadrantTime_stripTime hpcl hp0
  obtain ⟨i, rfl⟩ := (hiff p hpcl).1 (by
    rw [diskExtension_quadrantDisc_eq v hpcl hp0]
    exact (hB.cross _ hqs).2 (by rwa [hqe]))
  obtain ⟨hga, hg0, -, hev⟩ := hg i
  -- the crossing value is the function `g i`
  have hval : ∀ᶠ z in 𝓝 (p' i), crossingValue S.coord v z = g i z := by
    filter_upwards [hev, isOpen_quadrant.eventually_mem hpq,
      hga.continuousAt.norm.eventually (eventually_lt_nhds (b := 1) (by simp [hg0]))]
      with z ⟨w, hw, hwv⟩ hzq hz1
    have hz0 : z ≠ 0 := fun h => by simp [h, quadrant] at hzq
    rw [diskExtension_quadrantDisc_eq v ⟨hzq.1.le, hzq.2.le⟩ hz0] at hw
    have hwm := Multiset.mem_filter.1 (hw ▸ Multiset.mem_singleton_self w :
      w ∈ (points (stripForm v (stripTime z))).filter (· ∈ coordDisc S.coord 3))
    have h1 : (points (stripForm v (stripTime z))).countP (· ∈ coordDisc S.coord 3) = 1 := by
      rw [Multiset.countP_eq_card_filter, hw, Multiset.card_singleton]
    obtain ⟨r, -, -, hd⟩ := exists_cons_of_single S.target h1 hwm.1
      ⟨hwm.2.1, mem_ball_zero_iff.2 (by rwa [hwv])⟩
    rw [crossingValue, hd, Multiset.sum_singleton, hwv]
  -- the quotient has a simple pole
  set N : ℂ → ℂ := fun z => freePoly γ x z
  have hNd : Differentiable ℂ N := by simp only [N, freePoly]; fun_prop
  have hN0 : N (p' i) = 0 := (hQ.zero _ hpcl).2 hp
  have hNq : ∀ z, z ≠ p' i → N z = (z - p' i) * dslope N (p' i) z := fun z _ => by
    rw [← smul_eq_mul, sub_smul_dslope, hN0, sub_zero]
  have hD : dslope N (p' i) (p' i) ≠ 0 := fun hD0 => by
    obtain ⟨r, -, hlim⟩ := hQ.simple _ hp
    have hdc : ContinuousAt (dslope N (p' i)) (p' i) :=
      continuousAt_dslope_same.2 (hNd _)
    have hneg : ContinuousAt (fun z => N (-z)) (p' i) :=
      (hNd.continuous.comp continuous_neg).continuousAt
    refine hQ.neg _ hpcl (tendsto_nhds_unique (l := 𝓝[≠] p' i)
      (hneg.tendsto.mono_left nhdsWithin_le_nhds) ?_)
    have h := hlim.mul (hdc.tendsto.mono_left nhdsWithin_le_nhds)
    rw [hD0, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_quadrant.eventually_mem hpq),
      nhdsWithin_le_nhds ((F.finite_toSet.subset (Set.sdiff_subset
        (s := (↑F : Set ℂ)) (t := {p' i}))).isClosed.isOpen_compl.mem_nhds (by simp))]
      with z hz hzq hzF
    have hNz : freePoly γ x z ≠ 0 := fun h0 =>
      hzF ⟨(hQ.zero _ ⟨hzq.1.le, hzq.2.le⟩).1 h0, hz⟩
    have := hNq z hz
    simp only [N, γ] at this hNz ⊢
    rw [freeQuotient]
    field_simp
    linear_combination freePoly γ x (-z) * this.symm
  -- the limit
  set Φ : ℂ → ℂ := fun z => dslope (g i) (p' i) z * (N (-z) / dslope N (p' i) z)
  have hgd : AnalyticAt ℂ (dslope (g i) (p' i)) (p' i) := by
    obtain ⟨s, hs, hgs⟩ : ∃ s ∈ 𝓝 (p' i), DifferentiableOn ℂ (g i) s := by
      obtain ⟨r, hr, hball⟩ := hga.exists_ball_analyticOnNhd
      exact ⟨_, ball_mem_nhds _ hr, hball.differentiableOn⟩
    exact ((Complex.differentiableOn_dslope hs).2 hgs).analyticAt hs
  have hNa : AnalyticAt ℂ (dslope N (p' i)) (p' i) :=
    ((Complex.differentiableOn_dslope univ_mem).2 hNd.differentiableOn).analyticAt univ_mem
  have hΦ : AnalyticAt ℂ Φ (p' i) :=
    hgd.mul (((hNd.comp differentiable_neg).analyticAt _).div hNa hD)
  have heq : ∀ᶠ z in 𝓝 (p' i), z ≠ p' i →
      z ∉ F ∧ crossingValue S.coord v z * freeQuotient γ x z = Φ z := by
    filter_upwards [hval, isOpen_quadrant.eventually_mem hpq,
      (F.finite_toSet.subset (Set.sdiff_subset
        (s := (↑F : Set ℂ)) (t := {p' i}))).isClosed.isOpen_compl.mem_nhds
        (show p' i ∈ ((↑F : Set ℂ) \ {p' i})ᶜ by simp)] with z hz hzq hzF hne
    refine ⟨fun hm => hzF ⟨hm, hne⟩, ?_⟩
    have hgz : g i z = (z - p' i) * dslope (g i) (p' i) z := by
      rw [← smul_eq_mul, sub_smul_dslope, hg0, sub_zero]
    have hsub : z - p' i ≠ 0 := sub_ne_zero.2 hne
    rw [hz, hgz, freeQuotient, show freePoly γ x z = _ from hNq z hne]
    simp only [Φ, N]
    field_simp
  have hQp : Q (p' i) = Φ (p' i) := by
    rw [hQF _ hp]
    refine ((hΦ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_).limUnder_eq
    filter_upwards [nhdsWithin_le_nhds heq, self_mem_nhdsWithin] with z hz hz' using (hz hz').2.symm
  refine ((hΦ.contDiffAt (n := ω)).restrict_scalars ℝ).of_le le_top |>.congr_of_eventuallyEq ?_
  filter_upwards [heq] with z hz
  by_cases hzp : z = p' i
  · rw [hzp, hQp]
  · rw [hQd z (hz hzp).1, (hz hzp).2]

/-! ### The disc -/

/-- A point within `1 / C` of the centre: the time is interior, the others avoid the closed disc
of radius two and the crossing value is its coordinate. -/
theorem IsDiscBound.exists_near (hB : IsDiscBound S O a τ η F x v C) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hG : ∃ w ∈ points (stripForm v q), w ∈ coordDisc S.coord (1 / C)) :
    q ∈ interior strip ∧
      ∃ (w : P.D.Surface) (r : Multiset P.D.Surface), points (stripForm v q) = w ::ₘ r ∧
        w ∈ coordDisc S.coord (1 / C) ∧ w ∈ coordDisc S.coord 1 ∧
        (∀ b ∈ r, b ∈ (closure (coordDisc S.coord 2))ᶜ) ∧
        crossingValue S.coord v (quadrantTime q) = S.coord.coord 0 w := by
  classical
  obtain ⟨w, hw, hwd⟩ := hG
  have hw1 := coordDisc_mono S.coord
    ((div_le_one (by linarith [hB.one_lt] : (0 : ℝ) < C)).2 hB.one_lt.le) hwd
  obtain ⟨r, hr, hrout, hd⟩ := exists_cons_of_single S.target (hB.single q hq w hw hwd) hw hw1
  refine ⟨(hB.near q hq w hw hwd).1, w, r, hr, hwd, hw1, hrout, ?_⟩
  rw [crossingValue, stripTime_quadrantTime hq, hd, Multiset.sum_singleton]

/-- Near the centre the coordinate times the quotient, continued to the poles, is at most `C`. -/
theorem IsDiscBound.norm_crossing_product_le (hB : IsDiscBound S O a τ η F x v C)
    (hF : ↑F ⊆ quadrant) {Q : ℂ → ℂ}
    (hQd : ∀ z ∉ F, Q z = crossingValue S.coord v z * freeQuotient (innerWeight a τ) x z)
    (hQs : ∀ p ∈ F, ContinuousAt Q p) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hG : ∃ w ∈ points (stripForm v q), w ∈ coordDisc S.coord (1 / C)) :
    ‖Q (quadrantTime q)‖ ≤ C := by
  have hoff : ∀ q ∈ strip, (∃ w ∈ points (stripForm v q), w ∈ coordDisc S.coord (1 / C)) →
      quadrantTime q ∉ F → ‖Q (quadrantTime q)‖ ≤ C := fun q hq hG hqF => by
    obtain ⟨-, w, r, hr, -, hw1, -, hcv⟩ := hB.exists_near hq hG
    rw [hQd _ hqF, hcv]
    exact hB.upper q hq hqF w (hr ▸ Multiset.mem_cons_self _ _) hw1
  by_cases hqF : quadrantTime q ∈ F
  swap
  · exact hoff q hq hG hqF
  set p := quadrantTime q
  have hpq : p ∈ quadrant := hF hqF
  have hsub : quadrant ⊆ closedQuadrant \ {0} := fun z hz =>
    ⟨⟨hz.1.le, hz.2.le⟩, fun h => by rw [mem_singleton_iff.1 h] at hz; exact lt_irrefl _ hz.1⟩
  have hpre : ∀ᶠ z in 𝓝 p,
      ∃ w ∈ points (stripForm v (stripTime z)), w ∈ coordDisc S.coord (1 / C) := by
    have hT : Tendsto stripTime (𝓝[quadrant] p) (𝓝[strip] q) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz =>
        (quadrantTime_stripTime (hsub hz).1 (hsub hz).2).1⟩
      have := ((continuousOn_stripTime p (hsub hpq)).mono hsub).tendsto
      rwa [stripTime_quadrantTime hq] at this
    have := ((StripDisc.continuousOn_stripForm v q hq).tendsto.comp hT).eventually
      ((isOpen_setOf_exists_mem (isOpen_coordDisc S.coord (1 / C))).mem_nhds hG)
    rwa [isOpen_quadrant.nhdsWithin_eq hpq] at this
  refine le_of_tendsto ((hQs p hqF).norm.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {p}ᶜ))) ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_quadrant.mem_nhds hpq),
    nhdsWithin_le_nhds hpre, self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((F.finite_toSet.subset (Set.sdiff_subset
      (s := (↑F : Set ℂ)) (t := {p}))).isClosed.isOpen_compl.mem_nhds (by simp))]
    with z h1 h2 h3 h4
  obtain ⟨hm, hz⟩ := quadrantTime_stripTime (hsub h1).1 (hsub h1).2
  have := hoff _ hm h2 (by rw [hz]; exact fun h => h4 ⟨h, h3⟩)
  rwa [hz] at this

/-- Where no point of `v` is in the closed disc of radius `2 t ^ 10` the time is off the poles
and the point of coordinate `t ^ 40` times the inner quotient is within `t ^ 10` of the centre. -/
theorem IsFreeNeckModel.appended_point_mem (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
    (htC : 12 * C * t ≤ 1) (hB : IsDiscBound S O a τ η F x v C) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hU : ∀ b ∈ points (stripForm v q), b ∈ (coordOuter S.coord (2 * t ^ 10)).target) :
    quadrantTime q ∉ F ∧
      freePoint S.coord (t ^ 40) (innerQuotient a τ x (quadrantTime q)) ∈
        coordDisc S.coord (t ^ 10) ∧
      ((t ^ 40 : ℝ) : ℂ) * innerQuotient a τ x (quadrantTime q) ∈ (S.coord.coord 0).target := by
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  obtain ⟨f1, -, -, -, -, -⟩ := small_facts hM.pos hM.lt_half hB.one_lt htC
  have hl : (0 : ℝ) < t ^ 40 := pow_pos hM.pos 40
  set c := S.coord
  set ρ := t ^ 10
  have hqF : quadrantTime q ∉ F := fun hF => disjoint_left.1 (disjoint_coordOuter_coordDisc c _)
    (hU _ ((hB.cross q hq).2 hF))
    ⟨c.point_mem 0, by rw [mem_preimage, c.coord_point 0]; exact mem_ball_self (by linarith)⟩
  have hQb : ‖freeQuotient (innerWeight a τ) x (quadrantTime q)‖ * (2 * ρ) ≤ C := by
    by_cases hex : ∃ w ∈ points (stripForm v q), w ∈ coordDisc c 1
    · obtain ⟨w, hw, hw1⟩ := hex
      refine le_trans ?_ (hB.upper q hq hqF w hw hw1)
      rw [norm_mul, mul_comm ‖c.coord 0 w‖]
      exact mul_le_mul_of_nonneg_left (le_norm_of_mem_coordOuter (hU w hw) hw1.1) (norm_nonneg _)
    · push Not at hex
      exact (mul_le_of_le_one_right (norm_nonneg _) (by linarith)).trans (hB.outer q hq hex)
  have hE : ‖((t ^ 40 : ℝ) : ℂ) * innerQuotient a τ x (quadrantTime q)‖ < ρ := by
    have hσ : ‖innerSign a‖ = 1 := by cases a <;> simp [innerSign]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le, innerQuotient_eq, norm_mul, hσ,
      one_mul]
    refine lt_of_mul_lt_mul_right (a := 2 * ρ) ?_ (by positivity)
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hQb hl.le).trans_lt ?_
    rw [mul_comm]
    nlinarith [pow_pos hρ 2]
  have ht : ((t ^ 40 : ℝ) : ℂ) * innerQuotient a τ x (quadrantTime q) ∈ (c.coord 0).target := by
    rw [S.target, mem_ball_zero_iff]
    linarith
  exact ⟨hqF, ⟨(c.coord 0).map_target ht, by
    rw [mem_preimage, freePoint, (c.coord 0).right_inv ht]; exact mem_ball_zero_iff.2 hE⟩, ht⟩

/-- The quotient is smooth off the poles. -/
theorem IsCrossingQuotient.contDiffAt (hQ : IsCrossingQuotient a τ δ η₀ F x) {z : ℂ}
    (hz : z ∈ closedQuadrant) (hzF : z ∉ F) :
    ContDiffAt ℝ ∞ (freeQuotient (innerWeight a τ) x) z := by
  have hp : ∀ s : ℂ, ContDiff ℂ ω fun z => freePoly (innerWeight a τ) x (s * z) := fun s => by
    unfold freePoly
    fun_prop
  have h1 := hp 1
  have h2 := hp (-1)
  simp only [one_mul, neg_one_mul] at h1 h2
  exact (((h2.contDiffAt.div h1.contDiffAt fun h0 => hzF ((hQ.zero z hz).1 h0)).restrict_scalars
    ℝ).of_le le_top)

/-- The point of the quadrant depends smoothly on the time. -/
theorem contDiff_quadrantTime : ContDiff ℝ ∞ quadrantTime := by
  have : ContDiff ℂ ∞ fun w : ℂ => Complex.I * Complex.exp (-(π / 2 : ℝ) * Complex.I * w) := by
    fun_prop
  exact (this.restrict_scalars ℝ).comp (((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))))

open Classical in
/-- **The map of the strip.**  Over a disc with bounds, with a function continuing the coordinate
times the quotient smoothly to the poles, there is a map of the strip into the two regions over
it, of its shape, continuous, smooth inside, and appending the point of coordinate `t ^ 40` times
the inner quotient where no point of `v` is near the centre. -/
theorem IsFreeNeckModel.exists_shape_map (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
    (htC : 12 * C * t ≤ 1) (hB : IsDiscBound S O a τ η F x v C)
    (hQ : IsCrossingQuotient a τ δ η₀ F x)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin P.D.d → ℂ) ∞ (diskExtension v) (ball 0 1)) {Q : ℂ → ℂ}
    (hQd : ∀ z ∉ F, Q z = crossingValue S.coord v z * freeQuotient (innerWeight a τ) x z)
    (hQs : ∀ p ∈ F, ContDiffAt ℝ ∞ Q p) :
    ∃ f : ℝ × ℝ → SymmetricProductSpace P.D.Surface (P.D.d + 1),
      ContinuousOn f strip ∧
      (∀ q ∈ interior strip, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) ∞ f q) ∧
      (∀ q ∈ strip, f q ∈ pairRegion S.coord β (t ^ 10) ∪ innerRegion S.coord (t ^ 10)) ∧
      (∀ q ∈ strip, freeProjection S.coord β (t ^ 10) (f q) = stripForm v q) ∧
      (∀ q ∈ strip, f q ∈ innerRegion S.coord (t ^ 10) → ∀ w ∈ points (f q),
        w ∈ coordDisc S.coord (t ^ 10) → S.coord.coord 0 w =
          ((t ^ 40 : ℝ) : ℂ) * innerQuotient a τ x (quadrantTime q)) ∧
      (∀ q ∈ strip, f q ∈ pairRegion S.coord β (t ^ 10) →
        (discValues S.coord 1 (f q)).prod * freePoly (innerWeight a τ) x (quadrantTime q) =
          ((t ^ 40 : ℝ) : ℂ) * innerSign a * pairSum β (discValues S.coord 1 (f q)) *
            freePoly (innerWeight a τ) x (-quadrantTime q)) ∧
      ∀ q ∈ strip, (∀ b ∈ points (stripForm v q), b ∈ (coordOuter S.coord (2 * t ^ 10)).target) →
        f q = appendPoint (stripForm v q,
          freePoint S.coord (t ^ 40) (innerQuotient a τ x (quadrantTime q))) := by
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  obtain ⟨-, f2, -, -, f5, -⟩ := small_facts hM.pos hM.lt_half hB.one_lt htC
  have hl : (0 : ℝ) < t ^ 40 := pow_pos hM.pos 40
  set c := S.coord
  set ρ := t ^ 10
  set γ := innerWeight a τ
  have hvs : ∀ q ∈ interior strip,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin P.D.d → ℂ) ∞ (stripForm v) q := fun q hq => by
    rw [strip, interior_prod_eq, interior_Icc, interior_univ] at hq
    exact (StripDisc.contMDiffOn_stripForm hsm).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
  have hvc : ContinuousOn (stripForm v) strip := StripDisc.continuousOn_stripForm v
  set G : Set (SymmetricProductSpace P.D.Surface P.D.d) :=
    {z | ∃ w ∈ points z, w ∈ coordDisc c (1 / C)}
  have hGo : IsOpen G := isOpen_setOf_exists_mem (isOpen_coordDisc c _)
  set U : Set (SymmetricProductSpace P.D.Surface P.D.d) :=
    {z | ∀ b ∈ points z, b ∈ (coordOuter c (2 * ρ)).target}
  have hUo : IsOpen U :=
    SymmetricProductSpace.isOpen_setOf_forall_mem (coordOuter c (2 * ρ)).open_target
  have hcov : ∀ z, z ∉ G → z ∈ U := fun z hz b hb =>
    mem_coordOuter S.target (by linarith) fun hs => lt_of_not_ge fun hle =>
      hz ⟨b, hb, hs, mem_ball_zero_iff.2 (by linarith)⟩
  set E : ℝ × ℝ → ℂ := fun q => ((t ^ 40 : ℝ) : ℂ) * innerQuotient a τ x (quadrantTime q)
  set y₂ : ℝ × ℝ → SymmetricProductSpace P.D.Surface (P.D.d + 1) := fun q =>
    appendPoint (stripForm v q, freePoint c (t ^ 40) (innerQuotient a τ x (quadrantTime q)))
  have hy₂ : ∀ q ∈ strip, stripForm v q ∈ U → y₂ q ∈ innerRegion c ρ ∧
      freeProjection c β ρ (y₂ q) = stripForm v q ∧ innerValue c ρ (y₂ q) = E q := by
    intro q hq hU
    obtain ⟨-, he, ht⟩ := hM.appended_point_mem htC hB hq hU
    obtain ⟨h1, h2, h3⟩ := inner_appendPoint hρ' hM.beta_one hM.beta_zero hU he
    exact ⟨h1, h2, h3.trans ((c.coord 0).right_inv ht)⟩
  -- the pairs
  set Pf : ℝ × ℝ → ℂ := fun q => ((t ^ 40 : ℝ) : ℂ) * innerSign a * Q (quadrantTime q)
  have hPs : ∀ q ∈ strip, stripForm v q ∈ G →
      16 * (1 / t ^ 11 * ρ + 1) * ‖Pf q‖ < ρ ^ 2 := fun q hq hG => by
    refine lift_small hM.pos hM.lt_half htC ?_
    have hσ : ‖innerSign a‖ = 1 := by cases a <;> simp [innerSign]
    simp only [Pf]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le, hσ, mul_one, mul_comm C]
    exact mul_le_mul_of_nonneg_left
      (hB.norm_crossing_product_le hQ.subset hQd (fun p hp => (hQs p hp).continuousAt) hq hG) hl.le
  have hex : ∀ q, ∃ y, q ∈ strip → stripForm v q ∈ G →
      y ∈ pairRegion c β ρ ∧ freeProjection c β ρ y = stripForm v q ∧
        (discValues c 1 y).prod = Pf q := by
    intro q
    by_cases hq : q ∈ strip ∧ stripForm v q ∈ G
    · obtain ⟨-, w, r, hr, -, hw1, hrout, -⟩ := hB.exists_near hq.1 hq.2
      obtain ⟨y, hy⟩ := exists_pair_lift S.target hρ f5 hM.contDiff_beta hM.beta_one hM.beta_zero
        hM.beta_mem hM.deriv_beta hr hw1 hrout (hPs q hq.1 hq.2)
      exact ⟨y, fun _ _ => hy⟩
    · exact ⟨y₂ q, fun h h' => absurd ⟨h, h'⟩ hq⟩
  choose Y hY using hex
  have hYu : ∀ q ∈ strip, stripForm v q ∈ G → ∀ y ∈ pairRegion c β ρ,
      freeProjection c β ρ y = stripForm v q → (discValues c 1 y).prod = Pf q → Y q = y := by
    intro q hq hG y hy hπ hpr
    obtain ⟨h1, h2, h3⟩ := hY q hq hG
    refine eq_of_pair_lift hρ f5 hM.contDiff_beta hM.beta_one hM.beta_zero hM.beta_mem hM.deriv_beta
      h1 hy (h2.trans hπ.symm) (h3.trans hpr.symm) ?_
    rw [h3]
    exact hPs q hq hG
  set f : ℝ × ℝ → SymmetricProductSpace P.D.Surface (P.D.d + 1) := fun q =>
    if stripForm v q ∈ G then Y q else y₂ q
  have hfU : ∀ q ∈ strip, stripForm v q ∈ U → f q = y₂ q := by
    intro q hq hU
    by_cases hG : stripForm v q ∈ G
    swap
    · exact if_neg hG
    simp only [f, if_pos hG]
    obtain ⟨h1, h2, h3⟩ := hy₂ q hq hU
    obtain ⟨-, w, r, hr, -, hw1, hrout, hcv⟩ := hB.exists_near hq hG
    have hp := mem_pairRegion_of_inner hρ' hM.beta_one hM.beta_zero h1
      (h2.symm ▸ hr) hw1 hrout
    refine hYu q hq hG _ hp h2 ?_
    rw [prod_eq_innerValue_mul hρ' hM.beta_one hM.beta_zero ⟨hp, h1⟩, h3]
    obtain ⟨-, b, hb, hb1, hbs⟩ := pairRegion_sum f5 hM.beta_mem hM.beta_zero hp
    rw [h2, hr] at hb
    rw [← hbs, (Multiset.mem_cons.1 hb).resolve_right fun h =>
      hrout b h (subset_closure (coordDisc_mono c one_le_two hb1))]
    simp only [Pf, E]
    rw [hQd _ (hM.appended_point_mem htC hB hq hU).1, hcv, innerQuotient_eq]
    ring
  -- smoothness and continuity
  have hPsm : ∀ q ∈ interior strip, stripForm v q ∈ G → ContDiffAt ℝ ∞ Pf q := by
    intro q hq hG
    have hqs := interior_subset hq
    refine contDiffAt_const.mul ?_
    by_cases hqF : quadrantTime q ∈ F
    · exact (hQs _ hqF).comp q contDiff_quadrantTime.contDiffAt
    obtain ⟨-, w, r, hr, hwd, hw1, -, -⟩ := hB.exists_near hqs hG
    have hwm : w ∈ points (stripForm v q) := hr ▸ Multiset.mem_cons_self _ _
    have hd := (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_discSum_single S.target
      (hB.single q hqs w hwm hwd) hwm hw1).comp q (hvs q hq)))
    refine (hd.mul ((hQ.contDiffAt (quadrantTime_mem hqs).1 hqF).comp q
      contDiff_quadrantTime.contDiffAt)) |>.congr_of_eventuallyEq ?_
    filter_upwards [(contDiff_quadrantTime.continuous.continuousAt).eventually_mem
      (F.finite_toSet.isClosed.isOpen_compl.mem_nhds hqF),
      mem_interior_iff_mem_nhds.1 hq] with q' h1 h2
    rw [Function.comp_apply, hQd _ h1]
    simp only [Function.comp_apply, crossingValue, stripTime_quadrantTime h2]
    rfl
  have hfs : ∀ q ∈ interior strip, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) ∞ f q := by
    intro q hq
    have hqs := interior_subset hq
    have hnb := mem_interior_iff_mem_nhds.1 hq
    by_cases hG : stripForm v q ∈ G
    · obtain ⟨h1, h2, h3⟩ := hY q hqs hG
      obtain ⟨L, hL, -, hLev⟩ := exists_eventually_pair_lift hρ f5 hM.contDiff_beta hM.beta_one
        hM.beta_zero hM.beta_mem hM.deriv_beta h1 (by rw [h3]; exact hPs q hqs hG)
      rw [h2, h3] at hL hLev
      have hm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓘(ℝ, Fin P.D.d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞
          (fun q => (stripForm v q, Pf q)) q :=
        (hvs q hq).prodMk (hPsm q hq hG).contMDiffAt
      refine (hL.comp (f := fun q => (stripForm v q, Pf q)) q hm).congr_of_eventuallyEq ?_
      filter_upwards [hnb, (hvs q hq).continuousAt.eventually_mem (hGo.mem_nhds hG),
        hm.continuousAt.eventually hLev] with q' hq' hG' hL'
      simp only [f, if_pos hG', Function.comp_apply]
      exact hYu q' hq' hG' _ hL'.1 hL'.2.1 hL'.2.2
    · have hU := hcov _ hG
      obtain ⟨hqF, -, ht⟩ := hM.appended_point_mem htC hB hqs hU
      have hEs : ContDiffAt ℝ ∞ E q := by
        refine contDiffAt_const.mul ?_
        simp only [innerQuotient_eq]
        exact contDiffAt_const.mul ((hQ.contDiffAt (quadrantTime_mem hqs).1 hqF).comp q
          contDiff_quadrantTime.contDiffAt)
      have hs := ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞)
        (mem_maximalAtlas_real (c.coord_mem 0))).contMDiffAt
          ((c.coord 0).open_target.mem_nhds ht)).comp q hEs.contMDiffAt
      refine ((contMDiffAt_appendPoint_real _).comp q ((hvs q hq).prodMk hs)).congr_of_eventuallyEq
        ?_
      filter_upwards [hnb, (hvs q hq).continuousAt.eventually_mem (hUo.mem_nhds hU)]
        with q' hq' hU' using hfU q' hq' hU'
  have hfc : ContinuousOn f strip := by
    intro q hq
    by_cases hG : stripForm v q ∈ G
    · exact (hfs q (hB.exists_near hq hG).1).continuousAt.continuousWithinAt
    have hU := hcov _ hG
    have hnb : strip ∩ stripForm v ⁻¹' U ∈ 𝓝[strip] q :=
      inter_mem self_mem_nhdsWithin ((hvc q hq).preimage_mem_nhdsWithin (hUo.mem_nhds hU))
    have hEc : ContinuousOn E (strip ∩ stripForm v ⁻¹' U) := by
      refine continuousOn_const.mul ?_
      simp only [innerQuotient_eq]
      exact continuousOn_const.mul (hQ.continuousOn.comp continuous_quadrantTime.continuousOn
        fun q' hq' => ⟨(quadrantTime_mem hq'.1).1, (hM.appended_point_mem htC hB hq'.1 hq'.2).1⟩)
    have hy : ContinuousOn y₂ (strip ∩ stripForm v ⁻¹' U) :=
      continuous_appendPoint.comp_continuousOn ((hvc.mono inter_subset_left).prodMk
        ((c.coord 0).continuousOn_symm.comp hEc fun q' hq' =>
          (hM.appended_point_mem htC hB hq'.1 hq'.2).2.2))
    exact ((hy q ⟨hq, hU⟩).congr (fun q' hq' => hfU q' hq'.1 hq'.2)
      (hfU q hq hU)).mono_of_mem_nhdsWithin hnb
  -- the shape
  have hfπ : ∀ q ∈ strip, f q ∈ pairRegion c β ρ ∪ innerRegion c ρ ∧
      freeProjection c β ρ (f q) = stripForm v q := by
    intro q hq
    by_cases hG : stripForm v q ∈ G
    · simp only [f, if_pos hG]
      exact ⟨Or.inl (hY q hq hG).1, (hY q hq hG).2.1⟩
    · have hU := hcov _ hG
      rw [hfU q hq hU]
      exact ⟨Or.inr (hy₂ q hq hU).1, (hy₂ q hq hU).2.1⟩
  refine ⟨f, hfc, hfs, fun q hq => (hfπ q hq).1, fun q hq => (hfπ q hq).2,
    fun q hq hin w hw hwd => ?_, fun q hq hp => ?_, hfU⟩
  · have hU : stripForm v q ∈ U := by
      rw [← (hfπ q hq).2, freeProjection_of_inner hρ' hM.beta_one hM.beta_zero hin]
      exact ((Stab.mem_splitChart_source _ _ _).1 (OpenPartialHomeomorph.map_target _ hin.1)).1
    rw [hfU q hq hU] at hin hw
    refine Eq.trans ?_ (hy₂ q hq hU).2.2
    rw [innerValue, ← (Stab.snd_splitChart_symm_spec _ _ _ hin.1).2.2 w hw
      (coordDisc_mono c (by linarith) hwd)]
  · obtain ⟨-, b, hb, hb1, hbs⟩ := pairRegion_sum f5 hM.beta_mem hM.beta_zero hp
    rw [(hfπ q hq).2] at hb
    by_cases hG : stripForm v q ∈ G
    · obtain ⟨-, w, r, hr, -, -, hrout, hcv⟩ := hB.exists_near hq hG
      rw [hr] at hb
      have hbw := (Multiset.mem_cons.1 hb).resolve_right fun h =>
        hrout b h (subset_closure (coordDisc_mono c one_le_two hb1))
      rw [← hbs, hbw]
      rw [show (discValues S.coord 1 (f q)).prod = Pf q by
        rw [show f q = Y q from if_pos hG]; exact (hY q hq hG).2.2]
      simp only [Pf]
      by_cases hqF : quadrantTime q ∈ F
      · rw [(hQ.zero _ (quadrantTime_mem hq).1).2 hqF, mul_zero]
        have hc0 : c.point 0 = w := by
          have := (hB.cross q hq).2 hqF
          rw [hr] at this
          refine (Multiset.mem_cons.1 this).resolve_right fun h => hrout _ h (subset_closure ?_)
          exact ⟨c.point_mem 0, by
            rw [mem_preimage, c.coord_point 0]; exact mem_ball_self two_pos⟩
        rw [← hc0, c.coord_point 0, mul_zero, zero_mul]
      · have hN : freePoly γ x (quadrantTime q) ≠ 0 := fun h0 =>
          hqF ((hQ.zero _ (quadrantTime_mem hq).1).1 h0)
        rw [hQd _ hqF, hcv, freeQuotient]
        simp only [γ, c] at hN ⊢
        field_simp
    · have hU := hcov _ hG
      rw [hfU q hq hU] at hp hbs ⊢
      obtain ⟨hin, -, hval⟩ := hy₂ q hq hU
      have hN : freePoly γ x (quadrantTime q) ≠ 0 := fun h0 =>
        (hM.appended_point_mem htC hB hq hU).1 ((hQ.zero _ (quadrantTime_mem hq).1).1 h0)
      rw [prod_eq_innerValue_mul hρ' hM.beta_one hM.beta_zero ⟨hp, hin⟩, hval]
      simp only [E, innerQuotient_eq, freeQuotient]
      simp only [γ] at hN ⊢
      field_simp

/-- The quotient at the two ends of the strip. -/
theorem IsCrossingQuotient.tendsto_ends (hQ : IsCrossingQuotient a τ δ η₀ F x) :
    Tendsto (fun q => freeQuotient (innerWeight a τ) x (quadrantTime q)) GLUB.stripBot (𝓝 1) ∧
      Tendsto (fun q => freeQuotient (innerWeight a τ) x (quadrantTime q)) GLUB.stripTop (𝓝 1) := by
  have hN0 : (0 : ℂ) ∈ closedQuadrant \ ↑F :=
    ⟨⟨le_rfl, le_rfl⟩, fun h0 => lt_irrefl _ (hQ.subset h0).1⟩
  have hQ0 : freeQuotient (innerWeight a τ) x 0 = 1 := by
    rw [freeQuotient, neg_zero, div_self fun h0 => hN0.2 ((hQ.zero 0 hN0.1).1 h0)]
  constructor
  · have hz : Tendsto quadrantTime GLUB.stripBot (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      simp only [norm_quadrantTime]
      exact Real.tendsto_exp_atBot.comp
        ((tendsto_comap.mono_left inf_le_left).const_mul_atBot (by positivity))
    have hmem : ∀ᶠ q in GLUB.stripBot, quadrantTime q ∈ closedQuadrant \ ↑F := by
      filter_upwards [mem_inf_of_right (mem_principal_self _),
        hz.eventually (F.finite_toSet.isClosed.isOpen_compl.mem_nhds hN0.2)] with q hq hqF
      exact ⟨(quadrantTime_mem hq).1, hqF⟩
    have := (hQ.continuousOn 0 hN0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hz, hmem⟩)
    rwa [hQ0] at this
  · refine hQ.tendsto_one.comp (tendsto_inf.2 ⟨?_, tendsto_principal.2
      (mem_of_superset (mem_inf_of_right (mem_principal_self _))
        fun q hq => (quadrantTime_mem hq).1)⟩)
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_quadrantTime]
    exact Real.tendsto_exp_atTop.comp
      ((tendsto_comap.mono_left inf_le_left).const_mul_atTop (by positivity))

/-- On the edge `s = 1` the inner quotient is on the first circle, on `s = 0` on the second. -/
theorem IsCrossingQuotient.mem_circles (hQ : IsCrossingQuotient a τ δ η₀ F x) (hτ : τ ≠ 0)
    (r : ℝ) :
    innerQuotient a τ x (quadrantTime (1, r)) ∈
        sphere (-Complex.I / (τ : ℂ)) (lowerRadius τ) ∧
      innerQuotient a τ x (quadrantTime (0, r)) ∈
        sphere ((τ : ℂ) * Complex.I) (upperRadius τ) := by
  obtain ⟨τ', hγ, hσ⟩ : ∃ τ' : ℝ, innerWeight a τ = 1 - (τ' : ℂ) * Complex.I ∧
      (a = true ∧ τ' = -τ ∨ a = false ∧ τ' = τ) := by
    cases a
    · exact ⟨τ, by simp [innerWeight], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨-τ, by simp [innerWeight], Or.inl ⟨rfl, rfl⟩⟩
  have hedge : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      ((quadrantTime (s, r)).im = 0 ∨ (quadrantTime (s, r)).re = 0) →
      freePoly (1 - (τ' : ℂ) * Complex.I) x (quadrantTime (s, r)) ≠ 0 := fun s hs hor h0 => by
    have hm := quadrantTime_mem (q := (s, r)) ⟨hs, mem_univ _⟩
    have hF := hQ.subset ((hQ.zero _ hm.1).1 (hγ ▸ h0))
    rcases hor with h | h
    · exact hF.2.ne' h
    · exact hF.1.ne' h
  constructor
  · have h1 := (quadrantTime_edges r).2
    have := (freeQuotient_edges (even_two_mul F.card) τ' x (Or.inl h1)
      (hedge 1 (right_mem_Icc.2 zero_le_one) (Or.inl h1))).1 h1
    rw [mem_sphere_lower_iff hτ, innerQuotient_eq, hγ]
    rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [innerSign] at this ⊢ <;> linarith
  · have h0 := (quadrantTime_edges r).1
    have := (freeQuotient_edges (even_two_mul F.card) τ' x (Or.inr h0)
      (hedge 0 (left_mem_Icc.2 zero_le_one) (Or.inr h0))).2 h0
    rw [mem_sphere_upper_iff τ, innerQuotient_eq, hγ]
    rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [innerSign] at this ⊢ <;> linarith

open Classical in
/-- **The disc of the shape.**  Over a disc of index at most one, with bounds, there is a Whitney
disc of the pair of its shape, smooth inside. -/
theorem IsFreeNeckModel.exists_shape_disc (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
    (hτ : 0 < τ) (htC : 12 * C * t ≤ 1) (hB : IsDiscBound S O a τ η F x v C)
    (hQ : IsCrossingQuotient a τ δ η₀ F x)
    (hμ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) ψ μ) (hμ1 : μ ≤ 1)
    (hn : IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (S.coord.point 0) ψ n)
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
      (torus (range ∘ P.D.upper)) x₀.1 y₀.1 ψ) (hne : ∃ z z', v z ≠ v z') :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1)),
      IsFreeShape S.coord β (t ^ 10) (t ^ 40) a τ x v u ∧
      IsWhitneyDisk (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
        (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
        (freeGenerators S.target S.disjoint h (x₀, a)).1
        (freeGenerators S.target S.disjoint h (y₀, a)).1 u ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) ∞ (diskExtension u) (ball 0 1) := by
  obtain ⟨-, hW, -, hsm, -⟩ := id hv
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  obtain ⟨-, f2, -, -, -, -⟩ := small_facts hM.pos hM.lt_half hB.one_lt htC
  set c := S.coord
  set ρ := t ^ 10
  set Q : ℂ → ℂ := fun z => if z ∈ F then
      limUnder (𝓝[≠] z) (fun z => crossingValue c v z * freeQuotient (innerWeight a τ) x z)
    else crossingValue c v z * freeQuotient (innerWeight a τ) x z
  obtain ⟨f, hfc, hfs, hfR, hfπ, hinner, hpair, hfU⟩ :=
    hM.exists_shape_map htC hB hQ hsm (Q := Q) (fun z hz => if_neg hz) fun p hp =>
      S.contDiffAt_crossing_product hμ hμ1 hn hv hne hB hQ (fun z hz => if_neg hz)
        (fun p hp => if_pos hp) hp
  have hUo : IsOpen {z : SymmetricProductSpace P.D.Surface P.D.d |
      ∀ b ∈ points z, b ∈ (coordOuter c (2 * ρ)).target} :=
    SymmetricProductSpace.isOpen_setOf_forall_mem (coordOuter c (2 * ρ)).open_target
  -- the ends
  have hgen : ∀ (g : P.D.Generator) {L : Filter (ℝ × ℝ)}, (∀ᶠ q in L, q ∈ strip) →
      Tendsto (stripForm v) L (𝓝 g.1) →
      Tendsto (fun q => freeQuotient (innerWeight a τ) x (quadrantTime q)) L (𝓝 1) →
      Tendsto f L (𝓝 (freeGenerators S.target S.disjoint h (g, a)).1) := by
    intro g L hLs hLv hLQ
    have hgU : ∀ b ∈ points g.1, b ∈ (coordOuter c (2 * ρ)).target := fun b hb =>
      mem_coordOuter S.target (by linarith) fun hs =>
        absurd hs ((freeGenerators_mem_innerRegion (h := h) (ρ := ρ)
          (pow_lt_pow_right_of_lt_one₀ hM.pos (by linarith [hM.lt_half]) (by norm_num)) hρ' g a).2
            b hb)
    refine Tendsto.congr' (f₁ := fun q => appendPoint (stripForm v q,
      freePoint c (t ^ 40) (innerQuotient a τ x (quadrantTime q)))) ?_ ?_
    · filter_upwards [hLs, hLv.eventually (hUo.mem_nhds hgU)] with q hq hU using (hfU q hq hU).symm
    · rw [coe_freeGenerators]
      refine (continuous_appendPoint.tendsto _).comp (hLv.prodMk_nhds ?_)
      have ht : ((t ^ 40 : ℝ) : ℂ) * (if a then -1 else 1) ∈ (c.coord 0).target := by
        rw [S.target, mem_ball_zero_iff]
        have := pow_le_pow_left₀ hM.pos.le hM.lt_half.le 40
        cases a <;> simp [abs_of_pos hM.pos] <;> linarith
      refine ((c.coord 0).continuousAt_symm ht).tendsto.comp ?_
      have := (hLQ.const_mul (innerSign a)).const_mul ((t ^ 40 : ℝ) : ℂ)
      rw [mul_one] at this
      exact this.congr fun q => by simp only [innerQuotient_eq]
  have hbot := hgen x₀ (mem_inf_of_right (mem_principal_self _))
    (GLUB.tendsto_stripForm_atBot hW) hQ.tendsto_ends.1
  have htop := hgen y₀ (mem_inf_of_right (mem_principal_self _))
    (GLUB.tendsto_stripForm_atTop hW) hQ.tendsto_ends.2
  -- the edges
  have hedge : ∀ s : ℝ, (s = 0 ∨ s = 1) → ∀ r : ℝ, f (s, r) = appendPoint (stripForm v (s, r),
      freePoint c (t ^ 40) (innerQuotient a τ x (quadrantTime (s, r)))) := by
    intro s hs r
    have hq : ((s, r) : ℝ × ℝ) ∈ strip := ⟨by rcases hs with rfl | rfl <;> simp, mem_univ _⟩
    refine hfU _ hq fun b hb => mem_coordOuter S.target (by linarith) fun hsrc =>
      lt_of_not_ge fun hle => ?_
    have hi := (hB.exists_near hq ⟨b, hb, hsrc, mem_ball_zero_iff.2 (by linarith)⟩).1
    rw [strip, interior_prod_eq, interior_Icc, interior_univ] at hi
    rcases hs with rfl | rfl
    · exact lt_irrefl _ hi.1.1
    · exact lt_irrefl _ hi.1.2
  have hα : ∀ r : ℝ, f (1, r) ∈
      torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower) := fun r => by
    rw [hedge 1 (Or.inr rfl) r]
    refine BP.PairData.appendPoint_mem_lower _ ?_ (StripDisc.stripForm_mem_of_one hW r)
    show _ ∈ range (freeLower c τ (t ^ 40))
    rw [range_freeLower c h]
    exact mem_image_of_mem _ (hQ.mem_circles hτ.ne' r).1
  have hβ : ∀ r : ℝ, f (0, r) ∈
      torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper) := fun r => by
    rw [hedge 0 (Or.inl rfl) r]
    refine BP.PairData.appendPoint_mem_upper _ ?_ (StripDisc.stripForm_mem_of_zero hW r)
    show _ ∈ range (freeUpper c τ (t ^ 40))
    rw [range_freeUpper c h]
    exact mem_image_of_mem _ (hQ.mem_circles hτ.ne' r).2
  obtain ⟨u, hu, huf⟩ := GLUB.exists_whitneyDisk_of_strip hfc hbot htop hβ hα
    (freeGenerators S.target S.disjoint h (x₀, a)).2
    (freeGenerators S.target S.disjoint h (y₀, a)).2
  refine ⟨u, ⟨fun q hq => by rw [huf q hq]; exact hfR q hq,
    fun q hq => by rw [huf q hq]; exact hfπ q hq,
    fun q hq => by rw [huf q hq]; exact hinner q hq,
    fun q hq => by rw [huf q hq]; exact hpair q hq⟩, hu, fun z hz => ?_⟩
  have hn := mem_ball_zero_iff.1 hz
  set g : ℂ → ℝ × ℝ := fun z => Complex.equivRealProdCLM (stripInv z)
  have hg : ∀ z ∈ ball (0 : ℂ) 1, g z ∈ interior strip := fun z hz => by
    rw [strip, interior_prod_eq, interior_Icc, interior_univ]
    exact ⟨⟨re_stripInv_pos (mem_ball_zero_iff.1 hz),
      re_stripInv_lt_one (mem_ball_zero_iff.1 hz)⟩, mem_univ _⟩
  have hgs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ g z :=
    (Complex.equivRealProdCLM.contDiff.contDiffAt.comp z
      (StripDisc.contDiffAt_stripInv (fun h => by simp [h] at hn)
        (Or.inr (im_halfPlanePoint_pos hn).ne'))).contMDiffAt
  refine ((hfs _ (hg z hz)).comp z hgs).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
  filter_upwards [isOpen_ball.mem_nhds hz] with z' hz'
  rw [Function.comp_apply, ← huf _ (interior_subset (hg z' hz')), StripDisc.stripForm_eq,
    ContinuousLinearEquiv.symm_apply_apply, stripMap_stripInv (mem_ball_zero_iff.1 hz')]

end FloerAnalysis.Link

end
