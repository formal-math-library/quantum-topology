/-
The discs of the shape of a disc of the diagram stay where the projection intertwines the paths.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeDiscBounds
import Canon.Lemmas.FloerAnalysis.LINK.FreeInnerTimes
import Canon.Lemmas.FloerAnalysis.LINK.FreeKernel
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckGeometry

/-!
# Confinement of the discs of the shape

Let `u` have the shape of a disc `v` with bounds `C` and let `t` be small against `1 / C`.  Where
`u` has two points in the disc and not one near the centre, its product is between `t ^ 40 / C`
and `C t ^ 40`, so the sum is near the centre: the time is interior and the other points with the
centre form a tuple of `O`.  Where one point is near the centre, either it is where the cut-off is
one or the old path is the complex structure.  So near every interior value of `u` the projection,
and the two functions of the pair or that of the inner point, intertwine the paths.

## Main results

* `FloerAnalysis.Link.IsFreeShape.norm_prod_le`: the product is small.
* `FloerAnalysis.Link.IsFreeShape.pair_facts`: where two points are in the disc.
* `FloerAnalysis.Link.IsFreeNeckModel.eventually_intertwines_pair`,
  `FloerAnalysis.Link.IsFreeNeckModel.eventually_intertwines_inner`: the intertwining near `u`.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open GLUA (mapDeriv valueDeriv)
open GLUB (flatPath)

section Coordinates

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c : BoundaryCoordinates X 1} {d : ℕ} {β : ℝ → ℝ} {ρ : ℝ}

/-- Two points in the disc with small product and none near the centre alone: the sum is near the
centre. -/
theorem norm_pairSum_le_of_notMem_inner (hc : (c.coord 0).target = ball 0 4) (hρ : 0 < ρ)
    (hρ' : 2 * ρ ≤ 1) (hI : ∀ r, β r ∈ Icc (0 : ℝ) 1) {y : SymmetricProductSpace X (d + 1)}
    (hy : y ∈ pairRegion c β ρ) (hP : ‖(discValues c 1 y).prod‖ < ρ ^ 2)
    (hin : y ∉ innerRegion c ρ) : ‖pairSum β (discValues c 1 y)‖ ≤ 3 * ρ := by
  classical
  obtain ⟨x, r, hyr, hr, hx, -, -⟩ := hy
  obtain ⟨p, q, hab⟩ := Multiset.card_eq_two.1 (card_points x)
  have hp := hx p (by rw [hab]; simp)
  have hq := hx q (by rw [hab]; simp)
  have hval := (points_freeProjection_of_pair (β := β) (ρ := ρ) (hab ▸ hyr) hp hq
    fun z hz h => hr z hz (subset_closure (coordDisc_mono c one_le_two h))).2
  rw [hval] at hP ⊢
  wlog hle : ‖c.coord 0 q‖ ≤ ‖c.coord 0 p‖ generalizing p q
  · rw [Multiset.pair_comm] at hP ⊢
    refine this q p ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first
      | exact le_of_not_ge hle
      | assumption
      | rw [hab, Multiset.pair_comm]
      | rw [hval, Multiset.pair_comm]
  have hqρ : ‖c.coord 0 q‖ < ρ := by
    by_contra hcon
    push Not at hcon
    rw [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton, norm_mul] at hP
    nlinarith [norm_nonneg (c.coord 0 q)]
  have hpρ : ‖c.coord 0 p‖ ≤ 2 * ρ := by
    by_contra hcon
    push Not at hcon
    refine hin ?_
    have hqd : q ∈ coordDisc c (2 * ρ) := ⟨hq.1, mem_ball_zero_iff.2 (by linarith)⟩
    have hpo : p ∈ (coordOuter c (2 * ρ)).target := mem_coordOuter hc (by linarith) fun _ => hcon
    have hro : ∀ z ∈ r, z ∈ (coordOuter c (2 * ρ)).target := fun z hz h =>
      hr z hz (closure_mono (coordDisc_mono c (by linarith)) h)
    set Θ := Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
      (disjoint_coordOuter_coordDisc c _)
    have hnd : ∀ z, z ∈ (coordOuter c (2 * ρ)).target → z ∉ coordDisc c (2 * ρ) := fun z hz h =>
      disjoint_left.1 (disjoint_coordOuter_coordDisc c _) hz h
    have hT : y ∈ Θ.target := by
      refine (Stab.mem_splitChart_target_iff _ _ _).2 ⟨fun z hz => ?_, ?_⟩
      · rw [hyr, hab] at hz
        simp only [Multiset.insert_eq_cons, Multiset.mem_add, Multiset.mem_cons,
          Multiset.mem_singleton] at hz
        rcases hz with (rfl | rfl) | hz
        · exact Or.inl hpo
        · exact Or.inr hqd
        · exact Or.inl (hro z hz)
      · rw [hyr, hab, Multiset.countP_add,
          Multiset.countP_eq_zero.2 fun z hz => hnd z (hro z hz), Multiset.insert_eq_cons,
          Multiset.countP_cons_of_neg _ (hnd p hpo)]
        rw [← Multiset.cons_zero,
          Multiset.countP_cons_of_pos (p := fun x => x ∈ coordDisc c (2 * ρ)) _ hqd,
          Multiset.countP_zero]
    obtain ⟨-, -, hu⟩ := Stab.snd_splitChart_symm_spec _ _ _ hT
    refine ⟨hT, mem_univ _, ?_⟩
    rw [← hu q (by rw [hyr, hab]; simp) hqd]
    exact ⟨hq.1, mem_ball_zero_iff.2 hqρ⟩
  rw [pairSum_pair]
  have hmul : ∀ r : ℝ, ∀ z : ℂ, ‖(β r : ℂ) * z‖ ≤ ‖z‖ := fun r z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hI r).1]
    exact mul_le_of_le_one_left (norm_nonneg z) (hI r).2
  exact (norm_add_le _ _).trans ((add_le_add (hmul _ _) (hmul _ _)).trans (by linarith))

open Classical in
/-- That the others with the centre form a tuple of an open set is an open condition. -/
theorem eventually_others_mem {O : Set (SymmetricProductSpace X d)} (hO : IsOpen O)
    {y : SymmetricProductSpace X (d + 1)} (hy : y ∈ pairRegion c β ρ)
    (h : ∀ x : SymmetricProductSpace X d,
      points x = c.point 0 ::ₘ (points y).filter (· ∉ coordDisc c 1) → x ∈ O) :
    ∀ᶠ z in 𝓝 y, ∀ x : SymmetricProductSpace X d,
      points x = c.point 0 ::ₘ (points z).filter (· ∉ coordDisc c 1) → x ∈ O := by
  obtain ⟨m, rfl⟩ := exists_succ_of_mem_pairRegion hy
  have hT := (mem_pairRegion_iff.1 hy).1
  have hfil : ∀ z ∈ (pairChart c m).target,
      points (appendPoint (((pairChart c m).symm z).1, c.point 0)) =
        c.point 0 ::ₘ (points z).filter (· ∉ coordDisc c 1) := by
    intro z hz
    obtain ⟨hr, hx⟩ := (Stab.mem_blockChart_source _ _ _).1 ((pairChart c m).map_target hz)
    rw [points_appendPoint]
    congr 1
    conv_rhs => rw [← (pairChart c m).right_inv hz]
    show _ = Multiset.filter _ (points (Stab.appendTuple _))
    rw [Stab.points_appendTuple, Multiset.filter_add,
      Multiset.filter_eq_nil.2 fun a ha => not_not.2 (hx a ha), add_zero,
      (Multiset.filter_eq_self (p := fun x => x ∉ coordDisc c 1)).2
        fun a ha ha1 => hr a ha (subset_closure (coordDisc_mono c one_le_two ha1))]
  have hc : ContinuousAt
      (fun z => appendPoint (((pairChart c m).symm z).1, c.point 0)) y :=
    ContinuousAt.comp (g := appendPoint) (f := fun z => (((pairChart c m).symm z).1, c.point 0))
      (contMDiffAt_appendPoint_real _).continuousAt
      ((contMDiffAt_pairCoefficients hT).1.continuousAt.prodMk continuousAt_const)
  filter_upwards [hc.eventually_mem (hO.mem_nhds (h _ (hfil y hT))),
    (pairChart c m).open_target.mem_nhds hT] with z hzO hzT x hx
  have : x = appendPoint (((pairChart c m).symm z).1, c.point 0) :=
    SymmetricProductSpace.ext (hx.trans (hfil z hzT).symm)
  exact this ▸ hzO

variable {l τ : ℝ} {a : Bool} {m : ℕ} {x : Fin m → ℝ}
  {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X (d + 1))}

omit [RiemannSurface X] in
/-- Off the zeros of the denominator the product is the factor times the sum times the quotient. -/
theorem IsFreeShape.prod_eq (hu : IsFreeShape c β ρ l a τ x v u) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hy : stripForm u q ∈ pairRegion c β ρ)
    (hN : freePoly (innerWeight a τ) x (quadrantTime q) ≠ 0) :
    (discValues c 1 (stripForm u q)).prod = l * innerSign a *
      (pairSum β (discValues c 1 (stripForm u q)) *
        freeQuotient (innerWeight a τ) x (quadrantTime q)) := by
  rw [freeQuotient, mul_div_assoc', mul_div_assoc', eq_div_iff hN, hu.pair q hq hy]
  ring

end Coordinates

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η t C : ℝ} {a : Bool} {F : Finset ℂ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {h : IsFreeScale τ (t ^ 40)}
  {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  {x : Fin (2 * F.card) → ℝ}
  {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))}

/-- The sizes for `t` small against `1 / C`. -/
theorem small_facts (ht : 0 < t) (ht2 : t < 1 / 2) (hC : 1 < C) (htC : 12 * C * t ≤ 1) :
    C * t ^ 40 < (t ^ 10) ^ 2 ∧ 3 * t ^ 10 < 1 / C ∧ C * t ^ 40 < t ^ 26 ∧ t < 1 / C ∧
      4 * t ^ 10 ≤ 1 ∧ (1 / t ^ 11 * t ^ 10 + 1) * (C * t ^ 40) < (t ^ 10) ^ 2 := by
  have hC0 : (0 : ℝ) < C := by linarith
  have hpow : ∀ n : ℕ, 1 ≤ n → t ^ n ≤ t := fun n hn => by
    calc t ^ n ≤ t ^ 1 := pow_le_pow_of_le_one ht.le (by linarith) hn
      _ = t := pow_one t
  have hCt : C * t ≤ 1 / 12 := by linarith
  have hC10 : C * t ^ 10 ≤ C * t := mul_le_mul_of_nonneg_left (hpow 10 (by norm_num)) hC0.le
  have hC14 : C * t ^ 14 ≤ C * t := mul_le_mul_of_nonneg_left (hpow 14 (by norm_num)) hC0.le
  have hC20 : C * t ^ 20 ≤ C * t := mul_le_mul_of_nonneg_left (hpow 20 (by norm_num)) hC0.le
  have hC19 : C * t ^ 19 ≤ C * t := mul_le_mul_of_nonneg_left (hpow 19 (by norm_num)) hC0.le
  have ht20 : (0 : ℝ) < t ^ 20 := pow_pos ht 20
  have ht26 : (0 : ℝ) < t ^ 26 := pow_pos ht 26
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (t ^ 10) ^ 2 = t ^ 20 by ring, show C * t ^ 40 = C * t ^ 20 * t ^ 20 by ring]
    exact mul_lt_of_lt_one_left ht20 (by linarith)
  · rw [lt_div_iff₀ hC0]
    linarith
  · rw [show C * t ^ 40 = C * t ^ 14 * t ^ 26 by ring]
    exact mul_lt_of_lt_one_left ht26 (by linarith)
  · rw [lt_div_iff₀ hC0]
    linarith
  · have := mul_le_mul_of_nonneg_right hC.le (pow_nonneg ht.le 10)
    linarith
  · rw [show (t ^ 10) ^ 2 = t ^ 20 by ring,
      show (1 / t ^ 11 * t ^ 10 + 1) * (C * t ^ 40) = (C * t ^ 19 + C * t ^ 20) * t ^ 20 by
        field_simp]
    exact mul_lt_of_lt_one_left ht20 (by linarith)

/-- A product of size at most `C t ^ 40` is small enough for the lift. -/
theorem lift_small (ht : 0 < t) (ht2 : t < 1 / 2) (htC : 12 * C * t ≤ 1) {P : ℂ}
    (hP : ‖P‖ ≤ C * t ^ 40) : 16 * (1 / t ^ 11 * t ^ 10 + 1) * ‖P‖ < (t ^ 10) ^ 2 := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hP (by positivity)) ?_
  have h18 : t ^ 18 ≤ (1 / 2) ^ 18 := pow_le_pow_left₀ ht.le ht2.le 18
  calc 16 * (1 / t ^ 11 * t ^ 10 + 1) * (C * t ^ 40)
      = 16 * (C * t) * (1 + t) * t ^ 38 := by field_simp
    _ ≤ 16 * (1 / 12) * 2 * t ^ 38 := by
        gcongr
        · linarith
        · linarith
    _ = 8 / 3 * t ^ 18 * t ^ 20 := by ring
    _ < 1 * t ^ 20 := mul_lt_mul_of_pos_right (by norm_num at h18; linarith) (pow_pos ht 20)
    _ = (t ^ 10) ^ 2 := by ring

variable (hM : IsFreeNeckModel S τ η O O' t h χ β A' J') (htC : 12 * C * t ≤ 1)
  (hB : IsDiscBound S O a τ η F x v C) (hF : ↑F ⊆ quadrant)
  (hN : ∀ z ∈ closedQuadrant, freePoly (innerWeight a τ) x z = 0 ↔ z ∈ F)
  (hu : IsFreeShape S.coord β (t ^ 10) (t ^ 40) a τ x v u)

include hM hB hF hN hu

omit hB hN hu in
/-- A bound for the product at the times off `F` holds at all times. -/
theorem IsFreeNeckModel.prod_bound_of_off {B : Set ℂ} (hB' : IsClosed B)
    {G : Set (SymmetricProductSpace P.D.Surface (P.D.d + 1))} (hG : IsOpen G)
    (hG' : G ⊆ pairRegion S.coord β (t ^ 10))
    (hoff : ∀ q ∈ strip, quadrantTime q ∉ F → stripForm u q ∈ G →
      (discValues S.coord 1 (stripForm u q)).prod ∈ B)
    {q : ℝ × ℝ} (hq : q ∈ strip) (hy : stripForm u q ∈ G) :
    (discValues S.coord 1 (stripForm u q)).prod ∈ B := by
  by_cases hqF : quadrantTime q ∈ F
  swap
  · exact hoff q hq hqF hy
  set p := quadrantTime q
  have hpq : p ∈ quadrant := hF hqF
  have hsub : quadrant ⊆ closedQuadrant \ {0} := fun z hz =>
    ⟨⟨hz.1.le, hz.2.le⟩, fun h => by rw [mem_singleton_iff.1 h] at hz; exact lt_irrefl _ hz.1⟩
  have he : stripTime p = q := stripTime_quadrantTime hq
  have hqi : q ∈ interior strip := he ▸ stripTime_mem_interior hpq
  have hTc : ContinuousAt stripTime p :=
    continuousOn_stripTime.continuousAt (mem_of_superset (isOpen_quadrant.mem_nhds hpq) hsub)
  have hUc : ContinuousAt (stripForm u) q :=
    (StripDisc.continuousOn_stripForm u).continuousAt (mem_interior_iff_mem_nhds.1 hqi)
  have hc : ContinuousAt (fun z => (discValues S.coord 1 (stripForm u (stripTime z))).prod) p :=
    ContinuousAt.comp (g := fun y => (discValues S.coord 1 y).prod)
      (f := stripForm u ∘ stripTime) (by
        rw [Function.comp_apply, he]
        exact contMDiffOn_discProd.continuousOn.continuousAt
          ((isOpen_pairRegion hM.contDiff_beta hM.radius_facts.1 hM.beta_one).mem_nhds (hG' hy)))
      (ContinuousAt.comp (g := stripForm u) (he.symm ▸ hUc) hTc)
  have hev : ∀ᶠ z in 𝓝[≠] p, (discValues S.coord 1 (stripForm u (stripTime z))).prod ∈ B := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_quadrant.mem_nhds hpq),
      nhdsWithin_le_nhds ((ContinuousAt.comp (g := stripForm u) (he.symm ▸ hUc) hTc).eventually_mem
        (hG.mem_nhds (show stripForm u (stripTime p) ∈ G by rwa [he]))),
      self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((F.finite_toSet.subset (Set.sdiff_subset
        (s := (↑F : Set ℂ)) (t := {p}))).isClosed.isOpen_compl.mem_nhds (by simp))]
      with z h1 h2 h3 h4
    obtain ⟨hm, hz⟩ := quadrantTime_stripTime (hsub h1).1 (hsub h1).2
    exact hoff _ hm (by rw [hz]; exact fun h => h4 ⟨h, h3⟩) h2
  have := hB'.mem_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) hev
  rwa [he] at this

/-- **The product is small.** -/
theorem IsFreeShape.norm_prod_le {q : ℝ × ℝ} (hq : q ∈ strip)
    (hy : stripForm u q ∈ pairRegion S.coord β (t ^ 10)) :
    ‖(discValues S.coord 1 (stripForm u q)).prod‖ ≤ C * t ^ 40 := by
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  refine mem_closedBall_zero_iff.1 (hM.prod_bound_of_off hF isClosed_closedBall
    (isOpen_pairRegion hM.contDiff_beta hρ hM.beta_one) subset_rfl (fun q hq hqF hy => ?_) hq hy)
  have h4 : 4 * t ^ 10 ≤ 1 := by
    have := pow_le_pow_left₀ hM.pos.le hM.lt_half.le 10
    norm_num at this
    linarith
  obtain ⟨-, w, hw, hw1, hwZ⟩ := pairRegion_sum h4 hM.beta_mem hM.beta_zero hy
  rw [hu.projection q hq] at hw
  rw [mem_closedBall_zero_iff, hu.prod_eq hq hy fun h0 => hqF ((hN _ (quadrantTime_mem hq).1).1 h0),
    norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hM.pos.le 40), ← hwZ]
  have hσ : ‖innerSign a‖ = 1 := by cases a <;> simp [innerSign]
  rw [hσ, mul_one, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hB.upper q hq hqF w hw hw1) (pow_nonneg hM.pos.le 40)

include htC

open Classical in
/-- **Two points in the disc and none near the centre alone.** -/
theorem IsFreeShape.pair_facts {q : ℝ × ℝ} (hq : q ∈ strip)
    (hy : stripForm u q ∈ pairRegion S.coord β (t ^ 10))
    (hin : stripForm u q ∉ innerRegion S.coord (t ^ 10)) :
    q ∈ interior strip ∧
      (∀ x' : SymmetricProductSpace P.D.Surface P.D.d, points x' = S.coord.point 0 ::ₘ
        (points (stripForm u q)).filter (· ∉ coordDisc S.coord 1) → x' ∈ O) ∧
      1 / C * t ^ 40 ≤ ‖(discValues S.coord 1 (stripForm u q)).prod‖ := by
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  obtain ⟨f1, f2, -, -, f5, -⟩ := small_facts hM.pos hM.lt_half hB.one_lt htC
  set Z : SymmetricProductSpace P.D.Surface (P.D.d + 1) → ℂ := fun y =>
    pairSum β (discValues S.coord 1 y)
  have hZ := norm_pairSum_le_of_notMem_inner S.target hρ hρ' hM.beta_mem hy
    ((hu.norm_prod_le hM hB hF hN hq hy).trans_lt f1) hin
  have hnear : ∀ q ∈ strip, stripForm u q ∈ pairRegion S.coord β (t ^ 10) →
      ‖Z (stripForm u q)‖ < 1 / C → ∃ w ∈ points (stripForm v q),
        w ∈ coordDisc S.coord (1 / C) ∧ S.coord.coord 0 w = Z (stripForm u q) := by
    intro q hq hy hlt
    obtain ⟨-, w, hw, hw1, hwZ⟩ := pairRegion_sum f5 hM.beta_mem hM.beta_zero hy
    rw [hu.projection q hq] at hw
    exact ⟨w, hw, ⟨hw1.1, mem_ball_zero_iff.2 (by rwa [hwZ])⟩, hwZ⟩
  obtain ⟨w, hw, hwd, -⟩ := hnear q hq hy (hZ.trans_lt f2)
  obtain ⟨hqi, hO, -⟩ := hB.near q hq w hw hwd
  refine ⟨hqi, ?_, ?_⟩
  · -- the others of `u` are those of `v`
    intro x' hx'
    refine hO x' (hx'.trans (congrArg _ ?_))
    obtain ⟨y₂, r, hyr, hr, hx, -, hZt⟩ := id hy
    obtain ⟨p₁, p₂, hab⟩ := Multiset.card_eq_two.1 (card_points y₂)
    have hrd : ∀ z ∈ r, z ∉ coordDisc S.coord 1 := fun z hz h =>
      hr z hz (subset_closure (coordDisc_mono _ one_le_two h))
    obtain ⟨hpr, hval⟩ := points_freeProjection_of_pair (β := β) (ρ := t ^ 10) (hab ▸ hyr)
      (hx p₁ (by rw [hab]; simp)) (hx p₂ (by rw [hab]; simp)) hrd
    have hS : (S.coord.coord 0).symm (pairSum β {S.coord.coord 0 p₁, S.coord.coord 0 p₂}) ∈
        coordDisc S.coord 1 := by
      rw [hab, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        ← Multiset.insert_eq_cons] at hZt
      refine ⟨(S.coord.coord 0).map_target hZt, ?_⟩
      rw [mem_preimage, (S.coord.coord 0).right_inv hZt, mem_ball_zero_iff, ← hval]
      exact hZ.trans_lt (by linarith)
    rw [← hu.projection q hq, hpr,
      Multiset.filter_cons_of_neg (p := fun x => x ∉ coordDisc S.coord 1) _ (not_not.2 hS),
      Multiset.filter_eq_self.2 hrd, hyr, Multiset.filter_add,
      Multiset.filter_eq_nil.2 fun z hz => not_not.2 (hx z hz), Multiset.filter_eq_self.2 hrd,
      zero_add]
  · set G := pairRegion S.coord β (t ^ 10) ∩ Z ⁻¹' ball 0 (1 / C)
    have hG : IsOpen G :=
      (contMDiffOn_discSum hρ hM.contDiff_beta hM.beta_one).continuousOn.isOpen_inter_preimage
        (isOpen_pairRegion hM.contDiff_beta hρ hM.beta_one) isOpen_ball
    refine hM.prod_bound_of_off hF (B := {z | 1 / C * t ^ 40 ≤ ‖z‖})
      (isClosed_le continuous_const continuous_norm) hG inter_subset_left
      (fun q hq hqF hy' => ?_) hq ⟨hy, mem_ball_zero_iff.2 (hZ.trans_lt f2)⟩
    obtain ⟨w, hw, hwd, hwZ⟩ := hnear q hq hy'.1 (mem_ball_zero_iff.1 hy'.2)
    have hlow := (hB.near q hq w hw hwd).2.2 hqF
    have hσ : ‖innerSign a‖ = 1 := by cases a <;> simp [innerSign]
    show 1 / C * t ^ 40 ≤ ‖_‖
    rw [hu.prod_eq hq hy'.1 fun h0 => hqF ((hN _ (quadrantTime_mem hq).1).1 h0),
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hM.pos.le 40), hσ,
      mul_one, mul_comm (t ^ 40)]
    rw [show pairSum β (discValues S.coord 1 (stripForm u q)) = S.coord.coord 0 w from hwZ.symm]
    exact mul_le_mul_of_nonneg_right hlow (pow_nonneg hM.pos.le 40)

open Classical in
/-- **The intertwining near a time of two points in the disc.** -/
theorem IsFreeNeckModel.eventually_intertwines_pair (hOo : IsOpen O)
    (hOnd : ∀ x ∈ O, (points x).Nodup) {q : ℝ × ℝ} (hq : q ∈ interior strip)
    (hy : stripForm u q ∈ pairRegion S.coord β (t ^ 10))
    (hin : stripForm u q ∉ innerRegion S.coord (t ^ 10)) :
    (1 / t ^ 11 * t ^ 10 + 1) * ‖(discValues S.coord 1 (stripForm u q)).prod‖ < (t ^ 10) ^ 2 ∧
    ∀ᶠ z in 𝓝 (stripForm u q), ∀ w : Fin (P.D.d + 1) → ℂ,
      mapDeriv (e := P.D.d) (freeProjection S.coord β (t ^ 10)) z (flatPath J' q.1 z w) =
          flatPath J q.1 (freeProjection S.coord β (t ^ 10) z)
            (mapDeriv (e := P.D.d) (freeProjection S.coord β (t ^ 10)) z w) ∧
        valueDeriv (fun y => (discValues S.coord 1 y).prod) z (flatPath J' q.1 z w) =
          Complex.I * valueDeriv (fun y => (discValues S.coord 1 y).prod) z w ∧
        valueDeriv (fun y => pairSum β (discValues S.coord 1 y)) z (flatPath J' q.1 z w) =
          Complex.I * valueDeriv (fun y => pairSum β (discValues S.coord 1 y)) z w := by
  have hqs := interior_subset hq
  have hC := hB.one_lt
  have hl : (0 : ℝ) < t ^ 40 := pow_pos hM.pos 40
  obtain ⟨-, hO, hlo⟩ := hu.pair_facts hM htC hB hF hN hqs hy hin
  have hhi := hu.norm_prod_le hM hB hF hN hqs hy
  obtain ⟨hρ, -, -⟩ := hM.radius_facts
  obtain ⟨-, -, -, f4, -, f6⟩ := small_facts hM.pos hM.lt_half hC htC
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left hhi
    (by have := hM.pos; positivity)) f6, ?_⟩
  have hP := (isOpen_pairRegion (c := S.coord) (d := P.D.d) hM.contDiff_beta hρ
    hM.beta_one).mem_nhds hy
  have hnorm := ((contMDiffOn_discProd (c := S.coord) (β := β)
    (ρ := t ^ 10)).continuousOn.continuousAt hP).norm
  have hl1 : 1 / (2 * C) * t ^ 40 < ‖(discValues S.coord 1 (stripForm u q)).prod‖ :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (one_div_lt_one_div_of_lt (by linarith) (by linarith)) hl) hlo
  have hl2 : ‖(discValues S.coord 1 (stripForm u q)).prod‖ < 2 * C * t ^ 40 :=
    lt_of_le_of_lt hhi (mul_lt_mul_of_pos_right (by linarith) hl)
  filter_upwards [hP, eventually_others_mem hOo hy hO, hnorm.eventually (Ioo_mem_nhds hl1 hl2)]
    with z hz hzO hzn w
  refine hM.intertwines_pair hqs.1 hOnd hz (fun {_} x hx => hzO x (by convert hx)) ?_ ?_
    hzn.1.le hzn.2.le w
  · rw [le_div_iff₀ (by linarith)]
    nlinarith
  · nlinarith [hM.pos]

omit hF in
open Classical in
/-- **The intertwining near a time of one point near the centre.** -/
theorem IsFreeNeckModel.eventually_intertwines_inner {q : ℝ × ℝ} (hq : q ∈ interior strip)
    (hy : stripForm u q ∈ innerRegion S.coord (t ^ 10)) :
    ∀ᶠ z in 𝓝 (stripForm u q), ∀ w : Fin (P.D.d + 1) → ℂ,
      mapDeriv (e := P.D.d) (freeProjection S.coord β (t ^ 10)) z (flatPath J' q.1 z w) =
          flatPath J q.1 (freeProjection S.coord β (t ^ 10) z)
            (mapDeriv (e := P.D.d) (freeProjection S.coord β (t ^ 10)) z w) ∧
        valueDeriv (innerValue S.coord (t ^ 10)) z (flatPath J' q.1 z w) =
          Complex.I * valueDeriv (innerValue S.coord (t ^ 10)) z w := by
  have hqs := interior_subset hq
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  obtain ⟨-, -, f3, f4, -, -⟩ := small_facts hM.pos hM.lt_half hB.one_lt htC
  set c := S.coord
  set ρ := t ^ 10
  have hI : IsOpen (innerRegion (d := P.D.d) c ρ) := isOpen_innerRegion
  have hR := ((isOpen_pairRegion (c := c) (d := P.D.d) hM.contDiff_beta hρ hM.beta_one).union
    hI).mem_nhds (Or.inr hy)
  rcases hB.far q hq with hfar | ⟨hQC, hmark⟩
  · rw [← hu.projection q hqs] at hfar
    filter_upwards [hI.mem_nhds hy,
      ((contMDiffOn_freeProjection hρ hρ' hM.contDiff_beta hM.beta_one
        hM.beta_zero).continuousOn.continuousAt hR).eventually hfar] with z hz hzI w
    exact hM.intertwines_inner hqs.1 hz (Or.inr hzI) w
  -- the inner point
  have hspec : ∀ z ∈ innerRegion (d := P.D.d) c ρ, ∀ b ∈ points z, b ∈ coordDisc c ρ →
      c.coord 0 b = innerValue c ρ z := fun z hz b hb hbd => by
    rw [innerValue, ← (Stab.snd_splitChart_symm_spec _ _ _ hz.1).2.2 b hb
      (coordDisc_mono c (by linarith) hbd)]
  have hval : innerValue c ρ (stripForm u q) =
      (t ^ 40 : ℝ) * innerQuotient a τ x (quadrantTime q) := by
    obtain ⟨hmem, -, -⟩ := Stab.snd_splitChart_symm_spec _ _ _ hy.1
    exact hu.inner q hqs hy _ hmem hy.2.2
  have hl : (0 : ℝ) < t ^ 40 := pow_pos hM.pos 40
  have hc : ContinuousAt (innerValue c ρ) (stripForm u q) :=
    contMDiffOn_innerValue.continuousOn.continuousAt (hI.mem_nhds hy)
  have hlt : ‖innerValue c ρ (stripForm u q)‖ < t ^ 26 := by
    have hσ : ‖innerQuotient a τ x (quadrantTime q)‖ ≤ C := by
      rw [innerQuotient_eq, norm_mul]
      cases a <;> simpa [innerSign] using hQC
    rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hσ hl.le) (by linarith)
  have hfarm : ∀ m, t < ‖innerValue c ρ (stripForm u q) / ((t ^ 40 : ℝ) : ℂ) - freeMark τ η m‖ := by
    intro m
    rw [hval, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hl.ne')]
    exact f4.trans_le (hmark m)
  filter_upwards [hI.mem_nhds hy, hc.norm.eventually (eventually_lt_nhds hlt),
    eventually_all.2 fun m => (((hc.div_const _).sub continuousAt_const).norm).eventually
      (eventually_gt_nhds (hfarm m))] with z hz h26 hzm w
  refine hM.intertwines_inner hqs.1 hz (Or.inl fun b hb hbd => ?_) w
  refine hM.cutoff_one b hbd.1 ?_ fun m => ?_
  · rw [hspec z hz b hb hbd]
    exact h26.le
  · rw [hspec z hz b hb hbd]
    exact (hzm m).le

end FloerAnalysis.Link

end
