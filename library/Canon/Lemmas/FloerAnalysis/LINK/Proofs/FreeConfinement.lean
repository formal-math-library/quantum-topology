/-
Discs of small free pairs near their limit are near pairs.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeRing
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeLimit

/-!
# The confinement of discs of small free pairs

Near a limit of discs of a small free pair, off small balls about the translated crossings of
the limit with the divisor of the centre no point comes to a thin ring, so one point is inside, and by the maximum modulus it is in `‖ζ‖ ≤ t ^ 26`; in slightly
larger balls the band `1 / 4 < ‖ζ‖ < 3` is missed, two points are inside it, the others are near
the crossing tuple, and on the annuli one of the two is close to the point of the limit.

## Main results

* `FloerAnalysis.Link.FreeNeckDisc.norm_inner_le`: the maximum modulus.
* `FloerAnalysis.Link.IsFreeLimit.eventually_off_crossings`: away from the crossings.
* `FloerAnalysis.Link.IsFreeLimit.eventually_near_crossing`: at the crossings.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-- An open annulus about zero is connected. -/
theorem isPreconnected_openAnnulus {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected {ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < b} := by
  have heq : {ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < b} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioo a b ×ˢ univ) := by
    ext ζ
    refine ⟨fun hζ => ⟨(‖ζ‖, ζ.arg), ⟨hζ, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I ζ⟩, ?_⟩
    rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
    simpa [abs_of_pos (ha.trans_lt hr.1)] using hr
  rw [heq]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- An open band of a coordinate is connected. -/
theorem isPreconnected_coordBand {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] (c : BoundaryCoordinates X 1) (hc : (c.coord 0).target = ball 0 4) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 4) : IsPreconnected (coordBand c a b) := by
  have hsub : {ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < b} ⊆ (c.coord 0).target := fun ζ hζ => by
    rw [hc, mem_ball_zero_iff]
    exact hζ.2.trans_le hb
  rw [coordBand, ← (c.coord 0).symm_image_eq_source_inter_preimage hsub]
  exact (isPreconnected_openAnnulus ha).image _ ((c.coord 0).continuousOn_symm.mono hsub)

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η : ℝ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {x y : P.D.Generator} {a b : Bool}
  {f : P.D.Surface → ℤ} {v : Fin 3 → ℤ} {N : ℕ}

open Classical

section Pointwise

variable {t : ℝ} (D : FreeNeckDisc S τ η O O' x y a b f v N t)

/-- The points on the edges are on the circles. -/
theorem FreeNeckDisc.notMem_edge {z : ℝ × ℝ} (hz : z.1 = 0 ∨ z.1 = 1) {q : P.D.Surface}
    (hq : q ∈ offCurves (range ∘ (freePairData S.target S.disjoint D.scale).addPair.lower)
      (range ∘ (freePairData S.target S.disjoint D.scale).addPair.upper)) :
    q ∉ points (stripForm D.disc z) := by
  intro hqz
  obtain ⟨hqa, hqb⟩ := notMem_of_mem_offCurves hq
  obtain ⟨s, r⟩ := z
  rcases hz with rfl | rfl
  · obtain ⟨p, hp, hpe⟩ := StripDisc.stripForm_mem_of_zero D.mem_moduliSpace.2.1 r
    rw [← hpe] at hqz
    obtain ⟨l, rfl⟩ := mem_points_mk.1 hqz
    exact hqb l (hp l)
  · obtain ⟨p, hp, hpe⟩ := StripDisc.stripForm_mem_of_one D.mem_moduliSpace.2.1 r
    rw [← hpe] at hqz
    obtain ⟨l, rfl⟩ := mem_points_mk.1 hqz
    exact hqa l (hp l)

/-- The band `t ^ 7 < ‖ζ‖ < 3` is open, off the circles, and satisfies the conditions on outer
points. -/
theorem FreeNeckDisc.band_facts (hτ : 0 < τ) (h33 : 3 * t ^ 33 < τ)
    (hO' : ∀ x ∈ O', (points x).countP (· ∈ coordDisc S.coord 3) = 1) :
    IsOpen (coordBand S.coord (t ^ 7) 3) ∧
      coordBand S.coord (t ^ 7) 3 ⊆
        offCurves (range ∘ (freePairData S.target S.disjoint D.scale).addPair.lower)
          (range ∘ (freePairData S.target S.disjoint D.scale).addPair.upper) ∧
      (∀ q ∈ coordBand S.coord (t ^ 7) 3, q ∈ (S.coord.coord 0).source →
        t ^ 7 < ‖S.coord.coord 0 q‖) ∧
      (∀ q ∈ coordBand S.coord (t ^ 7) 3, ∀ z ∈ O', S.coord.point 0 ∈ points z → q ∉ points z) ∧
      ∀ q ∈ coordBand S.coord (t ^ 7) 3, ∀ p : Fin P.D.d → P.D.Surface, (∃ l, p l = q) →
        SymmetricProductSpace.mk p ∈ A.nearDiagonal := by
  refine ⟨(S.coord.coord 0).isOpen_inter_preimage
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)), fun q hq => ?_, fun q hq _ => hq.2.1,
    fun q hq z hz hc => S.notMem_of_countP_eq_one hO' ⟨hq.1, mem_ball_zero_iff.2 hq.2.2⟩
      (fun h => ?_) hz hc,
    fun q hq p ⟨l, hl⟩ => S.mem_nearDiagonal _ ⟨q, mem_points_mk.2 ⟨l, hl⟩, hq.1⟩⟩
  · refine (D.scale.freeDomain_of_outside (S := S) hτ f v
      (source_subset_offCurves S.disjoint hq.1) fun _ => ?_).1
    calc 3 * t ^ 40 = t ^ 7 * (3 * t ^ 33) := by ring
      _ < t ^ 7 * τ := mul_lt_mul_of_pos_left h33 (pow_pos D.isModel.pos 7)
      _ < ‖S.coord.coord 0 q‖ * τ := mul_lt_mul_of_pos_right hq.2.1 hτ
  · have h' := hq.2.1
    rw [h, S.coord.coord_point 0, norm_zero] at h'
    linarith [pow_pos D.isModel.pos 7]

/-- A point inside a split tuple is the inner point. -/
theorem eq_inner_of_mem_target {t : ℝ} {z : SymmetricProductSpace P.D.Surface (P.D.d + 1)}
    (hz : z ∈ (freeSplit S t).target) :
    points z = ((freeSplit S t).symm z).2 ::ₘ points ((freeSplit S t).symm z).1 ∧
      ((freeSplit S t).symm z).2 ∈ coordDisc S.coord (t ^ 6) ∧
      ∀ p ∈ points ((freeSplit S t).symm z).1, p ∉ closure (coordDisc S.coord (t ^ 6)) := by
  have : Nonempty P.D.Surface := ⟨S.coord.point 0⟩
  obtain ⟨hout, hin⟩ := (Stab.mem_splitChart_source _ _ _).1 ((freeSplit S t).map_target hz)
  refine ⟨?_, hin, fun p hp => hout p hp⟩
  conv_lhs => rw [← (freeSplit S t).right_inv hz]
  simp only [freeSplit, Stab.coe_splitChart, Stab.points_gluePoint]
  exact congrArg _ (Multiset.map_id _)

/-- A tuple with one point inside and none on the band outside is split. -/
theorem mem_target_of_countP {t b : ℝ} (ht : 0 < t) (ht1 : t < 1) (hb : t ^ 6 < b)
    {z : SymmetricProductSpace P.D.Surface (P.D.d + 1)}
    (hcount : (points z).countP (· ∈ coordDisc S.coord (t ^ 6)) = 1)
    (hband : ∀ p ∈ points z, p ∉ coordBand S.coord (t ^ 7) b) : z ∈ (freeSplit S t).target := by
  have : Nonempty P.D.Surface := ⟨S.coord.point 0⟩
  refine (Stab.mem_splitChart_target_iff _ _ _).2 ⟨fun p hp => ?_, by convert hcount⟩
  by_cases hpd : p ∈ coordDisc S.coord (t ^ 6)
  · exact Or.inr hpd
  refine Or.inl (mem_coordOuter S.target ((pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num))
    fun hps => ?_)
  have hge : t ^ 6 ≤ ‖S.coord.coord 0 p‖ :=
    le_of_not_gt fun hlt => hpd ⟨hps, mem_ball_zero_iff.2 hlt⟩
  exact hb.trans_le (le_of_not_gt fun hlt => hband p hp ⟨hps,
    (pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num)).trans_le hge, hlt⟩)

/-- On an edge one point is inside a disc about the two circles, and within `3 t ^ 40 / τ`. -/
theorem FreeNeckDisc.norm_inner_edge (hτ : 0 < τ) {z : ℝ × ℝ} (hz : z.1 = 0 ∨ z.1 = 1)
    (hzt : stripForm D.disc z ∈ (freeSplit S t).target) :
    ‖S.coord.coord 0 ((freeSplit S t).symm (stripForm D.disc z)).2‖ * τ ≤ 3 * t ^ 40 := by
  obtain ⟨hpts, hin, -⟩ := eq_inner_of_mem_target hzt
  refine le_of_not_gt fun hlt => ?_
  refine D.notMem_edge hz (D.scale.freeDomain_of_outside (S := S) hτ f v
    (source_subset_offCurves S.disjoint hin.1) fun _ => hlt).1 ?_
  rw [hpts]
  exact Multiset.mem_cons_self _ _

end Pointwise

/-- **The maximum modulus.**  Where a disc has one point inside and none in a band about the
circle, that point is at most `t ^ 26` on a small ball, as it is so off the squares. -/
theorem FreeNeckDisc.norm_inner_le {t : ℝ} (D : FreeNeckDisc S τ η O O' x y a b f v N t)
    (hτ : τ ∈ Ioc (0 : ℝ) 1) (h13 : 3 * t ^ 13 < τ) {Z : Fin (5 * N) → ℝ × ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hconf : D.IsConfinedBy Z δ) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {r : ℝ}
    (hr : (15 * N + 4 : ℝ) * δ ≤ r)
    (hsplit : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist w z ≤ r →
      stripForm D.disc w ∈ (freeSplit S (t)).target) :
    ‖S.coord.coord 0 ((freeSplit S (t)).symm (stripForm D.disc z)).2‖ ≤ t ^ 26 := by
  have : Nonempty P.D.Surface := ⟨S.coord.point 0⟩
  have hpos := D.isModel.pos
  have hedge : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist w z ≤ r → (w.1 = 0 ∨ w.1 = 1) →
      ‖S.coord.coord 0 ((freeSplit S (t)).symm (stripForm D.disc w)).2‖ ≤ t ^ 26 :=
    fun w hw hwz hw0 => by
      refine le_of_mul_le_mul_right ?_ hτ.1
      refine (D.norm_inner_edge hτ.1 hw0 (hsplit w hw hwz)).trans ?_
      have h14 : t ^ 40 ≤ t ^ 39 :=
        pow_le_pow_of_le_one hpos.le (by linarith [D.isModel.lt_half]) (by norm_num)
      calc 3 * t ^ 40 ≤ 3 * t ^ 39 := by linarith
        _ = t ^ 26 * (3 * t ^ 13) := by ring
        _ ≤ t ^ 26 * τ := mul_le_mul_of_nonneg_left h13.le (pow_nonneg hpos.le 26)
  by_cases hz0 : z.1 = 0 ∨ z.1 = 1
  · exact hedge z hz (by simpa using le_trans (by have := hδ; positivity) hr) hz0
  -- a radius whose sphere misses the squares
  obtain ⟨j, hj⟩ : ∃ j : Fin (5 * N + 1), ∀ i,
      dist (Z i) z ∉ Icc ((3 * (j : ℝ) + 1) * δ) ((3 * (j : ℝ) + 3) * δ) := by
    by_contra h
    push Not at h
    choose g hg using h
    have hinj : Function.Injective g := fun j j' he => by
      refine Fin.ext (le_antisymm ?_ ?_)
      all_goals
        by_contra hlt
        have h1 := hg j
        have h2 := hg j'
        rw [he] at h1
        rw [not_le, ← Nat.add_one_le_iff] at hlt
        have h3 : ((_ + 1 : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 hlt
        push_cast at h3
        nlinarith [h1.1, h1.2, h2.1, h2.2, hδ]
    have := Fintype.card_le_of_injective g hinj
    simp at this
  set s : ℝ := (3 * (j : ℝ) + 2) * δ with hs
  have hj5 : (j : ℝ) ≤ 5 * N := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hsr : s ≤ r := by nlinarith [hδ]
  have hs0 : 0 < s := by
    have := hδ
    positivity
  have hsphere : ∀ w : ℝ × ℝ, dist w z = s → ∀ i, δ < dist w (Z i) := by
    intro w hw i
    by_contra hle
    refine hj i ⟨?_, ?_⟩
    · linarith [dist_triangle w (Z i) z]
    · linarith [dist_triangle_left (Z i) z w]
  set e := Complex.equivRealProdCLM with he
  set Ω : Set ℂ := e.toHomeomorph ⁻¹' (ball z s ∩ Ioo (0 : ℝ) 1 ×ˢ univ) with hΩ
  have hcl : closure Ω = e.toHomeomorph ⁻¹' closure (ball z s ∩ Ioo (0 : ℝ) 1 ×ˢ univ) :=
    (e.toHomeomorph.preimage_closure _).symm
  have hclT : ∀ w ∈ closure (ball z s ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧ dist w z ≤ s := fun w hw => by
    refine ⟨?_, mem_closedBall.1 (closure_ball_subset_closedBall
      (closure_mono inter_subset_left hw))⟩
    have := closure_mono inter_subset_right hw
    rwa [closure_prod_eq, closure_Ioo (zero_ne_one' ℝ), closure_univ] at this
  set g : ℂ → ℂ := fun w =>
    S.coord.coord 0 ((freeSplit S (t)).symm (stripForm D.disc (e w))).2 with hg
  have hgd : DiffContOnCl ℂ g Ω := by
    refine ⟨fun w hw => (mdifferentiableAt_iff_differentiableAt.1 ?_).differentiableWithinAt, ?_⟩
    · have hwT := hclT _ (subset_closure hw)
      have hin := (eq_inner_of_mem_target (hsplit _ hwT.1 (hwT.2.trans hsr))).2.1
      exact (((contMDiffOn_of_mem_maximalAtlas (S.coord.coord_mem 0)).contMDiffAt
        ((S.coord.coord 0).open_source.mem_nhds hin.1)).mdifferentiableAt (by simp)).comp w
        (D.isModel.mdifferentiableAt_inner D.mem_moduliSpace hw.2
          (hsplit _ hwT.1 (hwT.2.trans hsr)))
    · rw [hcl]
      refine (S.coord.coord 0).continuousOn.comp (continuous_snd.comp_continuousOn
        ((freeSplit S (t)).continuousOn_symm.comp ((StripDisc.continuousOn_stripForm _).comp
          e.continuous.continuousOn fun w hw => (hclT _ hw).1)
          fun w hw => hsplit _ (hclT _ hw).1 ((hclT _ hw).2.trans hsr))) fun w hw => ?_
      exact (eq_inner_of_mem_target (hsplit _ (hclT _ hw).1 ((hclT _ hw).2.trans hsr))).2.1.1
  have hb : Bornology.IsBounded Ω :=
    ((e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall z s)).isBounded).subset
      fun w hw => ball_subset_closedBall hw.1
  have hzΩ : e.symm z ∈ closure Ω := by
    refine subset_closure ?_
    show e (e.symm z) ∈ ball z s ∩ Ioo (0 : ℝ) 1 ×ˢ univ
    rw [e.apply_symm_apply]
    push Not at hz0
    exact ⟨mem_ball_self hs0, ⟨lt_of_le_of_ne hz.1.1 (Ne.symm hz0.1),
      lt_of_le_of_ne hz.1.2 hz0.2⟩, mem_univ _⟩
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le hb hgd (C := t ^ 26)
    (fun w hw => ?_) hzΩ
  · simpa [hg] using key
  have hwc : e w ∈ closure (ball z s ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    have := frontier_subset_closure hw
    rwa [hcl] at this
  obtain ⟨hwT, hwz⟩ := hclT _ hwc
  by_cases hw0 : (e w).1 = 0 ∨ (e w).1 = 1
  · exact hedge _ hwT (hwz.trans hsr) hw0
  push Not at hw0
  have hne : dist (e w) z = s := hwz.antisymm (not_lt.1 fun hlt => by
    have hwi : w ∈ interior Ω := by
      rw [((isOpen_ball.inter (isOpen_Ioo.prod isOpen_univ)).preimage
        e.toHomeomorph.continuous).interior_eq]
      exact ⟨mem_ball.2 hlt, ⟨lt_of_le_of_ne hwT.1.1 (Ne.symm hw0.1),
        lt_of_le_of_ne hwT.1.2 hw0.2⟩, mem_univ _⟩
    exact hw.2 hwi)
  exact (hconf _ hwT (hsphere _ hne)).2.2.2.1

/-- The times at which a disc of the diagram passes the centre. -/
def crossingSet (S : FreeSetup P A J j₀)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)) : Set (ℝ × ℝ) :=
  {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | S.coord.point 0 ∈ points (stripForm u z)}

/-- The tuples with the points outside the closed disc of radius `r` form an open set. -/
theorem FreeSetup.isOpen_setOf_forall_lt (S : FreeSetup P A J j₀) {r : ℝ} (hr : r < 4) :
    IsOpen {z : SymmetricProductSpace P.D.Surface P.D.d |
      ∀ p ∈ points z, p ∈ (S.coord.coord 0).source → r < ‖S.coord.coord 0 p‖} := by
  have h : {z : SymmetricProductSpace P.D.Surface P.D.d |
      ∀ p ∈ points z, p ∈ (S.coord.coord 0).source → r < ‖S.coord.coord 0 p‖} =
      {z | ∀ p ∈ points z,
        p ∈ ((S.coord.coord 0).source ∩ S.coord.coord 0 ⁻¹' closedBall 0 r)ᶜ} := by
    ext z
    simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_preimage,
      mem_closedBall_zero_iff, not_and, not_le]
  rw [h]
  exact SymmetricProductSpace.isOpen_setOf_forall_mem
    (Stab.isClosed_closedDisc_of_target S.coord S.target hr).isOpen_compl

/-- The generators have no point in the coordinate. -/
theorem FreeSetup.notMem_source_of_generator (S : FreeSetup P A J j₀) (g : P.D.Generator)
    {p : P.D.Surface} (hp : p ∈ points g.1) : p ∉ (S.coord.coord 0).source := fun hs => by
  obtain ⟨q, hq, hqx⟩ := g.2.1
  rw [← hqx] at hp
  obtain ⟨j, rfl⟩ := mem_points_mk.1 hp
  obtain ⟨s, hs'⟩ := hq j
  exact disjoint_left.1 S.disjoint hs (Or.inl (Or.inl (mem_iUnion.2 ⟨j, s, hs'⟩)))

section Limit

variable {t : ℕ → ℝ} {D : ∀ n, FreeNeckDisc S τ η O O' x y a b f v N (t n)}
  {Z : ℕ → Fin (5 * N) → ℝ × ℝ} {δ c : ℕ → ℝ} {B : Set (ℝ × ℝ)}
  {φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
  (hL : IsFreeLimit D Z δ c B φ u)
include hL

/-- The crossings of the limit are finitely many. -/
theorem IsFreeLimit.finite_crossingSet : (crossingSet S u).Finite := by
  obtain ⟨-, ⟨-, -, hV, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hs := S.coord.point_mem 0
  obtain ⟨ha, hb⟩ := notMem_of_mem_offCurves (source_subset_offCurves S.disjoint hs)
  exact (Bubble.finite_and_ncard_preimage_le hV ha hb
    (fun p ⟨j, hj⟩ => S.mem_nearDiagonal _ ⟨_, mem_points_mk.2 ⟨j, hj⟩, hs⟩)
    ((hL.isDomain _ (source_subset_offCurves S.disjoint hs) _).2 rfl) hL.mem_moduliSpace.2.1
    hL.mem_moduliSpace.2.2.1
    (Bubble.IsHolomorphicIn.of_mem_moduliSpace (fun s hs => S.good.1.2.1 s hs)
      hL.mem_moduliSpace)).1

/-- **Away from its crossings** the limit has its points outside some radius. -/
theorem IsFreeLimit.exists_radius {r : ℝ} (hr : 0 < r) : ∃ r₀ ∈ Ioc (0 : ℝ) (1 / 4),
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ p ∈ crossingSet S u, r ≤ dist z p) →
      ∀ q ∈ points (stripForm u z), q ∈ (S.coord.coord 0).source →
        r₀ < ‖S.coord.coord 0 q‖ := by
  obtain ⟨-, hW, -⟩ := id hL.mem_moduliSpace
  obtain ⟨R, hR⟩ := Stab.exists_forall_abs_mem (GLUB.tendsto_stripForm_atBot hW)
    (GLUB.tendsto_stripForm_atTop hW) (S.isOpen_setOf_forall_lt (r := 1) (by norm_num))
    (fun p hp hps => absurd hps (S.notMem_source_of_generator x hp))
    (fun p hp hps => absurd hps (S.notMem_source_of_generator y hp))
  set K : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) \ ⋃ p ∈ crossingSet S u, ball p r with hK
  have hKc : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).diff (isOpen_biUnion fun p _ => isOpen_ball)
  have hKT : K ⊆ Icc (0 : ℝ) 1 ×ˢ univ := fun z hz => ⟨hz.1.1, mem_univ _⟩
  -- the centre is met only at the crossings
  have hne : ∀ z ∈ K, S.coord.point 0 ∉ points (stripForm u z) := by
    intro z hz hzp
    obtain ⟨⟨s, r'⟩, hs⟩ : ∃ w, w = z := ⟨z, rfl⟩
    obtain ⟨hca, hcb⟩ := notMem_of_mem_offCurves
      (source_subset_offCurves S.disjoint (S.coord.point_mem 0))
    by_cases hz0 : z.1 ∈ Ioo (0 : ℝ) 1
    · exact hz.2 (mem_iUnion₂.2 ⟨z, ⟨⟨hz0, mem_univ _⟩, hzp⟩, mem_ball_self hr⟩)
    subst hs
    rcases hz.1.1.1.eq_or_lt with h | h
    · simp only at h
      subst h
      obtain ⟨p, hp, hpe⟩ := StripDisc.stripForm_mem_of_zero hW r'
      rw [← hpe] at hzp
      obtain ⟨l, hl⟩ := mem_points_mk.1 hzp
      exact hcb l (hl ▸ hp l)
    · obtain rfl : s = 1 := le_antisymm hz.1.1.2 (not_lt.1 fun h' => hz0 ⟨h, h'⟩)
      obtain ⟨p, hp, hpe⟩ := StripDisc.stripForm_mem_of_one hW r'
      rw [← hpe] at hzp
      obtain ⟨l, hl⟩ := mem_points_mk.1 hzp
      exact hca l (hl ▸ hp l)
  have hrad : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 4) ≤ 1 / 4 := fun n =>
    one_div_le_one_div_of_le (by norm_num) (by simp)
  set U : ℕ → Set (SymmetricProductSpace P.D.Surface P.D.d) := fun n =>
    {w | ∀ q ∈ points w, q ∈ (S.coord.coord 0).source →
      1 / ((n : ℝ) + 4) < ‖S.coord.coord 0 q‖} with hU
  obtain ⟨n, hn⟩ := (hKc.image_of_continuousOn
      ((StripDisc.continuousOn_stripForm u).mono hKT)).elim_directed_cover U
    (fun n => S.isOpen_setOf_forall_lt ((hrad n).trans_lt (by norm_num)))
    (by
      rintro _ ⟨z, hz, rfl⟩
      have hev : ∀ᶠ n : ℕ in atTop, ∀ q ∈ (points (stripForm u z)).toFinset,
          q ∈ (S.coord.coord 0).source → 1 / ((n : ℝ) + 4) < ‖S.coord.coord 0 q‖ := by
        refine (Finset.eventually_all _).2 fun q hq => ?_
        by_cases hqs : q ∈ (S.coord.coord 0).source
        · have hpos : 0 < ‖S.coord.coord 0 q‖ := norm_pos_iff.2 fun h0 => hne z hz (by
            rw [← S.coord.coord_point 0] at h0
            rw [← (S.coord.coord 0).injOn hqs (S.coord.point_mem 0) h0]
            exact Multiset.mem_toFinset.1 hq)
          have ht : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop 1
          exact (ht.eventually_lt_const hpos).mono fun n hn _ => hn
        · exact Eventually.of_forall fun n h => absurd h hqs
      obtain ⟨n, hn⟩ := hev.exists
      exact mem_iUnion.2 ⟨n, fun q hq hqs => hn q (Multiset.mem_toFinset.2 hq) hqs⟩)
    (Monotone.directed_le fun m n hmn w hw q hq hqs =>
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by simpa using hmn))
        (hw q hq hqs))
  refine ⟨1 / ((n : ℝ) + 4), ⟨by positivity, hrad n⟩, fun z hz hfar q hq hqs => ?_⟩
  by_cases hzR : |z.2| ≤ R
  · refine hn (mem_image_of_mem _ ⟨⟨hz.1, abs_le.1 hzR⟩, fun h => ?_⟩) q hq hqs
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 h
    exact (hfar p hp).not_gt (mem_ball.1 hzp)
  · exact lt_of_le_of_lt ((hrad n).trans (by norm_num))
      (hR z hz (le_of_not_ge hzR) q hq hqs)

omit hL in
/-- Translating the time keeps distances. -/
theorem dist_translate (z p : ℝ × ℝ) (s : ℝ) :
    dist (z.1, z.2 + s) p = dist z (p.1, p.2 - s) := by
  simp only [Prod.dist_eq, Real.dist_eq]
  ring_nf

/-- **Near the limit.**  On a compact set of times of the open strip off `B` where the limit is in
an open set, eventually the translated times are off the squares and the outer parts are in it. -/
theorem IsFreeLimit.eventually_mem {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKT : K ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ B) {G : Set (SymmetricProductSpace P.D.Surface P.D.d)}
    (hG : IsOpen G) (hu : ∀ z ∈ K, stripForm u z ∈ G) :
    ∀ᶠ n in atTop, ∀ z ∈ K, (∀ i, δ n < dist (z.1, z.2 + c n) (Z n i)) ∧
      (D n).outer (z.1, z.2 + c n) ∈ G := by
  refine Bubble.eventually_forall_mem_of_isCompact hK (P := fun n z =>
    (∀ i, δ n < dist (z.1, z.2 + c n) (Z n i)) ∧ (D n).outer (z.1, z.2 + c n) ∈ G) fun z hz => ?_
  obtain ⟨r, hr, hfar⟩ := hL.avoid z (hKT hz)
  have hlim : ∀ᶠ p : ℕ × (ℝ × ℝ) in atTop ×ˢ 𝓝[K] z,
      (D p.1).outer (p.2.1, p.2.2 + c p.1) ∈ G :=
    ((hL.tendsto z (hKT hz)).mono_left (prod_mono le_rfl (nhdsWithin_mono z hKT))).eventually
      (hG.mem_nhds (hu z hz))
  filter_upwards [hlim, hfar.prod_mk
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr) : closedBall z r ∈ 𝓝[K] z)]
    with p hp ⟨hsq, hpz⟩
  refine ⟨fun i => ?_, hp⟩
  rw [dist_translate]
  by_contra hle
  refine disjoint_left.1 (hsq i) hpz (mem_closedBall.2 ((not_lt.1 hle).trans ?_))
  linarith [hL.pos p.1]

/-- Off the squares the points are the inner one, inside `t ^ 26`, and the outer ones. -/
theorem IsFreeLimit.mem_points_of_far {n : ℕ} {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hoff : ∀ i, δ n < dist z (Z n i))
    {q : P.D.Surface} (hq : q ∈ points (stripForm (D n).disc z)) :
    (q ∈ coordDisc S.coord (t n ^ 6) ∧ ‖S.coord.coord 0 q‖ ≤ t n ^ 26) ∨
      (q ∈ points ((D n).outer z) ∧ q ∉ closure (coordDisc S.coord (t n ^ 6))) := by
  obtain ⟨hz', -, -, h26, -⟩ := hL.confined n z hz hoff
  obtain ⟨hpts, hin, hout⟩ := eq_inner_of_mem_target hz'
  rw [hpts, Multiset.mem_cons] at hq
  rcases hq with rfl | hq
  exacts [Or.inl ⟨hin, h26⟩, Or.inr ⟨hq, hout q hq⟩]

/-- Far in time the outer points are outside radius three and the squares are passed. -/
theorem IsFreeLimit.exists_far (n : ℕ) (M : ℝ) :
    ∃ R, M ≤ R ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |z.2| →
      (∀ i, δ n < dist z (Z n i)) ∧ ∀ q ∈ points (stripForm (D n).disc z),
        q ∈ (S.coord.coord 0).source → ‖S.coord.coord 0 q‖ ≤ t n ^ 26 ∨
          3 < ‖S.coord.coord 0 q‖ := by
  obtain ⟨R, hR⟩ := Stab.exists_forall_abs_mem (D n).tendsto_outer.1 (D n).tendsto_outer.2
    (S.isOpen_setOf_forall_lt (r := 3) (by norm_num))
    (fun p hp hps => absurd hps (S.notMem_source_of_generator x hp))
    (fun p hp hps => absurd hps (S.notMem_source_of_generator y hp))
  obtain ⟨R', hR'⟩ := (finite_range fun i => |(Z n i).2| + δ n).bddAbove
  refine ⟨max M (max R (R' + 1)), le_max_left _ _, fun z hz hzR => ?_⟩
  have hoff : ∀ i, δ n < dist z (Z n i) := fun i => by
    have h1 := hR' (mem_range_self i)
    have h2 := abs_sub_abs_le_abs_sub z.2 (Z n i).2
    have h3 : |z.2 - (Z n i).2| ≤ dist z (Z n i) :=
      (Real.dist_eq _ _).symm.le.trans (le_max_right _ _)
    linarith [(le_max_right R (R' + 1)).trans ((le_max_right M _).trans hzR)]
  refine ⟨hoff, fun q hq hqs => ?_⟩
  rcases hL.mem_points_of_far hz hoff hq with ⟨-, h⟩ | ⟨h, -⟩
  exacts [Or.inl h,
    Or.inr (hR z hz ((le_max_left R _).trans ((le_max_right M _).trans hzR)) q h hqs)]

/-- **Away from the crossings.**  Eventually one point is inside, and within `t ^ 26`, off balls
about the translated crossings of the limit. -/
theorem IsFreeLimit.eventually_off_crossings (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (hO' : ∀ x ∈ O', (points x).countP (· ∈ coordDisc S.coord 3) = 1) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (∀ p ∈ crossingSet S u, r ≤ dist (z.1, z.2 - c n) p) →
      (points (stripForm (D n).disc z)).countP (· ∈ coordDisc S.coord (t n ^ 6)) = 1 ∧
        ∀ q ∈ points (stripForm (D n).disc z), q ∈ coordDisc S.coord (t n ^ 6) →
          ‖S.coord.coord 0 q‖ ≤ t n ^ 26 := by
  have : Nonempty P.D.Surface := ⟨S.coord.point 0⟩
  have hC := hL.finite_crossingSet
  have : Finite (crossingSet S u) := hC.to_subtype
  set m := Nat.card (crossingSet S u) with hm
  -- a small radius
  obtain ⟨s, hs, hsr, hsball, hsB, hssep⟩ : ∃ s > 0, (4 * (m : ℝ) + 6) * s ≤ r ∧
      (∀ p ∈ crossingSet S u, closedBall p s ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ p ∈ crossingSet S u, ∀ b' ∈ B, dist b' p ≠ s) ∧
      ∀ p ∈ crossingSet S u, ∀ p' ∈ crossingSet S u, p ≠ p' → 2 * s < dist p p' := by
    have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, (4 * (m : ℝ) + 6) * s ≤ r :=
      eventually_nhdsWithin_of_eventually_nhds (((continuous_const.mul continuous_id).tendsto'
        0 0 (mul_zero _)).eventually_le_const hr)
    have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ p ∈ crossingSet S u,
        closedBall p s ⊆ Ioo (0 : ℝ) 1 ×ˢ univ := hC.eventually_all.2 fun p hp =>
      eventually_nhdsWithin_of_eventually_nhds
        (eventually_closedBall_subset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp.1))
    have h3 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ p ∈ crossingSet S u, ∀ b' ∈ B, dist b' p ≠ s :=
      hC.eventually_all.2 fun p _ => hL.finite.eventually_all.2 fun b' _ => by
        rcases (dist_nonneg : 0 ≤ dist b' p).eq_or_lt with h | h
        · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          linarith
        · exact eventually_nhdsWithin_of_eventually_nhds
            ((gt_mem_nhds h).mono fun s hs => ne_of_gt hs)
    have h4 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ p ∈ crossingSet S u, ∀ p' ∈ crossingSet S u,
        p ≠ p' → 2 * s < dist p p' := hC.eventually_all.2 fun p _ =>
      hC.eventually_all.2 fun p' _ => eventually_imp_distrib_left.2 fun hne =>
        eventually_nhdsWithin_of_eventually_nhds (((continuous_const.mul continuous_id).tendsto'
          0 0 (mul_zero _)).eventually_lt_const (dist_pos.2 hne))
    have h0 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    obtain ⟨s, hs, h1, h2, h3, h4⟩ := (h0.and (h1.and (h2.and (h3.and h4)))).exists
    exact ⟨s, hs, h1, h2, h3, h4⟩
  obtain ⟨r₀, ⟨hr₀, hr₀4⟩, hrad⟩ := hL.exists_radius (half_pos hs)
  set Ks : Set (ℝ × ℝ) := ⋃ p ∈ crossingSet S u, sphere p s with hKs
  have hKsT : Ks ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ B := fun z hz => by
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
    refine ⟨prod_mono Ioo_subset_Icc_self Subset.rfl (hsball p hp (sphere_subset_closedBall hzp)),
      fun hzB => hsB p hp z hzB (mem_sphere.1 hzp)⟩
  have hsph := hL.eventually_mem (hC.isCompact_biUnion fun p _ => isCompact_sphere p s) hKsT
    (S.isOpen_setOf_forall_lt (r := r₀) (by linarith))
    fun z hz => hrad z (hKsT hz).1 fun p' hp' => by
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
      rw [mem_sphere] at hzp
      by_cases h : p = p'
      · subst h; linarith
      · linarith [hssep p hp p' hp' h, dist_triangle_left p p' z]
  obtain ⟨q₁, hq₁, hnear⟩ := hL.near_inner r₀ hr₀
  have hpow : ∀ {j : ℕ}, j ≠ 0 → ∀ {x : ℝ}, 0 < x → ∀ᶠ n in atTop, t n ^ j < x :=
    fun hj _ hx => Stab.eventually_pow_lt hL.tendsto_param hj hx
  filter_upwards [hsph, hnear (s / 4) (by linarith), hpow (by norm_num : 13 ≠ 0)
      (div_pos hτ.1 three_pos), hpow (by norm_num : 7 ≠ 0) hq₁.2.1,
    hpow (by norm_num : 6 ≠ 0) hr₀,
    (((hL.tendsto_side.const_mul (15 * (N : ℝ) + 4))).eventually_le_const
      (by simpa using half_pos hs) : ∀ᶠ n in atTop, (15 * (N : ℝ) + 4) * δ n ≤ s / 2)]
    with n hsph hnear h13 h7 h6 hδs z hz hfar
  have hpos := (D n).isModel.pos
  have ht1 : t n < 1 := (D n).isModel.lt_half.trans (by norm_num)
  have hpl : ∀ {a b : ℕ}, a < b → t n ^ b < t n ^ a := fun hab =>
    pow_lt_pow_right_of_lt_one₀ hpos ht1 hab
  have h13' : 3 * t n ^ 13 < τ := by linarith
  have h33 : 3 * t n ^ 33 < τ := by linarith [hpl (show 13 < 33 by norm_num)]
  obtain ⟨hUo, hUoff, hU7, hUz, hUV⟩ := (D n).band_facts hτ.1 h33 hO'
  set L := coordBand S.coord (t n ^ 7) r₀ with hLdef
  have hLU : L ⊆ coordBand S.coord (t n ^ 7) 3 := fun q hq =>
    ⟨hq.1, hq.2.1, hq.2.2.trans_le (by linarith)⟩
  -- no point in the band off the balls
  have hnone : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (∀ p ∈ crossingSet S u, s ≤ dist (w.1, w.2 - c n) p) →
      ∀ q ∈ points (stripForm (D n).disc w), q ∉ L := by
    intro w hw hwfar q hq
    obtain ⟨M, hM⟩ := (hC.image fun p => |p.2 + c n| + s).bddAbove
    obtain ⟨R, hMR, hR⟩ := hL.exists_far n (max (|w.2| + 1) M)
    set K : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) \
      ⋃ p ∈ crossingSet S u, ball (p.1, p.2 + c n) s with hK
    have hd : ∀ w' p : ℝ × ℝ, dist w' (p.1, p.2 + c n) = dist (w'.1, w'.2 - c n) p :=
      fun w' p => by
        simp only [Prod.dist_eq, Real.dist_eq]
        ring_nf
    refine (D n).isModel.notMem_of_frontier hUo hU7 hUz hUV (D n).mem_moduliSpace (D n).isDomain
      (isPreconnected_coordBand S.coord S.target (pow_nonneg hpos.le 7) (by linarith)) hLU
      (hLU.trans hUoff) ((isCompact_Icc.prod isCompact_Icc).diff
        (isOpen_biUnion fun p _ => isOpen_ball) : IsCompact K)
      (fun w' hw' => ⟨hw'.1.1, mem_univ _⟩) ?_ (q := q₁) ⟨hq₁.1, h7, hq₁.2.2⟩ ?_
      (z := w) ?_ hq
    · intro w' hw' hwi p hp hpL
      by_cases hedge : w'.1 = 0 ∨ w'.1 = 1
      · exact (D n).notMem_edge hedge (hUoff (hLU hpL)) hp
      have hw'T : w' ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hw'.1.1, mem_univ _⟩
      by_cases hwR : R ≤ |w'.2|
      · rcases (hR w' hw'T hwR).2 p hp hpL.1 with h | h
        · linarith [hpL.2.1, hpl (show 7 < 26 by norm_num)]
        · linarith [hpL.2.2]
      by_cases hsphw : ∃ p₀ ∈ crossingSet S u, dist (w'.1, w'.2 - c n) p₀ = s
      · obtain ⟨p₀, hp₀, hd₀⟩ := hsphw
        obtain ⟨hoff, hout⟩ := hsph (w'.1, w'.2 - c n) (mem_biUnion hp₀ (mem_sphere.2 hd₀))
        simp only [sub_add_cancel, Prod.mk.eta] at hoff hout
        rcases hL.mem_points_of_far hw'T hoff hp with ⟨-, h⟩ | ⟨h, -⟩
        · linarith [hpL.2.1, hpl (show 7 < 26 by norm_num)]
        · linarith [hout p h hpL.1, hpL.2.2]
      push Not at hedge hsphw hwR
      refine hwi (mem_interior.2 ⟨(Ioo (0 : ℝ) 1 ×ˢ Ioo (-R) R) ∩
        ⋂ p₀ ∈ crossingSet S u, {v | s < dist v (p₀.1, p₀.2 + c n)}, ?_,
        ((isOpen_Ioo.prod isOpen_Ioo).inter (hC.isOpen_biInter fun p₀ _ =>
          isOpen_lt continuous_const (continuous_id.dist continuous_const))), ?_⟩)
      · rintro v ⟨hv, hv'⟩
        refine ⟨⟨Ioo_subset_Icc_self hv.1, Ioo_subset_Icc_self hv.2⟩, fun h => ?_⟩
        obtain ⟨p₀, hp₀, hvp⟩ := mem_iUnion₂.1 h
        exact (mem_iInter₂.1 hv' p₀ hp₀).le.not_gt (mem_ball.1 hvp)
      · refine ⟨⟨⟨lt_of_le_of_ne hw'.1.1.1 (Ne.symm hedge.1), lt_of_le_of_ne hw'.1.1.2 hedge.2⟩,
          abs_lt.1 hwR⟩, mem_iInter₂.2 fun p₀ hp₀ => ?_⟩
        refine lt_of_le_of_ne (not_lt.1 fun h => hw'.2 (mem_biUnion hp₀ (mem_ball.2 h))) ?_
        rw [hd]
        exact (hsphw p₀ hp₀).symm
    · intro w' hw' hqw
      have hwO : w' ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
        have := interior_mono (show K ⊆ Icc (0 : ℝ) 1 ×ˢ univ from
          fun v hv => ⟨hv.1.1, mem_univ _⟩) hw'
        rwa [interior_prod_eq, interior_Icc, interior_univ] at this
      obtain ⟨z₀, hz₀, hqz₀, hd₀⟩ := hnear w' hwO hqw
      have : ∃ p₀ ∈ crossingSet S u, dist z₀ p₀ < s / 2 := by
        by_contra h
        push Not at h
        linarith [hrad z₀ ⟨Ioo_subset_Icc_self hz₀.1, mem_univ _⟩ h q₁ hqz₀ hq₁.1, hq₁.2.2]
      obtain ⟨p₀, hp₀, hdp⟩ := this
      refine (interior_subset hw').2 (mem_biUnion hp₀ (mem_ball.2 ?_))
      rw [hd]
      linarith [dist_triangle (w'.1, w'.2 - c n) z₀ p₀]
    · refine ⟨⟨hw.1, abs_le.1 (by linarith [le_max_left (|w.2| + 1) M, hMR])⟩, fun h => ?_⟩
      obtain ⟨p₀, hp₀, hwp⟩ := mem_iUnion₂.1 h
      rw [mem_ball, hd] at hwp
      exact (hwfar p₀ hp₀).not_gt hwp
  have hcount : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (∀ p ∈ crossingSet S u, (4 * (m : ℝ) + 5) * s < dist (w.1, w.2 - c n) p) →
      (points (stripForm (D n).disc w)).countP (· ∈ coordDisc S.coord (t n ^ 6)) = 1 ∧
        stripForm (D n).disc w ∈ (freeSplit S (t n)).target := by
    intro w hw hwfar
    have hc1 := Stab.countP_eq_of_far (v := stripForm (D n).disc)
      (StripDisc.continuousOn_stripForm _) (isOpen_coordDisc S.coord (t n ^ 6))
      (fun r => countP_edge_of_mem_moduliSpace hτ (D n).mem_moduliSpace (by
        calc 3 * t n ^ 40 = t n ^ 7 * (3 * t n ^ 33) := by ring
          _ < t n ^ 7 * τ := mul_lt_mul_of_pos_left h33 (pow_pos hpos 7)
          _ ≤ t n ^ 6 * τ := mul_le_mul_of_nonneg_right (hpl (by norm_num)).le hτ.1.le) r)
      (ι := crossingSet S u) (c := fun p => (p.1.1, p.1.2 + c n)) (δ := s) (N := m) le_rfl
      (fun w' hw' hfree q hq hqf => by
        obtain ⟨hqs, hqn⟩ := mem_circle_of_mem_frontier S.target
          ((pow_le_one₀ hpos.le ht1.le).trans_lt (by norm_num)) hqf
        refine hnone w' hw' (fun p hp => ?_) q hq
          ⟨hqs, (hpl (by norm_num)).trans_eq hqn.symm, hqn.trans_lt h6⟩
        have h := hfree ⟨p, hp⟩
        simp only [Prod.dist_eq, Real.dist_eq] at h ⊢
        ring_nf at h ⊢
        exact h.le) hw (fun p => by
          have h := hwfar p.1 p.2
          simp only [Prod.dist_eq, Real.dist_eq] at h ⊢
          ring_nf at h ⊢
          exact h)
    refine ⟨hc1, mem_target_of_countP hpos ht1 h6 hc1 (hnone w hw fun p hp => ?_)⟩
    have hms : 0 ≤ (m : ℝ) * s := by positivity
    linarith [hwfar p hp]
  have hfar' : ∀ p ∈ crossingSet S u, (4 * (m : ℝ) + 5) * s < dist (z.1, z.2 - c n) p :=
    fun p hp => by linarith [hfar p hp]
  obtain ⟨hc1, hzt⟩ := hcount z hz hfar'
  refine ⟨hc1, fun q hq hqd => ?_⟩
  have hle := (D n).norm_inner_le hτ h13' (hL.pos n) (hL.confined n) hz hδs fun w hw hwz =>
    (hcount w hw fun p hp => by
    have h1 := hfar p hp
    have h2 : dist (z.1, z.2 - c n) (w.1, w.2 - c n) ≤ s / 2 := by
      refine le_of_eq_of_le ?_ hwz
      rw [dist_comm w z]
      simp [Prod.dist_eq, Real.dist_eq]
    have h3 := dist_triangle (z.1, z.2 - c n) (w.1, w.2 - c n) p
    linarith).2
  obtain ⟨hpts, hin, hout⟩ := eq_inner_of_mem_target hzt
  rw [hpts, Multiset.mem_cons] at hq
  rcases hq with rfl | hq
  exacts [hle, absurd (subset_closure hqd) (hout q hq)]

omit hL in
/-- Collapsing the disc twice is collapsing it once. -/
theorem collapseDisc_collapseDisc (q : P.D.Surface) :
    Stab.collapseDisc S.coord 1 (Stab.collapseDisc S.coord 1 q) =
      Stab.collapseDisc S.coord 1 q := by
  by_cases h : q ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 q‖ < 1
  · have heq : Stab.collapseDisc S.coord 1 q = S.coord.point 0 := if_pos h
    rw [heq]
    exact if_pos ⟨S.coord.point_mem 0, by simp [S.coord.coord_point 0]⟩
  · have heq : Stab.collapseDisc S.coord 1 q = q := if_neg h
    rw [heq, heq]

/-- The crossings are at crossing tuples. -/
theorem IsFreeLimit.mem_crossings {p : ℝ × ℝ} (hp : p ∈ crossingSet S u) :
    stripForm u p ∈ S.crossings :=
  (S.mem_crossings x y φ 1 (f (S.coord.point 0)) hL.index_one le_rfl
    ((hL.isDomain _ (source_subset_offCurves S.disjoint (S.coord.point_mem 0)) _).2 rfl) u
    hL.mem_moduliSpace hL.nonconstant).1 p ⟨Ioo_subset_Icc_self hp.1.1, mem_univ _⟩ hp.2

/-- **At a crossing.**  For every small radius eventually, on the translated disc about a crossing,
two points are in the unit disc and none on its circle, the others with the centre form tuples of
`O`, and on the annuli one of the two is close to the point of the limit. -/
theorem IsFreeLimit.eventually_near_crossing (hτ : τ ∈ Ioc (0 : ℝ) 1) (hO : IsOpen O)
    (hSO : ∀ ξ ∈ S.crossings, ξ ∈ O)
    (hO' : ∀ x ∈ O', (points x).countP (· ∈ coordDisc S.coord 3) = 1) {p : ℝ × ℝ}
    (hp : p ∈ crossingSet S u) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), closedBall p ρ ⊆ Ioo (0 : ℝ) 1 ×ˢ univ ∧
      ∀ r > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ closedBall p ρ,
        (points (stripForm (D n).disc (z.1, z.2 + c n))).countP (· ∈ coordDisc S.coord 1) = 2 ∧
        (∀ e ∈ points (stripForm (D n).disc (z.1, z.2 + c n)),
          e ∈ coordDisc S.coord 1 ∨ e ∉ closure (coordDisc S.coord 1)) ∧
        (∀ w : SymmetricProductSpace P.D.Surface P.D.d,
          points w = S.coord.point 0 ::ₘ
            (points (stripForm (D n).disc (z.1, z.2 + c n))).filter (· ∉ coordDisc S.coord 1) →
          w ∈ O) ∧
        (r ≤ dist z p → ∀ e ∈ points (stripForm (D n).disc (z.1, z.2 + c n)),
          e ∈ coordDisc S.coord 1 → e ∉ coordDisc S.coord (t n ^ 6) →
          ∀ e' ∈ points (stripForm u z), e' ∈ coordDisc S.coord 3 →
            ‖S.coord.coord 0 e - S.coord.coord 0 e'‖ ≤ ε) := by
  have : Nonempty P.D.Surface := ⟨S.coord.point 0⟩
  have : CompactSpace P.D.Surface := P.D.isOfType.compactSpace
  have : PreconnectedSpace P.D.Surface := P.D.isOfType.connectedSpace.toPreconnectedSpace
  have hξ := hL.mem_crossings hp
  obtain ⟨hξc, hξn, hξf⟩ := S.points_crossing _ hξ
  obtain ⟨W, L, hWo, hξW, hLc, hL₁, hL₂, hW, hcont⟩ :=
    Stab.exists_crossingRegion_of_coord S.coord S.target hO hξc hξn hξf (hSO _ hξ)
  have hW1 : ∀ w ∈ W, (points w).countP (· ∈ coordDisc S.coord 1) = 1 := fun w hw => (hW w hw).1
  set G : Set (ℝ × ℝ) := (Ioo (0 : ℝ) 1 ×ˢ univ ∩ stripForm u ⁻¹' W) \ (B \ {p}) with hG
  have hGo : IsOpen G := (((StripDisc.continuousOn_stripForm u).mono
    (prod_mono Ioo_subset_Icc_self Subset.rfl)).isOpen_inter_preimage
      (isOpen_Ioo.prod isOpen_univ) hWo).sdiff (hL.finite.subset sdiff_subset).isClosed
  obtain ⟨ρ₁, hρ₁, hρ₁G⟩ := nhds_basis_closedBall.mem_iff.1
    (hGo.mem_nhds ⟨⟨hp.1, hξW⟩, fun h => h.2 rfl⟩)
  filter_upwards [Ioc_mem_nhdsGT (half_pos hρ₁)] with ρ ⟨hρ, hρle⟩
  have hρG : closedBall p ρ ⊆ G := (closedBall_subset_closedBall (by linarith)).trans hρ₁G
  refine ⟨fun z hz => (hρG hz).1.1, fun r hr ε hε => ?_⟩
  set r' := min r ρ with hr'
  have hr'0 : 0 < r' := lt_min hr hρ
  set K : Set (ℝ × ℝ) := closedBall p ρ \ ball p r' with hK
  have hKc : IsCompact K := (isCompact_closedBall p ρ).diff isOpen_ball
  have hKT : K ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ B := fun z hz => by
    refine ⟨prod_mono Ioo_subset_Icc_self Subset.rfl (hρG hz.1).1.1, fun hzB => (hρG hz.1).2
      ⟨hzB, fun hzp => hz.2 ?_⟩⟩
    rw [mem_singleton_iff.1 hzp]
    exact mem_ball_self hr'0
  have hout := hL.eventually_mem hKc hKT hWo fun z hz => (hρG hz.1).1.2
  -- one point of an outer tuple of the region is in the unit disc
  have hone : ∀ w ∈ W, ∀ e₁ ∈ points w, ∀ e₂ ∈ points w, e₁ ∈ coordDisc S.coord 1 →
      e₂ ∈ coordDisc S.coord 1 → e₁ = e₂ := by
    intro w hw e₁ h1 e₂ h2 hd1 hd2
    have hc := hW1 w hw
    rw [Multiset.countP_eq_card_filter, Multiset.card_eq_one] at hc
    obtain ⟨e₀, he₀⟩ := hc
    have hm : ∀ e ∈ points w, e ∈ coordDisc S.coord 1 → e = e₀ := fun e he hd =>
      Multiset.mem_singleton.1 (he₀ ▸ Multiset.mem_filter.2 ⟨he, hd⟩)
    rw [hm e₁ h1 hd1, hm e₂ h2 hd2]
  have hW3 : ∀ w ∈ W, ∀ e ∈ points w, e ∈ coordDisc S.coord 3 → e ∈ coordDisc S.coord 1 :=
    fun w hw e he hd => by
      rcases (hW w hw).2 e he with ⟨hs, h⟩ | ⟨-, h⟩
      · exact ⟨hs, mem_ball_zero_iff.2 (by linarith)⟩
      · exact absurd ⟨hd.1, (mem_ball_zero_iff.1 hd.2).le⟩ h
  have hclose : ∀ᶠ n in atTop, ∀ z ∈ K, ∀ e ∈ points ((D n).outer (z.1, z.2 + c n)),
      e ∈ coordDisc S.coord 1 → ∀ e' ∈ points (stripForm u z), e' ∈ coordDisc S.coord 1 →
        ‖S.coord.coord 0 e - S.coord.coord 0 e'‖ ≤ ε := by
    refine Bubble.eventually_forall_mem_of_isCompact hKc (P := fun n z =>
      ∀ e ∈ points ((D n).outer (z.1, z.2 + c n)), e ∈ coordDisc S.coord 1 →
        ∀ e' ∈ points (stripForm u z), e' ∈ coordDisc S.coord 1 →
          ‖S.coord.coord 0 e - S.coord.coord 0 e'‖ ≤ ε) fun z hz => ?_
    obtain ⟨e₀, he₀, he₀d⟩ := Multiset.countP_pos.1
      (lt_of_lt_of_eq one_pos (hW1 _ (hρG hz.1).1.2).symm)
    set U₀ : Set P.D.Surface := coordDisc S.coord 1 ∩
      ((S.coord.coord 0).source ∩ S.coord.coord 0 ⁻¹' ball (S.coord.coord 0 e₀) (ε / 2)) with hU₀
    have hU₀o : IsOpen U₀ := (isOpen_coordDisc _ _).inter
      ((S.coord.coord 0).isOpen_inter_preimage isOpen_ball)
    set G₀ : Set (SymmetricProductSpace P.D.Surface P.D.d) :=
      W ∩ {w | ∃ e ∈ points w, e ∈ U₀} with hG₀
    have hG₀o : IsOpen G₀ := hWo.inter (Bubble.isOpen_setOf_exists_mem hU₀o)
    have hzG : stripForm u z ∈ G₀ :=
      ⟨(hρG hz.1).1.2, e₀, he₀, he₀d, he₀d.1, mem_ball_self (half_pos hε)⟩
    have hnear : ∀ w ∈ G₀, ∀ e ∈ points w, e ∈ coordDisc S.coord 1 →
        dist (S.coord.coord 0 e) (S.coord.coord 0 e₀) < ε / 2 := by
      rintro w ⟨hw, e₁, he₁, hd₁, -, hb⟩ e he hd
      rw [hone w hw e he e₁ he₁ hd hd₁]
      exact mem_ball.1 hb
    have hlim : ∀ᶠ q : ℕ × (ℝ × ℝ) in atTop ×ˢ 𝓝[K] z,
        (D q.1).outer (q.2.1, q.2.2 + c q.1) ∈ G₀ :=
      ((hL.tendsto z (hKT hz)).mono_left (prod_mono le_rfl (nhdsWithin_mono z hKT))).eventually
        (hG₀o.mem_nhds hzG)
    have hu : ∀ᶠ q : ℕ × (ℝ × ℝ) in atTop ×ˢ 𝓝[K] z, stripForm u q.2 ∈ G₀ :=
      tendsto_snd.eventually ((((StripDisc.continuousOn_stripForm u).mono
        (hKT.trans sdiff_subset)) z hz).tendsto.eventually (hG₀o.mem_nhds hzG))
    filter_upwards [hlim, hu] with q h1 h2 e he hd e' he' hd'
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (S.coord.coord 0 e) (S.coord.coord 0 e') (S.coord.coord 0 e₀),
      hnear _ h1 e he hd, hnear _ h2 e' he' hd']
  obtain ⟨q₂, hq₂, hwide⟩ := hL.near_wide
  filter_upwards [hout, hclose, hwide (ρ₁ / 4) (by linarith),
    Stab.eventually_pow_lt hL.tendsto_param (by norm_num : 6 ≠ 0) (by norm_num : (0 : ℝ) < 1 / 4),
    Stab.eventually_pow_lt hL.tendsto_param (by norm_num : 13 ≠ 0) (div_pos hτ.1 three_pos)]
    with n hout hclose hwide h6 h13
  have hpos := (D n).isModel.pos
  have ht1 : t n < 1 := (D n).isModel.lt_half.trans (by norm_num)
  have hpl : ∀ {a b : ℕ}, a < b → t n ^ b < t n ^ a := fun hab =>
    pow_lt_pow_right_of_lt_one₀ hpos ht1 hab
  have h33 : 3 * t n ^ 33 < τ := by linarith [hpl (show 13 < 33 by norm_num)]
  obtain ⟨hUo, hUoff, hU7, hUz, hUV⟩ := (D n).band_facts hτ.1 h33 hO'
  set v' := stripForm (D n).disc with hv'
  set p' : ℝ × ℝ := (p.1, p.2 + c n) with hp'
  set B₀ := coordBand S.coord (1 / 4) 3 with hB₀
  have hBU : B₀ ⊆ coordBand S.coord (t n ^ 7) 3 := fun e he =>
    ⟨he.1, by linarith [he.2.1, hpl (show 6 < 7 by norm_num)], he.2.2⟩
  have hback : ∀ w : ℝ × ℝ, ((w.1, w.2 - c n).1, (w.1, w.2 - c n).2 + c n) = w := fun w => by
    simp
  have hdist : ∀ w : ℝ × ℝ, dist (w.1, w.2 - c n) p = dist w p' := fun w => by
    simp only [hp', Prod.dist_eq, Real.dist_eq]
    ring_nf
  have hin : ∀ w ∈ closedBall p' ρ, (w.1, w.2 - c n) ∈ closedBall p ρ := fun w hw => by
    rwa [mem_closedBall, hdist]
  have hball : closedBall p' ρ ⊆ Ioo (0 : ℝ) 1 ×ˢ univ := fun w hw =>
    ⟨(hρG (hin w hw)).1.1.1, mem_univ _⟩
  -- the annulus
  have hann : ∀ w ∈ closedBall p' ρ, r' ≤ dist w p' →
      v' w ∈ (freeSplit S (t n)).target ∧ (D n).outer w ∈ W ∧
      ∀ e ∈ points (v' w), (e ∈ coordDisc S.coord (t n ^ 6) ∧ ‖S.coord.coord 0 e‖ ≤ t n ^ 26) ∨
        (e ∈ points ((D n).outer w) ∧ e ∉ closure (coordDisc S.coord (t n ^ 6))) := by
    intro w hw hrw
    obtain ⟨hoff, hWw⟩ := hout (w.1, w.2 - c n)
      ⟨hin w hw, fun h => by rw [mem_ball, hdist] at h; linarith⟩
    simp only [sub_add_cancel, Prod.mk.eta] at hoff hWw
    have hwT : w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
      ⟨Ioo_subset_Icc_self (hball hw).1, mem_univ _⟩
    exact ⟨(hL.confined n w hwT hoff).1, hWw, fun e he => hL.mem_points_of_far hwT hoff he⟩
  have hsphB : ∀ w ∈ closedBall p' ρ, r' ≤ dist w p' → ∀ e ∈ points (v' w), e ∉ B₀ := by
    intro w hw hrw e he heB
    obtain ⟨-, hWw, hsplit⟩ := hann w hw hrw
    rcases hsplit e he with ⟨-, h⟩ | ⟨h, -⟩
    · linarith [heB.2.1, hpl (show 6 < 26 by norm_num)]
    · rcases (hW _ hWw).2 e h with ⟨-, h'⟩ | ⟨-, h'⟩
      · linarith [heB.2.1]
      · exact h' ⟨heB.1, heB.2.2.le⟩
  -- no point in the wide band on the disc
  have hnone : ∀ w ∈ closedBall p' ρ, ∀ e ∈ points (v' w), e ∉ B₀ := by
    intro w hw e he
    refine (D n).isModel.notMem_of_frontier hUo hU7 hUz hUV (D n).mem_moduliSpace (D n).isDomain
      (isPreconnected_coordBand S.coord S.target (by norm_num) (by norm_num)) hBU
      (hBU.trans hUoff) (isCompact_closedBall p' ρ)
      (hball.trans (prod_mono Ioo_subset_Icc_self Subset.rfl)) (fun w' hw' hwi => ?_)
      (q := q₂) ⟨hq₂.1, hq₂.2.1, hq₂.2.2.trans (by norm_num)⟩ (fun w' hw' hq => ?_) hw he
    · rw [interior_closedBall p' hρ.ne'] at hwi
      exact hsphB w' hw' ((min_le_right r ρ).trans (not_lt.1 fun h => hwi (mem_ball.2 h)))
    · obtain ⟨z₀, hz₀, hqz₀, hd₀⟩ := hwide w' (hball (interior_subset hw')) hq
      have hz₀ρ : z₀ ∉ closedBall p ρ₁ := fun h => by
        rcases (hW _ (hρ₁G h).1.2).2 q₂ hqz₀ with ⟨-, h'⟩ | ⟨-, h'⟩
        · linarith [hq₂.2.1]
        · exact h' ⟨hq₂.1, by linarith [hq₂.2.2]⟩
      refine hz₀ρ (mem_closedBall.2 ?_)
      have hwp : dist (w'.1, w'.2 - c n) p ≤ ρ := hin w' (interior_subset hw')
      linarith [dist_triangle_left z₀ p (w'.1, w'.2 - c n)]
  have hband : ∀ w ∈ closedBall p' ρ, ∀ e ∈ points (v' w),
      ¬ (e ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 e‖ ∈ Icc (1 / 2 : ℝ) 2) :=
    fun w hw e he h => hnone w hw e he ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
  -- two points inside
  have hfilter : ∀ w ∈ closedBall p' ρ, r' ≤ dist w p' →
      (points (v' w)).countP (· ∈ coordDisc S.coord 1) = 2 ∧
      (points (v' w)).filter (· ∉ coordDisc S.coord 1) =
        (points ((D n).outer w)).filter (· ∉ coordDisc S.coord 1) := by
    intro w hw hrw
    obtain ⟨htgt, hWw, -⟩ := hann w hw hrw
    obtain ⟨hpts, hd6, -⟩ := eq_inner_of_mem_target htgt
    have hd1 : ((freeSplit S (t n)).symm (v' w)).2 ∈ coordDisc S.coord 1 :=
      ⟨hd6.1, mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hd6.2).trans (by linarith))⟩
    rw [hpts, Multiset.countP_cons_of_pos _ hd1,
      Multiset.filter_cons_of_neg (p := fun e => e ∉ coordDisc S.coord 1) _ (not_not.2 hd1)]
    exact ⟨congrArg (· + 1) (hW1 _ hWw), rfl⟩
  obtain ⟨w₀, hw₀⟩ : (sphere p' ρ).Nonempty := NormedSpace.sphere_nonempty.2 hρ.le
  have h2 : ∀ w ∈ closedBall p' ρ, (points (v' w)).countP (· ∈ coordDisc S.coord 1) = 2 :=
    fun w hw => (Stab.countP_eq_of_isPreconnected (convex_closedBall p' ρ).isPreconnected
      ((StripDisc.continuousOn_stripForm _).mono
        (hball.trans (prod_mono Ioo_subset_Icc_self Subset.rfl)))
      (isOpen_coordDisc S.coord 1) (fun w' hw' e he hef => by
        obtain ⟨hes, hen⟩ := mem_circle_of_mem_frontier S.target (by norm_num) hef
        exact hnone w' hw' e he ⟨hes, by rw [hen]; norm_num, by rw [hen]; norm_num⟩)
      hw (sphere_subset_closedBall hw₀)).trans
      (hfilter w₀ (sphere_subset_closedBall hw₀)
        ((min_le_right r ρ).trans (mem_sphere.1 hw₀).ge)).1
  set κ := Stab.collapseDisc S.coord 1 with hκ
  have hκin : ∀ {e}, e ∈ coordDisc S.coord 1 → κ e = S.coord.point 0 := fun {e} he =>
    if_pos ⟨he.1, mem_ball_zero_iff.1 he.2⟩
  have hκout : ∀ {e}, e ∉ coordDisc S.coord 1 → κ e = e := fun {e} he =>
    if_neg fun h => he ⟨h.1, mem_ball_zero_iff.2 h.2⟩
  intro z hz
  set w : ℝ × ℝ := (z.1, z.2 + c n) with hw
  have hwz : (w.1, w.2 - c n) = z := by simp [hw]
  have hwb : w ∈ closedBall p' ρ := by rwa [mem_closedBall, ← hdist, hwz]
  refine ⟨h2 w hwb, fun e he => ?_, fun e he => ?_, fun hrz e he hd hd6 e' he' hd' => ?_⟩
  · by_cases hd : e ∈ coordDisc S.coord 1
    · exact Or.inl hd
    refine Or.inr fun hcl => ?_
    have hfr : e ∈ frontier (coordDisc S.coord 1) := by
      rw [(isOpen_coordDisc S.coord 1).frontier_eq]
      exact ⟨hcl, hd⟩
    obtain ⟨hes, hen⟩ := mem_circle_of_mem_frontier S.target (by norm_num) hfr
    exact hnone w hwb e he ⟨hes, by rw [hen]; norm_num, by rw [hen]; norm_num⟩
  · refine IsFreeNeckModel.outer_mem_ball (D n).isModel
      ((D n).isModel.isStripSolution_stripForm (D n).mem_moduliSpace) hρ hball h2 hband
      (W := SymmetricProductSpace.map κ '' W) hLc hL₁ hL₂ ?_ ?_ ?_ hwb he
    · rintro _ ⟨x₀, hx₀, rfl⟩ e he
      rw [points_map, Multiset.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      by_cases hd : e₀ ∈ coordDisc S.coord 1
      · rw [hκin hd]
        exact Or.inl ⟨S.coord.point_mem 0, by simp [S.coord.coord_point 0]⟩
      · rw [hκout hd]
        exact ((hW x₀ hx₀).2 e₀ he₀).imp_right And.left
    · rintro T F hT hF hmiss z₀ hz₀ ⟨_, ⟨x₀, hx₀, rfl⟩, hF₀⟩
      refine hcont T F hT hF hmiss z₀ hz₀ ⟨x₀, hx₀, hF₀.trans ?_⟩
      refine congrArg (fun w => appendPoint (w, S.coord.point 0)) (SymmetricProductSpace.ext ?_)
      simp only [points_map, Multiset.map_map, hκ, Function.comp_def, collapseDisc_collapseDisc]
    · intro w' hw' e he
      have hw'b := sphere_subset_closedBall hw'
      have hrw : r' ≤ dist w' p' := (min_le_right r ρ).trans (mem_sphere.1 hw').ge
      obtain ⟨-, hWw, -⟩ := hann w' hw'b hrw
      refine ⟨(D n).outer w', hWw, SymmetricProductSpace.ext ?_⟩
      rw [he, (hfilter w' hw'b hrw).2, points_map]
      conv_lhs => rw [← Multiset.filter_add_not (· ∈ coordDisc S.coord 1)
        (points ((D n).outer w'))]
      rw [Multiset.map_add,
        Multiset.map_congr rfl fun e he => hκin (Multiset.mem_filter.1 he).2,
        Multiset.map_congr rfl fun e he => hκout (Multiset.mem_filter.1 he).2, Multiset.map_id',
        Multiset.map_const', ← Multiset.countP_eq_card_filter, hW1 _ hWw]
      simp
  · have hrw : r' ≤ dist w p' := by
      rw [← hdist, hwz]
      exact (min_le_left r ρ).trans hrz
    obtain ⟨-, hWw, hsplit⟩ := hann w hwb hrw
    rcases hsplit e he with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h hd6
    · refine hclose z ⟨hz, fun h' => ?_⟩ e h hd e' he' (hW3 _ (hρG hz).1.2 e' he' hd')
      rw [mem_ball] at h'
      linarith [min_le_left r ρ]

end Limit

end FloerAnalysis.Link

end
