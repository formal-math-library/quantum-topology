/-
Bounds along a disc of a diagram for the quotient of a small free pair over it.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeCrossingTimes
import Canon.Lemmas.FloerAnalysis.LINK.FreeEdgeTimes
import Canon.Lemmas.FloerAnalysis.LINK.FreeShape
import Canon.Lemmas.FloerAnalysis.LINK.FreeZone

/-!
# A disc of the diagram and the quotient over it

For small `τ` the quotient with simple poles at the crossings of a disc `v` has no zero on the
closed quadrant and keeps from the marks away from the axes.  By compactness one constant then
bounds all that the discs over `v` need: near the crossings the point of `v` in the disc is the
only one, the others with the centre form tuples of `O` and its coordinate times the quotient is
bounded above and below, and elsewhere either the quotient is bounded and off the marks or the
path is the complex structure.  None of this involves the factor of the pair.

## Main definitions

* `FloerAnalysis.Link.IsCrossingQuotient`: the quotient.
* `FloerAnalysis.Link.crossingValue`: the coordinate of the point in the disc.
* `FloerAnalysis.Link.IsDiscBound`: the bounds.

## Main results

* `FloerAnalysis.Link.exists_isCrossingQuotient`: the quotient for small `τ`.
* `FloerAnalysis.Link.FreeSetup.exists_isDiscBound`: the bounds.
-/

open Set Metric Topology Filter Bornology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Link

/-- The quotient of the weight of the point `a` and parameter `τ` with simple poles at `F` and no
zero, at distance from the marks of height at most `η₀` in the sector `δ ‖z‖ ≤ re z, im z`. -/
structure IsCrossingQuotient (a : Bool) (τ δ η₀ : ℝ) (F : Finset ℂ)
    (x : Fin (2 * F.card) → ℝ) : Prop where
  /-- The poles are in the quadrant. -/
  subset : ↑F ⊆ quadrant
  /-- They are the zeros of the denominator. -/
  zero : ∀ z ∈ closedQuadrant, freePoly (innerWeight a τ) x z = 0 ↔ z ∈ F
  /-- They are simple. -/
  simple : ∀ p ∈ F, ∃ r ≠ 0,
    Tendsto (fun z => (z - p) * freeQuotient (innerWeight a τ) x z) (𝓝[≠] p) (𝓝 r)
  /-- The numerator has no zero. -/
  neg : ∀ z ∈ closedQuadrant, freePoly (innerWeight a τ) x (-z) ≠ 0
  /-- It is continuous off the poles. -/
  continuousOn : ContinuousOn (freeQuotient (innerWeight a τ) x) (closedQuadrant \ ↑F)
  /-- It tends to one at infinity. -/
  tendsto_one :
    Tendsto (freeQuotient (innerWeight a τ) x) (cocompact ℂ ⊓ 𝓟 closedQuadrant) (𝓝 1)
  /-- It keeps from the marks. -/
  marks : ∃ r₀ > 0, ∀ z ∈ closedQuadrant \ ↑F, δ * ‖z‖ ≤ z.re → δ * ‖z‖ ≤ z.im →
    ∀ η ∈ Icc 0 η₀, ∀ m, r₀ ≤ ‖innerQuotient a τ x z - freeMark τ η m‖

/-- **The quotient.**  For small `τ` it exists, for the point over `-1` and, without poles, for
the other. -/
theorem exists_isCrossingQuotient {F : Finset ℂ} (hF : ↑F ⊆ quadrant) {a : Bool}
    (ha : a = true ∨ F = ∅) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∃ x : Fin (2 * F.card) → ℝ,
      (∀ x' : Fin (2 * F.card) → ℝ, (∀ z ∈ F, freePoly (innerWeight a τ) x' z = 0) → x' = x) ∧
      ∃ η₀ > 0, IsCrossingQuotient a τ δ η₀ F x := by
  classical
  set p : Fin F.card → ℂ := fun i => (F.equivFin.symm i : ℂ)
  have hp : Function.Injective p := Subtype.val_injective.comp F.equivFin.symm.injective
  have hpF : ∀ i, p i ∈ F := fun i => (F.equivFin.symm i).2
  have hFp : ∀ z ∈ F, ∃ i, p i = z := fun z hz => ⟨F.equivFin ⟨z, hz⟩, by simp [p]⟩
  have himage : Finset.univ.image p = F := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hpF i, hFp z⟩
  have hq : ∀ i, p i ∈ quadrant := fun i => hF (hpF i)
  obtain ⟨X, hX, hXe⟩ := exists_continuousAt_freePoly hp fun i => (hq i).2
  obtain ⟨X', -, -, hX'e⟩ := exists_freeQuotient hp hq
  have hx0 : ∀ i, freePoly 1 (X (1, p)) (p i) = 0 := (hXe.self_of_nhds _).2 rfl
  set τ' : ℝ → ℝ := fun τ => if a then -τ else τ
  have hτ' : Tendsto τ' (𝓝[>] 0) (𝓝 0) := by
    refine ((?_ : Continuous τ').tendsto' 0 0 (by cases a <;> simp [τ'])).mono_left
      nhdsWithin_le_nhds
    cases a <;> simp [τ'] <;> fun_prop
  have hG : Tendsto (fun τ => ((1 - (τ' τ : ℂ) * Complex.I), p)) (𝓝[>] 0) (𝓝 (1, p)) := by
    have h : Continuous fun r : ℝ => ((1 - (r : ℂ) * Complex.I), p) := by fun_prop
    exact (h.tendsto' 0 (1, p) (by simp)).comp hτ'
  have hY : Tendsto (fun τ => ((1 - (τ' τ : ℂ) * Complex.I),
      X (1 - (τ' τ : ℂ) * Complex.I, p))) (𝓝[>] 0) (𝓝 (1, X (1, p))) :=
    ((continuous_fst.tendsto _).comp hG).prodMk_nhds (hX.tendsto.comp hG)
  filter_upwards [hG.eventually hXe, (hτ'.prodMk_nhds tendsto_const_nhds).eventually hX'e,
    hY.eventually (eventually_norm_freePoly_lt hp hq hx0), self_mem_nhdsWithin]
    with τ hiff hfacts hlt hτ
  have hτ0 : (0 : ℝ) < τ := hτ
  obtain ⟨hfree, hres, hzero, -⟩ := hfacts
  set γ : ℂ := 1 - (τ' τ : ℂ) * Complex.I
  have hγ : innerWeight a τ = γ := by cases a <;> simp [innerWeight, γ, τ']
  have hXX : X' (γ, p) = X (γ, p) := (hiff _).1 fun i =>
    (hzero _ ⟨(hq i).1.le, (hq i).2.le⟩).2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [show ((γ : ℂ), p) = (γ, p) from rfl] at hXX
  rw [hXX, himage] at hfree hzero
  rw [hXX] at hres
  set x := X (γ, p)
  have hneg : ∀ z ∈ closedQuadrant, freePoly γ x (-z) ≠ 0 := fun z hz h0 => by
    have := hlt z hz
    change ‖freePoly γ x z‖ < 2 * ‖freePoly γ x (-z)‖ at this
    rw [h0, norm_zero, mul_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  refine ⟨x, fun x' h => (hiff _).1 fun i => hγ ▸ h _ (hpF i), ?_⟩
  have hm : Even (2 * F.card) := even_two_mul _
  obtain ⟨r₁, hr₁, hlow⟩ := exists_eventually_le_dist hm (γ, x) isClosed_closedQuadrant zero_ne_one
    fun z hz => by rw [zero_mul]; exact hneg z hz
  have hlow' : ∀ z ∈ closedQuadrant \ ↑F, r₁ ≤ ‖freeQuotient γ x z‖ := fun z hz =>
    dist_zero_right (freeQuotient γ x z) ▸
      hlow.self_of_nhds z hz.1 fun h => hz.2 ((hzero z hz.1).1 h)
  obtain ⟨η₀, hη₀, r₂, hr₂, hmarks⟩ : ∃ η₀ > 0, ∃ r₀ > 0, ∀ z ∈ closedQuadrant \ ↑F,
      δ * ‖z‖ ≤ z.re → δ * ‖z‖ ≤ z.im → ∀ η ∈ Icc 0 η₀, ∀ m,
        r₀ ≤ ‖innerQuotient a τ x z - freeMark τ η m‖ := by
    rcases Bool.eq_false_or_eq_true a with rfl | rfl
    · obtain ⟨η₀, hη₀, r₂, hr₂, h⟩ := exists_eventually_le_dist_marks (y := (γ, x)) hm hτ0
        (by simpa [τ'] using hfree) hzero hneg hδ
      refine ⟨η₀, hη₀, min r₁ r₂, lt_min hr₁ hr₂, fun z hz hre him η hη m => ?_⟩
      obtain ⟨h1, h2⟩ := h.self_of_nhds z hre him (fun h0 => hz.2 ((hzero z hz.1).1 h0)) η hη
      rw [dist_eq_norm] at h1 h2
      have hiq : innerQuotient true τ x z = -freeQuotient γ x z := by
        simp [innerQuotient, γ, τ']
      fin_cases m
      · simpa [hiq, freeMark] using (min_le_left r₁ r₂).trans (hlow' z hz)
      · simpa [hiq, freeMark] using (min_le_right r₁ r₂).trans h1
      · simpa [hiq, freeMark] using (min_le_right r₁ r₂).trans h2
    · obtain rfl : F = ∅ := ha.resolve_left (by simp)
      refine ⟨1, one_pos, 1, one_pos, fun z _ _ _ η _ m => ?_⟩
      have : IsEmpty (Fin (2 * (∅ : Finset ℂ).card)) := ⟨fun i => absurd i.2 (by simp)⟩
      have hiq : innerQuotient false τ x z = 1 := by
        simp only [innerQuotient, freeQuotient, freePoly, Finset.univ_eq_empty, Finset.sum_empty]
        simp
      rw [hiq]
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      fin_cases m <;> simp [freeMark]
  refine ⟨η₀, hη₀, hF, hγ.symm ▸ hzero, fun q hq' => ?_, hγ.symm ▸ hneg,
    hγ.symm ▸ hfree.continuousOn, hγ.symm ▸ hfree.tendsto_one, r₂, hr₂, hmarks⟩
  obtain ⟨i, rfl⟩ := hFp q hq'
  exact hγ.symm ▸ hres i

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}

/-- The coordinate of the point in the unit disc of a disc read on the quadrant. -/
def crossingValue {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {d : ℕ} (c : BoundaryCoordinates X 1)
    (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)) (z : ℂ) : ℂ :=
  (discValues c 1 (stripForm v (stripTime z))).sum

open Classical in
/-- The bounds along a disc `v` with crossings `F` for the discs of a small pair over it. -/
structure IsDiscBound (S : FreeSetup P A J j₀)
    (O : Set (SymmetricProductSpace P.D.Surface P.D.d)) (a : Bool) (τ η : ℝ) (F : Finset ℂ)
    (x : Fin (2 * F.card) → ℝ)
    (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)) (C : ℝ) : Prop where
  /-- The constant. -/
  one_lt : 1 < C
  /-- The crossings. -/
  cross : ∀ q ∈ strip, S.coord.point 0 ∈ points (stripForm v q) ↔ quadrantTime q ∈ F
  /-- Near them the coordinate of the point in the disc is the crossing value. -/
  value : ∀ p ∈ F, ∀ᶠ z in 𝓝 p, ∀ w ∈ points (stripForm v (stripTime z)),
    w ∈ coordDisc S.coord 1 → S.coord.coord 0 w = crossingValue S.coord v z
  /-- It has zeros of order below two. -/
  simple : ∀ p ∈ F, Tendsto (fun z => (z - p) ^ 2 / crossingValue S.coord v z) (𝓝[≠] p) (𝓝 0)
  /-- The coordinate of a point in the disc times the quotient is bounded. -/
  upper : ∀ q ∈ strip, quadrantTime q ∉ F → ∀ w ∈ points (stripForm v q),
    w ∈ coordDisc S.coord 1 →
      ‖S.coord.coord 0 w * freeQuotient (innerWeight a τ) x (quadrantTime q)‖ ≤ C
  /-- A point near the centre is the only one in the disc of radius three. -/
  single : ∀ q ∈ strip, ∀ w ∈ points (stripForm v q), w ∈ coordDisc S.coord (1 / C) →
    (points (stripForm v q)).countP (· ∈ coordDisc S.coord 3) = 1
  /-- At such a point the time is interior, the others with the centre form a tuple of `O`, and
  the product is bounded below. -/
  near : ∀ q ∈ strip, ∀ w ∈ points (stripForm v q), w ∈ coordDisc S.coord (1 / C) →
    q ∈ interior strip ∧
      (∀ x' : SymmetricProductSpace P.D.Surface P.D.d, points x' = S.coord.point 0 ::ₘ
        (points (stripForm v q)).filter (· ∉ coordDisc S.coord 1) → x' ∈ O) ∧
      (quadrantTime q ∉ F →
        1 / C ≤ ‖S.coord.coord 0 w * freeQuotient (innerWeight a τ) x (quadrantTime q)‖)
  /-- Where the path is not the complex structure the quotient is bounded and off the marks. -/
  far : ∀ q ∈ interior strip,
    (∀ᶠ x' in 𝓝 (stripForm v q), ∀ w, GLUB.flatPath J q.1 x' w = Complex.I • w) ∨
      (‖freeQuotient (innerWeight a τ) x (quadrantTime q)‖ ≤ C ∧
        ∀ m, 1 / C ≤ ‖innerQuotient a τ x (quadrantTime q) - freeMark τ η m‖)
  /-- Where no point is in the unit disc the quotient is bounded. -/
  outer : ∀ q ∈ strip, (∀ w ∈ points (stripForm v q), w ∉ coordDisc S.coord 1) →
    ‖freeQuotient (innerWeight a τ) x (quadrantTime q)‖ ≤ C

open Classical in
/-- Near a crossing tuple one point is in the unit disc and the others with the centre form tuples
of an open set about it. -/
theorem FreeSetup.eventually_crossing (S : FreeSetup P A J j₀)
    {O : Set (SymmetricProductSpace P.D.Surface P.D.d)} (hO : IsOpen O)
    {ξ : SymmetricProductSpace P.D.Surface P.D.d} (hξ : ξ ∈ S.crossings) (hξO : ξ ∈ O) :
    ∀ᶠ y in 𝓝 ξ, ∃ w, (points y).filter (· ∈ coordDisc S.coord 1) = {w} ∧
      ∀ x' : SymmetricProductSpace P.D.Surface P.D.d, points x' = S.coord.point 0 ::ₘ
        (points y).filter (· ∉ coordDisc S.coord 1) → x' ∈ O := by
  obtain ⟨hmem, hnd, honly⟩ := S.points_crossing ξ hξ
  obtain ⟨p₀, rfl⟩ := mk_surjective ξ
  obtain ⟨i₀, hi₀⟩ := mem_points_mk.1 hmem
  have hinj := nodup_points_mk.1 hnd
  have hout : ∀ n, n ≠ i₀ → p₀ n ∈ (closure (coordDisc S.coord 1))ᶜ := fun n hn =>
    mem_coordOuter S.target (by norm_num) fun hs => absurd
      (hinj ((honly _ (mem_points_mk.2 ⟨n, rfl⟩) hs).trans hi₀.symm)) hn
  have hcentre : S.coord.point 0 ∈ coordDisc S.coord 1 :=
    ⟨S.coord.point_mem 0, by rw [mem_preimage, S.coord.coord_point]; exact mem_ball_self one_pos⟩
  have hupd : ∀ᶠ p in 𝓝 p₀,
      SymmetricProductSpace.mk (Function.update p i₀ (S.coord.point 0)) ∈ O := by
    refine (SymmetricProductSpace.mk.continuous.comp
      (continuous_id.update i₀ continuous_const)).continuousAt.eventually_mem (hO.mem_nhds ?_)
    show SymmetricProductSpace.mk (Function.update p₀ i₀ (S.coord.point 0)) ∈ O
    rwa [← hi₀, Function.update_eq_self]
  have hin : ∀ᶠ p in 𝓝 p₀, p i₀ ∈ coordDisc S.coord 1 :=
    (continuous_apply i₀).continuousAt.eventually_mem
      ((isOpen_coordDisc S.coord 1).mem_nhds (hi₀ ▸ hcentre))
  have hoff : ∀ᶠ p in 𝓝 p₀, ∀ n, n ≠ i₀ → p n ∉ coordDisc S.coord 1 := eventually_all.2 fun n => by
    by_cases hn : n = i₀
    · exact Eventually.of_forall fun p h => absurd hn h
    · filter_upwards [(continuous_apply n).continuousAt.eventually_mem
        (isClosed_closure.isOpen_compl.mem_nhds (hout n hn))] with p hp _
      exact fun h => hp (subset_closure h)
  have hmap := SymmetricProductSpace.isOpenMap_mk.image_mem_nhds (hupd.and (hin.and hoff))
  refine mem_of_superset hmap ?_
  rintro _ ⟨p, ⟨hpO, hp1, hp2⟩, rfl⟩
  have hfil : (Finset.univ.filter fun n => p n ∈ coordDisc S.coord 1) = {i₀} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by_contra fun hn => hp2 n hn h, fun h => h ▸ hp1⟩
  have hfil' : (Finset.univ.filter fun n => p n ∉ coordDisc S.coord 1) =
      Finset.univ.erase i₀ := by
    rw [Finset.filter_not, hfil, Finset.sdiff_singleton_eq_erase]
  refine ⟨p i₀, ?_, fun x' hx' => ?_⟩
  · rw [points_mk, ← Fin.univ_val_map, Multiset.filter_map]
    refine (congrArg (fun T : Finset (Fin P.D.d) => T.val.map p) hfil).trans ?_
    simp
  · convert hpO using 1
    refine SymmetricProductSpace.ext ?_
    rw [hx', points_mk, points_mk, ← Fin.univ_val_map, ← Fin.univ_val_map, Multiset.filter_map]
    refine (congrArg (fun T : Finset (Fin P.D.d) => S.coord.point 0 ::ₘ T.val.map p) hfil').trans ?_
    conv_rhs => rw [← Finset.insert_erase (Finset.mem_univ i₀),
      Finset.insert_val_of_notMem (Finset.notMem_erase i₀ _), Multiset.map_cons,
      Function.update_self]
    exact congrArg _ (Multiset.map_congr rfl fun n hn =>
      (Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_def.2 hn)) _ _).symm)

/-- The path is the complex structure near the edges of the strip. -/
theorem FreeSetup.exists_edge_width (S : FreeSetup P A J j₀) :
    ∃ ε > 0, ε < 1 / 2 ∧ ∀ s ∈ Icc (0 : ℝ) 1, (s < ε ∨ 1 - ε < s) →
      ∀ (x : SymmetricProductSpace P.D.Surface P.D.d) (v : Fin P.D.d → ℂ),
        GLUB.flatPath J s x v = Complex.I • v := by
  obtain ⟨h0, h1⟩ := eventually_sup.1 S.eq_I_edge
  obtain ⟨e₀, he₀, hb₀⟩ := Metric.mem_nhdsWithin_iff.1 h0
  obtain ⟨e₁, he₁, hb₁⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨min (1 / 4) (min e₀ e₁), lt_min (by norm_num) (lt_min he₀ he₁),
    (min_le_left _ _).trans_lt (by norm_num), fun s hs hor => ?_⟩
  have hle₀ : min (1 / 4) (min e₀ e₁) ≤ e₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hle₁ : min (1 / 4) (min e₀ e₁) ≤ e₁ := (min_le_right _ _).trans (min_le_right _ _)
  rcases hor with h | h
  · exact hb₀ ⟨by rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hs.1]; linarith, hs⟩
  · refine hb₁ ⟨?_, hs⟩
    rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
    linarith

/-- A time away from the edges gives a point of a sector. -/
theorem sector_quadrantTime {ε : ℝ} (hε : 0 < ε) {q : ℝ × ℝ} (hq : q.1 ∈ Icc ε (1 - ε)) :
    Real.sin (π / 2 * ε) * ‖quadrantTime q‖ ≤ (quadrantTime q).re ∧
      Real.sin (π / 2 * ε) * ‖quadrantTime q‖ ≤ (quadrantTime q).im := by
  obtain ⟨h1, h2⟩ := hq
  have hπ := Real.pi_pos
  rw [norm_quadrantTime, (quadrantTime_re_im q).1, (quadrantTime_re_im q).2,
    mul_comm (Real.sin _)]
  refine ⟨mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le,
    mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le⟩
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
  · rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)

/-- The tuples with a point in an open set form an open set. -/
theorem isOpen_setOf_exists_mem {X : Type*} [TopologicalSpace X] {d : ℕ} {U : Set X}
    (hU : IsOpen U) : IsOpen {y : SymmetricProductSpace X d | ∃ a ∈ points y, a ∈ U} := by
  rw [← isQuotientMap_mk.isOpen_preimage]
  have : (SymmetricProductSpace.mk : (Fin d → X) → SymmetricProductSpace X d) ⁻¹'
      {y | ∃ a ∈ points y, a ∈ U} = ⋃ k, (fun p : Fin d → X => p k) ⁻¹' U := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, mem_points_mk, mem_iUnion]
    exact ⟨fun ⟨_, ⟨k, hk⟩, ha⟩ => ⟨k, hk ▸ ha⟩, fun ⟨k, hk⟩ => ⟨_, ⟨k, rfl⟩, hk⟩⟩
  rw [this]
  exact isOpen_iUnion fun k => hU.preimage (continuous_apply k)

open Classical in
/-- The ball of a crossing: one point in the unit disc, with the crossing function as coordinate,
the others with the centre in `O`, and the coordinate times the quotient bounded above and below. -/
theorem FreeSetup.exists_crossing_ball (S : FreeSetup P A J j₀)
    {O : Set (SymmetricProductSpace P.D.Surface P.D.d)} (hO : IsOpen O)
    {W : ℂ → SymmetricProductSpace P.D.Surface P.D.d} {p : ℂ} (hp : p ∈ quadrant)
    (hW : ContinuousAt W p) (hcross : W p ∈ S.crossings) (hpO : W p ∈ O) {g : ℂ → ℂ}
    (hga : AnalyticAt ℂ g p) (hg0 : g p = 0) (hg1 : deriv g p ≠ 0)
    (hev : ∀ᶠ z in 𝓝 p, ∃ a, (points (W z)).filter (· ∈ coordDisc S.coord 3) = {a} ∧
      S.coord.coord 0 a = g z) {Q : ℂ → ℂ}
    (hQ : ∃ r ≠ 0, Tendsto (fun z => (z - p) * Q z) (𝓝[≠] p) (𝓝 r)) {G : Set ℂ}
    (hG : G ∈ 𝓝[≠] p) :
    ∃ r > 0, ∃ K > 1, ∀ z ∈ ball p r, z ∈ quadrant ∧
      (∃ w, (points (W z)).filter (· ∈ coordDisc S.coord 1) = {w} ∧ S.coord.coord 0 w = g z ∧
        ∀ x' : SymmetricProductSpace P.D.Surface P.D.d, points x' = S.coord.point 0 ::ₘ
          (points (W z)).filter (· ∉ coordDisc S.coord 1) → x' ∈ O) ∧
      (z ≠ p → z ∈ G ∧ 1 / K ≤ ‖g z * Q z‖ ∧ ‖g z * Q z‖ ≤ K) := by
  obtain ⟨r, hr, hlim⟩ := hQ
  have hgd : Tendsto (fun z => g z / (z - p)) (𝓝[≠] p) (𝓝 (deriv g p)) :=
    hga.differentiableAt.hasDerivAt.tendsto_slope.congr' (Eventually.of_forall fun z => by
      simp [slope_def_field, hg0])
  have hprod : Tendsto (fun z => g z * Q z) (𝓝[≠] p) (𝓝 (deriv g p * r)) := by
    refine (hgd.mul hlim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have : z - p ≠ 0 := sub_ne_zero.2 hz
    field_simp
  set L := ‖deriv g p * r‖
  have hL : 0 < L := norm_pos_iff.2 (mul_ne_zero hg1 hr)
  have hbnd := eventually_nhdsWithin_iff.1 ((eventually_mem_set.2 hG).and
    (hprod.norm.eventually (Icc_mem_nhds (by linarith : L / 2 < L) (by linarith : L < 2 * L))))
  obtain ⟨r', hr', hall⟩ := Metric.eventually_nhds_iff_ball.1
    ((isOpen_quadrant.eventually_mem hp).and (hev.and
      ((hW.eventually (S.eventually_crossing hO hcross hpO)).and hbnd)))
  have h2L : 0 ≤ 2 / L := by positivity
  refine ⟨r', hr', 2 + 2 * L + 2 / L, by linarith, fun z hz => ?_⟩
  obtain ⟨hzq, ⟨a₃, ha₃, hga₃⟩, ⟨w, hw, hwO⟩, hzb⟩ := hall z hz
  have hwm := Multiset.mem_filter.1 (hw ▸ Multiset.mem_singleton_self w :
    w ∈ (points (W z)).filter (· ∈ coordDisc S.coord 1))
  have hw3 : w = a₃ := Multiset.mem_singleton.1 (ha₃ ▸ Multiset.mem_filter.2
    ⟨hwm.1, coordDisc_mono S.coord (by norm_num) hwm.2⟩)
  refine ⟨hzq, ⟨w, hw, hw3 ▸ hga₃, hwO⟩, fun hzp => ⟨(hzb hzp).1, ?_, ?_⟩⟩
  · refine le_trans ?_ (hzb hzp).2.1
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have : L * (2 / L) = 2 := by field_simp
    nlinarith
  · exact (hzb hzp).2.2.trans (by linarith)

/-- Along a compact set of times at which the centre is no point, no point is in a small disc. -/
theorem FreeSetup.exists_avoid_coordDisc (S : FreeSetup P A J j₀) {K : Set ℂ} (hK : IsCompact K)
    {W : ℂ → SymmetricProductSpace P.D.Surface P.D.d} (hW : ContinuousOn W K)
    (hne : ∀ z ∈ K, S.coord.point 0 ∉ points (W z)) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ z ∈ K, ∀ w ∈ points (W z), w ∉ coordDisc S.coord δ := by
  classical
  obtain ⟨δ₀, h1, h2⟩ : ∃ δ₀ > (0 : ℝ), ∀ z ∈ K, ∀ w ∈ points (W z),
      w ∉ coordDisc S.coord δ₀ := by
    refine hK.induction_on (p := fun s => ∃ δ₀ > (0 : ℝ), ∀ z ∈ s, ∀ w ∈ points (W z),
        w ∉ coordDisc S.coord δ₀) ⟨1, one_pos, by simp⟩ (fun s s' hss ⟨δ, hδ, h⟩ =>
        ⟨δ, hδ, fun z hz => h z (hss hz)⟩) (fun s s' ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩ =>
        ⟨min δ δ', lt_min hδ hδ', fun z hz w hw hd => hz.elim
          (fun hz => h z hz w hw (coordDisc_mono _ (min_le_left _ _) hd))
          fun hz => h' z hz w hw (coordDisc_mono _ (min_le_right _ _) hd)⟩) fun z hz => ?_
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ w ∈ (points (W z)).toFinset,
        w ∈ (closure (coordDisc S.coord δ))ᶜ := by
      refine (Finset.eventually_all _).2 fun w hw => ?_
      rw [Multiset.mem_toFinset] at hw
      obtain ⟨m, hm, hm4, hcl⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 4 ∧
          (w ∈ (S.coord.coord 0).source → m ≤ ‖S.coord.coord 0 w‖) := by
        by_cases hws : w ∈ (S.coord.coord 0).source
        · refine ⟨min ‖S.coord.coord 0 w‖ 4, lt_min (norm_pos_iff.2 fun h0 => hne z hz ?_)
            (by norm_num), min_le_right _ _, fun _ => min_le_left _ _⟩
          rwa [← (S.coord.coord 0).left_inv hws, h0, ← S.coord.coord_point 0,
            (S.coord.coord 0).left_inv (S.coord.point_mem 0)] at hw
        · exact ⟨4, by norm_num, le_rfl, fun h => absurd h hws⟩
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hm)] with δ hδ
      exact mem_coordOuter S.target (hδ.trans_le hm4) fun hs => hδ.trans_le (hcl hs)
    obtain ⟨δ, hsub, hδ⟩ := (hev.and (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi 0)).exists
    have hopen := SymmetricProductSpace.isOpen_setOf_forall_mem (d := P.D.d)
      (U := (closure (coordDisc S.coord δ))ᶜ) isClosed_closure.isOpen_compl
    refine ⟨_, inter_mem self_mem_nhdsWithin ((hW z hz).preimage_mem_nhdsWithin (hopen.mem_nhds
      fun w hw => hsub w (Multiset.mem_toFinset.2 hw))), δ, hδ,
      fun z' hz' w hw hd => hz'.2 w hw (subset_closure hd)⟩
  exact ⟨min δ₀ 1, ⟨lt_min h1 one_pos, min_le_right _ _⟩, fun z hz w hw hd =>
    h2 z hz w hw (coordDisc_mono _ (min_le_left _ _) hd)⟩

/-- Far from the origin the quotient is bounded and no point is in the unit disc. -/
theorem FreeSetup.exists_far_radius (S : FreeSetup P A J j₀) (y : P.D.Generator)
    {W : ℂ → SymmetricProductSpace P.D.Surface P.D.d}
    (hW : Tendsto W (cocompact ℂ ⊓ 𝓟 closedQuadrant) (𝓝 y.1)) {Q : ℂ → ℂ}
    (hQ : Tendsto Q (cocompact ℂ ⊓ 𝓟 closedQuadrant) (𝓝 1)) :
    ∃ R : ℝ, ∀ z ∈ closedQuadrant, R < ‖z‖ →
      ‖Q z‖ ≤ 2 ∧ ∀ w ∈ points (W z), w ∉ coordDisc S.coord 1 := by
  have hyo : ∀ᶠ x' in 𝓝 (y : SymmetricProductSpace P.D.Surface P.D.d),
      ∀ w ∈ points x', w ∉ coordDisc S.coord 1 := by
    refine mem_of_superset ((SymmetricProductSpace.isOpen_setOf_forall_mem (d := P.D.d)
      (U := (closure (coordDisc S.coord 1))ᶜ) isClosed_closure.isOpen_compl).mem_nhds ?_)
      fun x' hx' w hw h => hx' w hw (subset_closure h)
    intro w hw
    refine mem_coordOuter S.target (by norm_num) fun hs => absurd hs ?_
    obtain ⟨p', hp', hpy⟩ := y.2.1
    rw [← hpy] at hw
    obtain ⟨j, rfl⟩ := mem_points_mk.1 hw
    exact fun hd => notMem_of_mem_source S.disjoint hd
      (Or.inl (Or.inl (mem_iUnion.2 ⟨j, hp' j⟩)))
  obtain ⟨s, hs, hsub⟩ := (Filter.hasBasis_cocompact.inf_principal closedQuadrant).mem_iff.1
    ((hQ.norm.eventually_le_const (by norm_num : ‖(1 : ℂ)‖ < 2)).and (hW.eventually hyo))
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
  exact ⟨R, fun z hz hlt => hsub ⟨fun h => (mem_closedBall_zero_iff.1 (hR h)).not_gt hlt, hz⟩⟩

open Classical in
/-- **The bounds.** -/
theorem FreeSetup.exists_isDiscBound (S : FreeSetup P A J j₀) {x y : P.D.Generator}
    {φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1} {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ) (hμ1 : μ ≤ 1)
    (hn : IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (S.coord.point 0) φ n)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
      (torus (range ∘ P.D.upper)) x.1 y.1 φ) (hne : ∃ z z', v z ≠ v z')
    {O : Set (SymmetricProductSpace P.D.Surface P.D.d)} (hO : IsOpen O)
    (hξ : ∀ ξ ∈ S.crossings, ξ ∈ O) :
    ∃ F : Finset ℂ, ↑F ⊆ quadrant ∧ (F.card : ℤ) = n ∧ ∀ {ε : ℝ}, 0 < ε →
      (∀ s ∈ Icc (0 : ℝ) 1, (s < ε ∨ 1 - ε < s) →
        ∀ (x : SymmetricProductSpace P.D.Surface P.D.d) (w : Fin P.D.d → ℂ),
          GLUB.flatPath J s x w = Complex.I • w) →
      ∀ {a : Bool} {τ η₀ : ℝ} {c : Fin (2 * F.card) → ℝ},
        IsCrossingQuotient a τ (Real.sin (π / 2 * ε)) η₀ F c →
        ∀ η ∈ Icc 0 η₀, ∃ C, IsDiscBound S O a τ η F c v C := by
  obtain ⟨m, p, g, hm, hp, hpq, hiff, hg⟩ := S.exists_crossing_times hμ hμ1 hn hv hne
  set F := Finset.univ.image p with hFdef
  refine ⟨F, by simpa [hFdef, Set.range_subset_iff] using hpq,
    by rw [hFdef, Finset.card_image_of_injective _ hp]; simpa using hm,
    fun {ε} hε hedge {a τ η₀ c} hQ η hη => ?_⟩
  set Q := freeQuotient (innerWeight a τ) c
  set W : ℂ → SymmetricProductSpace P.D.Surface P.D.d := fun z =>
    diskExtension v (quadrantDisc z)
  obtain ⟨-, hW, -, -⟩ := id hv
  have hWc : ContinuousOn W closedQuadrant := continuousOn_diskExtension_quadrantDisc v
  have hmem : ∀ z, z ∈ F ↔ ∃ i, p i = z := fun z => by simp [hFdef]
  have hWS : ∀ q ∈ strip, stripForm v q = W (quadrantTime q) := fun q hq => by
    conv_lhs => rw [← stripTime_quadrantTime hq]
    obtain ⟨h1, h2⟩ := quadrantTime_mem hq
    exact (diskExtension_quadrantDisc_eq v h1 h2).symm
  have hcl : ∀ r : ℝ, r < 4 → ∀ {b : P.D.Surface}, b ∈ closure (coordDisc S.coord r) →
      b ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 b‖ ≤ r := fun r hr b hb => by
    by_contra hcon
    exact mem_coordOuter (a := b) S.target hr
      (fun hs => lt_of_not_ge fun hle => hcon ⟨hs, hle⟩) hb
  -- near the crossings
  have hnear : ∀ i, ∃ r > 0, ∃ K > 1, ∀ z ∈ ball (p i) r, z ∈ quadrant ∧
      (∃ w, (points (W z)).filter (· ∈ coordDisc S.coord 1) = {w} ∧ S.coord.coord 0 w = g i z ∧
        ∀ x' : SymmetricProductSpace P.D.Surface P.D.d, points x' = S.coord.point 0 ::ₘ
          (points (W z)).filter (· ∉ coordDisc S.coord 1) → x' ∈ O) ∧
      (z ≠ p i → z ∈ {z | z ∉ F} ∧ 1 / K ≤ ‖g i z * Q z‖ ∧ ‖g i z * Q z‖ ≤ K) ∧
      (points (W z)).countP (· ∈ coordDisc S.coord 3) = 1 := by
    intro i
    obtain ⟨hga, hg0, hg1, hev⟩ := hg i
    have hpcl : p i ∈ closedQuadrant := ⟨(hpq i).1.le, (hpq i).2.le⟩
    have h0 : p i ≠ 0 := fun h => by simpa [h, quadrant] using (hpq i).1
    have hWe : W (p i) = stripForm v (stripTime (p i)) :=
      diskExtension_quadrantDisc_eq v hpcl h0
    have hcross : W (p i) ∈ S.crossings := by
      rw [hWe]
      refine (S.mem_crossings x y φ μ n hμ hμ1 hn v hv hne).1 _
        (interior_subset (stripTime_mem_interior (hpq i))) ?_
      rw [← hWe]
      exact (hiff _ hpcl).2 ⟨i, rfl⟩
    have hWat : ContinuousAt W (p i) := hWc.continuousAt
      (mem_of_superset (isOpen_quadrant.mem_nhds (hpq i)) fun z hz => ⟨hz.1.le, hz.2.le⟩)
    suffices hball : _ by
      obtain ⟨r₁, hr₁, h₁⟩ := Metric.eventually_nhds_iff_ball.1 hev
      obtain ⟨r₂, hr₂, K, hK, h₂⟩ := S.exists_crossing_ball (Q := Q) (G := {z | z ∉ F}) hO
        (hpq i) hWat hcross (hξ _ hcross) hga hg0 hg1 hev (hQ.simple (p i) ((hmem _).2 ⟨i, rfl⟩))
        hball
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, K, hK, fun z hz => ?_⟩
      obtain ⟨hzq, hone, hbd⟩ := h₂ z (ball_subset_ball (min_le_right _ _) hz)
      obtain ⟨a, ha, -⟩ := h₁ z (ball_subset_ball (min_le_left _ _) hz)
      refine ⟨hzq, hone, hbd, ?_⟩
      rw [Multiset.countP_eq_card_filter, ha, Multiset.card_singleton]
    refine mem_of_superset (nhdsWithin_le_nhds ((F.finite_toSet.subset
      (Set.sdiff_subset (s := (↑F : Set ℂ)) (t := {p i}))).isClosed.isOpen_compl.mem_nhds
        (by simp)) |> fun h => inter_mem h self_mem_nhdsWithin) ?_
    exact fun z hz hzF => hz.1 ⟨hzF, hz.2⟩
  choose r hr K hK hnear using hnear
  set U : Set ℂ := ⋃ i, ball (p i) (r i)
  have hUo : IsOpen U := isOpen_iUnion fun i => isOpen_ball
  have hFU : ∀ z ∈ F, z ∈ U := fun z hz => by
    obtain ⟨i, rfl⟩ := (hmem _).1 hz
    exact mem_iUnion.2 ⟨i, mem_ball_self (hr i)⟩
  have hK₀ : IsClosed (closedQuadrant \ U) := isClosed_closedQuadrant.sdiff hUo
  -- the far end
  obtain ⟨R, hR⟩ := S.exists_far_radius y (tendsto_diskExtension_quadrantDisc hW) hQ.tendsto_one
  set K₁ := (closedQuadrant \ U) ∩ closedBall 0 R
  have hK₁ : IsCompact K₁ := (isCompact_closedBall _ _).inter_left hK₀
  obtain ⟨M, hM⟩ := hK₁.exists_bound_of_continuousOn
    (hQ.continuousOn.mono fun z hz => ⟨hz.1.1, fun h => hz.1.2 (hFU z h)⟩)
  have hQM : ∀ z ∈ closedQuadrant, z ∉ U → ‖Q z‖ ≤ max M 2 := fun z hz hzU => by
    rcases le_or_gt ‖z‖ R with h | h
    · exact (hM z ⟨⟨hz, hzU⟩, mem_closedBall_zero_iff.2 h⟩).trans (le_max_left _ _)
    · exact (hR z hz h).1.trans (le_max_right _ _)
  obtain ⟨δ₀, hδ₀, hlow⟩ := S.exists_avoid_coordDisc hK₁
    (hWc.mono fun z hz => hz.1.1) fun z hz h =>
      hz.1.2 (hFU z ((hmem z).2 ((hiff z hz.1.1).1 h)))
  obtain ⟨r₀, hr₀, hmarks⟩ := hQ.marks
  set C : ℝ := 3 + (∑ i, K i) + max M 2 + 1 / δ₀ + 1 / r₀
  have hpos : 0 ≤ (∑ i, K i) ∧ 0 ≤ max M 2 ∧ 0 ≤ 1 / δ₀ ∧ 0 ≤ 1 / r₀ :=
    ⟨Finset.sum_nonneg fun i _ => (zero_lt_one.trans (hK i)).le,
      zero_le_two.trans (le_max_right _ _), (one_div_pos.2 hδ₀.1).le, (one_div_pos.2 hr₀).le⟩
  have hKC : ∀ i, K i ≤ C := fun i => by
    have := Finset.single_le_sum (fun j _ => (zero_lt_one.trans (hK j)).le) (Finset.mem_univ i)
      (f := K)
    linarith [hpos.2.1, hpos.2.2.1, hpos.2.2.2]
  have hinv : ∀ b : ℝ, 0 < b → 1 / b ≤ C → 1 / C ≤ b := fun b hb h => by
    rw [div_le_iff₀ (by linarith [one_div_pos.2 hb] : (0 : ℝ) < C)]
    rwa [div_le_iff₀ hb, mul_comm] at h
  have hfilW : ∀ {z i w}, z ∈ ball (p i) (r i) → w ∈ points (W z) →
      w ∈ coordDisc S.coord 1 → S.coord.coord 0 w = g i z := by
    intro z i w hz hw hw1
    obtain ⟨-, ⟨w', hfil, hval, -⟩, -⟩ := hnear i z hz
    rwa [show w = w' from Multiset.mem_singleton.1
      (hfil ▸ Multiset.mem_filter.2 ⟨hw, hw1⟩)]
  have hqF : ∀ q ∈ strip, quadrantTime q ∈ closedQuadrant := fun q hq => (quadrantTime_mem hq).1
  have hC1 : 1 / C ≤ 1 := (div_le_one
    (by linarith [hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2] : (0 : ℝ) < C)).2
      (by linarith [hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2])
  have hcentred : ∀ q ∈ strip, ∀ w ∈ points (W (quadrantTime q)),
      w ∈ coordDisc S.coord (1 / C) → quadrantTime q ∈ U := fun q hq w hw hw1 => by
    by_contra hzU
    rcases le_or_gt ‖quadrantTime q‖ R with h | h
    · exact hlow _ ⟨⟨hqF q hq, hzU⟩, mem_closedBall_zero_iff.2 h⟩ w hw
        (coordDisc_mono S.coord (hinv δ₀ hδ₀.1 (by linarith [hpos.1, hpos.2.1, hpos.2.2.2])) hw1)
    · exact (hR _ (hqF q hq) h).2 w hw (coordDisc_mono S.coord hC1 hw1)
  refine ⟨C, ⟨by linarith [hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2], fun q hq => ?_,
    fun q hq => ?_, fun q hq => ?_, fun q hq hqn w hw hw1 => ?_, fun q hq w hw hw1 => ?_,
    fun q hq w hw hw1 => ?_, fun q hq => ?_, fun q hq hno => ?_⟩⟩
  · rw [hWS q hq, hmem]
    exact hiff _ (hqF q hq)
  · obtain ⟨i, rfl⟩ := (hmem _).1 hq
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (hr i))] with z hz w hw hw1
    obtain ⟨hzq, ⟨w', hfil, -⟩, -⟩ := hnear i z hz
    have h0 : z ≠ 0 := fun h => by simp [h, quadrant] at hzq
    have hWz := diskExtension_quadrantDisc_eq v ⟨hzq.1.le, hzq.2.le⟩ h0
    have hwe : w = w' := Multiset.mem_singleton.1
      (hfil ▸ Multiset.mem_filter.2 ⟨show w ∈ points (diskExtension v (quadrantDisc z)) by
        rw [hWz]; exact hw, hw1⟩)
    rw [crossingValue, discValues, ← hWz]
    simp [W] at hfil
    rw [hfil]
    simp [hwe]
  · obtain ⟨i, rfl⟩ := (hmem _).1 hq
    obtain ⟨hga, hg0, hg1, -⟩ := hg i
    have hgd : Tendsto (fun z => g i z / (z - p i)) (𝓝[≠] p i) (𝓝 (deriv (g i) (p i))) := by
      exact hga.differentiableAt.hasDerivAt.tendsto_slope.congr' (Eventually.of_forall fun z => by
        simp [slope_def_field, hg0])
    have hsub : Tendsto (fun z => z - p i) (𝓝[≠] p i) (𝓝 0) :=
      ((continuous_id.sub continuous_const).tendsto' _ _ (sub_self _)).mono_left
        nhdsWithin_le_nhds
    have h := hsub.div hgd hg1
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (hr i)))] with z hz hzb
    obtain ⟨hzq, ⟨w', hfil, hval, -⟩, -⟩ := hnear i z hzb
    have h0 : z ≠ 0 := fun h => by simp [h, quadrant] at hzq
    have hcv : crossingValue S.coord v z = g i z := by
      rw [crossingValue, discValues, ← diskExtension_quadrantDisc_eq v ⟨hzq.1.le, hzq.2.le⟩ h0]
      simp [W] at hfil
      simp [hfil, hval]
    rw [Pi.div_apply, hcv, div_div_eq_mul_div, sq]
  · rw [hWS q hq] at hw
    by_cases hzU : quadrantTime q ∈ U
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hzU
      obtain ⟨-, -, hb, -⟩ := hnear i _ hi
      rw [hfilW hi hw hw1]
      exact ((hb fun h => hqn ((hmem _).2 ⟨i, h.symm⟩)).2.2).trans (hKC i)
    · rw [norm_mul]
      have hQ' := hQM _ (hqF q hq) hzU
      have hw' := (mem_ball_zero_iff.1 hw1.2).le
      nlinarith [norm_nonneg (Q (quadrantTime q)), hpos.1, hpos.2.2.1, hpos.2.2.2]
  · rw [hWS q hq] at hw ⊢
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcentred q hq w hw hw1)
    exact (hnear i _ hi).2.2.2
  · rw [hWS q hq] at hw ⊢
    have hw1' := coordDisc_mono S.coord hC1 hw1
    have hzU := hcentred q hq w hw hw1
    obtain ⟨i, hi⟩ := mem_iUnion.1 hzU
    obtain ⟨hzq, ⟨w', -, -, hO'⟩, hb, -⟩ := hnear i _ hi
    refine ⟨?_, hO', fun hqn => ?_⟩
    · rw [← stripTime_quadrantTime hq]
      exact stripTime_mem_interior hzq
    · rw [hfilW hi hw hw1']
      refine le_trans ?_ (hb fun h => hqn ((hmem _).2 ⟨i, h.symm⟩)).2.1
      exact one_div_le_one_div_of_le (zero_lt_one.trans (hK i)) (hKC i)
  · have hqs := interior_subset hq
    by_cases hsrc : ∃ b ∈ points (stripForm v q), b ∈ (S.coord.coord 0).source
    · left
      obtain ⟨b, hb, hbs⟩ := hsrc
      filter_upwards [(isOpen_setOf_exists_mem (S.coord.coord 0).open_source).mem_nhds
        ⟨b, hb, hbs⟩] with x' hx'
      exact fun w => S.good.1.2.1 q.1 hqs.1 x' (S.mem_nearDiagonal x' hx') w
    by_cases hedge' : q.1 < ε ∨ 1 - ε < q.1
    · exact Or.inl (Eventually.of_forall fun x' w => hedge q.1 hqs.1 hedge' x' w)
    right
    push Not at hsrc hedge'
    have hzU : quadrantTime q ∉ U := fun hzU => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hzU
      obtain ⟨-, ⟨w, hfil, -⟩, -⟩ := hnear i _ hi
      have hwm := Multiset.mem_filter.1 (hfil ▸ Multiset.mem_singleton_self w :
        w ∈ (points (W (quadrantTime q))).filter (· ∈ coordDisc S.coord 1))
      exact hsrc w (hWS q hqs ▸ hwm.1) hwm.2.1
    refine ⟨(hQM _ (hqF q hqs) hzU).trans (by linarith [hpos.1, hpos.2.2.1, hpos.2.2.2]),
      fun j => ?_⟩
    obtain ⟨hre, him⟩ := sector_quadrantTime hε ⟨hedge'.1, hedge'.2⟩
    exact (hinv r₀ hr₀ (by linarith [hpos.1, hpos.2.1, hpos.2.2.1])).trans
      (hmarks _ ⟨hqF q hqs, fun h => hzU (hFU _ h)⟩ hre him η hη j)
  · have hzU : quadrantTime q ∉ U := fun hzU => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hzU
      obtain ⟨-, ⟨w, hfil, -⟩, -⟩ := hnear i _ hi
      have hwm := Multiset.mem_filter.1 (hfil ▸ Multiset.mem_singleton_self w :
        w ∈ (points (W (quadrantTime q))).filter (· ∈ coordDisc S.coord 1))
      exact hno w (hWS q hq ▸ hwm.1) hwm.2
    exact (hQM _ (hqF q hq) hzU).trans (by linarith [hpos.1, hpos.2.2.1, hpos.2.2.2])

end FloerAnalysis.Link

end
