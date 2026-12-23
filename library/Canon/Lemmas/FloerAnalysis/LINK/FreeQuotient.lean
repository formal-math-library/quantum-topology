/-
The quotients `N (-z) / N z` near the weight one, and their uniqueness.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeClassification

/-!
# The quotient with prescribed poles

Near the weight one and distinct points of the quadrant the polynomial with zeros there has no
other zero in the closed quadrant and simple zeros, so `N (-z) / N z` is a free function with
simple poles at the points.  It is the only one with at most `2 c` preimages of the values of the
four kinds, `c` the number of the points; in particular every such function is one at the corner.

## Main definitions

* `FloerAnalysis.Link.freeQuotient`: the quotient.

## Main results

* `FloerAnalysis.Link.eventually_forall_not_lt`: no polynomial of smaller degree has the zeros.
* `FloerAnalysis.Link.exists_freeQuotient`: existence and uniqueness.
-/

open Complex Filter Topology Set Metric Bornology
open scoped ComplexConjugate

noncomputable section

namespace FloerAnalysis.Link

variable {c : ℕ}

/-- The function `N (-z) / N z`. -/
def freeQuotient {m : ℕ} (γ : ℂ) (x : Fin m → ℝ) (z : ℂ) : ℂ := freePoly γ x (-z) / freePoly γ x z

/-- **No smaller degree.**  Near the weight one and `c` distinct points of the upper half plane
no polynomial of degree below `2 c` vanishes at the points. -/
theorem eventually_forall_not_lt {p : Fin c → ℂ} (hp : Function.Injective p)
    (him : ∀ i, 0 < (p i).im) :
    ∀ᶠ q in 𝓝 ((1 : ℂ), p), ∀ m < 2 * c, ∀ x : Fin m → ℝ, ¬ ∀ i, freePoly q.1 x (q.2 i) = 0 := by
  refine (Set.finite_Iio (2 * c)).eventually_all.2 fun m hm => ?_
  rw [mem_Iio] at hm
  let L : ℂ × (Fin c → ℂ) → (Fin (2 * c) → ℝ) →L[ℝ] (Fin c → ℂ) := fun q =>
    ContinuousLinearMap.pi fun i => ∑ j,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * c) => ℝ) j).smulRight
        (freeWeight q.1 m j * q.2 i ^ (j : ℕ))
  have hLa : ∀ q x i, L q x i = ∑ j, (x j : ℂ) * freeWeight q.1 m j * q.2 i ^ (j : ℕ) :=
    fun q x i => by simp [L, mul_assoc]
  have hL : Continuous L := continuous_clm_apply.2 fun x => continuous_pi fun i => by
    simp only [hLa]
    refine continuous_finsetSum _ fun j _ => (continuous_const.mul ?_).mul (by fun_prop)
    unfold freeWeight
    split_ifs <;> fun_prop
  have h1 : L (1, p) = freeEval 1 p := ContinuousLinearMap.ext fun x => funext fun i => by
    rw [hLa, freeEval_apply]
    simp [freeWeight]
  have hbij : Function.Bijective (L (1, p)) := by
    rw [h1]
    refine ⟨injective_freeEval_one hp him, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ?_).1 (injective_freeEval_one hp him)⟩
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
  let e := (LinearEquiv.ofBijective (L (1, p)).toLinearMap hbij).toContinuousLinearEquiv
  have hmem : ∀ᶠ q in 𝓝 ((1 : ℂ), p), L q ∈ range ((↑) :
      ((Fin (2 * c) → ℝ) ≃L[ℝ] (Fin c → ℂ)) → (Fin (2 * c) → ℝ) →L[ℝ] (Fin c → ℂ)) :=
    hL.continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds
      ⟨e, ContinuousLinearMap.ext fun x => rfl⟩)
  filter_upwards [hmem] with q ⟨g, hg⟩ x hx
  let v : Fin (2 * c) → ℝ := fun j =>
    if h : (j : ℕ) < m then x ⟨j, h⟩ else if (j : ℕ) = m then 1 else 0
  have hv0 : L q v = 0 := funext fun i => by
    rw [hLa, Pi.zero_apply]
    refine Eq.trans ?_ (hx i)
    rw [freePoly]
    let f : ℕ → ℂ := fun j =>
      ((if h : j < m then x ⟨j, h⟩ else if j = m then 1 else 0 : ℝ) : ℂ) *
        freeWeight q.1 m j * q.2 i ^ j
    have e1 : ∑ j : Fin (2 * c), (v j : ℂ) * freeWeight q.1 m j * q.2 i ^ (j : ℕ) =
        ∑ j ∈ Finset.range (2 * c), f j := (Finset.sum_range f).symm
    rw [e1, ← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ 2 * c))
      (fun j _ hj => by
        simp only [Finset.mem_range, not_lt] at hj
        simp [f, show ¬ j < m by omega, show j ≠ m by omega]), Finset.sum_range_succ, add_comm,
      Finset.sum_range]
    congr 1
    · simp [f, freeWeight, ← two_mul]
    · exact Finset.sum_congr rfl fun j _ => by simp [f]
  rw [← hg] at hv0
  have := congrFun (g.injective (hv0.trans (map_zero g).symm)) ⟨m, hm⟩
  simp [v] at this

/-- For real weights the parts of the polynomial at a real and at an imaginary point. -/
theorem freePoly_split {m : ℕ} (hm : Even m) (τ : ℝ) (x : Fin m → ℝ) (z : ℂ)
    (hz : z.im = 0 ∨ z.re = 0) :
    ∃ A O : ℂ, freePoly (1 - τ * I) x z = A + (1 - τ * I) * O ∧
      freePoly (1 - τ * I) x (-z) = A - (1 - τ * I) * O ∧ conj A = A ∧
      ((z.im = 0 → conj O = O) ∧ (z.re = 0 → conj O = -O)) := by
  classical
  refine ⟨z ^ m + ∑ j : Fin m, if Even (m + j) then (x j : ℂ) * z ^ (j : ℕ) else 0,
    ∑ j : Fin m, if Even (m + j) then 0 else (x j : ℂ) * z ^ (j : ℕ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [freePoly, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by unfold freeWeight; split_ifs <;> ring
  · rw [freePoly, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib, hm.neg_pow]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold freeWeight
    split_ifs with h
    · rw [((Nat.even_add.1 h).1 hm).neg_pow]
      ring
    · rw [(Nat.not_even_iff_odd.1 fun hj => h (hm.add hj)).neg_pow]
      ring
  · have hconj : ∀ k : ℕ, Even k → conj (z ^ k) = z ^ k := fun k hk => by
      rcases hz with h | h
      · rw [map_pow, conj_eq_iff_im.2 h]
      · rw [map_pow, show conj z = -z from Complex.ext (by simp [h]) (by simp), hk.neg_pow]
    rw [map_add, hconj m hm, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [map_mul, conj_ofReal, hconj _ ((Nat.even_add.1 h).1 hm)]
    · exact map_zero _
  · intro h
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact map_zero _
    · rw [map_mul, map_pow, conj_ofReal, conj_eq_iff_im.2 h]
  · intro h
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h'
    · rw [map_zero, neg_zero]
    · rw [map_mul, map_pow, conj_ofReal, show conj z = -z from Complex.ext (by simp [h]) (by simp),
        (Nat.not_even_iff_odd.1 fun hj => h' (hm.add hj)).neg_pow]
      ring

/-- The edges of the quotient lie on the two circles. -/
theorem freeQuotient_edges {m : ℕ} (hm : Even m) (τ : ℝ) (x : Fin m → ℝ) {z : ℂ}
    (hz : z.im = 0 ∨ z.re = 0) (hN : freePoly (1 - τ * I) x z ≠ 0) :
    (z.im = 0 → 2 * (freeQuotient (1 - τ * I) x z).im +
        τ * (normSq (freeQuotient (1 - τ * I) x z) - 1) = 0) ∧
      (z.re = 0 → normSq (freeQuotient (1 - τ * I) x z) -
        2 * τ * (freeQuotient (1 - τ * I) x z).im = 1) := by
  obtain ⟨A, O, h1, h2, hA, hOr, hOi⟩ := freePoly_split hm τ x z hz
  rw [freeQuotient, h1, h2]
  rw [h1] at hN
  have hA' := conj_eq_iff_im.1 hA
  have hN' : normSq (A + (1 - τ * I) * O) ≠ 0 := normSq_eq_zero.not.2 hN
  constructor <;> intro h
  · have hO := conj_eq_iff_im.1 (hOr h)
    rw [map_div₀, div_im]
    field_simp
    simp [normSq_apply, hA', hO]
    ring
  · have hO : O.re = 0 := by
      have := congrArg re (hOi h)
      simp at this
      linarith
    rw [map_div₀, div_im]
    field_simp
    simp [normSq_apply, hA', hO]
    ring

/-- **The quotient with prescribed poles.**  Near the weight one and distinct points of the
quadrant the quotient is a free function with simple poles at the points, and the only one with
few preimages of the four kinds. -/
theorem exists_freeQuotient {p : Fin c → ℂ} (hp : Function.Injective p)
    (hq : ∀ i, p i ∈ quadrant) :
    ∃ X : ℂ × (Fin c → ℂ) → Fin (2 * c) → ℝ, ContinuousAt X (1, p) ∧
      (∀ i, freePoly 1 (X (1, p)) (p i) = 0) ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ), p), let γ : ℂ := 1 - q.1 * I
        let x := X (γ, q.2)
        IsFreeFunction q.1 (Finset.univ.image q.2) (freeQuotient γ x) ∧
        (∀ i, ∃ r ≠ 0, Tendsto (fun z => (z - q.2 i) * freeQuotient γ x z)
          (𝓝[≠] q.2 i) (𝓝 r)) ∧
        (∀ z ∈ closedQuadrant, freePoly γ x z = 0 ↔ z ∈ Finset.univ.image q.2) ∧
        (q.1 ≠ 0 → ∀ (e : ℂ → ℂ) (nI n₀ nA nB : ℕ),
          IsFreeFunction q.1 (Finset.univ.image q.2) e → nI + n₀ + nA + nB ≤ 2 * c →
          (∀ᶠ w in cobounded ℂ, {z ∈ quadrant \ ↑(Finset.univ.image q.2) | e z = w}.Finite ∧
            {z ∈ quadrant \ ↑(Finset.univ.image q.2) | e z = w}.ncard ≤ nI) →
          (∀ᶠ w in 𝓝 (0 : ℂ), {z ∈ quadrant \ ↑(Finset.univ.image q.2) | e z = w}.Finite ∧
            {z ∈ quadrant \ ↑(Finset.univ.image q.2) | e z = w}.ncard ≤ n₀) →
          (∀ᶠ w in 𝓝 (-I / q.1 : ℂ), {z ∈ quadrant \ ↑(Finset.univ.image q.2) | e z = w}.Finite ∧
            {z ∈ quadrant \ ↑(Finset.univ.image q.2) | e z = w}.ncard ≤ nA) →
          (∀ᶠ w in 𝓝 (q.1 * I : ℂ), {z ∈ quadrant \ ↑(Finset.univ.image q.2) | e z = w}.Finite ∧
            {z ∈ quadrant \ ↑(Finset.univ.image q.2) | e z = w}.ncard ≤ nB) →
          e 0 = 1 ∧ EqOn e (freeQuotient γ x) (closedQuadrant \ ↑(Finset.univ.image q.2))) := by
  classical
  have him : ∀ i, 0 < (p i).im := fun i => (hq i).2
  obtain ⟨X, hX, hXe⟩ := exists_continuousAt_freePoly hp him
  have hx0 : ∀ i, freePoly 1 (X (1, p)) (p i) = 0 :=
    (hXe.self_of_nhds (X (1, p))).2 rfl
  refine ⟨X, hX, hx0, ?_⟩
  let G : ℝ × (Fin c → ℂ) → ℂ × (Fin c → ℂ) := fun q => (1 - q.1 * I, q.2)
  have hG : Tendsto G (𝓝 (0, p)) (𝓝 (1, p)) := by
    have : Continuous G := by fun_prop
    simpa [G] using this.tendsto (0, p)
  have hY : Tendsto (fun q => ((G q).1, X (G q))) (𝓝 (0, p)) (𝓝 (1, X (1, p))) :=
    ((continuous_fst.tendsto _).comp hG).prodMk_nhds (hX.tendsto.comp hG)
  -- separation of the points
  obtain ⟨ε, hε, hball, hsep⟩ : ∃ ε > 0, (∀ i, closedBall (p i) ε ⊆ quadrant) ∧
      ∀ i j, i ≠ j → 2 * ε < dist (p i) (p j) := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, closedBall (p i) ε ⊆ quadrant :=
      eventually_all.2 fun i => eventually_nhdsWithin_of_eventually_nhds
        (eventually_closedBall_subset (isOpen_quadrant.mem_nhds (hq i)))
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ε < dist (p i) (p j) :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ h => absurd hij h
        · have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝 0) :=
            ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero 2)).mono_left
              nhdsWithin_le_nhds
          exact (this.eventually_lt_const (dist_pos.2 (hp.ne hij))).mono fun _ h _ => h
    obtain ⟨ε, ha, hb, hc⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε) (h1.and h2)).exists
    exact ⟨ε, ha, hb, hc⟩
  -- the divided difference
  let D : (ℂ × (Fin (2 * c) → ℝ)) × ℂ × ℂ → ℂ := fun u =>
    (∑ k ∈ Finset.range (2 * c), u.2.1 ^ k * u.2.2 ^ (2 * c - 1 - k)) +
      ∑ j : Fin (2 * c), (u.1.2 j : ℂ) * freeWeight u.1.1 (2 * c) j *
        ∑ k ∈ Finset.range j, u.2.1 ^ k * u.2.2 ^ ((j : ℕ) - 1 - k)
  have hDeq : ∀ y z w, (D (y, z, w)) * (z - w) = freePoly y.1 y.2 z - freePoly y.1 y.2 w := by
    intro y z w
    show (_ + _) * (z - w) = _
    have hj : ∀ j : Fin (2 * c), (y.2 j : ℂ) * freeWeight y.1 (2 * c) j *
        (∑ k ∈ Finset.range (j : ℕ), z ^ k * w ^ ((j : ℕ) - 1 - k)) * (z - w) =
        (y.2 j : ℂ) * freeWeight y.1 (2 * c) j * z ^ (j : ℕ) -
          (y.2 j : ℂ) * freeWeight y.1 (2 * c) j * w ^ (j : ℕ) := fun j => by
      rw [mul_assoc _ _ (z - w), geom_sum₂_mul, mul_sub]
    rw [add_mul, Finset.sum_mul (Finset.univ : Finset (Fin (2 * c))), geom_sum₂_mul, freePoly,
      freePoly, Finset.sum_congr rfl fun j _ => hj j, Finset.sum_sub_distrib]
    ring
  have hDc : Continuous D := by
    refine (continuous_finsetSum _ fun k _ => by fun_prop).add
      (continuous_finsetSum _ fun j _ => Continuous.mul (Continuous.mul (by fun_prop) ?_)
        (continuous_finsetSum _ fun k _ => by fun_prop))
    unfold freeWeight
    split_ifs <;> fun_prop
  set y₀ : ℂ × (Fin (2 * c) → ℝ) := (1, X (1, p))
  have hD0 : ∀ i, D (y₀, p i, p i) ≠ 0 := fun i => by
    let g : ℂ → ℂ := fun z =>
      (z - conj (p i)) * ∏ j ∈ Finset.univ.erase i, (z - p j) * (z - conj (p j))
    have hev : ∀ z, z ≠ p i → D (y₀, z, p i) = g z := fun z hz => by
      refine mul_right_cancel₀ (sub_ne_zero.2 hz) ?_
      rw [hDeq, show freePoly y₀.1 y₀.2 (p i) = 0 from hx0 i, sub_zero,
        show freePoly y₀.1 y₀.2 z = ∏ j, (z - p j) * (z - conj (p j)) from
          freePoly_one_eq_prod hp him hx0 z, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [g]
      ring
    have h1 : Tendsto (fun z => D (y₀, z, p i)) (𝓝[≠] p i) (𝓝 (D (y₀, p i, p i))) :=
      ((hDc.comp (f := fun z => (y₀, z, p i)) (by fun_prop)).tendsto _).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z => D (y₀, z, p i)) (𝓝[≠] p i) (𝓝 (g (p i))) := by
      refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun z hz => (hev z hz).symm) ?_
      exact ((by fun_prop : Continuous g).tendsto _).mono_left nhdsWithin_le_nhds
    rw [tendsto_nhds_unique h1 h2]
    refine mul_ne_zero (fun h => ?_) (Finset.prod_ne_zero_iff.2 fun j hj =>
      mul_ne_zero (sub_ne_zero.2 (hp.ne (Finset.ne_of_mem_erase hj).symm)) fun h => ?_)
    · have := congrArg im h
      simp at this
      linarith [him i]
    · have := congrArg im h
      simp at this
      linarith [him i, him j]
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ > 0, ∀ i, ∀ u, dist u (y₀, p i, p i) < δ → D u ≠ 0 := by
    have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, ball (y₀, p i, p i) δ ⊆ {u | D u ≠ 0} :=
      eventually_all.2 fun i => eventually_nhdsWithin_of_eventually_nhds
        (eventually_ball_subset ((isOpen_ne_fun hDc continuous_const).mem_nhds (hD0 i)))
    obtain ⟨δ, ha, hb⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ) this).exists
    exact ⟨δ, ha, fun i u hu => hb i (mem_ball.2 hu)⟩
  set η := min ε (δ / 2)
  have hη : 0 < η := lt_min hε (by linarith)
  obtain ⟨M, hM⟩ := exists_eventually_norm_freePoly_neg_lt hp hq hx0 hη
  filter_upwards [hG.eventually hXe, hY.eventually (eventually_norm_freePoly_lt hp hq hx0),
    hY.eventually hM, hG.eventually (eventually_forall_not_lt hp him),
    hY.eventually (eventually_nhds_iff_ball.2 ⟨δ / 2, by linarith, fun y hy => hy⟩ :
      ∀ᶠ y in 𝓝 y₀, y ∈ ball y₀ (δ / 2)),
    (continuous_snd.tendsto ((0 : ℝ), p)).eventually (ball_mem_nhds p hη)]
    with q hroot hbig hout hsmall hy hqp
  intro γ x
  have hroots : ∀ i, freePoly γ x (q.2 i) = 0 := (hroot x).2 rfl
  have hnear : ∀ i, dist (q.2 i) (p i) < η := fun i =>
    (dist_le_pi_dist q.2 p i).trans_lt hqp
  have hqq : ∀ i, q.2 i ∈ quadrant := fun i =>
    hball i (mem_closedBall.2 ((hnear i).le.trans (min_le_left _ _)))
  have hinj : Function.Injective q.2 := fun i j hij => by
    by_contra hne
    have := hsep i j hne
    have h1 := dist_triangle_left (p i) (p j) (q.2 i)
    have h2 := hnear i
    have h3 := hnear j
    rw [hij] at h1 h2
    linarith [min_le_left ε (δ / 2)]
  have hDne : ∀ i z, dist z (p i) < η → D ((γ, x), z, q.2 i) ≠ 0 := fun i z hz => by
    refine hδD i _ ?_
    simp only [Prod.dist_eq, max_lt_iff]
    have hy' : dist ((γ, x) : ℂ × (Fin (2 * c) → ℝ)) y₀ < δ / 2 := hy
    rw [Prod.dist_eq, max_lt_iff] at hy'
    refine ⟨⟨hy'.1.trans (by linarith), hy'.2.trans (by linarith)⟩, ?_, ?_⟩
    · exact hz.trans_le ((min_le_right _ _).trans (by linarith))
    · exact (hnear i).trans_le ((min_le_right _ _).trans (by linarith))
  have hneg : ∀ z ∈ closedQuadrant, freePoly γ x (-z) ≠ 0 := fun z hz h0 => by
    have := hbig z hz
    change ‖freePoly γ x z‖ < 2 * ‖freePoly γ x (-z)‖ at this
    rw [h0, norm_zero, mul_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  have hzero : ∀ z ∈ closedQuadrant, freePoly γ x z = 0 ↔ z ∈ Finset.univ.image q.2 := by
    intro z hz
    refine ⟨fun h0 => ?_, fun h => ?_⟩
    · by_contra hnot
      have hfar : ∀ i, η ≤ dist z (p i) := fun i => by
        by_contra hlt
        push Not at hlt
        refine hDne i z hlt ?_
        have := hDeq (γ, x) z (q.2 i)
        rw [h0, hroots i, sub_zero] at this
        exact (mul_eq_zero.1 this).resolve_right
          (sub_ne_zero.2 fun h => hnot (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have := hout z hz hfar
      change ‖freePoly γ x (-z)‖ < M * ‖freePoly γ x z‖ at this
      rw [h0, norm_zero, mul_zero] at this
      exact absurd this (not_lt.2 (norm_nonneg _))
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact hroots i
  have heven : Even (2 * c) := even_two_mul c
  have hcontq : ContinuousOn (freeQuotient γ x)
      (closedQuadrant \ ↑(Finset.univ.image q.2)) :=
    ((continuous_freePoly_eval γ x).comp continuous_neg).continuousOn.div
      (continuous_freePoly_eval γ x).continuousOn fun z hz h0 => hz.2 ((hzero z hz.1).1 h0)
  have hlim : ∀ i, Tendsto (fun z => (z - q.2 i) * freeQuotient γ x z) (𝓝[≠] q.2 i)
      (𝓝 (freePoly γ x (-q.2 i) / D ((γ, x), q.2 i, q.2 i))) := fun i => by
    have hne := hDne i (q.2 i) (hnear i)
    have hc : ContinuousAt (fun z => freePoly γ x (-z) / D ((γ, x), z, q.2 i)) (q.2 i) :=
      ((continuous_freePoly_eval γ x).comp continuous_neg).continuousAt.div
        (hDc.comp (f := fun z => ((γ, x), z, q.2 i)) (by fun_prop)).continuousAt hne
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzq : z - q.2 i ≠ 0 := sub_ne_zero.2 hz
    have := hDeq (γ, x) z (q.2 i)
    rw [hroots i, sub_zero] at this
    rw [freeQuotient, ← this, mul_comm (D ((γ, x), z, q.2 i)), ← mul_div_assoc,
      mul_div_mul_left _ _ hzq]
  have hr : ∀ i, freePoly γ x (-q.2 i) / D ((γ, x), q.2 i, q.2 i) ≠ 0 := fun i =>
    div_ne_zero (hneg _ ⟨(hqq i).1.le, (hqq i).2.le⟩) (hDne i _ (hnear i))
  refine ⟨⟨?_, hcontq, ?_, ?_, ?_, ?_, ?_⟩, fun i => ⟨_, hr i, hlim i⟩, hzero, ?_⟩
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact hqq i
  · refine DifferentiableOn.div ?_ ?_ fun z hz h0 =>
      hz.2 ((hzero z ⟨hz.1.1.le, hz.1.2.le⟩).1 h0)
    · unfold freePoly
      fun_prop
    · unfold freePoly
      fun_prop
  · intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    rw [← tendsto_norm_atTop_iff_cobounded]
    have h0 : Tendsto (fun z => z - q.2 i) (𝓝[≠] q.2 i) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.sub continuous_const).tendsto' _ 0 (sub_self _)).mono_left
          nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun z hz => sub_ne_zero.2 hz)
    have h1 := tendsto_norm_atTop_iff_cobounded.2 (tendsto_inv₀_nhdsNE_zero.comp h0)
    refine (Tendsto.pos_mul_atTop (norm_pos_iff.2 (hr i)) (hlim i).norm h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzq : z - q.2 i ≠ 0 := sub_ne_zero.2 hz
    simp only [Function.comp, norm_mul, norm_inv]
    field_simp
  · intro s hs
    have hsq : (s : ℂ) ∈ closedQuadrant := ⟨by simpa using hs, by simp⟩
    refine (freeQuotient_edges heven q.1 x (Or.inl (ofReal_im s)) fun h0 => ?_).1 (ofReal_im s)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 ((hzero _ hsq).1 h0)
    have := (hqq i).2
    rw [hi, ofReal_im] at this
    exact lt_irrefl _ this
  · intro s hs
    have hsq : (s : ℂ) * I ∈ closedQuadrant := ⟨by simp, by simpa using hs⟩
    have hre : ((s : ℂ) * I).re = 0 := by simp
    refine (freeQuotient_edges heven q.1 x (Or.inr hre) fun h0 => ?_).2 hre
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 ((hzero _ hsq).1 h0)
    have := (hqq i).1
    rw [hi, hre] at this
    exact lt_irrefl _ this
  · have hne : ∀ᶠ z in cocompact ℂ, z ≠ 0 :=
      (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
    have h1 : ∀ s : ℂ, s ^ (2 * c) = 1 → Tendsto (fun z => freePoly γ x (s * z) / z ^ (2 * c))
        (cocompact ℂ) (𝓝 1) := fun s hs => by
      have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) :=
        tendsto_inv₀_cobounded.mono_left Metric.cobounded_eq_cocompact.ge
      have := (tendsto_finsetSum Finset.univ fun (j : Fin (2 * c)) _ =>
        ((hinv.pow (2 * c - j)).const_mul ((x j : ℂ) * freeWeight γ (2 * c) j * s ^ (j : ℕ))))
      have h2 := (tendsto_const_nhds (x := (1 : ℂ))).add this
      rw [Finset.sum_eq_zero (fun j _ => by
        rw [zero_pow (by have := j.isLt; omega), mul_zero]), add_zero] at h2
      refine h2.congr' (hne.mono fun z hz => ?_)
      have hz' : z ^ (2 * c) ≠ 0 := pow_ne_zero _ hz
      dsimp only
      rw [freePoly, mul_pow, hs, one_mul, add_div, div_self hz', Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inv_pow, mul_pow, pow_sub₀ z hz j.isLt.le]
      field_simp
    have := (h1 (-1) (by simp)).div (h1 1 (one_pow _)) one_ne_zero
    rw [div_one] at this
    refine (this.congr' (hne.mono fun z hz => ?_)).mono_left inf_le_left
    simp only [Pi.div_apply, neg_one_mul, one_mul, freeQuotient]
    rw [div_div_div_cancel_right₀ (pow_ne_zero _ hz)]
  · intro hτ e nI n₀ nA nB he hsum hI h0 hA hB
    obtain ⟨m, x', h00, hm, hz', heq⟩ := he.exists_freePoly hτ hI h0 hA hB
    have hm2 : m = 2 * c := by
      by_contra hne
      exact hsmall m (by omega) x' fun i =>
        (hz' _ ⟨(hqq i).1.le, (hqq i).2.le⟩).2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    subst hm2
    have hxx : x' = x := (hroot x').1 fun i =>
      (hz' _ ⟨(hqq i).1.le, (hqq i).2.le⟩).2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    subst hxx
    refine ⟨by rw [h00, (even_two_mul c).neg_one_pow], fun z hz => ?_⟩
    have hne : freePoly γ x z ≠ 0 := fun h => hz.2 ((hzero z hz.1).1 h)
    have := heq z hz
    rw [(even_two_mul c).neg_one_pow, one_mul] at this
    rw [freeQuotient, eq_div_iff hne]
    exact this

end FloerAnalysis.Link
