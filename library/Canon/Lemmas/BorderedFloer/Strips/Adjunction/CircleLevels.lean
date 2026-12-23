/-
The winding of the self-incidence near the circle in terms of the pushed generators and the heights.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LevelCells

/-!
# The winding near the circle

For finitely many heights at which the puncture is reached, the winding of the self-incidence on a
circle close to the unit circle differs from the windings about the generators, pushed to the two
sides, by the defects of the diagonals at the heights less those of the squares of two heights.

## Main results

* `BorderedFloer.Strips.Adjunction.eventually_winding_levels`: the formula for small times.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk SymmetricProductSpace FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.TransverseField

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- A sum whose even terms vanish is the sum of the odd ones. -/
theorem sum_range_odd {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → M)
    (h : ∀ l, F (2 * l) = 0) :
    ∑ i ∈ Finset.range (2 * N + 1), F i = ∑ l ∈ Finset.range N, F (2 * l + 1) := by
  induction N with
  | zero => simpa using h 0
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ _ N,
      show 2 * N + 1 + 1 = 2 * (N + 1) by ring, h, add_zero]

/-- The points of the right half circle have different angles. -/
theorem eq_of_circlePoint_eq {θ θ' : ℝ} (hθ : θ ∈ Icc (-(π / 2)) (π / 2))
    (hθ' : θ' ∈ Icc (-(π / 2)) (π / 2)) (h : circlePoint θ = circlePoint θ') : θ = θ' := by
  have key : ∀ {x : ℝ}, x ∈ Icc (-(π / 2)) (π / 2) → (circlePoint x).arg = x := fun {x} hx => by
    rw [circlePoint, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self _).2 ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
  rw [← key hθ, h, key hθ']

/-- The ends of the arcs, in order between `-π/2` and `π/2`. -/
def cut {N : ℕ} (a b : Fin N → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then -(π / 2)
  else if h : (i - 1) / 2 < N then (if i % 2 = 1 then a ⟨_, h⟩ else b ⟨_, h⟩) else π / 2

variable {N : ℕ} {a b : Fin N → ℝ}

/-- The first end of the arc `l`. -/
theorem cut_odd (l : Fin N) : cut a b (2 * (l : ℕ) + 1) = a l := by
  have h : (2 * (l : ℕ) + 1 - 1) / 2 = (l : ℕ) := by omega
  rw [cut, if_neg (by omega), dif_pos (by omega), if_pos (by omega)]
  exact congrArg a (Fin.ext h)

/-- The last end of the arc `l`. -/
theorem cut_even (l : Fin N) : cut a b (2 * (l : ℕ) + 2) = b l := by
  have h : (2 * (l : ℕ) + 2 - 1) / 2 = (l : ℕ) := by omega
  rw [cut, if_neg (by omega), dif_pos (by omega), if_neg (by omega)]
  exact congrArg b (Fin.ext h)

/-- The last cut. -/
theorem cut_last : cut a b (2 * N + 1) = π / 2 := by
  rw [cut, if_neg (by omega), dif_neg (by omega)]

variable (hab : ∀ l, -(π / 2) ≤ a l ∧ a l ≤ b l ∧ b l ≤ π / 2) (hord : ∀ l m, l < m → b l ≤ a m)

include hab hord in
/-- The cuts increase. -/
theorem cut_le {i : ℕ} (hi : i < 2 * N + 1) : cut a b i ≤ cut a b (i + 1) := by
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' i
  · rcases q with _ | q
    · rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp [cut]
        linarith [Real.pi_pos]
      · rw [show cut a b (2 * 0) = -(π / 2) by simp [cut]]
        exact (hab ⟨0, hN⟩).1.trans_eq (cut_odd ⟨0, hN⟩).symm
    · rw [show 2 * (q + 1) = 2 * q + 2 by ring, cut_even (a := a) ⟨q, by omega⟩]
      rcases Nat.lt_or_ge (q + 1) N with h | h
      · exact (hord ⟨q, by omega⟩ ⟨q + 1, h⟩ (Nat.lt_succ_self q)).trans_eq
          (cut_odd ⟨q + 1, h⟩).symm
      · rw [show 2 * q + 2 + 1 = 2 * N + 1 by omega, cut_last]
        exact (hab _).2.2
  · rw [cut_odd ⟨q, by omega⟩, show 2 * q + 1 + 1 = 2 * q + 2 by ring, cut_even ⟨q, by omega⟩]
    exact (hab _).2.1

include hab hord in
/-- Between two arcs no angle is inside an arc. -/
theorem cut_gap {q : ℕ} (hq : q ≤ N) {θ : ℝ}
    (hθ : θ ∈ Icc (cut a b (2 * q)) (cut a b (2 * q + 1))) :
    θ ∈ Icc (-(π / 2)) (π / 2) ∧ ∀ l, θ ∉ Ioo (a l) (b l) := by
  have hle : ∀ i j, i ≤ j → j ≤ 2 * N + 1 → cut a b i ≤ cut a b j := fun i j hij hj =>
    tau_le (fun _ hi => cut_le hab hord hi) hij hj
  refine ⟨⟨?_, ?_⟩, fun l hl => ?_⟩
  · have := hle 0 (2 * q) (Nat.zero_le _) (by omega)
    rw [show cut a b 0 = -(π / 2) by simp [cut]] at this
    exact this.trans hθ.1
  · exact hθ.2.trans ((hle (2 * q + 1) (2 * N + 1) (by omega) le_rfl).trans_eq cut_last)
  · rcases Nat.lt_or_ge (l : ℕ) q with h | h
    · have := hle (2 * (l : ℕ) + 2) (2 * q) (by omega) (by omega)
      rw [cut_even] at this
      exact (hl.2.trans_le (this.trans hθ.1)).false
    · have := hle (2 * q + 1) (2 * (l : ℕ) + 1) (by omega) (by omega)
      rw [cut_odd] at this
      exact (hl.1.trans_le (hθ.2.trans this)).false

omit hab hord in
/-- Short arcs round the angles of increasing heights. -/
theorem exists_arcs {t : Fin N → ℝ} (ht : StrictMono t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : Fin N → ℝ, (∀ l, a l ∈ Ioo (-(π / 2)) (edgeAngle (t l)) ∧
      b l ∈ Ioo (edgeAngle (t l)) (π / 2)) ∧ (∀ l m, l < m → b l ≤ a m) ∧
      ∀ l, ∀ θ ∈ Icc (a l) (b l), dist (circlePoint θ) (circlePoint (edgeAngle (t l))) ≤ δ := by
  have small : ∀ c : ℝ, 0 < c → ∀ᶠ η : ℝ in 𝓝[>] 0, η < c := fun c hc =>
    (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds
  have hclose : ∀ l, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ θ,
      |θ - edgeAngle (t l)| ≤ η → dist (circlePoint θ) (circlePoint (edgeAngle (t l))) ≤ δ := by
    intro l
    obtain ⟨ε, hε, he⟩ := Metric.continuousAt_iff.1
      (continuous_circlePoint.continuousAt (x := edgeAngle (t l))) δ hδ
    filter_upwards [small ε hε] with η hη θ hθ
    exact (he (by rw [Real.dist_eq]; linarith)).le
  have hsep : ∀ l m : Fin N, l < m → ∀ᶠ η : ℝ in 𝓝[>] 0,
      η < (edgeAngle (t m) - edgeAngle (t l)) / 2 := fun l m hlm =>
    small _ (half_pos (sub_pos.2 (edgeAngle_strictMono (ht hlm))))
  obtain ⟨η, hη, hc, hs, he⟩ := (eventually_mem_nhdsWithin.and ((eventually_all.2 hclose).and
    ((eventually_all.2 fun l => eventually_all.2 fun m =>
      eventually_imp_distrib_left.2 (hsep l m)).and (eventually_all.2 fun l =>
        (small _ (sub_pos.2 (edgeAngle_spec (t l)).1.1)).and
          (small _ (sub_pos.2 (edgeAngle_spec (t l)).1.2)))))).exists
  have hη0 : 0 < η := hη
  refine ⟨fun l => edgeAngle (t l) - η, fun l => edgeAngle (t l) + η, fun l => ?_,
    fun l m h => by linarith [hs l m h], fun l θ hθ => hc l θ
      (abs_sub_le_iff.2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)⟩
  exact ⟨⟨by linarith [(he l).1], by linarith⟩, ⟨by linarith, by linarith [(he l).2]⟩⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : H.Surface → ℂ}
  {x y : H.Generator}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {n : H.Surface → ℤ}

omit hab hord in
open Classical in
/-- **The winding near the circle.** -/
theorem eventually_winding_levels (Φ : RotatingPush H V) (hV : IsAngularField H V)
    (hbd : ∀ z : ℂ, ‖z‖ = 1 → (0 ≤ z.re → ∀ p ∈ points (diskExtension w z), p ∈ H.alphaSet) ∧
      (z.re ≤ 0 → ∀ p ∈ points (diskExtension w z), p ∈ H.betaSet))
    (hx : (points (diskExtension w (-Complex.I))).Nodup ∧
      ∀ p, p ∈ points (diskExtension w (-Complex.I)) ↔ p ∈ x.1)
    (hy : (points (diskExtension w Complex.I)).Nodup ∧
      ∀ p, p ∈ points (diskExtension w Complex.I) ↔ p ∈ y.1)
    (hn : ∀ p ∉ H.alphaSet ∪ H.betaSet, HasWindingAt p w (n p))
    {t : Fin N → ℝ} (ht : StrictMono t) {R : Fin N → ℝ}
    {P : Fin N → Fin H.genus → ℂ → H.Surface} {C : Fin N → Finset (Fin H.genus)}
    {ch : Fin N → Fin H.genus → Fin (4 * k) × Fin (4 * k)} {g : Fin N → Fin H.genus → ℂ → ℂ}
    (hl : ∀ l, IsLevel H (diskExtension w) (t l) (R l) (P l) (C l) (ch l) (g l))
    (hout : ∀ z : ℂ, ‖z‖ = 1 → (∀ l, z ≠ circlePoint (edgeAngle (t l))) →
      H.puncture ∉ points (diskExtension w z))
    {FR : ℂ → ℂ} (hFR : IsGlued (closedBall 0 1) (diskExtension w) (diskExtension w)
      (fun φ z => selfIncidence V φ.1 (diskExtension w z)) FR)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ < 1)
    (hzero : ∀ z : ℂ, ρ₀ ≤ ‖z‖ → ‖z‖ ≤ 1 → FR z = 0 →
      ‖z‖ = 1 ∧ H.puncture ∈ points (diskExtension w z))
    {W : ℤ} (hW : ∀ ρ ∈ Ico ρ₀ 1, HasWinding (fun z => FR (ρ * z)) W) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0,
      2 * (W - (∑ᶠ p ∈ x.1, n (Φ.map s p)) - ∑ᶠ p ∈ y.1, n (Φ.map (-s) p)) =
        (∑ l, ∑ i ∈ C l, ∑ j ∈ C l,
          levelDefect H.angle (endSign Z) (Narrower H.angle (ch l i) (ch l j)) (ch l i) (ch l j)
            s) -
        ∑ l, ∑ m ∈ Finset.Iio l, ∑ i ∈ C l, ∑ j ∈ C m,
          squareDefect H.angle (endSign Z) (ch l i) (ch m j) s := by
  have hf : ContinuousOn (diskExtension w) (closedBall 0 1) :=
    MultiplicityUnique.continuousOn_diskExtension w
  have hdom := fun l => (hl l).exists_dominance Φ.profile
  choose r hr0 hrR hdom using hdom
  have hα := fun z hz => (hbd z hz).1
  obtain ⟨δ, hδ0, hδd, hδu⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_all.2 fun l => eventually_levelDisc (t l) (hr0 l)).and
      (eventually_all.2 fun l => eventually_all.2 fun m =>
        eventually_exists_unit Φ hV hα (hl l) (hl m)))).exists
  have hδ0 : 0 < δ := hδ0
  obtain ⟨a, b, hab, hord, hclose⟩ := exists_arcs ht (half_pos hδ0)
  obtain ⟨ρ, ⟨hρ, hρ1⟩⟩ : (Ioo (max (max ρ₀ 0) (1 - δ / 2)) 1).Nonempty :=
    nonempty_Ioo.2 (max_lt (max_lt hρ₀ one_pos) (by linarith))
  simp only [max_lt_iff] at hρ
  have hab' : ∀ l, -(π / 2) ≤ a l ∧ a l ≤ b l ∧ b l ≤ π / 2 := fun l =>
    ⟨(hab l).1.1.le, ((hab l).1.2.trans (hab l).2.1).le, (hab l).2.2.le⟩
  -- the set away from the arcs
  set A : Set ℝ := Icc (π / 2) (3 * π / 2) ∪ (Icc (-(π / 2)) (π / 2) \ ⋃ l, Ioo (a l) (b l))
  have hA : IsCompact A :=
    isCompact_Icc.union (isCompact_Icc.diff (isOpen_iUnion fun l => isOpen_Ioo))
  have hAne : ∀ θ ∈ A, ∀ l, circlePoint θ ≠ circlePoint (edgeAngle (t l)) := by
    intro θ hθ l e
    rcases hθ with hθ | hθ
    · have := congrArg Complex.re e
      rw [re_circlePoint, re_circlePoint] at this
      linarith [Real.cos_pos_of_mem_Ioo (edgeAngle_spec (t l)).1,
        Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])]
    · rw [eq_of_circlePoint_eq hθ.1 (Ioo_subset_Icc_self (edgeAngle_spec (t l)).1) e] at hθ
      exact hθ.2 (mem_iUnion.2 ⟨l, (hab l).1.2, (hab l).2.1⟩)
  set Kc : Set ℂ := (fun p : ℝ × ℝ => (p.2 : ℂ) * circlePoint p.1) '' (A ×ˢ Icc ρ 1)
  have hKc : IsCompact Kc := (hA.prod isCompact_Icc).image
    ((Complex.continuous_ofReal.comp continuous_snd).mul
      (continuous_circlePoint.comp continuous_fst))
  have hnorm : ∀ {u : ℝ} (θ : ℝ), 0 ≤ u → ‖(u : ℂ) * circlePoint θ‖ = u := fun {u} θ hu => by
    rw [norm_mul, norm_circlePoint, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
  have hKd : Kc ⊆ closedBall 0 1 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_closedBall_zero_iff, hnorm _ (by linarith [hρ.1.2, hp.2.1])]
    exact hp.2.2
  have hK0 : ∀ z ∈ Kc, FR z ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩ h0
    have hn' := hnorm p.1 (show (0 : ℝ) ≤ p.2 by linarith [hρ.1.2, hp.2.1])
    obtain ⟨h1, h2⟩ := hzero _ (by rw [hn']; linarith [hρ.1.1, hp.2.1])
      (by rw [hn']; exact hp.2.2) h0
    rw [hn'] at h1
    simp only [h1, Complex.ofReal_one, one_mul] at h2
    exact hout _ (norm_circlePoint _) (hAne _ hp.1) h2
  filter_upwards [eventually_diag_ne_zero Φ.isPush hf hFR hKc hKd hK0,
    eventually_twoPoint_ends Φ hV hbd hx hy hn,
    eventually_hasWinding_diag Φ.isPush hf hFR ⟨hρ.1.2.le, hρ1.le⟩
      (hW ρ ⟨hρ.1.1.le, hρ1⟩),
    eventually_all.2 fun l => eventually_all.2 (hδu l), eventually_all.2 hdom,
    eventually_isSmallShift H.angle_spec.1 (endSign_eq (Z := Z)) H.angle_spec.2]
    with s hdiag hends hwind hunit hdom hsmall
  obtain ⟨hsh, hap⟩ := hsmall
  obtain ⟨G, hGc, hG⟩ := exists_twoPoint Φ.isPush.continuous hf s
  obtain ⟨hβ, hαsq, hn₁, hn₂⟩ := hends G hG
  choose U hUc hfac hU0 hUd using fun l m => hunit l m G hG
  have hlevel : ∀ l, ∀ θ ∈ Icc (a l) (b l), ∀ u ∈ Icc ρ 1,
      (u : ℂ) * circlePoint θ ∈ levelDisc (t l) δ := by
    intro l θ hθ u hu
    have hu0 : 0 ≤ u := by linarith [hρ.1.2, hu.1]
    refine ⟨?_, by rw [mem_closedBall_zero_iff, hnorm θ hu0]; exact hu.2⟩
    rw [Metric.mem_closedBall]
    refine (dist_triangle _ (circlePoint θ) _).trans ?_
    have e : dist ((u : ℂ) * circlePoint θ) (circlePoint θ) = 1 - u := by
      rw [dist_eq_norm, ← sub_one_mul, norm_mul, norm_circlePoint, mul_one, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.2 hu.2), neg_sub]
    linarith [hclose l θ hθ, hρ.2, hu.1]
  have hmaps : ∀ l, MapsTo circlePoint (Icc (a l) (b l)) (levelDisc (t l) δ) := fun l θ hθ => by
    simpa using hlevel l θ hθ 1 (right_mem_Icc.2 hρ1.le)
  have hR : ∀ l, ∀ θ ∈ Icc (a l) (b l), levelCoord (t l) (circlePoint θ) ∈ halfDisc (R l) :=
    fun l θ hθ => ⟨ball_subset_ball (hrR l) (hδd l _ (hmaps l hθ)).2.2.1,
      (hδd l _ (hmaps l hθ)).2.2.2⟩
  -- the points of the gaps
  have hgap : ∀ q ≤ N, ∀ θ ∈ Icc (cut a b (2 * q)) (cut a b (2 * q + 1)),
      θ ∈ A ∧ 0 ≤ (circlePoint θ).re ∧ H.puncture ∉ points (diskExtension w (circlePoint θ)) := by
    intro q hq θ hθ
    obtain ⟨h1, h2⟩ := cut_gap hab' hord hq hθ
    have hθA : θ ∈ A := Or.inr ⟨h1, fun h => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 h
      exact h2 l hl⟩
    exact ⟨hθA, re_circlePoint θ ▸ Real.cos_nonneg_of_mem_Icc h1,
      hout _ (norm_circlePoint θ) (hAne θ hθA)⟩
  have hright : ∀ i < 2 * N + 1, ∀ θ ∈ Icc (cut a b i) (cut a b (i + 1)),
      0 ≤ (circlePoint θ).re := by
    intro i hi θ hθ
    have h0 := tau_le (τ := cut a b) (fun _ hj => cut_le hab' hord hj) (Nat.zero_le i) hi.le
    have h1 := tau_le (τ := cut a b) (fun _ hj => cut_le hab' hord hj)
      (show i + 1 ≤ 2 * N + 1 by omega) le_rfl
    rw [show cut a b 0 = -(π / 2) by simp [cut]] at h0
    rw [cut_last] at h1
    exact re_circlePoint θ ▸ Real.cos_nonneg_of_mem_Icc ⟨h0.trans hθ.1, hθ.2.trans h1⟩
  -- the defects
  set DL : Fin N → ℤ := fun l => ∑ i ∈ C l, ∑ j ∈ C l,
    levelDefect H.angle (endSign Z) (Narrower H.angle (ch l i) (ch l j)) (ch l i) (ch l j) s
  set cL : Fin N → Fin N → ℤ := fun l m => ∑ i ∈ C l, ∑ j ∈ C m,
    squareDefect H.angle (endSign Z) (ch l i) (ch m j) s
  set D : ℕ → ℝ := fun i =>
    if h : i % 2 = 1 ∧ i / 2 < N then π * (DL ⟨i / 2, h.2⟩ : ℤ) else 0
  set c : ℕ → ℕ → ℝ := fun i j =>
    if h : (i % 2 = 1 ∧ i / 2 < N) ∧ j % 2 = 1 ∧ j / 2 < N then
      π * (cL ⟨i / 2, h.1.2⟩ ⟨j / 2, h.2.2⟩ : ℤ) else 0
  have hD0 : ∀ q, D (2 * q) = 0 := fun q => dif_neg fun h => by omega
  have hDl : ∀ l : Fin N, D (2 * (l : ℕ) + 1) = π * (DL l : ℤ) := fun l => by
    have e : (2 * (l : ℕ) + 1) / 2 = (l : ℕ) := by omega
    simp [D, e, l.isLt]
  have hcl : ∀ l m : Fin N, c (2 * (l : ℕ) + 1) (2 * (m : ℕ) + 1) = π * (cL l m : ℤ) := by
    intro l m
    have e : ∀ l : Fin N, (2 * (l : ℕ) + 1) / 2 = (l : ℕ) := fun l => by omega
    simp [c, e, l.isLt, m.isLt]
  have hc0 : ∀ q j, c (2 * q) j = 0 ∧ c j (2 * q) = 0 := fun q j =>
    ⟨dif_neg fun h => by omega, dif_neg fun h => by omega⟩
  have key := circle_winding (τ := cut a b) (m := 2 * N + 1) (D := D) (c := c)
    ⟨hρ.1.2.le, hρ1.le⟩ (by simp [cut]) cut_last (fun i hi => cut_le hab' hord hi) hGc hβ
    (fun u hu θ hθ => hdiag G hG _ ⟨(θ, u), ⟨Or.inl hθ, hu⟩, rfl⟩) hn₁ hn₂ (hwind G hG)
    (fun i hi => ?_) fun i hi j hj => ?_
  · rw [sum_range_odd N D hD0, Finset.sum_range fun l => D (2 * l + 1),
      sum_range_odd N (fun i => ∑ j ∈ Finset.range i, c i j)
        fun q => Finset.sum_eq_zero fun j _ => (hc0 q j).1] at key
    have hin : ∀ l : Fin N, ∑ j ∈ Finset.range (2 * (l : ℕ) + 1), c (2 * (l : ℕ) + 1) j =
        π * ((∑ m ∈ Finset.Iio l, cL l m : ℤ) : ℝ) := by
      intro l
      rw [sum_range_odd _ _ fun q => (hc0 q _).2, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio,
        Finset.sum_map, Int.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => hcl l m
    rw [Finset.sum_range fun l => ∑ j ∈ Finset.range (2 * l + 1), c (2 * l + 1) j,
      Finset.sum_congr rfl fun l _ => hin l, Finset.sum_congr rfl fun l _ => hDl l,
      ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← Int.cast_sum, ← Int.cast_sum,
      ← Int.cast_sub, mul_comm 2 π, mul_assoc] at key
    have h2 := mul_left_cancel₀ Real.pi_pos.ne' key
    exact_mod_cast h2
  · obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' i
    · have hq : q ≤ N := by omega
      have hle := cut_le hab' hord hi
      have hb := (cut_gap hab' hord hq (left_mem_Icc.2 hle)).1.1
      have hb' := (cut_gap hab' hord hq (right_mem_Icc.2 hle)).1.2
      obtain ⟨L, h, v, hL, he, hh, hv, hd⟩ := gap_diagonal ⟨hρ.1.2, hρ1.le⟩ hb hle hb' hGc
        (fun z hz => by
          obtain ⟨p, hp, rfl⟩ := hz
          exact hdiag G hG _ ⟨p, ⟨(hgap q hq _ hp.1).1, hp.2⟩, rfl⟩)
        fun u hu u' hu' => hαsq _ _ (norm_circlePoint u) (norm_circlePoint u') (hgap q hq u hu).2.1
          (hgap q hq u' hu').2.1 (Or.inl (hgap q hq u hu).2.2)
      exact ⟨_, L, h, v, hL, he,
        fun u hu => ⟨⟨(_, u), ⟨left_mem_Icc.2 hle, hu⟩, rfl⟩,
          ⟨(_, u), ⟨right_mem_Icc.2 hle, hu⟩, rfl⟩⟩,
        fun θ hθ => ⟨(θ, ρ), ⟨hθ, left_mem_Icc.2 hρ1.le⟩, rfl⟩, hh, hv,
        by rw [hd, hD0, add_zero]⟩
    · obtain ⟨l, rfl⟩ : ∃ l : Fin N, (l : ℕ) = q := ⟨⟨q, by omega⟩, rfl⟩
      obtain ⟨L, h, v, hL, he, hh, hv, hd⟩ := level_diagonal (G := G) (hl l)
        Φ.isEndProfile (hrR l) (hdom l) hsh hap
        (fun z hz => (hδd l z hz).2) (hUc l l) (hfac l l) (hU0 l l) (hUd l l rfl rfl rfl)
        (hab l).1 (hab l).2 (hmaps l)
      rw [cut_odd, show 2 * (l : ℕ) + 1 + 1 = 2 * (l : ℕ) + 2 by ring, cut_even]
      have hle := (hab' l).2.1
      have hne : ∀ θ ∈ Icc (a l) (b l), θ ≠ edgeAngle (t l) →
          circlePoint θ ≠ circlePoint (edgeAngle (t l)) := fun θ hθ h' e => h'
        (eq_of_circlePoint_eq ⟨(hab' l).1.trans hθ.1, hθ.2.trans (hab' l).2.2⟩
          (Ioo_subset_Icc_self (edgeAngle_spec (t l)).1) e)
      have hoff : ∀ θ ∈ Icc (a l) (b l), ∀ u ∈ Icc ρ 1, θ ≠ edgeAngle (t l) ∨ u < 1 →
          (u : ℂ) * circlePoint θ ∈ levelDisc (t l) δ \ {circlePoint (edgeAngle (t l))} := by
        intro θ hθ u hu hor
        refine ⟨hlevel l θ hθ u hu, fun e => ?_⟩
        have hn' := congrArg norm (show (u : ℂ) * circlePoint θ = _ from e)
        rw [hnorm θ (by linarith [hρ.1.2, hu.1]), norm_circlePoint] at hn'
        rw [mem_singleton_iff, hn', Complex.ofReal_one, one_mul] at e
        exact hor.elim (fun h' => hne θ hθ h' e) fun h' => h'.ne hn'
      exact ⟨_, L, h, v, hL, he,
        fun u hu => ⟨hoff _ (left_mem_Icc.2 hle) u hu (Or.inl (hab l).1.2.ne),
          hoff _ (right_mem_Icc.2 hle) u hu (Or.inl (hab l).2.1.ne')⟩,
        fun θ hθ => hoff θ hθ ρ (left_mem_Icc.2 hρ1.le) (Or.inr hρ1), hh, hv,
        by rw [hd, hDl]⟩
  · have hcb : ∀ u v : ℝ, MapsTo circlePoint (Icc u v) (closedBall 0 1) := fun u v θ _ => by
      simp [norm_circlePoint]
    have hlej := cut_le hab' hord (show j < 2 * N + 1 by omega)
    have hlei := cut_le hab' hord hi
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' i <;> obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' j
    rotate_left 3
    · obtain ⟨l, rfl⟩ : ∃ l : Fin N, (l : ℕ) = q := ⟨⟨q, by omega⟩, rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m : Fin N, (m : ℕ) = p := ⟨⟨p, by omega⟩, rfl⟩
      obtain ⟨h₀, h₁, v₀, v₁, e₁, e₂, e₃, e₄, hsum⟩ := level_square (G := G) (hl l)
        (hl m) Φ.isEndProfile hap
        (hUc l m) (hfac l m) (hU0 l m) (hab l).1 (hab l).2 (hmaps l) (hR l) (hab m).1 (hab m).2
        (hmaps m) (hR m)
      simp only [cut_odd, show ∀ n : ℕ, 2 * n + 1 + 1 = 2 * n + 2 from fun n => by ring, cut_even]
      exact ⟨h₀, h₁, v₀, v₁, e₁, e₂, e₃, e₄, by rw [hcl, hsum]⟩
    all_goals
      obtain ⟨h₀, h₁, v₀, v₁, e₁, e₂, e₃, e₄, hsum⟩ := cell_square hGc hlei hlej (hcb _ _)
        (hcb _ _) fun u hu u' hu' => hαsq _ _ (norm_circlePoint u) (norm_circlePoint u')
          (hright _ hi u hu) (hright _ (by omega) u' hu') (by
            first
            | exact Or.inl (hgap _ (by omega) u hu).2.2
            | exact Or.inr (hgap _ (by omega) u' hu').2.2)
      refine ⟨h₀, h₁, v₀, v₁, e₁, e₂, e₃, e₄, ?_⟩
      rw [hsum]
      first
      | exact (hc0 _ _).1
      | exact (hc0 _ _).2

end BorderedFloer.Strips.Adjunction
