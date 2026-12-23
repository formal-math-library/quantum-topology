/-
The star charts of the Y-clasper of the 3-torus in the model space: which points of the chart
domains have congruent images modulo the lattice.
-/
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.TorusY.Unroll
import Canon.Lemmas.Clasper.TorusY.Lattice

/-!
# The footprints of the star charts of the Y-clasper of the torus

The Y-clasper of the flat 3-torus has the node and the three bands of the flat Y-clasper, and
three leaves which run around the three circles of the torus: the star chart of the node is the
covering `Clasper.TorusY.toTorus` itself, and the star charts of the leaves are the covering
composed with the leaf maps `leafP`, `leafV`, `leafS` of the model space.  On the sector
`Re ζ ≥ (11/20) |ζ|` of its domain a leaf map is the chart of the flat Y-clasper; the rest of
the leaf is carried away from the node.

This file shows that two points of the chart domains have images congruent modulo the lattice
of periods exactly when the charts of the flat Y-clasper take the same value at them
(`Clasper.TorusY.torusYModel_congr_iff`), so that the charts of the torus identify the same
points as those of the flat Y-clasper.  The reasons:

* the node and the parts of the leaves near the bands stay in a region smaller than the periods;
* a leaf map is injective modulo the lattice, because the unrolling is injective modulo its
  period;
* outside the sector, the unrolled leaves at slots `0` and `2` leave the footprint of the node
  sideways, and the leaf at slot `1` keeps its flat footprint, which meets the node only in the
  sector;
* the footprint of the leaf at slot `1` is disjoint from the strips of the other two, and where
  the strips of the leaves at slots `0` and `2` cross, the former is lowered by `3`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper.TorusY

/-- The star charts of the Y-clasper of the torus, in the model space: the leaf maps `leafP`,
`leafV`, `leafS` for the leaves at the slots `0`, `1`, `2`, and the identity for the node. -/
def torusYModel : Fin 3 ⊕ Fin 0 ⊕ Fin 1 → ℝ × ℂ → ℝ × ℂ :=
  Sum.elim (fun k => ![leafP, leafV, leafS] k) (Sum.elim (fun d => d.elim0) (fun _ => id))

/-- The star charts of the Y-clasper of the torus. -/
def torusYChart (c : Fin 3 ⊕ Fin 0 ⊕ Fin 1) (p : ℝ × ℂ) : Manifold.FlatTorus 3 :=
  toTorus (torusYModel c p)

/-- On the sector `Re ζ ≥ (11/20) |ζ|` the chart of a leaf is that of the flat Y-clasper. -/
theorem torusYModel_inl_of_rigid (k : Fin 3) {p : ℝ × ℂ} (h : 11 / 20 * ‖p.2‖ ≤ p.2.re) :
    torusYModel (Sum.inl k) p = slotRot k (stdFlip false p) := by
  fin_cases k
  · exact leafP_of_rigid h
  · exact leafV_of_rigid h
  · exact leafS_of_rigid h

/-! ### The unrolling and the domain of a leaf -/

/-- The bent angle is an odd function. -/
theorem bend_neg (θ : ℝ) : bend (-θ) = -bend θ := by
  rw [bend, bend, cutoff_neg]
  ring

/-- The imaginary part of the unrolling is at most half a period in absolute value. -/
theorem abs_unroll_im_le_pi {ζ : ℂ} (h : ‖ζ‖ ≤ 7) : |(unroll ζ).im| ≤ 14 * Real.pi := by
  rw [unroll_im]
  have hθ := Complex.abs_arg_le_pi ζ
  rcases le_or_gt (Real.cos ζ.arg) (1 / 2) with hc | hc
  · rw [turn_of_cos_le hc, bend_of_cos_le hc, Real.sin_zero, mul_zero, add_zero, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 14)]
    linarith
  · have hθ3 := abs_lt_of_half_lt_cos hθ hc
    have ht := abs_turn_le_abs ζ.arg
    have hs := mul_le_mul h (Real.abs_sin_le_one (bend ζ.arg)) (abs_nonneg _) (by norm_num)
    calc |14 * turn ζ.arg + ‖ζ‖ * Real.sin (bend ζ.arg)|
        ≤ |14 * turn ζ.arg| + |‖ζ‖ * Real.sin (bend ζ.arg)| := abs_add_le _ _
      _ = 14 * |turn ζ.arg| + ‖ζ‖ * |Real.sin (bend ζ.arg)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg ζ)]
        norm_num
      _ ≤ 14 * Real.pi := by linarith [Real.two_le_pi]

/-- For an angle `θ` in `[0, π]` with `cos θ < 11/20` and a radius `r < 3` with
`r cos (bend θ) > 17/10`, the height `14 · turn θ + r sin (bend θ)` of the unrolled point is at
least `11/5`. -/
theorem le_turn_add_sin_bend {θ r : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) (hr : r < 3)
    (hn : Real.cos θ < 11 / 20) (hX : 17 / 10 < r * Real.cos (bend θ)) :
    11 / 5 ≤ 14 * turn θ + r * Real.sin (bend θ) := by
  have hθ : |θ| ≤ Real.pi := abs_le.2 ⟨by linarith [Real.pi_pos], hπ⟩
  have hb0 : 0 ≤ bend θ := mul_nonneg h0 (cutoff_nonneg θ)
  have hbθ : bend θ ≤ θ := mul_le_of_le_one_right h0 (cutoff_le_one θ)
  have hb3 := (abs_le.1 (abs_bend_le hθ)).2
  have hs0 : 0 ≤ Real.sin (bend θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith [Real.pi_pos])
  have hc := half_le_cos_bend hθ
  have hsc := Real.sin_sq_add_cos_sq (bend θ)
  have hlip := (abs_le.1 (Real.abs_cos_sub_cos_le (bend θ) θ)).2
  rw [abs_of_nonpos (by linarith : bend θ - θ ≤ 0)] at hlip
  have hturn : Real.cos (bend θ) - 11 / 20 < turn θ := by
    rw [turn]
    linarith
  have hr0 : 0 < r := by nlinarith
  rcases le_or_gt (7072 / 10000) (Real.cos (bend θ)) with hA | hA
  · nlinarith [mul_nonneg hr0.le hs0]
  rcases le_or_gt (62 / 100) (Real.cos (bend θ)) with hB | hB
  · have hs : 99 / 100 * Real.cos (bend θ) ≤ Real.sin (bend θ) := by nlinarith
    nlinarith
  · have hs : 78 / 100 ≤ Real.sin (bend θ) := by nlinarith
    nlinarith

/-- Outside the sector `Re ζ ≥ (11/20) |ζ|`, a point of the punctured disc of radius `3` whose
unrolling has real part greater than `17/10` is unrolled to a point with imaginary part at least
`11/5` in absolute value: the unrolled leaf leaves the box of its band and the disc of the node
sideways. -/
theorem le_abs_unroll_im_of_not_rigid {ζ : ℂ} (h0 : ζ ≠ 0) (hr : ‖ζ‖ < 3)
    (hn : ζ.re < 11 / 20 * ‖ζ‖) (hX : 17 / 10 < (unroll ζ).re) : 11 / 5 ≤ |(unroll ζ).im| := by
  have hcos : Real.cos ζ.arg < 11 / 20 := by
    rwa [Complex.cos_arg h0, div_lt_iff₀ (norm_pos_iff.2 h0)]
  rw [unroll_re] at hX
  rw [unroll_im]
  rcases le_total 0 ζ.arg with hθ | hθ
  · exact (le_turn_add_sin_bend hθ (Complex.arg_le_pi ζ) hr hcos hX).trans (le_abs_self _)
  · have := le_turn_add_sin_bend (θ := -ζ.arg) (neg_nonneg.2 hθ)
      (by linarith [Complex.neg_pi_lt_arg ζ]) hr (by rwa [Real.cos_neg])
      (by rwa [bend_neg, Real.cos_neg])
    rw [turn_neg, bend_neg, Real.sin_neg] at this
    exact (by linarith : (11 / 5 : ℝ) ≤ -(14 * turn ζ.arg + ‖ζ‖ * Real.sin (bend ζ.arg))).trans
      (neg_le_abs _)

/-- Where the turn is less than `1/20`, within the radius `3`, the unrolled point `X + i Y`
satisfies `|Y| + X / √3 < 9/2`. -/
theorem abs_unroll_im_add_lt {ζ : ℂ} (hr : ‖ζ‖ < 3) (ht : |turn ζ.arg| < 1 / 20) :
    |(unroll ζ).im| + (unroll ζ).re / Real.sqrt 3 < 9 / 2 := by
  rw [unroll_im, unroll_re]
  have hr0 : 0 ≤ ‖ζ‖ := norm_nonneg ζ
  have hc := half_le_cos_bend (Complex.abs_arg_le_pi ζ)
  have hsc := Real.sin_sq_add_cos_sq (bend ζ.arg)
  have ht3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have ht1 : Real.sqrt 3 < 19 / 10 := by nlinarith
  have hcs : Real.sqrt 3 * |Real.sin (bend ζ.arg)| + Real.cos (bend ζ.arg) ≤ 2 := by
    have habs := sq_abs (Real.sin (bend ζ.arg))
    nlinarith [sq_nonneg (|Real.sin (bend ζ.arg)| - Real.sqrt 3 * Real.cos (bend ζ.arg)),
      abs_nonneg (Real.sin (bend ζ.arg))]
  have hY : |14 * turn ζ.arg + ‖ζ‖ * Real.sin (bend ζ.arg)| ≤
      7 / 10 + ‖ζ‖ * |Real.sin (bend ζ.arg)| := by
    calc |14 * turn ζ.arg + ‖ζ‖ * Real.sin (bend ζ.arg)|
        ≤ |14 * turn ζ.arg| + |‖ζ‖ * Real.sin (bend ζ.arg)| := abs_add_le _ _
      _ = 14 * |turn ζ.arg| + ‖ζ‖ * |Real.sin (bend ζ.arg)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hr0]
        norm_num
      _ ≤ 7 / 10 + ‖ζ‖ * |Real.sin (bend ζ.arg)| := by linarith
  have hX : ‖ζ‖ * Real.cos (bend ζ.arg) / Real.sqrt 3 =
      ‖ζ‖ * Real.cos (bend ζ.arg) * Real.sqrt 3 / 3 := by
    field_simp
    nlinarith
  rw [hX]
  nlinarith [mul_le_mul_of_nonneg_left hcs hr0, abs_nonneg (Real.sin (bend ζ.arg)),
    mul_nonneg hr0 (abs_nonneg (Real.sin (bend ζ.arg)))]

/-- A point with real part at least `17/10` and imaginary part at most `11/5` in absolute value
lies in the sector `Re ζ ≥ (11/20) |ζ|`. -/
theorem rigid_of_le_re_of_abs_im_le {ζ : ℂ} (h1 : 17 / 10 ≤ ζ.re) (h2 : |ζ.im| ≤ 11 / 5) :
    11 / 20 * ‖ζ‖ ≤ ζ.re := by
  have hn : ‖ζ‖ ^ 2 = ζ.re * ζ.re + ζ.im * ζ.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have him : ζ.im * ζ.im ≤ (11 / 5) ^ 2 := by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  by_contra hlt
  nlinarith [norm_nonneg ζ]

/-- The points of the domain of a leaf at distance at least `3` from the axis lie in the box of
the band, hence in the sector `Re ζ ≥ (11/20) |ζ|`. -/
theorem rigid_of_mem_leafDomain {p : ℝ × ℂ} (hp : p ∈ leafDomain) (h : 3 ≤ ‖p.2‖) :
    11 / 20 * ‖p.2‖ ≤ p.2.re := by
  rcases hp.1 with hd | hs
  · exact absurd hd.2 (not_lt.2 h)
  · obtain ⟨-, hre, -, him⟩ := hs
    have hn : ‖p.2‖ ^ 2 = p.2.re * p.2.re + p.2.im * p.2.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have him' : p.2.im * p.2.im < (11 / 5) ^ 2 := by
      rw [← sq, ← sq_abs]
      exact pow_lt_pow_left₀ him (abs_nonneg _) (by norm_num)
    exact rigid_of_le_re_of_abs_im_le (by nlinarith) him.le

/-- The real part of the unrolling on the domain of a leaf lies between `0` and `7/2`. -/
theorem unroll_re_mem_of_mem_leafDomain {p : ℝ × ℂ} (hp : p ∈ leafDomain) :
    0 < (unroll p.2).re ∧ (unroll p.2).re < 7 / 2 := by
  refine ⟨by linarith [half_norm_le_unroll_re p.2, hp.2], ?_⟩
  rcases lt_or_ge ‖p.2‖ 3 with h3 | h3
  · linarith [unroll_re_le p.2]
  · rw [unroll_of_rigid (rigid_of_mem_leafDomain hp h3)]
    rcases hp.1 with hd | hs
    · exact absurd hd.2 (not_lt.2 h3)
    · exact hs.2.2.1

/-- The box on which the charts at the two ends of an edge overlap lies in the sector
`Re ζ ≥ (11/20) |ζ|`, and so does its image under the half turn of the band. -/
theorem rigid_of_mem_stdOverlap {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    11 / 20 * ‖q.2‖ ≤ q.2.re ∧ 11 / 20 * ‖(stdFlip false q).2‖ ≤ (stdFlip false q).2.re := by
  obtain ⟨-, h1, h2, h3⟩ := hq
  refine ⟨rigid_of_le_re_of_abs_im_le h1.le h3.le, rigid_of_le_re_of_abs_im_le ?_ ?_⟩
  · simp only [stdFlip, Bool.false_eq_true, if_false, Complex.sub_re]
    norm_num
    linarith
  · simp only [stdFlip, Bool.false_eq_true, if_false, Complex.sub_im]
    norm_num
    exact h3.le

/-! ### Congruences between points of the charts -/

/-- An integer multiple of `c` which is smaller than `c` in absolute value vanishes. -/
theorem eq_zero_of_abs_mul_lt {c : ℝ} {m : ℤ} (h : |c * m| < c) : m = 0 := by
  by_contra hm
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hc : 0 < c := lt_of_le_of_lt (abs_nonneg _) h
  rw [abs_mul, abs_of_pos hc] at h
  nlinarith

/-- The horizontal period `14π√3` of the lattice is greater than `20`. -/
theorem lt_period_re : (20 : ℝ) < 14 * Real.pi * Real.sqrt 3 := by
  have h3 : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.2 (by norm_num)
  nlinarith [Real.two_le_pi]

/-- The direction of a slot has modulus `1`. -/
theorem norm_slotDir_eq_one (k : Fin 3) : ‖slotDir k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The conjugate of the direction of a slot is its inverse. -/
theorem conj_slotDir_mul_self_eq_one (k : Fin 3) : (starRingEnd ℂ) (slotDir k) * slotDir k = 1 := by
  rw [Complex.conj_mul', norm_slotDir_eq_one]
  norm_num

/-- A point of the box around the standard band is at distance less than `9/2` from the axis. -/
theorem norm_snd_lt_of_mem_stdStrip {q : ℝ × ℂ} (hq : q ∈ stdStrip) : ‖q.2‖ < 9 / 2 := by
  obtain ⟨-, h1, h2, h3⟩ := hq
  have hn : ‖q.2‖ ^ 2 = q.2.re * q.2.re + q.2.im * q.2.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have him : q.2.im * q.2.im < (11 / 5) ^ 2 := by
    rw [← sq, ← sq_abs]
    exact pow_lt_pow_left₀ h3 (abs_nonneg _) (by norm_num)
  by_contra hlt
  nlinarith [norm_nonneg q.2]

/-- A point of the domain of the node has height less than `1` in absolute value and is at
distance less than `9/2` from the axis. -/
theorem bound_of_mem_nodeDomain {p : ℝ × ℂ} (hp : p ∈ nodeDomain) :
    |p.1| < 1 ∧ ‖p.2‖ < 9 / 2 := by
  rcases hp with hd | hs
  · exact ⟨hd.1, by linarith [hd.2]⟩
  · obtain ⟨k, q, hq, rfl⟩ := Set.mem_iUnion.1 hs
    refine ⟨hq.1, ?_⟩
    rw [slotRot, norm_mul, norm_slotDir_eq_one, one_mul]
    exact norm_snd_lt_of_mem_stdStrip hq

/-- A point of the domain of a leaf has height less than `1` in absolute value and is at
distance less than `9/2` from the axis. -/
theorem bound_of_mem_leafDomain {p : ℝ × ℂ} (hp : p ∈ leafDomain) :
    |p.1| < 1 ∧ ‖p.2‖ < 9 / 2 := by
  rcases hp.1 with hd | hs
  · exact ⟨hd.1, by linarith [hd.2]⟩
  · exact ⟨hs.1, norm_snd_lt_of_mem_stdStrip hs⟩

/-- Two points which differ by a lattice vector, whose heights differ by less than `16` and
whose planar components differ by less than `28π`, are equal. -/
theorem eq_of_eq_add_period_of_lt {p p' : ℝ × ℂ} {a b n : ℤ} (h : p' = p + period a b n)
    (h1 : |p'.1 - p.1| < 16) (h2 : ‖p'.2 - p.2‖ < 28 * Real.pi) : p = p' :=
  eq_of_toTorus_eq (toTorus_eq_toTorus_iff.2 ⟨a, b, n, h⟩) h1 h2

/-- Two points of the domain of the node which differ by a lattice vector are equal. -/
theorem eq_of_nodeDomain_of_eq_add_period {p p' : ℝ × ℂ} (hp : p ∈ nodeDomain)
    (hp' : p' ∈ nodeDomain) {a b n : ℤ} (h : p' = p + period a b n) : p = p' := by
  obtain ⟨h1, h2⟩ := bound_of_mem_nodeDomain hp
  obtain ⟨h1', h2'⟩ := bound_of_mem_nodeDomain hp'
  refine eq_of_eq_add_period_of_lt h ?_ ?_
  · have := abs_sub p'.1 p.1
    linarith
  · have := norm_sub_le p'.2 p.2
    linarith [Real.two_le_pi]

/-- Two points of the punctured plane whose unrollings differ by an integer multiple of the
period `28πi`, the first with `Re (unroll ζ) ≤ 7/2`, are equal. -/
theorem eq_of_unroll_eq_add_of_re {ζ ζ' : ℂ} (hζ : ζ ≠ 0) (hX : (unroll ζ).re ≤ 7 / 2) {w : ℂ}
    {m : ℤ} (hw0 : w.re = 0) (hw : w.im = m * (28 * Real.pi)) (h : unroll ζ' = unroll ζ + w) :
    ζ' = ζ := by
  refine eq_of_unroll_eq_add hζ hX (n := m) ?_
  rw [h]
  congr 1
  apply Complex.ext <;> simp [hw0, hw]

/-- Each leaf map is injective modulo the lattice on the domain of a leaf. -/
theorem eq_of_leaf_eq_add_period (k : Fin 3) {p p' : ℝ × ℂ} (hp : p ∈ leafDomain)
    (hp' : p' ∈ leafDomain) {a b n : ℤ}
    (h : torusYModel (Sum.inl k) p' = torusYModel (Sum.inl k) p + period a b n) : p = p' := by
  obtain ⟨hh, hr⟩ := bound_of_mem_leafDomain hp
  obtain ⟨hh', hr'⟩ := bound_of_mem_leafDomain hp'
  have hζ : p.2 ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) hp.2)
  obtain ⟨hX0, hX⟩ := unroll_re_mem_of_mem_leafDomain hp
  obtain ⟨hX0', hX'⟩ := unroll_re_mem_of_mem_leafDomain hp'
  have hheight : p'.2 = p.2 → p'.1 = p.1 + 16 * a → p = p' := by
    intro h2 h1
    have ha : a = 0 := eq_zero_of_abs_mul_lt (c := 16) (by
      rw [show (16 : ℝ) * a = p'.1 - p.1 by linarith]
      have := abs_sub p'.1 p.1
      linarith)
    rw [ha] at h1
    exact Prod.ext (by simpa using h1.symm) h2.symm
  fin_cases k
  · -- the leaf at slot `0`
    have h' : leafP p' = leafP p + period a b n := h
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    simp only [leafP, Prod.fst_add, Prod.snd_add, period_fst] at h1 h2
    have h2r := congrArg Complex.re h2
    simp only [Complex.sub_re, Complex.add_re, period_snd_re] at h2r
    have hn : n = 0 := eq_zero_of_abs_mul_lt (c := 14 * Real.pi * Real.sqrt 3) (by
      rw [show 14 * Real.pi * Real.sqrt 3 * n = (unroll p.2).re - (unroll p'.2).re by linarith]
      rw [abs_lt]
      constructor <;> linarith [lt_period_re])
    subst hn
    have hζζ : p'.2 = p.2 := by
      refine eq_of_unroll_eq_add_of_re hζ hX.le (w := -(period a b 0).2) (m := -b) ?_ ?_ ?_
      · simp [period_snd_re]
      · simp only [Complex.neg_im, period_snd_im]
        push_cast
        ring
      · linear_combination (-1 : ℂ) * h2
    rw [hζζ] at h1
    exact hheight hζζ (by linarith)
  · -- the leaf at slot `1`
    have h' : leafV p' = leafV p + period a b n := h
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    simp only [leafV, Prod.fst_add, Prod.snd_add, period_fst] at h1 h2
    have hP : (period a b n).2 = slotDir 1 * (p.2 - p'.2) := by
      linear_combination (-1 : ℂ) * h2
    have hbn : b = 0 ∧ n = 0 := by
      refine eq_zero_of_norm_period_snd_lt (a := a) ?_
      rw [hP, norm_mul, norm_slotDir_eq_one, one_mul]
      have := norm_sub_le p.2 p'.2
      linarith [Real.two_le_pi]
    have hζζ : p'.2 = p.2 := by
      rw [hbn.1, hbn.2] at hP
      have h0 : slotDir 1 * (p.2 - p'.2) = 0 := by
        rw [← hP]
        simp [period]
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact absurd h0 (slotDir_ne_zero 1)
      · exact (sub_eq_zero.1 h0).symm
    rw [hζζ] at h1
    exact hheight hζζ (by linarith)
  · -- the leaf at slot `2`
    have h' : leafS p' = leafS p + period a b n := h
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    simp only [leafS, Prod.fst_add, Prod.snd_add, period_fst] at h1 h2
    have hs := conj_slotDir_mul_self_eq_one 2
    have h3 : 26 / 5 - unroll p'.2 =
        26 / 5 - unroll p.2 + (starRingEnd ℂ) (slotDir 2) * (period a b n).2 := by
      linear_combination (starRingEnd ℂ) (slotDir 2) * h2 -
        ((26 / 5 - unroll p'.2) - (26 / 5 - unroll p.2)) * hs
    have h3r := congrArg Complex.re h3
    simp only [Complex.sub_re, Complex.add_re, conj_slotDir_mul_period_snd_re,
      Matrix.cons_val] at h3r
    have hb : b = 0 := eq_zero_of_abs_mul_lt (c := 14 * Real.pi * Real.sqrt 3) (by
      rw [show 14 * Real.pi * Real.sqrt 3 * b = (unroll p'.2).re - (unroll p.2).re by linarith]
      rw [abs_lt]
      constructor <;> linarith [lt_period_re])
    subst hb
    have hw : (starRingEnd ℂ) (slotDir 2) * (period a 0 n).2 =
        ((n * (28 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      simp only [period]
      push_cast
      linear_combination (n * (28 * Real.pi * Complex.I) : ℂ) * hs
    have hζζ : p'.2 = p.2 := by
      refine eq_of_unroll_eq_add_of_re hζ hX.le
        (w := -((starRingEnd ℂ) (slotDir 2) * (period a 0 n).2)) (m := -n) ?_ ?_ ?_
      · rw [hw]
        simp
      · rw [hw]
        simp
      · linear_combination (-1 : ℂ) * h3
    exact hheight hζζ (by linarith)

/-- **Where the strips of the leaves at the slots `0` and `2` cross, the former is lowered**:
if the planar components of a point of the leaf at slot `0` and of a point of the leaf at slot
`2` agree modulo the lattice, the dip of the first is `1`. -/
theorem dip_eq_one_of_leafS_eq_leafP {p p' : ℝ × ℂ} (hp : p ∈ leafDomain)
    (hp' : p' ∈ leafDomain) {a b n : ℤ}
    (h : (leafS p').2 = (leafP p).2 + (period a b n).2) : dip p.2 = 1 := by
  obtain ⟨-, hr⟩ := bound_of_mem_leafDomain hp
  obtain ⟨hX0, hX⟩ := unroll_re_mem_of_mem_leafDomain hp
  obtain ⟨hX0', hX'⟩ := unroll_re_mem_of_mem_leafDomain hp'
  have h2 := h
  simp only [leafS, leafP] at h2
  have hs := conj_slotDir_mul_self_eq_one 2
  have h3 : 26 / 5 - unroll p'.2 = (starRingEnd ℂ) (slotDir 2) * (26 / 5 - unroll p.2) +
      (starRingEnd ℂ) (slotDir 2) * (period a b n).2 := by
    linear_combination (starRingEnd ℂ) (slotDir 2) * h2 - (26 / 5 - unroll p'.2) * hs
  have hre : ∀ z : ℂ, (26 / 5 - z).re = 26 / 5 - z.re := fun z => by simp
  have him : ∀ z : ℂ, (26 / 5 - z).im = -z.im := fun z => by simp
  have h3r := congrArg Complex.re h3
  rw [Complex.add_re, conj_slotDir_mul_period_snd_re, Complex.mul_re, hre, hre, him,
    Complex.conj_re, Complex.conj_im, slotDir_two] at h3r
  simp only [Matrix.cons_val] at h3r
  have ht3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have ht0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have ht1 : 17 / 10 < Real.sqrt 3 := by nlinarith
  have ht2 : Real.sqrt 3 < 7 / 4 := by nlinarith
  have hY := abs_le.1 (abs_unroll_im_le_pi (ζ := p.2) (by linarith))
  have hYu := mul_le_mul_of_nonneg_left hY.2 (by positivity : 0 ≤ Real.sqrt 3 / 2)
  have hYl := mul_le_mul_of_nonneg_left hY.1 (by positivity : 0 ≤ Real.sqrt 3 / 2)
  -- the lattice vector has no component along the strip of the leaf at slot `2`
  have hb : b = 0 := eq_zero_of_abs_mul_lt (c := 14 * Real.pi * Real.sqrt 3) (by
    rw [show 14 * Real.pi * Real.sqrt 3 * b = -(26 / 5 - (unroll p'.2).re) -
      (26 / 5 - (unroll p.2).re) / 2 + Real.sqrt 3 / 2 * (unroll p.2).im by linarith, abs_lt]
    constructor <;> nlinarith [Real.two_le_pi, mul_pos Real.pi_pos ht0])
  rw [hb] at h3r
  simp only [Int.cast_zero, neg_zero, mul_zero, add_zero] at h3r
  -- so the first point is unrolled far from the axis of its strip, and is lowered
  rcases lt_or_ge ‖p.2‖ 3 with hlt | hge
  · refine dip_of_le_abs_turn ?_
    by_contra hturn
    have hadd := abs_unroll_im_add_lt hlt (not_le.1 hturn)
    have hdiv : (unroll p.2).re / Real.sqrt 3 = (unroll p.2).re * Real.sqrt 3 / 3 := by
      rw [div_eq_iff ht0.ne']
      linear_combination (-((unroll p.2).re / 3)) * ht3
    rw [hdiv] at hadd
    have hle := le_abs_self (unroll p.2).im
    nlinarith
  · exfalso
    have hrig := rigid_of_mem_leafDomain hp hge
    rw [unroll_of_rigid hrig] at h3r
    rcases hp.1 with hd | hs
    · exact absurd hd.2 (not_lt.2 hge)
    · have him2 := (abs_lt.1 hs.2.2.2).2
      have hre2 := hs.2.2.1
      nlinarith

/-- The images of the leaves at the slots `0` and `2` are disjoint modulo the lattice: where
their strips cross, the leaf at slot `0` is lowered by `3`. -/
theorem leafS_ne_leafP_add_period {p p' : ℝ × ℂ} (hp : p ∈ leafDomain) (hp' : p' ∈ leafDomain)
    (a b n : ℤ) : leafS p' ≠ leafP p + period a b n := by
  intro h
  obtain ⟨hh, -⟩ := bound_of_mem_leafDomain hp
  obtain ⟨hh', -⟩ := bound_of_mem_leafDomain hp'
  have h1 := congrArg Prod.fst h
  simp only [leafS, leafP, Prod.fst_add, period_fst] at h1
  rw [dip_eq_one_of_leafS_eq_leafP hp hp' (congrArg Prod.snd h)] at h1
  have ha : (16 : ℝ) * a = p'.1 - p.1 + 3 := by linarith
  have h1' := abs_lt.1 hh
  have h2' := abs_lt.1 hh'
  rcases le_or_gt a 0 with ha0 | ha0
  · have : (a : ℝ) ≤ 0 := by exact_mod_cast ha0
    linarith
  · have : (1 : ℝ) ≤ a := by exact_mod_cast ha0
    linarith

/-- The direction of the second slot. -/
theorem slotDir_one : slotDir 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  simpa using slotDir_eq_cases 1

/-- The real part of the planar component `s · (26/5 - ζ)` of a flat leaf at a slot `s ≠ 1`,
over the domain of a leaf, lies between `-71/10` and `17/10`. -/
theorem re_rot_sub_mem {p : ℝ × ℂ} (hp : p ∈ leafDomain) {s : ℂ}
    (hs : s = ⟨-1 / 2, Real.sqrt 3 / 2⟩ ∨ s = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩) :
    -(71 / 10) < (s * (26 / 5 - p.2)).re ∧ (s * (26 / 5 - p.2)).re < 17 / 10 := by
  have ht3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have ht0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have ht2 : Real.sqrt 3 < 7 / 4 := by nlinarith
  have hre : (26 / 5 - p.2).re = 26 / 5 - p.2.re := by simp
  have him : (26 / 5 - p.2).im = -p.2.im := by simp
  have hn : ‖p.2‖ ^ 2 = p.2.re * p.2.re + p.2.im * p.2.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hr := (bound_of_mem_leafDomain hp).2
  have hn0 := norm_nonneg p.2
  rcases hs with rfl | rfl
  · rw [Complex.mul_re, hre, him]
    have hcs := abs_le_of_sq_le_sq' (a := p.2.re / 2 + Real.sqrt 3 / 2 * p.2.im) (b := ‖p.2‖)
      (by nlinarith [sq_nonneg (Real.sqrt 3 / 2 * p.2.re - p.2.im / 2)]) hn0
    refine ⟨by linarith [hcs.1], ?_⟩
    rcases hp.1 with hd | hb
    · linarith [hcs.2, hd.2]
    · obtain ⟨-, h1, h2, h3⟩ := hb
      have h3' := abs_lt.1 h3
      nlinarith
  · rw [Complex.mul_re, hre, him]
    have hcs := abs_le_of_sq_le_sq' (a := p.2.re / 2 - Real.sqrt 3 / 2 * p.2.im) (b := ‖p.2‖)
      (by nlinarith [sq_nonneg (Real.sqrt 3 / 2 * p.2.re + p.2.im / 2)]) hn0
    refine ⟨by linarith [hcs.1], ?_⟩
    rcases hp.1 with hd | hb
    · linarith [hcs.2, hd.2]
    · obtain ⟨-, h1, h2, h3⟩ := hb
      have h3' := abs_lt.1 h3
      nlinarith

/-- The images of the leaves at the slots `0` and `1` are disjoint modulo the lattice: the flat
leaf at slot `1` stays off the strip of the leaf at slot `0`. -/
theorem leafV_ne_leafP_add_period {p p' : ℝ × ℂ} (hp : p ∈ leafDomain) (hp' : p' ∈ leafDomain)
    (a b n : ℤ) : leafV p' ≠ leafP p + period a b n := by
  intro h
  obtain ⟨hX0, hX⟩ := unroll_re_mem_of_mem_leafDomain hp
  have h2 := congrArg Prod.snd h
  simp only [leafV, leafP, Prod.snd_add] at h2
  have hre : (26 / 5 - unroll p.2).re = 26 / 5 - (unroll p.2).re := by simp
  have h2r := congrArg Complex.re h2
  rw [Complex.add_re, period_snd_re, hre] at h2r
  obtain ⟨hl, hu⟩ := re_rot_sub_mem hp' (Or.inl slotDir_one)
  have hn : n = 0 := eq_zero_of_abs_mul_lt (c := 14 * Real.pi * Real.sqrt 3) (by
    rw [show 14 * Real.pi * Real.sqrt 3 * n =
      (slotDir 1 * (26 / 5 - p'.2)).re - (26 / 5 - (unroll p.2).re) by linarith, abs_lt]
    constructor <;> linarith [lt_period_re])
  rw [hn] at h2r
  simp only [Int.cast_zero, mul_zero, add_zero] at h2r
  linarith

/-- The images of the leaves at the slots `1` and `2` are disjoint modulo the lattice: the flat
leaf at slot `1` stays off the strip of the leaf at slot `2`. -/
theorem leafS_ne_leafV_add_period {p p' : ℝ × ℂ} (hp : p ∈ leafDomain) (hp' : p' ∈ leafDomain)
    (a b n : ℤ) : leafS p' ≠ leafV p + period a b n := by
  intro h
  obtain ⟨hX0', hX'⟩ := unroll_re_mem_of_mem_leafDomain hp'
  have ht3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2 := congrArg Prod.snd h
  simp only [leafS, leafV, Prod.snd_add] at h2
  have hs := conj_slotDir_mul_self_eq_one 2
  have hrot : (starRingEnd ℂ) (slotDir 2) * slotDir 1 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
    rw [slotDir_two, slotDir_one]
    apply Complex.ext
    · simp
      nlinarith
    · simp
      ring
  have h3 : 26 / 5 - unroll p'.2 = (⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ) * (26 / 5 - p.2) +
      (starRingEnd ℂ) (slotDir 2) * (period a b n).2 := by
    rw [← hrot]
    linear_combination (starRingEnd ℂ) (slotDir 2) * h2 - (26 / 5 - unroll p'.2) * hs
  have hre : (26 / 5 - unroll p'.2).re = 26 / 5 - (unroll p'.2).re := by simp
  have h3r := congrArg Complex.re h3
  rw [Complex.add_re, conj_slotDir_mul_period_snd_re, hre] at h3r
  simp only [Matrix.cons_val] at h3r
  obtain ⟨hl, hu⟩ := re_rot_sub_mem hp (Or.inr rfl)
  have hb : b = 0 := eq_zero_of_abs_mul_lt (c := 14 * Real.pi * Real.sqrt 3) (by
    rw [show 14 * Real.pi * Real.sqrt 3 * b =
      ((⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ) * (26 / 5 - p.2)).re -
        (26 / 5 - (unroll p'.2).re) by linarith, abs_lt]
    constructor <;> linarith [lt_period_re])
  rw [hb] at h3r
  simp only [Int.cast_zero, neg_zero, mul_zero, add_zero] at h3r
  linarith

/-- The images of two different leaves are disjoint modulo the lattice. -/
theorem leaf_ne_leaf_add_period {k j : Fin 3} (hkj : k ≠ j) {p p' : ℝ × ℂ} (hp : p ∈ leafDomain)
    (hp' : p' ∈ leafDomain) (a b n : ℤ) :
    torusYModel (Sum.inl j) p' ≠ torusYModel (Sum.inl k) p + period a b n := by
  intro h
  have hsymm : torusYModel (Sum.inl k) p =
      torusYModel (Sum.inl j) p' + period (-a) (-b) (-n) := by
    rw [period_neg, h]
    abel
  fin_cases k <;> fin_cases j
  · exact hkj rfl
  · exact leafV_ne_leafP_add_period hp hp' a b n h
  · exact leafS_ne_leafP_add_period hp hp' a b n h
  · exact leafV_ne_leafP_add_period hp' hp _ _ _ hsymm
  · exact hkj rfl
  · exact leafS_ne_leafV_add_period hp hp' a b n h
  · exact leafS_ne_leafP_add_period hp' hp _ _ _ hsymm
  · exact leafS_ne_leafV_add_period hp' hp _ _ _ hsymm
  · exact hkj rfl

/-- A point with real part greater than `11/5`, rotated by a third of a turn in either sense,
leaves the box `0 < Re`, `|Im| < 11/5`. -/
theorem lt_abs_im_of_rot {g s : ℂ} (hu : 11 / 5 < g.re)
    (hs : s = ⟨-1 / 2, Real.sqrt 3 / 2⟩ * g ∨ s = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ * g)
    (hx : 0 < s.re) : 11 / 5 < |s.im| := by
  have ht3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have ht0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have ht2 : Real.sqrt 3 < 2 := by nlinarith
  rcases hs with rfl | rfl
  · simp only [Complex.mul_re, Complex.mul_im] at hx ⊢
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    nlinarith
  · simp only [Complex.mul_re, Complex.mul_im] at hx ⊢
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    nlinarith

/-- If the rotation to the slot `k` of a point `g` with real part greater than `11/5` lies in
the footprint of the node, then `g` lies in the disc of radius `3` or in the box of the band. -/
theorem of_slotDir_mul_mem_nodeDomain {k : Fin 3} {x : ℝ} {g : ℂ} (hg : 11 / 5 < g.re)
    (hp : (x, slotDir k * g) ∈ nodeDomain) : ‖g‖ < 3 ∨ g.re < 7 / 2 ∧ |g.im| < 11 / 5 := by
  rcases hp with hd | hs
  · left
    have := hd.2
    rwa [norm_mul, norm_slotDir_eq_one, one_mul] at this
  · obtain ⟨m, q, hq, hqe⟩ := Set.mem_iUnion.1 hs
    have hq2 : slotDir m * q.2 = slotDir k * g := congrArg Prod.snd hqe
    by_cases hmk : m = k
    · subst hmk
      have : q.2 = g := mul_left_cancel₀ (slotDir_ne_zero m) hq2
      rw [← this]
      exact Or.inr ⟨hq.2.2.1, hq.2.2.2⟩
    · exfalso
      have hrot : q.2 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ * g ∨
          q.2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ * g := by
        rcases slotDir_eq_mul_of_ne hmk with e | e
        · left
          rw [e, mul_assoc] at hq2
          exact mul_left_cancel₀ (slotDir_ne_zero m) hq2
        · right
          rw [e, mul_assoc] at hq2
          exact mul_left_cancel₀ (slotDir_ne_zero m) hq2
      exact absurd hq.2.2.2 (not_lt.2 (lt_abs_im_of_rot hg hrot hq.2.1).le)

/-- A point of a leaf whose image is congruent modulo the lattice to a point of the domain of the
node lies in the sector `Re ζ ≥ (11/20) |ζ|`, and its image is that point. -/
theorem rigid_of_leaf_eq_node_add_period (k : Fin 3) {p p' : ℝ × ℂ} (hp : p ∈ nodeDomain)
    (hp' : p' ∈ leafDomain) {a b n : ℤ} (h : torusYModel (Sum.inl k) p' = p + period a b n) :
    11 / 20 * ‖p'.2‖ ≤ p'.2.re ∧ torusYModel (Sum.inl k) p' = p := by
  obtain ⟨hh, hr⟩ := bound_of_mem_nodeDomain hp
  obtain ⟨hh', hr'⟩ := bound_of_mem_leafDomain hp'
  by_cases hrig : 11 / 20 * ‖p'.2‖ ≤ p'.2.re
  · -- in the sector the leaf is flat, and everything is smaller than the periods
    refine ⟨hrig, (eq_of_eq_add_period_of_lt h ?_ ?_).symm⟩
    · rw [torusYModel_inl_of_rigid k hrig]
      have := abs_sub p'.1 p.1
      simp only [slotRot, stdFlip, Bool.false_eq_true, if_false]
      linarith
    · rw [torusYModel_inl_of_rigid k hrig]
      simp only [slotRot, stdFlip, Bool.false_eq_true, if_false]
      have h1 := norm_sub_le (slotDir k * (26 / 5 - p'.2)) p.2
      have h2 := norm_sub_le (26 / 5 : ℂ) p'.2
      rw [norm_mul, norm_slotDir_eq_one, one_mul] at h1
      have h3 : ‖(26 / 5 : ℂ)‖ = 26 / 5 := by
        rw [show (26 / 5 : ℂ) = ((26 / 5 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
        norm_num
      linarith [Real.two_le_pi]
  · -- outside the sector the leaf has left the footprint of the node
    exfalso
    rw [not_le] at hrig
    have h3 : ‖p'.2‖ < 3 := by
      by_contra h3
      exact absurd (rigid_of_mem_leafDomain hp' (not_lt.1 h3)) (not_le.2 hrig)
    have hζ' : p'.2 ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) hp'.2)
    have h265 : ‖(26 / 5 : ℂ)‖ = 26 / 5 := by
      rw [show (26 / 5 : ℂ) = ((26 / 5 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
      norm_num
    -- the planar component of the leaf map is the rotation to the slot `k` of a point `g`
    obtain ⟨g, hg, hgre, hgnorm, hgnot⟩ : ∃ g : ℂ,
        (torusYModel (Sum.inl k) p').2 = slotDir k * g ∧ 11 / 5 < g.re ∧
          ‖g‖ ≤ 26 / 5 + 3 + 14 * Real.pi ∧ ¬(‖g‖ < 3 ∨ g.re < 7 / 2 ∧ |g.im| < 11 / 5) := by
      have hunroll : ∃ g : ℂ, g = 26 / 5 - unroll p'.2 ∧ 11 / 5 < g.re ∧
          ‖g‖ ≤ 26 / 5 + 3 + 14 * Real.pi ∧ ¬(‖g‖ < 3 ∨ g.re < 7 / 2 ∧ |g.im| < 11 / 5) := by
        have hX := unroll_re_le p'.2
        have hX0 := (unroll_re_mem_of_mem_leafDomain hp').1
        have hY := abs_unroll_im_le_pi (ζ := p'.2) (by linarith)
        have hre : (26 / 5 - unroll p'.2).re = 26 / 5 - (unroll p'.2).re := by simp
        have him : (26 / 5 - unroll p'.2).im = -(unroll p'.2).im := by simp
        refine ⟨_, rfl, by rw [hre]; linarith, ?_, ?_⟩
        · have h1 := norm_sub_le (26 / 5 : ℂ) (unroll p'.2)
          have h2 := Complex.norm_le_abs_re_add_abs_im (unroll p'.2)
          rw [abs_of_pos hX0] at h2
          linarith
        · have key : (26 / 5 - unroll p'.2).re < 7 / 2 → 11 / 5 ≤ |(26 / 5 - unroll p'.2).im| := by
            intro hlt
            rw [him, abs_neg]
            exact le_abs_unroll_im_of_not_rigid hζ' h3 hrig (by rw [hre] at hlt; linarith)
          rintro (hd | ⟨hs1, hs2⟩)
          · have hre3 : (26 / 5 - unroll p'.2).re < 3 :=
              lt_of_le_of_lt ((le_abs_self _).trans (Complex.abs_re_le_norm _)) hd
            have hk := key (by linarith)
            have hn : ‖26 / 5 - unroll p'.2‖ ^ 2 =
                (26 / 5 - unroll p'.2).re * (26 / 5 - unroll p'.2).re +
                  (26 / 5 - unroll p'.2).im * (26 / 5 - unroll p'.2).im := by
              rw [Complex.sq_norm, Complex.normSq_apply]
            have hi2 : (11 / 5 : ℝ) ^ 2 ≤ (26 / 5 - unroll p'.2).im ^ 2 := by
              rw [← sq_abs ((26 / 5 - unroll p'.2).im)]
              exact pow_le_pow_left₀ (by norm_num) hk 2
            have hr2 : (11 / 5 : ℝ) < (26 / 5 - unroll p'.2).re := by rw [hre]; linarith
            nlinarith [norm_nonneg (26 / 5 - unroll p'.2)]
          · exact absurd hs2 (not_lt.2 (key hs1))
      fin_cases k
      · obtain ⟨g, rfl, h1, h2, h3⟩ := hunroll
        exact ⟨_, by simp [torusYModel, leafP, slotDir], h1, h2, h3⟩
      · have hre : (26 / 5 - p'.2).re = 26 / 5 - p'.2.re := by simp
        have hre' : 71 / 20 < (26 / 5 - p'.2).re := by rw [hre]; linarith
        have hle := (le_abs_self _).trans (Complex.abs_re_le_norm (26 / 5 - p'.2))
        refine ⟨26 / 5 - p'.2, rfl, by linarith, ?_, ?_⟩
        · have h1 := norm_sub_le (26 / 5 : ℂ) p'.2
          linarith [Real.pi_pos]
        · rintro (hd | ⟨hs1, -⟩) <;> linarith
      · obtain ⟨g, rfl, h1, h2, h3⟩ := hunroll
        exact ⟨_, rfl, h1, h2, h3⟩
    -- the lattice vector has no planar component, for its size
    have h2 := congrArg Prod.snd h
    rw [Prod.snd_add, hg] at h2
    have hbn : b = 0 ∧ n = 0 := by
      refine eq_zero_of_norm_period_snd_lt (a := a) ?_
      rw [show (period a b n).2 = slotDir k * g - p.2 by rw [h2]; ring]
      have h1 := norm_sub_le (slotDir k * g) p.2
      rw [norm_mul, norm_slotDir_eq_one, one_mul] at h1
      linarith [Real.two_le_pi]
    rw [hbn.1, hbn.2] at h2
    have hp2 : p.2 = slotDir k * g := by
      rw [h2]
      simp [period]
    exact hgnot (of_slotDir_mul_mem_nodeDomain (x := p.1) hgre (by rw [← hp2]; exact hp))

/-- The chart of the torus is that of the flat Y-clasper at the points of the node, and at the
points of a leaf which lie in the sector `Re ζ ≥ (11/20) |ζ|`. -/
theorem torusYModel_eq_flatYChart {c : Fin 3 ⊕ Fin 0 ⊕ Fin 1} {p : ℝ × ℂ}
    (h : ∀ k, c = Sum.inl k → 11 / 20 * ‖p.2‖ ≤ p.2.re) : torusYModel c p = flatYChart c p := by
  rcases c with k | d | v
  · exact torusYModel_inl_of_rigid k (h k rfl)
  · exact d.elim0
  · rfl

/-- **The charts of the torus identify the same points as the charts of the flat Y-clasper**:
two points of chart domains have images congruent modulo the lattice exactly when the charts of
the flat Y-clasper take the same value at them. -/
theorem torusYModel_congr_iff {c c' : Fin 3 ⊕ Fin 0 ⊕ Fin 1} {p p' : ℝ × ℂ}
    (hp : p ∈ chartDomain c) (hp' : p' ∈ chartDomain c') :
    (∃ a b n : ℤ, torusYModel c' p' = torusYModel c p + period a b n) ↔
      flatYChart c p = flatYChart c' p' := by
  constructor
  · rintro ⟨a, b, n, h⟩
    rcases c with k | d | v
    · rcases c' with j | d' | v'
      · by_cases hkj : k = j
        · subst hkj
          rw [eq_of_leaf_eq_add_period k hp hp' h]
        · exact absurd h (leaf_ne_leaf_add_period hkj hp hp' a b n)
      · exact d'.elim0
      · have h' : torusYModel (Sum.inl k) p = p' + period (-a) (-b) (-n) := by
          have h'' : p' = torusYModel (Sum.inl k) p + period a b n := h
          rw [period_neg, h'']
          abel
        obtain ⟨hr, he⟩ := rigid_of_leaf_eq_node_add_period k hp' hp h'
        exact (torusYModel_inl_of_rigid k hr).symm.trans he
    · exact d.elim0
    · rcases c' with j | d' | v'
      · obtain ⟨hr, he⟩ := rigid_of_leaf_eq_node_add_period j hp hp' h
        exact he.symm.trans (torusYModel_inl_of_rigid j hr)
      · exact d'.elim0
      · exact eq_of_nodeDomain_of_eq_add_period hp hp' h
  · intro h
    refine ⟨0, 0, 0, ?_⟩
    rw [period_zero, add_zero]
    obtain ⟨-, -, -, -, -, -, hatlas, -⟩ :=
      isAtlas_flatY ∅ (fun _ _ _ => by simp) (fun _ _ => by simp)
    rcases (hatlas c c' p p' hp hp').1 h with ⟨rfl, rfl⟩ | ⟨x, y, -, -, rfl, rfl, q, hq, rfl, rfl⟩
    · rfl
    · obtain ⟨hq1, hq2⟩ := rigid_of_mem_stdOverlap hq
      have e1 : torusYModel (endConstituent x) (slotRot (endSlot x) q) =
          flatYChart (endConstituent x) (slotRot (endSlot x) q) := by
        refine torusYModel_eq_flatYChart fun k hk => ?_
        rcases x with k' | d | ⟨v, m⟩
        · simpa [endSlot, slotRot, slotDir] using hq1
        · exact d.elim0
        · simp [endConstituent] at hk
      have e2 : torusYModel (endConstituent y) (slotRot (endSlot y) (stdFlip false q)) =
          flatYChart (endConstituent y) (slotRot (endSlot y) (stdFlip false q)) := by
        refine torusYModel_eq_flatYChart fun k hk => ?_
        rcases y with k' | d | ⟨v, m⟩
        · simpa [endSlot, slotRot, slotDir] using hq2
        · exact d.elim0
        · simp [endConstituent] at hk
      exact e2.trans (h.symm.trans e1.symm)

/-- Two points of chart domains have the same image in the torus exactly when the charts of the
flat Y-clasper take the same value at them. -/
theorem torusYChart_eq_iff {c c' : Fin 3 ⊕ Fin 0 ⊕ Fin 1} {p p' : ℝ × ℂ}
    (hp : p ∈ chartDomain c) (hp' : p' ∈ chartDomain c') :
    torusYChart c p = torusYChart c' p' ↔ flatYChart c p = flatYChart c' p' := by
  rw [torusYChart, torusYChart, toTorus_eq_toTorus_iff]
  exact torusYModel_congr_iff hp hp'

end Clasper.TorusY
