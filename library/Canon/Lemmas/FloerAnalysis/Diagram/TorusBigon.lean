/-
Two curves on the torus of two angles that cross twice and cut it into two bigons and an annulus.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.FloerAnalysis.Diagram.TorusBigon.Basic

/-!
# The torus diagram with two bigons

On the torus of two angles `(x, y)` the circle `x = 0` and the circle `x = sin y` meet at `(0, 0)`
and `(0, π)`, transversally.  They cut the torus into the bigon `0 < x < sin y`, the bigon
`sin y < x < 0` and one further region.  With a basepoint in the further region this is the
standard admissible genus one diagram of `S¹ × S²`: the difference of the two bigons is a periodic
domain.

## Main results

* `FloerAnalysis.TorusBigon.isPeriodicDomain_weight`: the difference of the bigons is periodic.
* `FloerAnalysis.TorusBigon.isAdmissibleDiagram`: the diagram is admissible for the basepoint.
* `FloerAnalysis.TorusBigon.exists_mem_connectedComponentIn`: three points meet every region.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer

namespace FloerAnalysis.TorusBigon

/-- The angle `x` of a point, in `(-π, π]`. -/
noncomputable def angle (q : AngleTorus) : ℝ := (q.1 : ℂ).arg

/-- The height `sin y` of a point. -/
noncomputable def height (q : AngleTorus) : ℝ := (q.2 : ℂ).im

/-- The height of a point is at most one in absolute value. -/
theorem abs_height_le (q : AngleTorus) : |height q| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe _)

/-- A point is on the circle `x = 0` exactly when its angle vanishes. -/
theorem mem_circleSet_lower {q : AngleTorus} :
    q ∈ Manifold3.circleSet lowerCurve ↔ angle q = 0 := by
  rw [Manifold3.mem_circleSet]
  constructor
  · rintro ⟨i, u, rfl⟩
    show ((1 : Circle) : ℂ).arg = 0
    simp
  · intro h
    refine ⟨0, q.2, Prod.ext ?_ rfl⟩
    show (1 : Circle) = q.1
    rw [← Circle.exp_arg q.1, show (q.1 : ℂ).arg = 0 from h, Circle.exp_zero]

/-- A point is on the circle `x = sin y` exactly when its angle is its height. -/
theorem mem_circleSet_upper {q : AngleTorus} :
    q ∈ Manifold3.circleSet upperCurve ↔ angle q = height q := by
  rw [Manifold3.mem_circleSet]
  constructor
  · rintro ⟨i, u, rfl⟩
    show ((Circle.exp (u : ℂ).im : Circle) : ℂ).arg = (u : ℂ).im
    have h := (Complex.abs_im_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u)
    rw [abs_le] at h
    exact Circle.arg_exp (by linarith [Real.pi_gt_three])
        ((h.2.trans (by norm_num)).trans Real.pi_gt_three.le)
  · intro h
    refine ⟨0, q.2, Prod.ext ?_ rfl⟩
    show Circle.exp (height q) = q.1
    rw [← h]
    exact Circle.exp_arg q.1

/-- The multiplicity `1` on the bigon `0 < x < sin y`, `-1` on the bigon `sin y < x < 0` and `0`
on the further region. -/
noncomputable def weight (q : AngleTorus) : ℤ :=
  (if 0 < angle q then 1 else 0) - (if height q < angle q then 1 else 0)

/-- The height depends continuously on the point. -/
theorem continuous_height : Continuous height :=
  Complex.continuous_im.comp (continuous_subtype_val.comp AngleTorus.continuous_snd)

/-- The angle is continuous at the points off `x = π`. -/
theorem continuousAt_angle {q : AngleTorus} (h : (q.1 : ℂ) ∈ Complex.slitPlane) :
    ContinuousAt angle q :=
  ContinuousAt.comp (f := fun q : AngleTorus => (q.1 : ℂ)) (Complex.continuousAt_arg h)
    (continuous_subtype_val.comp AngleTorus.continuous_fst).continuousAt

/-- Where `cos x < 0`, no bigon lies. -/
theorem weight_eq_zero_of_re_neg {q : AngleTorus} (h : (q.1 : ℂ).re < 0) : weight q = 0 := by
  have h1 : ¬ |angle q| ≤ π / 2 := fun h' => (Complex.abs_arg_le_pi_div_two_iff.1 h').not_gt h
  have h2 := abs_le.1 (abs_height_le q)
  have h3 := Real.pi_gt_three
  rw [abs_le] at h1
  unfold weight
  rcases lt_or_ge 0 (angle q) with h4 | h4
  · have h5 : π / 2 < angle q := by
      by_contra hc
      exact h1 ⟨by linarith, not_lt.1 hc⟩
    rw [if_pos h4, if_pos (by linarith), sub_self]
  · have h5 : angle q < -(π / 2) := by
      by_contra hc
      exact h1 ⟨not_lt.1 hc, h4.trans (div_nonneg (le_trans (by norm_num) h3.le) zero_le_two)⟩
    rw [if_neg (by linarith), if_neg (by linarith), sub_self]

/-- Off the two circles the multiplicity is locally constant. -/
theorem eventually_weight_eq {q : AngleTorus}
    (hq : q ∉ Manifold3.circleSet lowerCurve ∪ Manifold3.circleSet upperCurve) :
    ∀ᶠ q' in 𝓝 q, weight q' = weight q := by
  rw [mem_union, not_or, mem_circleSet_lower, mem_circleSet_upper] at hq
  by_cases hre : (q.1 : ℂ).re < 0
  · filter_upwards [((Complex.continuous_re.comp (continuous_subtype_val.comp
      AngleTorus.continuous_fst)).continuousAt).eventually_lt_const hre] with q' hq'
    rw [weight_eq_zero_of_re_neg hre, weight_eq_zero_of_re_neg hq']
  · have hs : (q.1 : ℂ) ∈ Complex.slitPlane := by
      rcases (not_lt.1 hre).lt_or_eq with h | h
      · exact Or.inl h
      · refine Or.inr fun h0 => Circle.coe_ne_zero q.1 (Complex.ext h.symm h0)
    have hA := continuousAt_angle hs
    have hH : ContinuousAt height q := continuous_height.continuousAt
    have e1 : ∀ᶠ q' in 𝓝 q, (0 < angle q' ↔ 0 < angle q) := by
      rcases lt_or_gt_of_ne hq.1 with h | h
      · filter_upwards [hA.eventually_lt_const h] with q' hq'
        exact ⟨fun h' => absurd h' hq'.not_gt, fun h' => absurd h' h.not_gt⟩
      · filter_upwards [hA.eventually_const_lt h] with q' hq'
        exact ⟨fun _ => h, fun _ => hq'⟩
    have e2 : ∀ᶠ q' in 𝓝 q, (height q' < angle q' ↔ height q < angle q) := by
      rcases lt_or_gt_of_ne hq.2 with h | h
      · filter_upwards [hA.eventually_lt hH h] with q' hq'
        exact ⟨fun h' => absurd h' hq'.not_gt, fun h' => absurd h' h.not_gt⟩
      · filter_upwards [hH.eventually_lt hA h] with q' hq'
        exact ⟨fun _ => h, fun _ => hq'⟩
    filter_upwards [e1, e2] with q' h1 h2
    unfold weight
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]

/-- On a component of the complement of the circles the multiplicity is constant. -/
theorem weight_eq_of_mem_connectedComponentIn {x y : AngleTorus}
    (hy : y ∈ connectedComponentIn
      (univ \ (Manifold3.circleSet lowerCurve ∪ Manifold3.circleSet upperCurve)) x) :
    weight y = weight x := by
  refine IsPreconnected.constant (f := weight) isPreconnected_connectedComponentIn ?_ hy
    (mem_connectedComponentIn ?_)
  · intro z hz
    have h := eventually_weight_eq (connectedComponentIn_subset _ _ hz).2
    exact (continuousAt_const.congr (h.mono fun _ h' => h'.symm)).continuousWithinAt
  · by_contra hx
    rw [connectedComponentIn_eq_empty hx] at hy
    exact hy

/-! ### The crossings -/

/-- The basepoint `(π, 0)`, in the further region. -/
noncomputable def basepoint : AngleTorus := AngleTorus.mk (Circle.exp π) 1

/-- The difference of the two bigons is a periodic domain that vanishes at the basepoint. -/
theorem isPeriodicDomain_weight :
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet lowerCurve)
      (Manifold3.circleSet upperCurve) {basepoint} weight := by
  refine ⟨fun x _ y hy => weight_eq_of_mem_connectedComponentIn hy, ?_, ?_⟩
  · rintro _ rfl
    refine weight_eq_zero_of_re_neg ?_
    show ((Circle.exp π : Circle) : ℂ).re < 0
    simp [Circle.coe_exp]
  · intro p hp c hc q hq
    have hp0 : angle p = 0 := mem_circleSet_lower.1 hp.1
    have hU : IsOpen {y : AngleTorus | (y.1 : ℂ) ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp AngleTorus.continuous_fst)
    refine sum_quarter_eq_zero hc (F := fun y => if 0 < angle y then 1 else 0)
      (G := fun y => if height y < angle y then 1 else 0)
      (hU.mem_nhds (show (p.1 : ℂ) ∈ Complex.slitPlane from ?_))
      (fun x _ y hy => weight_eq_of_mem_connectedComponentIn hy) (fun y _ => rfl) ?_ ?_ q hq
    · rw [← Circle.exp_arg p.1, show (p.1 : ℂ).arg = 0 from hp0, Circle.exp_zero]
      simp
    · intro y hy
      have hA := continuousAt_angle hy.1
      rcases lt_or_gt_of_ne (fun h => hy.2 (mem_circleSet_lower.2 h)) with h | h
      · refine ((continuousAt_const (y := (0 : ℤ))).congr ?_).continuousWithinAt
        filter_upwards [hA.eventually_lt_const h] with z hz
        rw [if_neg hz.not_gt]
      · refine ((continuousAt_const (y := (1 : ℤ))).congr ?_).continuousWithinAt
        filter_upwards [hA.eventually_const_lt h] with z hz
        rw [if_pos hz]
    · intro y hy
      have hA := continuousAt_angle hy.1
      have hH : ContinuousAt height y := continuous_height.continuousAt
      rcases lt_or_gt_of_ne (fun h => hy.2 (mem_circleSet_upper.2 h)) with h | h
      · refine ((continuousAt_const (y := (0 : ℤ))).congr ?_).continuousWithinAt
        filter_upwards [hA.eventually_lt hH h] with z hz
        rw [if_neg hz.not_gt]
      · refine ((continuousAt_const (y := (1 : ℤ))).congr ?_).continuousWithinAt
        filter_upwards [hH.eventually_lt hA h] with z hz
        rw [if_pos hz]

/-! ### The curves -/

/-- The lower circle is injective. -/
theorem injective_lowerCurve (i : Fin 1) : Function.Injective (lowerCurve i) :=
  fun _ _ h => congrArg Prod.snd h

/-- The upper circle is injective. -/
theorem injective_upperCurve (i : Fin 1) : Function.Injective (upperCurve i) :=
  fun _ _ h => congrArg Prod.snd h

/-- The lower circle is a smoothly embedded circle. -/
theorem isSmoothEmbedding_lowerCurve (i : Fin 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (lowerCurve i) :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl) (injective_lowerCurve i)
    (AngleTorus.contMDiff_of_eq_proj (c := lowerCurve i)
      (φ := fun θ : ℝ => ((0 + 0 * θ : ℝ) : ℂ) + ((0 + 1 * θ : ℝ) : ℂ) * Complex.I)
      (fun θ => by rw [AngleTorus.proj_ofReal_add]; simp [lowerCurve])
      (AngleTorus.contDiff_affine 0 0 0 1))
    fun s => by
      show HeegaardFloer.velocity (lowerCurve i) s ≠ 0
      rw [velocity_lowerCurve]
      exact Complex.I_ne_zero

/-- The upper circle is a smoothly embedded circle. -/
theorem isSmoothEmbedding_upperCurve (i : Fin 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (upperCurve i) :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl) (injective_upperCurve i)
    (AngleTorus.contMDiff_of_eq_proj (c := upperCurve i)
      (φ := fun θ : ℝ => ((Real.sin θ : ℂ) + (θ : ℂ) * Complex.I))
      (fun θ => by simpa using upperCurve_exp i 0 θ)
      ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).add
        (Complex.ofRealCLM.contDiff.mul contDiff_const)))
    fun s => by
      show HeegaardFloer.velocity (upperCurve i) s ≠ 0
      rw [velocity_upperCurve]
      intro h
      simpa using congrArg Complex.im h

/-! ### The regions -/

/-- A point whose angle differs from `0` and from its height by non-zero numbers less than a full
turn lies off both circles. -/
theorem mk_exp_notMem {x y : ℝ} (h0 : x ≠ 0) (h0' : |x| < 2 * π)
    (h1 : x ≠ Real.sin y) (h1' : |x - Real.sin y| < 2 * π) :
    AngleTorus.mk (Circle.exp x) (Circle.exp y) ∈
      univ \ (Manifold3.circleSet lowerCurve ∪ Manifold3.circleSet upperCurve) := by
  have key : ∀ z : ℝ, Circle.exp x = Circle.exp z → |x - z| < 2 * π → x = z := by
    intro z h hlt
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    have : |(n : ℝ)| < 1 := by
      rw [hn, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
      nlinarith [Real.two_pi_pos]
    have : n = 0 := by exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    subst this
    simpa using hn
  refine ⟨mem_univ _, ?_⟩
  rw [mem_union, not_or, Manifold3.mem_circleSet, Manifold3.mem_circleSet]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, u, hu⟩
    have hu1 : (1 : Circle) = Circle.exp x := congrArg Prod.fst hu
    exact h0 (key 0 (by rw [← hu1, Circle.exp_zero]) (by simpa using h0'))
  · rintro ⟨i, u, hu⟩
    have h2 : u = Circle.exp y := congrArg Prod.snd hu
    subst h2
    have hu1 : Circle.exp ((Circle.exp y : Circle) : ℂ).im = Circle.exp x := congrArg Prod.fst hu
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at hu1
    exact h1 (key _ hu1.symm h1')

/-- The point of the bigon `0 < x < sin y` in the middle. -/
noncomputable def bigonPoint : AngleTorus :=
  AngleTorus.mk (Circle.exp (1 / 2)) (Circle.exp (π / 2))

/-- The point of the bigon `sin y < x < 0` in the middle. -/
noncomputable def bigonPoint' : AngleTorus :=
  AngleTorus.mk (Circle.exp (-(1 / 2))) (Circle.exp (-(π / 2)))

/-- Every point off the circles lies in the region of `basepoint`, `bigonPoint` or `bigonPoint'`,
the one with the same multiplicity. -/
theorem mem_connectedComponentIn {q : AngleTorus}
    (hq : q ∈ univ \ (Manifold3.circleSet lowerCurve ∪ Manifold3.circleSet upperCurve)) :
    q ∈ connectedComponentIn
      (univ \ (Manifold3.circleSet lowerCurve ∪ Manifold3.circleSet upperCurve))
      (if weight q = 0 then basepoint else if weight q = 1 then bigonPoint else bigonPoint') := by
  have hA : angle q ≠ 0 := fun h => hq.2 (Or.inl (mem_circleSet_lower.2 h))
  have hB : angle q ≠ height q := fun h => hq.2 (Or.inr (mem_circleSet_upper.2 h))
  have hS := abs_le.1 (abs_height_le q)
  have hX : -π < angle q ∧ angle q ≤ π := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hq' : q = AngleTorus.mk (Circle.exp (angle q)) (Circle.exp (q.2 : ℂ).arg) :=
    Prod.ext (Circle.exp_arg q.1).symm (Circle.exp_arg q.2).symm
  have hsin : Real.sin (q.2 : ℂ).arg = height q := by
    rw [Complex.sin_arg, Circle.norm_coe, div_one]; rfl
  have hcont : ∀ f : ℝ × ℝ → ℝ, Continuous f →
      Continuous fun a : ℝ × ℝ => AngleTorus.mk (Circle.exp (f a)) (Circle.exp a.2) :=
    fun f hf => AngleTorus.continuous_mk (Circle.exp.continuous.comp hf)
      (Circle.exp.continuous.comp _root_.continuous_snd)
  by_cases h0 : weight q = 0
  · rw [if_pos h0]
    set f : ℝ × ℝ → ℝ := fun a => max 0 (Real.sin a.2) +
      a.1 * (2 * π + min 0 (Real.sin a.2) - max 0 (Real.sin a.2)) with hf
    refine ((((convex_Ioo (0 : ℝ) 1).prod (convex_univ (𝕜 := ℝ) (E := ℝ))).isPreconnected).image _
      (hcont f (by fun_prop)).continuousOn).subset_connectedComponentIn ?_ ?_ ?_
    · refine ⟨(1 / 2, 0), ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩, ?_⟩
      simp only [hf, basepoint, Real.sin_zero, max_self, min_self, Circle.exp_zero]
      congr 2
      ring
    · rintro _ ⟨⟨t, y⟩, ⟨⟨ht0, ht1⟩, -⟩, rfl⟩
      have h1 := Real.neg_one_le_sin y
      have h2 := Real.sin_le_one y
      have h3 := Real.pi_gt_three
      have hgt : max 0 (Real.sin y) < f (t, y) := by
        simp only [hf]
        rcases le_total 0 (Real.sin y) with h | h <;> simp [h] <;> nlinarith
      have hlt : f (t, y) < min 0 (Real.sin y) + 2 * π := by
        simp only [hf]
        rcases le_total 0 (Real.sin y) with h | h <;> simp [h] <;> nlinarith
      have := le_max_left 0 (Real.sin y)
      have := le_max_right 0 (Real.sin y)
      have := min_le_left 0 (Real.sin y)
      have := min_le_right 0 (Real.sin y)
      exact mk_exp_notMem (((le_max_left _ _).trans_lt hgt).ne')
          (abs_lt.2 ⟨by linarith, hlt.trans_le
          (add_le_of_nonpos_of_le (min_le_left _ _) le_rfl)⟩)
          (((le_max_right _ _).trans_lt hgt).ne')
        (abs_lt.2 ⟨by linarith, sub_lt_iff_lt_add'.2 (hlt.trans_le (add_le_add this le_rfl))⟩)
    · set x := if 0 < angle q then angle q else angle q + 2 * π with hx
      have hxq : Circle.exp x = q.1 := by
        rw [hx]
        split_ifs with h
        · exact Circle.exp_arg q.1
        · rw [Circle.exp_add, Circle.exp_two_pi, mul_one]; exact Circle.exp_arg q.1
      have hbd : max 0 (height q) < x ∧ x < min 0 (height q) + 2 * π := by
        have h3 := Real.pi_gt_three
        unfold weight at h0
        rw [hx]
        split_ifs with h
        · rw [if_pos h] at h0
          have h4 : height q < angle q := by
            by_contra hc
            rw [if_neg hc] at h0
            omega
          exact ⟨max_lt h h4, by
            rw [← min_add_add_right]; exact lt_min (by linarith) (by linarith)⟩
        · rw [if_neg h] at h0
          have h4 : ¬ height q < angle q := by
            intro hc
            rw [if_pos hc] at h0
            omega
          have h5 : angle q < height q := lt_of_le_of_ne (not_lt.1 h4) hB
          have h6 : angle q < 0 := lt_of_le_of_ne (not_lt.1 h) hA
          exact ⟨max_lt (by linarith) (by linarith), by
            rw [← min_add_add_right]; exact lt_min (add_lt_add_of_lt_of_le h6 le_rfl)
                (add_lt_add_of_lt_of_le h5 le_rfl)⟩
      have hden : 0 < 2 * π + min 0 (height q) - max 0 (height q) := by linarith
      refine ⟨((x - max 0 (height q)) / (2 * π + min 0 (height q) - max 0 (height q)),
        (q.2 : ℂ).arg), ⟨⟨div_pos (sub_pos.2 hbd.1) hden, (div_lt_one hden).2
            (sub_lt_sub_right (sub_lt_iff_lt_add.1 (sub_lt_iff_lt_add'.2 hbd.2)) _)⟩,
        mem_univ _⟩, ?_⟩
      conv_rhs => rw [hq']
      have hfx : f ((x - max 0 (height q)) / (2 * π + min 0 (height q) - max 0 (height q)),
          (q.2 : ℂ).arg) = x := by
        simp only [hf, hsin]
        rw [div_mul_cancel₀ _ hden.ne']
        exact add_sub_cancel _ _
      show AngleTorus.mk (Circle.exp (f _)) _ = _
      rw [hfx, hxq]
      exact congrArg (fun u => AngleTorus.mk u (Circle.exp (q.2 : ℂ).arg))
        (Circle.exp_arg q.1).symm
  · -- the two bigons, `x = t sin y`
    rw [if_neg h0]
    have hbig : ∀ a b : ℝ, b ≠ 0 → |b| < π → 0 < a → a < 1 →
        AngleTorus.mk (Circle.exp (a * Real.sin b)) (Circle.exp b) ∈
          univ \ (Manifold3.circleSet lowerCurve ∪ Manifold3.circleSet upperCurve) := by
      intro a b hb hb' ha ha'
      have hs : Real.sin b ≠ 0 := by
        rw [abs_lt] at hb'
        rcases lt_or_gt_of_ne hb with h | h
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt h hb'.1).ne
        · exact (Real.sin_pos_of_pos_of_lt_pi h hb'.2).ne'
      have h1 := Real.abs_sin_le_one b
      have h2 := Real.pi_gt_three
      refine mk_exp_notMem (mul_ne_zero ha.ne' hs) ?_ ?_ ?_
      · rw [abs_mul, abs_of_pos ha]; nlinarith [abs_nonneg (Real.sin b)]
      · intro h
        exact ha'.ne (mul_right_cancel₀ hs (h.trans (one_mul _).symm))
      · rw [show a * Real.sin b - Real.sin b = (a - 1) * Real.sin b from by ring, abs_mul]
        have : |a - 1| ≤ 1 := abs_le.2
            ⟨le_sub_iff_add_le.2 (le_trans (by norm_num) ha.le), sub_le_iff_le_add.2
            (le_add_of_le_of_nonneg ha'.le zero_le_one)⟩
        nlinarith [abs_nonneg (Real.sin b), abs_nonneg (a - 1)]
    have hY : -π < (q.2 : ℂ).arg ∧ (q.2 : ℂ).arg ≤ π :=
      ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    by_cases h1 : weight q = 1
    · rw [if_pos h1]
      have hpos : 0 < angle q ∧ angle q < height q := by
        unfold weight at h1
        by_cases ha : 0 < angle q <;> by_cases hb : height q < angle q <;> simp [ha, hb] at h1
        exact ⟨ha, lt_of_le_of_ne (not_lt.1 hb) hB⟩
      have hy : 0 < (q.2 : ℂ).arg ∧ (q.2 : ℂ).arg < π := by
        have hs : 0 < Real.sin (q.2 : ℂ).arg := by rw [hsin]; exact hpos.1.trans_le hpos.2.le
        refine ⟨?_, lt_of_le_of_ne hY.2 fun h => by simp [h] at hs⟩
        by_contra hc
        linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hc) hY.1.le]
      refine (((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (0 : ℝ) π)).isPreconnected.image _
        (hcont (fun a => a.1 * Real.sin a.2) (by fun_prop)).continuousOn
        ).subset_connectedComponentIn ?_ ?_ ?_
      · exact ⟨(1 / 2, π / 2), ⟨⟨by norm_num, by norm_num⟩, by constructor <;> linarith
          [Real.pi_pos]⟩, by simp [bigonPoint]⟩
      · rintro _ ⟨⟨a, b⟩, ⟨⟨ha, ha'⟩, hb, hb'⟩, rfl⟩
        exact hbig a b hb.ne' (by rw [abs_of_pos hb]; exact hb') ha ha'
      · refine ⟨(angle q / height q, (q.2 : ℂ).arg), ⟨⟨div_pos hpos.1 (hpos.1.trans hpos.2),
          (div_lt_one (hpos.1.trans hpos.2)).2 hpos.2⟩, hy⟩, ?_⟩
        conv_rhs => rw [hq']
        simp only [hsin, div_mul_cancel₀ _ (hpos.1.trans hpos.2).ne']
    · rw [if_neg h1]
      have hneg : angle q < 0 ∧ height q < angle q := by
        unfold weight at h0 h1
        by_cases ha : 0 < angle q <;> by_cases hb : height q < angle q <;> simp [ha, hb] at h0 h1
        exact ⟨lt_of_le_of_ne (not_lt.1 ha) hA, hb⟩
      have hy : -π < (q.2 : ℂ).arg ∧ (q.2 : ℂ).arg < 0 := by
        refine ⟨hY.1, ?_⟩
        by_contra hc
        have := Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.1 hc) hY.2
        exact hneg.1.not_ge ((this.trans_eq hsin).trans hneg.2.le)
      refine (((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (-π) 0)).isPreconnected.image _
        (hcont (fun a => a.1 * Real.sin a.2) (by fun_prop)).continuousOn
        ).subset_connectedComponentIn ?_ ?_ ?_
      · exact ⟨(1 / 2, -(π / 2)), ⟨⟨by norm_num, by norm_num⟩, by constructor <;> linarith
          [Real.pi_pos]⟩, by simp [bigonPoint']⟩
      · rintro _ ⟨⟨a, b⟩, ⟨⟨ha, ha'⟩, hb, hb'⟩, rfl⟩
        exact hbig a b hb'.ne (by rw [abs_of_neg hb']; exact neg_lt.2 hb) ha ha'
      · have hh : height q < 0 := hneg.2.trans hneg.1
        refine ⟨(angle q / height q, (q.2 : ℂ).arg), ⟨⟨div_pos_of_neg_of_neg hneg.1 hh,
          (div_lt_one_of_neg hh).2 hneg.2⟩, hy⟩, ?_⟩
        conv_rhs => rw [hq']
        simp only [hsin, div_mul_cancel₀ _ hh.ne]

/-- Three points meet every region. -/
theorem exists_mem_connectedComponentIn {q : AngleTorus}
    (hq : q ∈ univ \ (Manifold3.circleSet lowerCurve ∪ Manifold3.circleSet upperCurve)) :
    ∃ z ∈ ({basepoint, bigonPoint, bigonPoint'} : Set AngleTorus), z ∈ connectedComponentIn
      (univ \ (Manifold3.circleSet lowerCurve ∪ Manifold3.circleSet upperCurve)) q := by
  have h := mem_connectedComponentIn hq
  refine ⟨_, ?_, connectedComponentIn_eq h ▸ _root_.mem_connectedComponentIn ?_⟩
  · split_ifs <;> simp
  · by_contra hc
    rw [connectedComponentIn_eq_empty hc] at h
    exact h

/-- The torus without the lower circle is connected and contains the basepoint. -/
theorem basepoint_mem_compl_lower {q : AngleTorus}
    (hq : q ∉ Manifold3.circleSet lowerCurve) :
    basepoint ∈ connectedComponentIn (Manifold3.circleSet lowerCurve)ᶜ q := by
  have hc : Continuous fun a : ℝ × ℝ => AngleTorus.mk (Circle.exp a.1) (Circle.exp a.2) :=
    AngleTorus.continuous_mk (Circle.exp.continuous.comp _root_.continuous_fst)
      (Circle.exp.continuous.comp _root_.continuous_snd)
  refine (((convex_Ioo (0 : ℝ) (2 * π)).prod (convex_univ (𝕜 := ℝ) (E := ℝ))).isPreconnected.image
    _ hc.continuousOn).subset_connectedComponentIn ?_ ?_ ?_
  · have hA : angle q ≠ 0 := fun h => hq (mem_circleSet_lower.2 h)
    have h1 : -π < angle q ∧ angle q ≤ π := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    rcases lt_or_gt_of_ne hA with h | h
    · refine ⟨(angle q + 2 * π, (q.2 : ℂ).arg), ⟨⟨by linarith [Real.pi_pos], sub_neg.1
        (sub_lt_iff_lt_add.2 (add_lt_add_of_lt_of_le h le_rfl))⟩,
        mem_univ _⟩, ?_⟩
      refine Prod.ext ?_ (Circle.exp_arg q.2)
      show Circle.exp (angle q + 2 * π) = q.1
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
      exact Circle.exp_arg q.1
    · exact ⟨(angle q, (q.2 : ℂ).arg), ⟨⟨h, (lt_add_of_le_of_pos h1.2 (h.trans_le h1.2)).trans_eq
        (two_mul _).symm⟩, mem_univ _⟩,
        Prod.ext (Circle.exp_arg q.1) (Circle.exp_arg q.2)⟩
  · rintro _ ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, -⟩, rfl⟩ hmem
    obtain ⟨i, u, hu⟩ := Manifold3.mem_circleSet.1 hmem
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (congrArg Prod.fst hu).symm
    have hn0 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
    have hn1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h2 : (0 : ℤ) < n := by exact_mod_cast hn0
    have h3 : n < (1 : ℤ) := by exact_mod_cast hn1
    omega
  · exact ⟨(π, 0), ⟨⟨Real.pi_pos, lt_mul_of_one_lt_left Real.pi_pos one_lt_two⟩, mem_univ _⟩,
      by simp [basepoint]⟩

/-- The torus without the upper circle is connected and contains the basepoint. -/
theorem basepoint_mem_compl_upper {q : AngleTorus}
    (hq : q ∉ Manifold3.circleSet upperCurve) :
    basepoint ∈ connectedComponentIn (Manifold3.circleSet upperCurve)ᶜ q := by
  have hc : Continuous fun a : ℝ × ℝ =>
      AngleTorus.mk (Circle.exp (Real.sin a.2 + a.1)) (Circle.exp a.2) :=
    AngleTorus.continuous_mk (Circle.exp.continuous.comp
      ((Real.continuous_sin.comp _root_.continuous_snd).add _root_.continuous_fst))
      (Circle.exp.continuous.comp _root_.continuous_snd)
  refine (((convex_Ioo (0 : ℝ) (2 * π)).prod (convex_univ (𝕜 := ℝ) (E := ℝ))).isPreconnected.image
    _ hc.continuousOn).subset_connectedComponentIn ?_ ?_ ?_
  · have hB : angle q ≠ height q := fun h => hq (mem_circleSet_upper.2 h)
    have h1 : -π < angle q ∧ angle q ≤ π := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have h2 := abs_le.1 (abs_height_le q)
    have hsin : Real.sin (q.2 : ℂ).arg = height q := by
      rw [Complex.sin_arg, Circle.norm_coe, div_one]; rfl
    have h3 := Real.pi_gt_three
    rcases lt_or_gt_of_ne hB with h | h
    · refine ⟨(angle q - height q + 2 * π, (q.2 : ℂ).arg),
        ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, ?_⟩
      refine Prod.ext ?_ (Circle.exp_arg q.2)
      show Circle.exp (Real.sin (q.2 : ℂ).arg + (angle q - height q + 2 * π)) = q.1
      rw [hsin, show height q + (angle q - height q + 2 * π) = angle q + 2 * π by ring,
        Circle.exp_add, Circle.exp_two_pi, mul_one]
      exact Circle.exp_arg q.1
    · refine ⟨(angle q - height q, (q.2 : ℂ).arg), ⟨⟨sub_pos.2 h, by linarith⟩, mem_univ _⟩, ?_⟩
      refine Prod.ext ?_ (Circle.exp_arg q.2)
      show Circle.exp (Real.sin (q.2 : ℂ).arg + (angle q - height q)) = q.1
      rw [hsin, add_sub_cancel]
      exact Circle.exp_arg q.1
  · rintro _ ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, -⟩, rfl⟩ hmem
    obtain ⟨i, u, hu⟩ := Manifold3.mem_circleSet.1 hmem
    have hu2 : u = Circle.exp y := congrArg Prod.snd hu
    subst hu2
    have hu1 : Circle.exp (Real.sin y + x) = Circle.exp (Real.sin y) := by
      have h : Circle.exp ((Circle.exp y : Circle) : ℂ).im = Circle.exp (Real.sin y + x) :=
        congrArg Prod.fst hu
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h
      exact h.symm
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hu1
    have hn0 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
    have hn1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h2 : (0 : ℤ) < n := by exact_mod_cast hn0
    have h3 : n < (1 : ℤ) := by exact_mod_cast hn1
    omega
  · exact ⟨(π, 0), ⟨⟨Real.pi_pos, lt_mul_of_one_lt_left Real.pi_pos one_lt_two⟩, mem_univ _⟩,
      by simp [basepoint]⟩

/-! ### Admissibility -/

/-- The coordinates `(4 (x - sin y), 4 x)` near the crossing `(0, 0)`, a crossing chart. -/
noncomputable def crossingChart : OpenPartialHomeomorph ↥(univ : Set AngleTorus) ℂ where
  toFun q := ⟨4 * (angle q.1 - height q.1), 4 * angle q.1⟩
  invFun z := ⟨AngleTorus.mk (Circle.exp (z.im / 4))
    (Circle.exp (Real.arcsin ((z.im - z.re) / 4))), mem_univ _⟩
  source := {q | (q.1.1 : ℂ) ∈ Complex.slitPlane ∧ 0 < (q.1.2 : ℂ).re ∧
    ‖(⟨4 * (angle q.1 - height q.1), 4 * angle q.1⟩ : ℂ)‖ < 1}
  target := Metric.ball 0 1
  map_source' q hq := mem_ball_zero_iff.2 hq.2.2
  map_target' z hz := by
    rw [mem_ball_zero_iff] at hz
    have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz.le)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz.le)
    have h3 := Real.pi_gt_three
    have ha : ((Circle.exp (z.im / 4) : Circle) : ℂ).arg = z.im / 4 :=
      Circle.arg_exp (by linarith) (by linarith)
    have hb : Real.sin (Real.arcsin ((z.im - z.re) / 4)) = (z.im - z.re) / 4 :=
      Real.sin_arcsin (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · show ((Circle.exp (z.im / 4) : Circle) : ℂ) ∈ Complex.slitPlane
      rw [Complex.mem_slitPlane_iff_arg, ha]
      exact ⟨by linarith, Circle.coe_ne_zero _⟩
    · show 0 < ((Circle.exp (Real.arcsin ((z.im - z.re) / 4)) : Circle) : ℂ).re
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]
      exact Real.sqrt_pos.2 (by nlinarith)
    · have e1 : angle (AngleTorus.mk (Circle.exp (z.im / 4))
          (Circle.exp (Real.arcsin ((z.im - z.re) / 4)))) = z.im / 4 := ha
      have e2 : height (AngleTorus.mk (Circle.exp (z.im / 4))
          (Circle.exp (Real.arcsin ((z.im - z.re) / 4)))) = (z.im - z.re) / 4 := by
        show ((Circle.exp (Real.arcsin ((z.im - z.re) / 4)) : Circle) : ℂ).im = _
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hb]
      rw [e1, e2]
      have e3 : (⟨4 * (z.im / 4 - (z.im - z.re) / 4), 4 * (z.im / 4)⟩ : ℂ) = z :=
        Complex.ext (by ring) (by ring)
      rw [e3]
      exact hz
  left_inv' q hq := by
    obtain ⟨-, hre, -⟩ := hq
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show Circle.exp (4 * angle q.1 / 4) = q.1.1
      rw [mul_div_cancel_left₀ _ (four_ne_zero' ℝ)]
      exact Circle.exp_arg q.1.1
    · show Circle.exp (Real.arcsin ((4 * angle q.1 - 4 * (angle q.1 - height q.1)) / 4)) = q.1.2
      have hh : (4 * angle q.1 - 4 * (angle q.1 - height q.1)) / 4 =
          Real.sin (q.1.2 : ℂ).arg := by
        rw [Complex.sin_arg, Circle.norm_coe, div_one, height]; ring
      have hlt := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
      rw [abs_lt] at hlt
      rw [hh, Real.arcsin_sin hlt.1.le hlt.2.le, Circle.exp_arg]
  right_inv' z hz := by
    rw [mem_ball_zero_iff] at hz
    have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz.le)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz.le)
    have h3 := Real.pi_gt_three
    have ha : angle (AngleTorus.mk (Circle.exp (z.im / 4))
        (Circle.exp (Real.arcsin ((z.im - z.re) / 4)))) = z.im / 4 :=
      Circle.arg_exp (by linarith) (by linarith)
    have hb : height (AngleTorus.mk (Circle.exp (z.im / 4))
        (Circle.exp (Real.arcsin ((z.im - z.re) / 4)))) = (z.im - z.re) / 4 := by
      show ((Circle.exp (Real.arcsin ((z.im - z.re) / 4)) : Circle) : ℂ).im = _
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
        Real.sin_arcsin (by linarith) (by linarith)]
    simp only [ha, hb]
    exact Complex.ext (by ring) (by ring)
  open_source := by
    have hs : IsOpen {q : ↥(univ : Set AngleTorus) |
        (q.1.1 : ℂ) ∈ Complex.slitPlane ∧ 0 < (q.1.2 : ℂ).re} :=
      ((Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp AngleTorus.continuous_fst))
        |>.inter (isOpen_lt continuous_const (Complex.continuous_re.comp
          (continuous_subtype_val.comp AngleTorus.continuous_snd)))).preimage continuous_subtype_val
    refine isOpen_iff_mem_nhds.2 fun q hq => ?_
    have hc : ContinuousAt (fun q : ↥(univ : Set AngleTorus) =>
        ‖(⟨4 * (angle q.1 - height q.1), 4 * angle q.1⟩ : ℂ)‖) q := by
      have hX : ContinuousAt (fun q : ↥(univ : Set AngleTorus) => angle q.1) q :=
        (continuousAt_angle hq.1).comp continuous_subtype_val.continuousAt
      have hH : ContinuousAt (fun q : ↥(univ : Set AngleTorus) => height q.1) q :=
        (continuous_height.comp continuous_subtype_val).continuousAt
      exact (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
        ((continuousAt_const.mul (hX.sub hH)).prodMk (continuousAt_const.mul hX))).norm
    filter_upwards [hs.mem_nhds ⟨hq.1, hq.2.1⟩, hc.eventually_lt_const hq.2.2] with x hx hx'
    exact ⟨hx.1, hx.2, hx'⟩
  open_target := Metric.isOpen_ball
  continuousOn_toFun q hq := by
    have hX : ContinuousAt (fun q : ↥(univ : Set AngleTorus) => angle q.1) q :=
      (continuousAt_angle hq.1).comp continuous_subtype_val.continuousAt
    have hH : ContinuousAt (fun q : ↥(univ : Set AngleTorus) => height q.1) q :=
      (continuous_height.comp continuous_subtype_val).continuousAt
    exact (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      ((continuousAt_const.mul (hX.sub hH)).prodMk (continuousAt_const.mul hX))).continuousWithinAt
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk (AngleTorus.continuous_mk ?_ ?_) _)
    · fun_prop
    · fun_prop

/-- The crossing chart at `(0, 0)`. -/
theorem isCrossingChart : Manifold3.IsCrossingChart univ (Manifold3.circleSet lowerCurve)
    (Manifold3.circleSet upperCurve) (AngleTorus.mk 1 1) crossingChart := by
  refine ⟨rfl, ?_, fun z hz => ?_⟩
  · show AngleTorus.mk (Circle.exp ((0 : ℂ).im / 4))
      (Circle.exp (Real.arcsin (((0 : ℂ).im - (0 : ℂ).re) / 4))) = _
    simp
  · have h := crossingChart.right_inv (show z ∈ crossingChart.target from hz)
    have hX : 4 * angle (crossingChart.symm z).1 = z.im := congrArg Complex.im h
    have hS : 4 * (angle (crossingChart.symm z).1 - height (crossingChart.symm z).1) = z.re :=
      congrArg Complex.re h
    rw [mem_circleSet_lower, mem_circleSet_upper]
    constructor <;> constructor <;> intro h' <;> linarith

/-- The diagram is admissible for the basepoint, although it has a non-zero periodic domain. -/
theorem isAdmissibleDiagram :
    Manifold3.IsAdmissibleDiagram univ lowerCurve upperCurve {basepoint} := by
  intro φ hφ hpos
  obtain ⟨hconst, hbase, hcross⟩ := hφ
  set F := univ \ (Manifold3.circleSet lowerCurve ∪ Manifold3.circleSet upperCurve) with hF
  set c := crossingChart with hc
  set pt : ℝ → ℝ → AngleTorus := fun a b => (c.symm ⟨a, b⟩ : _).1 with hpt
  have hball : ∀ a b : ℝ, |a| ≤ 1 / 4 → |b| ≤ 1 / 4 → (⟨a, b⟩ : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    fun a b ha hb => mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans_lt (by
      show |a| + |b| < 1
      linarith))
  have hw : ∀ a b : ℝ, |a| ≤ 1 / 4 → |b| ≤ 1 / 4 → a ≠ 0 → b ≠ 0 → pt a b ∈ F ∧
      weight (pt a b) = (if 0 < b then 1 else 0) - (if 0 < a then 1 else 0) := by
    intro a b ha hb ha0 hb0
    have h := c.right_inv (show (⟨a, b⟩ : ℂ) ∈ c.target from hball a b ha hb)
    have hX : 4 * angle (pt a b) = b := congrArg Complex.im h
    have hS : 4 * (angle (pt a b) - height (pt a b)) = a := congrArg Complex.re h
    refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
    · rintro (h' | h')
      · rw [mem_circleSet_lower] at h'; exact hb0 (by linarith)
      · rw [mem_circleSet_upper] at h'; exact ha0 (by linarith)
    · unfold weight
      have e1 : (0 < angle (pt a b)) ↔ 0 < b := by constructor <;> intro <;> linarith
      have e2 : (height (pt a b) < angle (pt a b)) ↔ 0 < a := by constructor <;> intro <;> linarith
      rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
  have hval : ∀ x ∈ F, φ x = φ (if weight x = 0 then basepoint
      else if weight x = 1 then bigonPoint else bigonPoint') := by
    intro x hx
    have h := mem_connectedComponentIn hx
    refine hconst _ ?_ _ h
    by_contra hn
    rw [connectedComponentIn_eq_empty hn] at h
    exact h
  have hr : |(1 / 4 : ℝ)| ≤ 1 / 4 := by norm_num
  have hr' : |(-(1 / 4) : ℝ)| ≤ 1 / 4 := by norm_num
  have q0 := hw (1 / 4) (1 / 4) hr hr (by norm_num) (by norm_num)
  have q1 := hw (-(1 / 4)) (1 / 4) hr' hr (by norm_num) (by norm_num)
  have q2 := hw (-(1 / 4)) (-(1 / 4)) hr' hr' (by norm_num) (by norm_num)
  have q3 := hw (1 / 4) (-(1 / 4)) hr hr' (by norm_num) (by norm_num)
  norm_num at q0 q1 q2 q3
  have hsum := hcross (AngleTorus.mk 1 1) ⟨mem_circleSet_lower.2 (by simp [angle, AngleTorus.mk]),
    mem_circleSet_upper.2 (by simp [angle, height, AngleTorus.mk])⟩ c isCrossingChart
    (![pt (1 / 4) (1 / 4), pt (-(1 / 4)) (1 / 4), pt (-(1 / 4)) (-(1 / 4)),
      pt (1 / 4) (-(1 / 4))] : Fin 4 → AngleTorus) (fun j => by
        fin_cases j
        · exact ⟨_, (Manifold3.mem_sector_zero_iff _).2
            ⟨mem_ball_zero_iff.1 (hball _ _ hr hr), by norm_num, by norm_num⟩, rfl⟩
        · exact ⟨_, (Manifold3.mem_sector_one_iff _).2
            ⟨mem_ball_zero_iff.1 (hball _ _ hr' hr), by norm_num, by norm_num⟩, rfl⟩
        · exact ⟨_, (Manifold3.mem_sector_two_iff _).2
            ⟨mem_ball_zero_iff.1 (hball _ _ hr' hr'), by norm_num, by norm_num⟩, rfl⟩
        · exact ⟨_, (Manifold3.mem_sector_three_iff _).2
            ⟨mem_ball_zero_iff.1 (hball _ _ hr hr'), by norm_num, by norm_num⟩, rfl⟩)
  rw [Manifold3.sum_neg_one_pow_mul_quarter] at hsum
  have e0 : φ (pt (1 / 4) (1 / 4)) = 0 := by
    rw [hval _ q0.1, if_pos q0.2]; exact hbase _ rfl
  have e2 : φ (pt (-(1 / 4)) (-(1 / 4))) = 0 := by
    rw [hval _ q2.1, if_pos q2.2]; exact hbase _ rfl
  have e1 : φ (pt (-(1 / 4)) (1 / 4)) = φ bigonPoint := by
    rw [hval _ q1.1, q1.2]; norm_num
  have e3 : φ (pt (1 / 4) (-(1 / 4))) = φ bigonPoint' := by
    rw [hval _ q3.1, q3.2]; norm_num
  have p1 := hpos _ q1.1
  have p3 := hpos _ q3.1
  change φ (pt (1 / 4) (1 / 4)) - φ (pt (-(1 / 4)) (1 / 4)) +
    φ (pt (-(1 / 4)) (-(1 / 4))) - φ (pt (1 / 4) (-(1 / 4))) = 0 at hsum
  intro x hx
  rw [hval x hx]
  split_ifs
  · exact hbase _ rfl
  · omega
  · omega

end FloerAnalysis.TorusBigon
