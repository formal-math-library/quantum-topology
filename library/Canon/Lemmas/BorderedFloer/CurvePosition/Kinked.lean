/-
A position of a curve that is not pulled tight, with another intersection Floer homology.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.NeverUpward
import Canon.Lemmas.FurtherNotions.CurveFloer.DimensionFormula

/-!
# The intersection Floer homology of a position that is not pulled tight

A horizontal curve is regularly homotopic to one with two opposite kinks.  The two are admissible
with a vertical curve, which meets the first one once and the other three times.  No bigon joins
the three crossings, so that the homology has dimension three instead of one: the pairing theorem
of immersed curves fails for positions that are not pulled tight.

## Main results

* `BorderedFloer.CurvePosition.exists_isIsomorphic_finrank_bigonHomology_ne`: two positions of one
  decorated curve have intersection Floer homology of different dimensions with a third curve.
-/

open Set Real
open scoped ContDiff Topology unitInterval

noncomputable section

namespace BorderedFloer.CurvePosition

open BorderedFloer SineFinger RegularHomotopy StatementNotions StatementNotions.ModelPairs

/-- Without bigons the homology has the crossings, with the two local systems, as a basis. -/
theorem finrank_bigonHomology_of_not_isBigon {c d : DecoratedCurve}
    (h : IsAdmissiblePair (fun _ : Fin 1 => c) fun _ : Fin 1 => d)
    (hb : ∀ s s' t t', ¬ IsBigon c.curve d.curve s s' t t') :
    Module.finrank (ZMod 2) (bigonHomology (fun _ : Fin 1 => c) (fun _ : Fin 1 => d) h) =
      (intersectionParameters c.curve d.curve).ncard * (d.rank * c.rank) := by
  let _ : Fintype (intersectionParameters c.curve d.curve) :=
    (finite_intersectionParameters c.isImmersed d.isImmersed (h 0 0).1).fintype
  have hM : bigonMatrix c d = 0 := Matrix.ext fun x y =>
    finsum_eq_zero_of_forall_eq_zero fun n => if_neg (hb _ _ _ _)
  rw [FurtherNotions.CurveFloer.finrank_bigonHomology_pair, hM]
  refine (finrank_homology_of_eq_zero (LinearMap.ext fun v => Matrix.vecMul_zero v)).trans ?_
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- A horizontal curve with two opposite kinks. -/
def kinked (t : ℝ) : ℝ × ℝ :=
  (1 / 2 + t - sin (2 * π * t) / 4, 1 / 2 + (sin (2 * π * t) + 3 * sin (4 * π * t)) / 16)

theorem hasDerivAt_kinked (t : ℝ) : HasDerivAt kinked
    (1 - π / 2 * cos (2 * π * t), π / 8 * (cos (2 * π * t) + 6 * cos (4 * π * t))) t := by
  have h1 : HasDerivAt (fun t => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h2 : HasDerivAt (fun t => 4 * π * t) (4 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * π)
  refine (((hasDerivAt_id t).const_add (1 / 2)).sub (h1.sin.div_const 4)).prodMk
    (((h1.sin.add (h2.sin.const_mul 3)).div_const 16).const_add (1 / 2)) |>.congr_deriv ?_
  ext <;> simp <;> ring

/-- The kinked curve stays strictly between two rows of the lattice. -/
theorem kinked_snd_mem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    1 / 2 + u * ((sin (2 * π * t) + 3 * sin (4 * π * t)) / 16) ∈ Ioo (0 : ℝ) 1 := by
  have h1 := abs_le.1 (abs_sin_le_one (2 * π * t))
  have h2 := abs_le.1 (abs_sin_le_one (4 * π * t))
  have h3 : |(sin (2 * π * t) + 3 * sin (4 * π * t)) / 16| ≤ 1 / 4 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : |u * ((sin (2 * π * t) + 3 * sin (4 * π * t)) / 16)| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans h3
  have h5 := abs_le.1 h4
  constructor <;> linarith

/-- The velocity of the kinked curve never points upwards. -/
theorem deriv_kinked_snd_neg (t : ℝ) : (deriv kinked t).2 < 0 ∨ (deriv kinked t).1 ≠ 0 := by
  rw [(hasDerivAt_kinked t).deriv]
  refine or_iff_not_imp_right.2 fun h => ?_
  have hpi := Real.pi_gt_d2
  have hc : cos (2 * π * t) * π = 2 := by linarith [not_not.1 h]
  have hc0 : 0 < cos (2 * π * t) := by
    by_contra! h0
    nlinarith [Real.pi_pos]
  have hc1 : cos (2 * π * t) < 16 / 25 := by
    by_contra! h0
    nlinarith [Real.pi_pos]
  have h4 : cos (4 * π * t) = 2 * cos (2 * π * t) ^ 2 - 1 := by
    rw [← cos_two_mul]
    ring_nf
  have h5 : cos (2 * π * t) + 6 * cos (4 * π * t) < 0 := by
    rw [h4]
    nlinarith
  nlinarith [Real.pi_pos]

theorem deriv_kinked_ne_zero (t : ℝ) : deriv kinked t ≠ 0 := fun h => by
  have := deriv_kinked_snd_neg t
  rw [h] at this
  simp at this

theorem kinked_add_one (t : ℝ) : kinked (t + 1) = kinked t + latticePoint (1, 0) := by
  have h1 : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
  have h2 : 4 * π * (t + 1) = 4 * π * t + (2 : ℕ) * (2 * π) := by push_cast; ring
  simp only [kinked, h1, h2, sin_add_two_pi, sin_add_nat_mul_two_pi, latticePoint]
  ext <;> simp
  ring

theorem isImmersed_kinked : IsImmersedCurve kinked := by
  refine ⟨⟨by unfold kinked; fun_prop, ⟨(1, 0), kinked_add_one⟩, fun t => ne_latticePoint ?_⟩,
    by unfold kinked; fun_prop, deriv_kinked_ne_zero⟩
  simpa [kinked] using kinked_snd_mem 1 ⟨zero_le_one, le_rfl⟩ t

theorem isFreelyHomotopic_kinked : IsFreelyHomotopic level kinked := by
  refine ⟨fun u t => (1 / 2 + t - u * (sin (2 * π * t) / 4),
    1 / 2 + u * ((sin (2 * π * t) + 3 * sin (4 * π * t)) / 16)), 0, ?_, fun u hu =>
      ⟨⟨(1, 0), fun t => ?_⟩, fun t => ne_latticePoint (kinked_snd_mem u hu t)⟩, ?_, fun t => ?_⟩
  · unfold Function.uncurry
    fun_prop
  · have h1 : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
    have h2 : 4 * π * (t + 1) = 4 * π * t + (2 : ℕ) * (2 * π) := by push_cast; ring
    simp only [h1, h2, sin_add_two_pi, sin_add_nat_mul_two_pi, latticePoint]
    ext <;> simp
    ring
  · funext t
    simp [level]
  · simp [kinked, latticePoint]

theorem isRegularlyHomotopic_kinked : IsRegularlyHomotopic level kinked := by
  refine isRegularlyHomotopic_of_isFreelyHomotopic isImmersed_level isImmersed_kinked
    isFreelyHomotopic_kinked (hasTurning_zero (p := (1, 0)) isImmersed_level.2.1 (fun t => ?_)
      fun t => ?_)
    (hasTurning_zero isImmersed_kinked.2.1 kinked_add_one deriv_kinked_snd_neg)
  · simp [level, latticePoint]
    ring
  · rw [(hasDerivAt_level t).deriv]
    exact Or.inr one_ne_zero

/-- The parameters at which a sine curve meets a line. -/
theorem eq_of_eq_sin {r : ℝ} (h : r = sin (2 * π * r) / 4) : r = 0 ∨ r = 1 / 4 ∨ r = -(1 / 4) := by
  have key (r : ℝ) (h0 : 0 < r) (h : r = sin (2 * π * r) / 4) : r = 1 / 4 := by
    have h1 := sin_le_one (2 * π * r)
    by_contra hne
    have hlt : r < 1 / 4 := lt_of_le_of_ne (by linarith) hne
    have h2 := mul_lt_sin (x := 2 * π * r) (by positivity) (by nlinarith [pi_pos])
    have h3 : 2 / π * (2 * π * r) = 4 * r := by
      field_simp
      ring
    linarith
  rcases lt_trichotomy r 0 with h0 | h0 | h0
  · refine Or.inr (Or.inr ?_)
    have := key (-r) (by linarith) (by rw [mul_neg, sin_neg]; linarith)
    linarith
  · exact Or.inl h0
  · exact Or.inr (Or.inl (key r h0 h))

/-- The kinked curve meets the vertical one at whole numbers and a quarter before and after. -/
theorem kinked_crossing {t : ℝ} {p : ℤ} (h : 1 / 2 = (kinked t).1 + p) :
    t = -p ∨ t = -p + 1 / 4 ∨ t = -p - 1 / 4 := by
  have e : 2 * π * (t + p) = 2 * π * t + p * (2 * π) := by ring
  have h1 := eq_of_eq_sin (r := t + p) (by
    rw [e, sin_add_int_mul_two_pi]
    simp only [kinked] at h
    linarith)
  rcases h1 with h1 | h1 | h1
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

theorem kinked_add_int (r : ℝ) (n : ℤ) :
    kinked (r + n) = kinked r + latticePoint (n, 0) ∧ deriv kinked (r + n) = deriv kinked r := by
  have h1 : 2 * π * (r + n) = 2 * π * r + n * (2 * π) := by ring
  have h2 : 4 * π * (r + n) = 4 * π * r + (2 * n : ℤ) * (2 * π) := by push_cast; ring
  constructor
  · simp only [kinked, h1, h2, sin_add_int_mul_two_pi, latticePoint]
    ext <;> simp
    ring
  · simp only [(hasDerivAt_kinked _).deriv, h1, h2, cos_add_int_mul_two_pi]

theorem kinked_zero : kinked 0 = (1 / 2, 1 / 2) ∧ (deriv kinked 0).1 = 1 - π / 2 := by
  simp [kinked, (hasDerivAt_kinked 0).deriv]

theorem kinked_quarter : kinked (1 / 4) = (1 / 2, 9 / 16) ∧ (deriv kinked (1 / 4)).1 = 1 := by
  have h1 : 2 * π * (1 / 4) = π / 2 := by ring
  have h2 : 4 * π * (1 / 4) = π := by ring
  rw [(hasDerivAt_kinked _).deriv]
  simp only [kinked, h1, h2]
  norm_num

theorem kinked_neg_quarter :
    kinked (-(1 / 4)) = (1 / 2, 7 / 16) ∧ (deriv kinked (-(1 / 4))).1 = 1 := by
  have h1 : 2 * π * -(1 / 4) = -(π / 2) := by ring
  have h2 : 4 * π * -(1 / 4) = -π := by ring
  rw [(hasDerivAt_kinked _).deriv]
  simp only [kinked, h1, h2, sin_neg, cos_neg]
  norm_num

/-- The kinked curve has no bigon with the vertical one. -/
theorem not_isBigon_kinked {s s' t t' : ℝ} : ¬ IsBigon upright kinked s s' t t' := fun h => by
  obtain ⟨⟨p, hp, hp'⟩, h1, h2, h3⟩ := upright_isBigon isImmersed_kinked.2.1 deriv_kinked_snd_neg h
  have key {t : ℝ} (h : 1 / 2 = (kinked t).1 + p) :
      ∃ r : ℝ, (r = 0 ∨ r = 1 / 4 ∨ r = -(1 / 4)) ∧ t = r + (-p : ℤ) := by
    rcases kinked_crossing h with rfl | rfl | rfl
    exacts [⟨0, Or.inl rfl, by simp⟩, ⟨1 / 4, Or.inr (Or.inl rfl), by push_cast; ring⟩,
      ⟨-(1 / 4), Or.inr (Or.inr rfl), by push_cast; ring⟩]
  obtain ⟨r, hr, rfl⟩ := key hp
  obtain ⟨r', hr', rfl⟩ := key hp'
  have hpi := Real.pi_gt_three
  rw [(kinked_add_int _ _).2] at h1 h2
  rw [(kinked_add_int _ _).1, (kinked_add_int _ _).1] at h3
  obtain rfl : r' = 0 := by
    rcases hr' with rfl | rfl | rfl
    · rfl
    · rw [kinked_quarter.2] at h2
      linarith
    · rw [kinked_neg_quarter.2] at h2
      linarith
  rcases hr with rfl | rfl | rfl
  · rw [kinked_zero.2] at h1
    linarith
  · rw [kinked_zero.1, kinked_quarter.1] at h3
    simp [latticePoint] at h3
    norm_num at h3
  · rw [kinked_zero.1, kinked_neg_quarter.1] at h3
    simp [latticePoint] at h3
    norm_num at h3

/-- The vertical curve meets the kinked one three times in a period. -/
theorem intersectionParameters_kinked :
    intersectionParameters upright kinked = {(0, 0), (1 / 16, 1 / 4), (15 / 16, 3 / 4)} := by
  have e : (3 / 4 : ℝ) = -(1 / 4) + (1 : ℤ) := by norm_num
  ext ⟨s, t⟩
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨s0, s1⟩, ⟨t0, t1⟩, ⟨p, q⟩, h⟩
    simp only at s0 s1 t0 t1 h
    have hq (y : ℝ) (h : 1 / 2 + s = 1 / 2 + y + q) (hy : |y| ≤ 1 / 16) :
        s = y ∧ 0 ≤ y ∨ s = y + 1 ∧ y < 0 := by
      have hy' := abs_le.1 hy
      have a1 : (-1 : ℝ) < q := by linarith
      have a2 : (q : ℝ) < 2 := by linarith
      have b1 : -1 < q := by exact_mod_cast a1
      have b2 : q < 2 := by exact_mod_cast a2
      obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
      · simp only [Int.cast_zero] at h
        exact Or.inl ⟨by linarith, by linarith⟩
      · simp only [Int.cast_one] at h
        exact Or.inr ⟨by linarith, by linarith⟩
    rcases kinked_crossing (congrArg Prod.fst h) with ht | ht | ht
    · have a1 : (-1 : ℝ) < p := by linarith
      have a2 : (p : ℝ) < 1 := by linarith
      have b1 : -1 < p := by exact_mod_cast a1
      have b2 : p < 1 := by exact_mod_cast a2
      obtain rfl : p = 0 := by omega
      simp only [Int.cast_zero, neg_zero] at ht
      subst ht
      rw [kinked_zero.1] at h
      have h2 := congrArg Prod.snd h
      simp only [upright, latticePoint, Prod.snd_add] at h2
      rcases hq 0 (by linarith) (by norm_num) with h3 | h3
      · exact Or.inl ⟨h3.1, rfl⟩
      · exact absurd h3.2 (lt_irrefl 0)
    · have a1 : (-1 : ℝ) < p := by linarith
      have a2 : (p : ℝ) < 1 := by linarith
      have b1 : -1 < p := by exact_mod_cast a1
      have b2 : p < 1 := by exact_mod_cast a2
      obtain rfl : p = 0 := by omega
      simp only [Int.cast_zero, neg_zero, zero_add] at ht
      subst ht
      rw [kinked_quarter.1] at h
      have h2 := congrArg Prod.snd h
      simp only [upright, latticePoint, Prod.snd_add] at h2
      rcases hq (1 / 16) (by linarith) (by norm_num [abs_le]) with h3 | h3
      · exact Or.inr (Or.inl ⟨h3.1, rfl⟩)
      · linarith [h3.2]
    · have a1 : (-2 : ℝ) < p := by linarith
      have a2 : (p : ℝ) < 0 := by linarith
      have b1 : -2 < p := by exact_mod_cast a1
      have b2 : p < 0 := by exact_mod_cast a2
      obtain rfl : p = -1 := by omega
      have ht' : t = 3 / 4 := by
        rw [ht]
        norm_num
      subst ht'
      rw [e, (kinked_add_int _ _).1, kinked_neg_quarter.1] at h
      have h2 := congrArg Prod.snd h
      simp only [upright, latticePoint, Prod.snd_add, Int.cast_zero, add_zero] at h2
      rcases hq (-(1 / 16)) (by linarith) (by norm_num [abs_le]) with h3 | h3
      · linarith [h3.2]
      · exact Or.inr (Or.inr ⟨by linarith [h3.1], rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by norm_num, by norm_num, 0, by simp [upright, kinked_zero.1, latticePoint]⟩
    · exact ⟨by norm_num, by norm_num, 0, by
        rw [kinked_quarter.1]
        simp [upright, latticePoint]
        norm_num⟩
    · exact ⟨by norm_num, by norm_num, (-1, 1), by
        rw [e, (kinked_add_int _ _).1, kinked_neg_quarter.1]
        simp [upright, latticePoint]
        norm_num⟩

theorem intersectionParameters_level : intersectionParameters upright level = {(0, 0)} := by
  ext ⟨s, t⟩
  simp only [mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨s0, s1⟩, ⟨t0, t1⟩, ⟨a, b⟩, e⟩
    simp only [upright, level, latticePoint, Prod.mk_add_mk, Prod.mk.injEq] at s0 s1 t0 t1 e
    have a1 : -1 < a := by exact_mod_cast (by linarith : (-1 : ℝ) < a)
    have a2 : a < 1 := by exact_mod_cast (by linarith : (a : ℝ) < 1)
    have b1 : -1 < b := by exact_mod_cast (by linarith : (-1 : ℝ) < b)
    have b2 : b < 1 := by exact_mod_cast (by linarith : (b : ℝ) < 1)
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    simp only [Int.cast_zero] at e
    exact ⟨by linarith [e.2], by linarith [e.1]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by norm_num, by norm_num, 0, by simp [level, upright, latticePoint]⟩

/-- The vertical curve cobounds no annulus with a curve that runs once round horizontally. -/
theorem not_boundsImmersedAnnulus_upright {V : ℝ → ℝ × ℝ}
    (hV : ∀ (t : ℝ) (n : ℤ), V (t + n) = V t + latticePoint (n, 0)) :
    ¬ BoundsImmersedAnnulus upright V := by
  rintro ⟨f, φ, ψ, p, q, e, e', -, -, -, he, -, hper, -, hside⟩
  obtain ⟨h1, hφ, -⟩ := hper 0 0
  obtain ⟨h2, -, hψ⟩ := hper 0 1
  rw [(hside _).1, (hside _).1, hφ] at h1
  rw [(hside _).2, (hside _).2, hψ, hV] at h2
  have h1' := congrArg Prod.snd h1
  have h2' := congrArg Prod.snd h2
  simp only [upright, latticePoint, Prod.snd_add, Int.cast_zero] at h1' h2'
  exact he (by exact_mod_cast (by linarith : (e : ℝ) = 0))

/-- **Off pulled tight positions the intersection Floer homology depends on the position.**  The
horizontal curve is regularly homotopic to one with two opposite kinks.  With the vertical curve
both form an admissible pair, the first with homology of dimension one, the other of dimension
three. -/
theorem exists_isIsomorphic_finrank_bigonHomology_ne :
    ∃ (c d d' : DecoratedCurve) (h : IsAdmissiblePair (fun _ : Fin 1 => c) fun _ : Fin 1 => d)
      (h' : IsAdmissiblePair (fun _ : Fin 1 => c) fun _ : Fin 1 => d'),
      c.IsPulledTight ∧ d.IsPulledTight ∧ d.IsIsomorphic d' ∧
        Module.finrank (ZMod 2) (bigonHomology _ _ h) = 1 ∧
        Module.finrank (ZMod 2) (bigonHomology _ _ h') = 3 := by
  let c : DecoratedCurve := ⟨upright, 1, 1, one_pos, isImmersed_upright⟩
  let d : DecoratedCurve := ⟨level, 1, 1, one_pos, isImmersed_level⟩
  let d' : DecoratedCurve := ⟨kinked, 1, 1, one_pos, isImmersed_kinked⟩
  have h : IsAdmissiblePair (fun _ : Fin 1 => c) fun _ : Fin 1 => d := fun _ _ => by
    refine ⟨fun s t p _ => ?_, not_boundsImmersedAnnulus_upright fun t n => ?_⟩
    · change cross (deriv upright s) (deriv level t) ≠ 0
      rw [(hasDerivAt_upright s).deriv, (hasDerivAt_level t).deriv]
      norm_num [cross]
    · change level _ = level _ + _
      simp only [level, latticePoint]
      ext <;> simp
      ring
  have h' : IsAdmissiblePair (fun _ : Fin 1 => c) fun _ : Fin 1 => d' := fun _ _ => by
    refine ⟨fun s t p h => ?_, not_boundsImmersedAnnulus_upright fun t n => (kinked_add_int t n).1⟩
    change cross (deriv upright s) (deriv kinked t) ≠ 0
    have hpi := Real.pi_gt_three
    have e : (deriv kinked t).1 ≠ 0 := by
      rcases kinked_crossing (p := p.1) (congrArg Prod.fst h) with ht | ht | ht
      · rw [show t = 0 + (-p.1 : ℤ) by rw [ht]; simp, (kinked_add_int _ _).2, kinked_zero.2]
        intro h0
        linarith
      · rw [show t = 1 / 4 + (-p.1 : ℤ) by rw [ht]; push_cast; ring, (kinked_add_int _ _).2,
          kinked_quarter.2]
        exact one_ne_zero
      · rw [show t = -(1 / 4) + (-p.1 : ℤ) by rw [ht]; push_cast; ring, (kinked_add_int _ _).2,
          kinked_neg_quarter.2]
        exact one_ne_zero
    rw [(hasDerivAt_upright s).deriv]
    simpa [cross] using e
  refine ⟨c, d, d', h, h', isPulledTight_of_curve_eq_upright rfl,
    isPulledTight_of_curve_eq_level rfl,
    ⟨LinearEquiv.refl _ _, Or.inl ⟨isRegularlyHomotopic_kinked, fun _ => rfl⟩⟩,
    (finrank_bigonHomology_of_not_isBigon h fun s s' t t' hb => ?_).trans ?_,
    (finrank_bigonHomology_of_not_isBigon h' fun s s' t t' => not_isBigon_kinked).trans ?_⟩
  · have h1 := (upright_isBigon isImmersed_level.2.1 (fun t => ?_) hb).2.2.1
    · rw [(hasDerivAt_level _).deriv] at h1
      exact absurd h1 (by norm_num)
    · rw [(hasDerivAt_level t).deriv]
      exact Or.inr one_ne_zero
  · change (intersectionParameters upright level).ncard * (1 * 1) = 1
    simp [intersectionParameters_level]
  · change (intersectionParameters upright kinked).ncard * (1 * 1) = 3
    rw [intersectionParameters_kinked, Set.ncard_eq_three.2
      ⟨(0, 0), (1 / 16, 1 / 4), (15 / 16, 3 / 4), by norm_num, by norm_num, by norm_num, rfl⟩]

end BorderedFloer.CurvePosition
