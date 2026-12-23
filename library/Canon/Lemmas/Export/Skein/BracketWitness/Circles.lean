import Canon.Lemmas.Export.Skein.BracketWitness.Bands

/-!
# Flat annuli round unit circles at different heights

The unit circles round given points of the plane, lifted to different heights, with the flat
annuli round them.  Their shadows are immersed; two of them cross transversely unless they
coincide or touch; and three of them have a common point only if the circles do.

## Main results

* `Export.BracketWitness.exists_circleBands`: the annuli form a family of bands of a framed link.
* `Export.BracketWitness.deriv_shadow_circles_ne_zero`,
  `Export.BracketWitness.linearIndependent_shadow_circles`,
  `Export.BracketWitness.eq_or_eq_or_eq_of_shadow_circles`: the shadows of their cores.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Export.BracketWitness

open Skein Skein.Fibred Skein.SurfaceDiagram Diagram Real

variable {n : ℕ}

/-- The unit circles round the points `a i` of the plane, the `i`-th in the level `i`. -/
def circles (a : Fin n → Plane) (i : Fin n) (θ : ℝ) : Space :=
  !₂[a i 0 + cos θ, a i 1 + sin θ, (i : ℕ)]

/-- The flat annuli of half-width `w` round the circles. -/
def circleBands (a : Fin n → Plane) (w : ℝ) : Fin n → ℝ × ℝ → Space :=
  curveBand (circles a) (fun _ => radial) w

variable (a : Fin n → Plane)

/-- The velocity of the circles. -/
theorem deriv_circles (i : Fin n) (θ : ℝ) : deriv (circles a i) θ = !₂[-sin θ, cos θ, 0] :=
  (hasDerivAt_vec ((hasDerivAt_cos θ).const_add _) ((hasDerivAt_sin θ).const_add _)
    (hasDerivAt_const θ _)).deriv

/-- The flat annuli round unit circles at different heights, if thin, form a framed link. -/
theorem exists_circleBands : ∃ w : ℝ, 0 < w ∧ IsBandFamily 𝓘(ℝ, Space) (circleBands a w) ∧
    ∃ L : FramedLink 𝓘(ℝ, Space) Space, (L : Set Space) = bandSet (circleBands a w) := by
  have hinj : ∀ i j s t, circles a i s = circles a j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := fun i j s t h => by
    obtain rfl : i = j := Fin.ext (by simpa [circles] using congrArg (fun x : Space => x 2) h)
    exact ⟨rfl, exists_sub_eq (by simpa [circles] using congrArg (fun x : Space => x 0) h)
      (by simpa [circles] using congrArg (fun x : Space => x 1) h)⟩
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_exists_framedLink_curveBand
    (c := circles a) (v := fun _ => radial)
    (fun i => contDiff_piLp' 2 fun k => by fin_cases k <;> simp [circles] <;> fun_prop)
    (fun _ => contDiff_data.2.1) (fun i θ => by simp [circles]) (fun _ => periodic_data.2.1) hinj
    fun i θ => linearIndependent_of_planeDet <| Or.inl <| by
      rw [deriv_circles, radial, shadowL_vec, shadowL_vec]
      simp [planeDet]
      nlinarith [sin_sq_add_cos_sq θ]
  obtain ⟨hb, -⟩ := h ε hε le_rfl
  exact ⟨ε, hε, hb, ⟨bandSet (circleBands a ε), n, _, hb, rfl⟩, rfl⟩

/-- The shadow of a core in the logarithmic chart. -/
theorem logChart_proj_circleBands (w : ℝ) (i : Fin n) (s : ℝ) :
    logChart (proj (circleBands a w i (s, 0))) =
      !₂[a i 0 + cos (2 * π * s), a i 1 + sin (2 * π * s)] := by
  rw [logChart_proj_eq, circleBands, curveBand_zero_right, circles, shadowL_vec]

/-- The velocity of the shadow of a core in the logarithmic chart. -/
theorem deriv_logChart_circleBands (w : ℝ) (i : Fin n) (s : ℝ) :
    deriv (fun s => logChart (proj (circleBands a w i (s, 0)))) s =
      (2 * π) • (!₂[-sin (2 * π * s), cos (2 * π * s)] : Plane) := by
  have hc : ContDiff ℝ ∞ (circles a i) :=
    contDiff_piLp' 2 fun k => by fin_cases k <;> simp [circles] <;> fun_prop
  refine (deriv_shadow hc radial w 0 s).trans ?_
  rw [deriv_circles, shadowL_vec]

/-- Two cores have the same shadow at the parameters `s` and `t` when the points of the two
circles at these angles agree. -/
theorem shadow_circles_eq_iff {w : ℝ} {i j : Fin n} {s t : ℝ} :
    proj (circleBands a w i (s, 0)) = proj (circleBands a w j (t, 0)) ↔
      a i 0 + cos (2 * π * s) = a j 0 + cos (2 * π * t) ∧
        a i 1 + sin (2 * π * s) = a j 1 + sin (2 * π * t) := by
  rw [← logChart.injOn.eq_iff (proj_mem_source _) (proj_mem_source _),
    logChart_proj_circleBands, logChart_proj_circleBands]
  refine ⟨fun h => ⟨by simpa using congrArg (fun x : Plane => x 0) h,
    by simpa using congrArg (fun x : Plane => x 1) h⟩, fun h => ?_⟩
  rw [h.1, h.2]

/-- The parameters at which one core has the same shadow differ by an integer. -/
theorem exists_eq_add_of_shadow_circles {w : ℝ} {i : Fin n} {s t : ℝ}
    (h : proj (circleBands a w i (s, 0)) = proj (circleBands a w i (t, 0))) :
    ∃ k : ℤ, t = s + k := by
  obtain ⟨h0, h1⟩ := (shadow_circles_eq_iff a).1 h
  obtain ⟨k, hk⟩ := exists_sub_eq (add_left_cancel h0) (add_left_cancel h1)
  refine ⟨-k, mul_left_cancel₀ two_pi_pos.ne' ?_⟩
  push_cast
  linarith

variable {a}

/-- The shadows of the cores are immersed. -/
theorem deriv_shadow_circles_ne_zero {w : ℝ} (hb : IsBandFamily 𝓘(ℝ, Space) (circleBands a w))
    {e : OpenPartialHomeomorph (EuclideanHalfSpace 2) Plane} {ψ : Space → Space}
    (h : IsFibreChart spaceOrientation proj e ψ) (i : Fin n) (s : ℝ)
    (hs : proj (circleBands a w i (s, 0)) ∈ e.source) :
    deriv (fun s => e (proj (circleBands a w i (s, 0)))) s ≠ 0 := by
  have hc := isCoreSystem_of_isBandFamily hb
  obtain ⟨L, hL⟩ := isFibreChart_id.exists_linearEquiv_deriv h (proj_mem_source _) hs
  rw [hL (fun s => circleBands a w i (s, 0)) s (hc.1 i).contMDiffAt (hc.2.2.2.2 i s) rfl, Ne,
    L.map_eq_zero_iff, deriv_logChart_circleBands, smul_eq_zero]
  rintro (h0 | h0)
  · exact two_pi_pos.ne' h0
  · have e0 := congrArg (fun x : Plane => x 0) h0
    have e1 := congrArg (fun x : Plane => x 1) h0
    simp at e0 e1
    simpa [e0, e1] using sin_sq_add_cos_sq (2 * π * s)

/-- The distance of two points of the plane in coordinates. -/
theorem dist_eq_iff {x y : Plane} {r : ℝ} (hr : 0 ≤ r) :
    dist x y = r ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    Real.sqrt_eq_iff_eq_sq (by positivity) hr]

/-- Where the circles neither coincide nor touch, their shadows cross transversely. -/
theorem linearIndependent_shadow_circles {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (circleBands a w))
    (ha : ∀ i j, i ≠ j → a i ≠ a j ∧ dist (a i) (a j) ≠ 2)
    {e : OpenPartialHomeomorph (EuclideanHalfSpace 2) Plane} {ψ : Space → Space}
    (h : IsFibreChart spaceOrientation proj e ψ) {i j : Fin n} {s t : ℝ}
    (hs : proj (circleBands a w i (s, 0)) ∈ e.source)
    (hst : proj (circleBands a w i (s, 0)) = proj (circleBands a w j (t, 0)))
    (hne : ¬ (i = j ∧ ∃ k : ℤ, t = s + k)) :
    LinearIndependent ℝ ![deriv (fun s => e (proj (circleBands a w i (s, 0)))) s,
      deriv (fun s => e (proj (circleBands a w j (s, 0)))) t] := by
  have hc := isCoreSystem_of_isBandFamily hb
  obtain ⟨L, hL⟩ := isFibreChart_id.exists_linearEquiv_deriv h (proj_mem_source _) hs
  rw [hL (fun s => circleBands a w i (s, 0)) s (hc.1 i).contMDiffAt (hc.2.2.2.2 i s) rfl,
    hL (fun s => circleBands a w j (s, 0)) t (hc.1 j).contMDiffAt (hc.2.2.2.2 j t) hst.symm,
    deriv_logChart_circleBands, deriv_logChart_circleBands, LinearIndependent.pair_iff]
  intro α β hαβ
  rw [← map_smul, ← map_smul, ← map_add, L.map_eq_zero_iff] at hαβ
  have e0 := congrArg (fun x : Plane => x 0) hαβ
  have e1 := congrArg (fun x : Plane => x 1) hαβ
  obtain ⟨h0, h1⟩ := (shadow_circles_eq_iff a).1 hst
  set S := 2 * π * s
  set T := 2 * π * t
  have hS := sin_sq_add_cos_sq S
  have hT := sin_sq_add_cos_sq T
  have e0' : α * sin S + β * sin T = 0 := by
    simp at e0
    refine mul_left_cancel₀ two_pi_pos.ne' ?_
    linear_combination -e0
  have e1' : α * cos S + β * cos T = 0 := by
    simp at e1
    refine mul_left_cancel₀ two_pi_pos.ne' ?_
    linear_combination e1
  have hα : α = -(β * (cos S * cos T + sin S * sin T)) := by
    linear_combination sin S * e0' + cos S * e1' - α * hS
  have hβ : β = -(α * (cos S * cos T + sin S * sin T)) := by
    linear_combination sin T * e0' + cos T * e1' - β * hT
  have hp : cos S * cos T + sin S * sin T ≠ 1 := fun hc1 => by
    obtain ⟨hcos, hsin⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (cos S - cos T))
      (sq_nonneg (sin S - sin T))).1 (by linear_combination hS + hT - 2 * hc1)
    rw [sq_eq_zero_iff, sub_eq_zero] at hcos hsin
    obtain rfl : i = j := by
      by_contra hij
      refine (ha i j hij).1 ?_
      ext k
      fin_cases k
      · simpa [hcos] using h0
      · simpa [hsin] using h1
    exact hne ⟨rfl, exists_eq_add_of_shadow_circles a hst⟩
  have hm : cos S * cos T + sin S * sin T ≠ -1 := fun hc1 => by
    obtain ⟨hcos, hsin⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (cos S + cos T))
      (sq_nonneg (sin S + sin T))).1 (by linear_combination hS + hT + 2 * hc1)
    rw [sq_eq_zero_iff, add_eq_zero_iff_eq_neg] at hcos hsin
    have hd : dist (a i) (a j) = 2 := by
      rw [dist_eq_iff two_pos.le]
      have d0 : a i 0 - a j 0 = 2 * cos T := by linarith
      have d1 : a i 1 - a j 1 = 2 * sin T := by linarith
      rw [d0, d1]
      linear_combination 4 * hT
    by_cases hij : i = j
    · subst hij
      norm_num at hd
    · exact (ha i j hij).2 hd
  have hz : α * ((1 - (cos S * cos T + sin S * sin T)) *
      (1 + (cos S * cos T + sin S * sin T))) = 0 := by
    linear_combination hα - (cos S * cos T + sin S * sin T) * hβ
  have h0 : α = 0 := (mul_eq_zero.1 hz).resolve_right
    (mul_ne_zero (sub_ne_zero.2 (Ne.symm hp)) fun h => hm (by linarith))
  exact ⟨h0, by rw [hβ, h0, zero_mul, neg_zero]⟩

/-- The points of the shadow of a core are the points at distance one from its centre. -/
theorem dist_eq_one_iff {x : Plane} {i : Fin n} : dist x (a i) = 1 ↔
    ∃ s : ℝ, a i 0 + cos (2 * π * s) = x 0 ∧ a i 1 + sin (2 * π * s) = x 1 := by
  rw [dist_eq_iff zero_le_one]
  constructor
  · intro h
    have hz : ‖(⟨x 0 - a i 0, x 1 - a i 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, h, one_pow, sqrt_one]
    refine ⟨Complex.arg ⟨x 0 - a i 0, x 1 - a i 1⟩ / (2 * π), ?_, ?_⟩ <;>
      rw [mul_div_cancel₀ _ two_pi_pos.ne']
    · have := Complex.norm_mul_cos_arg ⟨x 0 - a i 0, x 1 - a i 1⟩
      rw [hz] at this
      linarith
    · have := Complex.norm_mul_sin_arg ⟨x 0 - a i 0, x 1 - a i 1⟩
      rw [hz] at this
      linarith
  · rintro ⟨s, h0, h1⟩
    rw [← h0, ← h1]
    linear_combination sin_sq_add_cos_sq (2 * π * s)

/-- If no three of the circles pass through one point, no three points of the cores have the same
shadow. -/
theorem eq_or_eq_or_eq_of_shadow_circles {w : ℝ}
    (ha : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ x, dist x (a i) = 1 → dist x (a j) = 1 →
      dist x (a k) ≠ 1) {i j k : Fin n} {s s' s'' : ℝ}
    (h : proj (circleBands a w i (s, 0)) = proj (circleBands a w j (s', 0)))
    (h' : proj (circleBands a w j (s', 0)) = proj (circleBands a w k (s'', 0))) :
    (i = j ∧ ∃ m : ℤ, s' = s + m) ∨ (j = k ∧ ∃ m : ℤ, s'' = s' + m) ∨
      (i = k ∧ ∃ m : ℤ, s'' = s + m) := by
  by_cases hij : i = j
  · subst hij
    exact Or.inl ⟨rfl, exists_eq_add_of_shadow_circles a h⟩
  by_cases hjk : j = k
  · subst hjk
    exact Or.inr (Or.inl ⟨rfl, exists_eq_add_of_shadow_circles a h'⟩)
  by_cases hik : i = k
  · subst hik
    exact Or.inr (Or.inr ⟨rfl, exists_eq_add_of_shadow_circles a (h.trans h')⟩)
  have e := (shadow_circles_eq_iff a).1 h
  have e' := (shadow_circles_eq_iff a).1 h'
  refine absurd (dist_eq_one_iff.2 ⟨s'', ?_, ?_⟩) (ha i j k hij hjk hik
    !₂[a i 0 + cos (2 * π * s), a i 1 + sin (2 * π * s)] (dist_eq_one_iff.2 ⟨s, by simp⟩)
    (dist_eq_one_iff.2 ⟨s', by simp [e]⟩))
  · simp [e, e']
  · simp [e, e']

/-- **The shadows of the circles are regular** exactly if no two of the circles coincide or touch
and no three of them pass through one point. -/
theorem isRegularOver_circles_iff {w : ℝ} (hb : IsBandFamily 𝓘(ℝ, Space) (circleBands a w)) :
    IsRegularOver spaceOrientation proj (fun i s => circleBands a w i (s, 0)) univ ↔
      (∀ i j, i ≠ j → a i ≠ a j ∧ dist (a i) (a j) ≠ 2) ∧
        ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ x, dist x (a i) = 1 → dist x (a j) = 1 →
          dist x (a k) ≠ 1 := by
  refine ⟨fun h => ⟨fun i j hij => ?_, fun i j k hij hjk hik x hi hj hk => ?_⟩, fun h =>
    ⟨fun e ψ he i s _ hs => deriv_shadow_circles_ne_zero hb he i s hs,
      fun e ψ he i j s t _ hs hst hne => linearIndependent_shadow_circles hb h.1 he hs hst hne,
      fun i j k s s' s'' _ e e' => eq_or_eq_or_eq_of_shadow_circles h.2 e e'⟩⟩
  · have key : ∀ (s t ε : ℝ), cos (2 * π * t) = ε * cos (2 * π * s) →
        sin (2 * π * t) = ε * sin (2 * π * s) →
        a i 0 + cos (2 * π * s) = a j 0 + cos (2 * π * t) →
        a i 1 + sin (2 * π * s) = a j 1 + sin (2 * π * t) → False := by
      intro s t ε hc hs h0 h1
      have hli := h.2.1 logChart id isFibreChart_id i j s t (mem_univ _) (proj_mem_source _)
        ((shadow_circles_eq_iff a).2 ⟨h0, h1⟩) fun h => hij h.1
      rw [deriv_logChart_circleBands, deriv_logChart_circleBands, LinearIndependent.pair_iff] at hli
      refine one_ne_zero (hli (-ε) 1 ?_).2
      ext k
      fin_cases k
      · simp [hs]
        ring
      · simp [hc]
        ring
    refine ⟨fun e => key 0 0 1 (by simp) (by simp) (by rw [e]) (by rw [e]), fun e => ?_⟩
    rw [dist_eq_iff two_pos.le] at e
    have hx : ∀ l, l = i ∨ l = j → ∃ s : ℝ,
        a l 0 + cos (2 * π * s) = (a i 0 + a j 0) / 2 ∧
          a l 1 + sin (2 * π * s) = (a i 1 + a j 1) / 2 := fun l hl =>
      dist_eq_one_iff (x := !₂[(a i 0 + a j 0) / 2, (a i 1 + a j 1) / 2]).1 <| by
        rw [dist_eq_iff zero_le_one]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hl with rfl | rfl <;> linear_combination e / 4
    obtain ⟨s, h0, h1⟩ := hx i (Or.inl rfl)
    obtain ⟨t, h0', h1'⟩ := hx j (Or.inr rfl)
    exact key s t (-1) (by linarith) (by linarith) (h0.trans h0'.symm) (h1.trans h1'.symm)
  · obtain ⟨s, h0, h1⟩ := dist_eq_one_iff.1 hi
    obtain ⟨s', h0', h1'⟩ := dist_eq_one_iff.1 hj
    obtain ⟨s'', h0'', h1''⟩ := dist_eq_one_iff.1 hk
    rcases h.2.2 i j k s s' s'' (mem_univ _)
      ((shadow_circles_eq_iff a).2 ⟨h0.trans h0'.symm, h1.trans h1'.symm⟩)
      ((shadow_circles_eq_iff a).2 ⟨h0'.trans h0''.symm, h1'.trans h1''.symm⟩) with h | h | h
    exacts [hij h.1, hjk h.1, hik h.1]

end Export.BracketWitness
