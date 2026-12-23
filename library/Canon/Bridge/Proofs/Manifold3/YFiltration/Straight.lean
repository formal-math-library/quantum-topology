import Canon.Bridge.Proofs.Manifold3.YFiltration.Join
import Canon.Bridge.Proofs.Manifold3.YFiltration.StraightData
import Canon.Lemmas.Clasper.SlotDir
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The straight move is an isotopy in the handlebody

The certificate of `StraightData` says that along the straight move two curves never meet, no
curve meets itself, stops, or touches one of the three lines.  So the bijection of the classes of
homology spheres carries the filtration by Y-graphs of this library to that of the other.

## Main results

* `Clasper.straightFamily_apply`: the coordinates of the straight move.
* `Clasper.map_yFiltration_eq`: the two filtrations agree.
-/

open Real Set

noncomputable section

attribute [-simp] Complex.ofReal_sin Complex.ofReal_cos

namespace Clasper

open RationalArcs StraightMove

/-! ### The coordinates of the straight move -/

/-- The `m`th coordinate, counted from the slot, along the straight move, as a function of the
cosine and the sine. -/
def moveCoord (u : ℝ) (b : Bool) (m : Fin 3) (p : ℝ × ℝ) : ℝ :=
  (1 - u) * (coordNum false b m (1000 * √3) ⟨p.1, p.2, 1⟩ / 6552000) +
    u * (coordNum true b m (1000 * √3) ⟨p.1, p.2, 1⟩ / 34)

private theorem spaceMap_slotRot (k i : Fin 3) (h : ℝ) (z : ℂ) :
    spaceMap (slotRot k (h, z)) i = (5 / 7 * h + 10 / 3) / 3 +
      5 / 39 * (7 / 3 * (z * slotDir (-(i - k))).re +
        (5 / 7 * h + 1) * (z * slotDir (1 - (i - k))).re) := by
  have hk : slotDir k * (starRingEnd ℂ) (slotDir i) = slotDir (-(i - k)) := by
    have : slotDir k = slotDir (-(i - k)) * slotDir i := by rw [← slotDir_add]; congr 1; abel
    rw [this, mul_assoc, slotDir_mul_conj, mul_one]
  have h1 : slotDir (-(i - k)) * slotDir 1 = slotDir (1 - (i - k)) := by
    rw [← slotDir_add]; congr 1; abel
  have e : 5 / 26 * (slotDir k * z) * lineFactor h * (starRingEnd ℂ) (slotDir i) =
      ((5 / 26 * (7 / 3) : ℝ) : ℂ) * (z * slotDir (-(i - k))) +
        ((5 / 26 * (5 / 7 * h + 1) : ℝ) : ℂ) * (z * slotDir (1 - (i - k))) := by
    rw [← h1, ← hk, lineFactor]
    push_cast
    ring
  show (5 / 7 * h + 10 / 3) / 3 +
    2 / 3 * (5 / 26 * (slotDir k * z) * lineFactor h * (starRingEnd ℂ) (slotDir i)).re = _
  rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

private theorem exists_mirroredCore_eq (b : Bool) (k : Fin 3) (t : ℝ) :
    ∃ h z, mirroredCore (b, k) t = slotRot k (h, z) ∧ heightNum b ⟨cos t, sin t, 1⟩ = 20 * h ∧
      ∀ n, planeNum b n (1000 * √3) ⟨cos t, sin t, 1⟩ = 10000 * (z * slotDir n).re := by
  cases b
  · refine ⟨_, _, rfl, ?_, fun n => ?_⟩
    · simp [heightNum, sin_three_mul]
      ring
    · rw [slotDir_eq_cases]
      match n with
      | 0 | 1 | 2 => simp [planeNum, Complex.exp_re, Complex.exp_im]; ring
  · refine ⟨_, _, rfl, ?_, fun n => ?_⟩
    · simp [heightNum]
      ring
    · rw [slotDir_eq_cases]
      match n with
      | 0 | 1 | 2 => simp [planeNum, Complex.exp_re, Complex.exp_im]; ring

/-- The coordinates of the straight move. -/
theorem straightFamily_apply (b : Bool) (k i : Fin 3) (u t : ℝ) :
    straightFamily (b, k) u t i = moveCoord u b (i - k) (cos t, sin t) := by
  have h1 : spaceMap (mirroredCore (b, k) t) i =
      coordNum false b (i - k) (1000 * √3) ⟨cos t, sin t, 1⟩ / 6552000 := by
    obtain ⟨h, z, e, hh, hz⟩ := exists_mirroredCore_eq b k t
    rw [e, spaceMap_slotRot]
    simp only [coordNum, hh, hz]
    push_cast
    ring
  have h2 : targetCurve (b, k) t i =
      coordNum true b (i - k) (1000 * √3) ⟨cos t, sin t, 1⟩ / 34 := by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + k := ⟨i - k, by abel⟩
    cases b <;> simp only [targetCurve, add_comm k, add_eq_right, add_left_inj,
      add_sub_cancel_right] <;>
    match m with
    | 0 | 1 | 2 => simp [coordNum]; try ring
  rw [moveCoord, ← h1, ← h2]
  simp [straightFamily]

/-! ### The tests are sound -/

section Eval

variable {S : Type*} [CommRing S] (x : S) (b : Bool) (n : Fin 3) (p : ArcPoint Sized)

/-- The value of a point whose coordinates are polynomials. -/
private def evalPoint : ArcPoint S := ⟨p.c.eval x, p.s.eval x, p.d.eval x⟩

private theorem eval_heightNum : (heightNum b p).eval x = heightNum b (evalPoint x p) := by
  cases b <;> simp [heightNum, evalPoint]

private theorem eval_planeNum (r : Sized) :
    (planeNum b n r p).eval x = planeNum b n (r.eval x) (evalPoint x p) := by
  cases b <;> match n with
  | 0 | 1 | 2 => simp [planeNum, evalPoint]

private theorem eval_coordNum (e : Bool) (r : Sized) :
    (coordNum e b n r p).eval x = coordNum e b n (r.eval x) (evalPoint x p) := by
  cases e
  · simp [coordNum, eval_heightNum, eval_planeNum]
    simp [evalPoint]
  · cases b <;> match n with
    | 0 | 1 | 2 => simp [coordNum, evalPoint]

private theorem eval_speedNum (e : Bool) (r : Sized) :
    (speedNum e b n r p).eval x = speedNum e b n (r.eval x) (evalPoint x p) := by
  have hv : evalPoint x (velocity p) = velocity (evalPoint x p) := by simp [evalPoint, velocity]
  cases e
  · have h : (heightSpeed b p).eval x = heightSpeed b (evalPoint x p) := by
      cases b <;> simp [heightSpeed, evalPoint]
    simp [speedNum, eval_heightNum, eval_planeNum, h, hv]
    simp [evalPoint]
  · rw [speedNum, eval_coordNum, hv, speedNum]

private theorem eval_value (f : Plane) (e : Bool) (r : ℤ) :
    (f.value e b n (r : Sized) p).eval x = f.value e b n (r : S) (evalPoint x p) := by
  cases e <;> simp [Plane.value, eval_coordNum, weight] <;> simp [evalPoint]

private theorem eval_speed (f : Plane) (e : Bool) (r : ℤ) :
    (f.speed e b (r : Sized) p).eval x = f.speed e b (r : S) (evalPoint x p) := by
  simp [Plane.speed, eval_speedNum]

private theorem evalPoint_arcPoint (v w : ℤ × ℤ) :
    evalPoint x (arcPoint v w Sized.X) = arcPoint v w x := by
  simp [evalPoint, arcPoint]

end Eval

/-- A multiple of a point. -/
private def scale (a : ℝ) (p : ArcPoint ℝ) : ArcPoint ℝ := ⟨a * p.c, a * p.s, a * p.d⟩

section Real

variable (e b : Bool) (m : Fin 3) (r a : ℝ) (p : ArcPoint ℝ)

private theorem planeNum_linear :
    ∃ x y z : ℝ, ∀ p, planeNum b m r p = x * p.c + y * p.s + z * p.d :=
  ⟨planeNum b m r ⟨1, 0, 0⟩, planeNum b m r ⟨0, 1, 0⟩, planeNum b m r ⟨0, 0, 1⟩, fun p => by
    cases b <;> match m with
    | 0 | 1 | 2 => simp [planeNum]; ring⟩

private theorem coordNum_linear :
    ∃ x y z : ℝ, ∀ r p, coordNum true b m r p = x * p.c + y * p.s + z * p.d :=
  ⟨coordNum true b m 0 ⟨1, 0, 0⟩, coordNum true b m 0 ⟨0, 1, 0⟩, coordNum true b m 0 ⟨0, 0, 1⟩,
    fun r p => by
      cases b <;> match m with
      | 0 | 1 | 2 => simp [coordNum]; try ring⟩

private theorem coordNum_end : coordNum true b m r p = coordNum true b m 0 p := by
  obtain ⟨x, y, z, h⟩ := coordNum_linear b m
  rw [h, h]

private theorem planeNum_scale : planeNum b m r (scale a p) = a * planeNum b m r p := by
  obtain ⟨x, y, z, h⟩ := planeNum_linear b m r
  rw [h, h]
  simp only [scale]
  ring

private theorem heightNum_scale : heightNum b (scale a p) = a ^ 3 * heightNum b p := by
  cases b <;> simp only [heightNum, scale] <;> ring

private theorem coordNum_scale :
    coordNum e b m r (scale a p) = (bif e then a else a ^ 4) * coordNum e b m r p := by
  cases e
  · simp only [coordNum, heightNum_scale, planeNum_scale, cond_false]
    simp only [scale]
    ring
  · obtain ⟨x, y, z, h⟩ := coordNum_linear b m
    rw [h, h]
    simp only [scale, cond_true]
    ring

private theorem speedNum_scale :
    speedNum e b m r (scale a p) = (bif e then a else a ^ 4) * speedNum e b m r p := by
  have hv : velocity (scale a p) = scale a (velocity p) := by simp [velocity, scale]
  cases e
  · have h : heightSpeed b (scale a p) = a ^ 3 * heightSpeed b p := by
      cases b <;> simp only [heightSpeed, scale] <;> ring
    simp only [speedNum, h, hv, heightNum_scale, planeNum_scale, cond_false]
    simp only [scale]
    ring
  · rw [speedNum, hv, coordNum_scale, speedNum]

private theorem planeNum_affine : planeNum b m r p =
    (1733 - r) * planeNum b m 1732 p + (r - 1732) * planeNum b m 1733 p := by
  cases b <;> match m with
  | 0 | 1 | 2 => simp only [planeNum]; ring

end Real

/-- Positivity at both bounds of `1000 √3` and at the end is enough. -/
private theorem pos_of_ends {P : Bool × ℤ → Sized} {n : Bool × ℤ → ℤ} {F : Bool → ℝ → ℝ} {x a : ℝ}
    (h : (Plane.ends.all fun e => Sized.isPositive (P e) (n e)) = true)
    (hn : ∀ e, (P e).eval (2 ^ 200 : ℤ) = n e) (hx : 0 ≤ x) (ha : 0 < a)
    (hF : ∀ e, (P e).eval x = (bif e.1 then a else a ^ 4) * F e.1 e.2)
    (h0 : ∀ r, F false r = (1733 - r) * F false 1732 + (r - 1732) * F false 1733)
    (h1 : ∀ r, F true r = F true 0) (e : Bool) : 0 < F e (1000 * √3) := by
  have h' : ∀ e ∈ Plane.ends, 0 < F e.1 e.2 := fun e he => by
    have := Sized.eval_pos_of_isPositive (List.all_eq_true.1 h e he) (hn e) hx
    rw [hF] at this
    exact (mul_pos_iff_of_pos_left (by cases e.1 <;> simp [ha])).1 this
  simp only [Plane.ends, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h'
  cases e
  · have hr : 1.732 < √3 := lt_sqrt_of_sq_lt (by norm_num)
    have hr' : √3 < 1.733 := (sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [h0]
    have k1 := mul_pos (show 0 < 1733 - 1000 * √3 by linarith) h'.1
    have k2 := mul_pos (show 0 < 1000 * √3 - 1732 by linarith) h'.2.1
    push_cast at k1 k2
    exact add_pos k1 k2
  · rw [h1]
    exact_mod_cast h'.2.2

private theorem exists_eq_scale {v w : ℤ × ℤ} {p : ℝ × ℝ} (h : Covers v w p) :
    ∃ x a : ℝ, 0 ≤ x ∧ 0 < a ∧ arcPoint v w x = scale a ⟨p.1, p.2, 1⟩ := by
  obtain ⟨x, hx, hd, hc, hs⟩ := h
  exact ⟨x, _, hx, hd, by rw [scale, ← hc, ← hs, mul_one]⟩

/-- A curve is above a plane over an arc if it passes the test. -/
private theorem value_pos {f : Plane} {b : Bool} {k : Fin 3} {v w : ℤ × ℤ} {p : ℝ × ℝ}
    (h : f.above b k v w = true) (hp : Covers v w p) (e : Bool) :
    0 < f.value e b k (1000 * √3) ⟨p.1, p.2, 1⟩ := by
  obtain ⟨x, a, hx, ha, hp⟩ := exists_eq_scale hp
  refine pos_of_ends (F := fun e r => f.value e b k r ⟨p.1, p.2, 1⟩) h (fun e => ?_) hx ha
    (fun e => ?_) (fun r => ?_) (fun r => ?_) e
  · rw [eval_value, evalPoint_arcPoint]
    norm_cast
  · rw [eval_value, evalPoint_arcPoint, hp]
    simp only [Plane.value, coordNum_scale]
    cases e.1 <;> simp only [weight, scale, cond_true, cond_false] <;> ring
  · simp only [Plane.value, coordNum, planeNum_affine _ _ r]
    ring
  · simp only [Plane.value, coordNum_end _ _ r]

/-- A curve rises over an arc if it passes the test. -/
private theorem speed_pos {f : Plane} {b : Bool} {v w : ℤ × ℤ} {p : ℝ × ℝ}
    (h : f.rising b v w = true) (hp : Covers v w p) (e : Bool) :
    0 < f.speed e b (1000 * √3) ⟨p.1, p.2, 1⟩ := by
  obtain ⟨x, a, hx, ha, hp⟩ := exists_eq_scale hp
  refine pos_of_ends (F := fun e r => f.speed e b r ⟨p.1, p.2, 1⟩) h (fun e => ?_) hx ha
    (fun e => ?_) (fun r => ?_) (fun r => ?_) e
  · rw [eval_speed, evalPoint_arcPoint]
    norm_cast
  · rw [eval_speed, evalPoint_arcPoint, hp]
    simp only [Plane.speed, speedNum_scale]
    ring
  · simp only [Plane.speed, speedNum, planeNum_affine _ _ r]
    ring
  · simp only [Plane.speed, speedNum, coordNum_end _ _ r]

/-! ### Linear forms along the move -/

/-- The derivative of a coordinate along the straight move by the angle. -/
private def moveSpeed (u : ℝ) (b : Bool) (m : Fin 3) (p : ℝ × ℝ) : ℝ :=
  (1 - u) * (speedNum false b m (1000 * √3) ⟨p.1, p.2, 1⟩ / 6552000) +
    u * (speedNum true b m (1000 * √3) ⟨p.1, p.2, 1⟩ / 34)

private theorem combination_pos {u a b : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - u) * (a / 6552000) + u * (b / 34) := by
  rcases eq_or_lt_of_le hu.1 with rfl | h
  · simpa using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) (by positivity)) (by positivity)

/-- A curve above a plane at both ends of the move is so throughout it. -/
private theorem lt_of_above {f : Plane} {b : Bool} {k : Fin 3} {v w : ℤ × ℤ} {p : ℝ × ℝ} {u : ℝ}
    (h : f.above b k v w = true) (hp : Covers v w p) (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * f.l + u * f.m < 60 * (f.x * moveCoord u b (0 - k) p + f.y * moveCoord u b (1 - k) p +
      f.z * moveCoord u b (2 - k) p) := by
  have := combination_pos hu (value_pos h hp false) (value_pos h hp true)
  simp only [Plane.value, weight, cond_true, cond_false] at this
  push_cast at this
  simp only [moveCoord]
  linear_combination this

/-- A curve that rises at both ends of the move does so throughout it. -/
private theorem pos_of_rising {f : Plane} {b : Bool} {v w : ℤ × ℤ} {p : ℝ × ℝ} {u : ℝ}
    (h : f.rising b v w = true) (hp : Covers v w p) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < f.x * moveSpeed u b 0 p + f.y * moveSpeed u b 1 p + f.z * moveSpeed u b 2 p := by
  have := combination_pos hu (speed_pos h hp false) (speed_pos h hp true)
  simp only [Plane.speed] at this
  simp only [moveSpeed]
  linear_combination this

private theorem hasDerivAt_coordNum {c s : ℝ → ℝ} {t ω : ℝ} (hc : HasDerivAt c (-(ω * s t)) t)
    (hs : HasDerivAt s (ω * c t) t) (e b : Bool) (m : Fin 3) (r : ℝ) :
    HasDerivAt (fun t => coordNum e b m r ⟨c t, s t, 1⟩)
      (ω * speedNum e b m r ⟨c t, s t, 1⟩) t := by
  have hL : ∀ {L : ArcPoint ℝ → ℝ}, (∃ x y z : ℝ, ∀ p, L p = x * p.c + y * p.s + z * p.d) →
      HasDerivAt (fun t => L ⟨c t, s t, 1⟩) (ω * L (velocity ⟨c t, s t, 1⟩)) t := by
    rintro L ⟨x, y, z, h⟩
    simp only [h]
    refine (((hc.const_mul x).add (hs.const_mul y)).add_const _).congr_deriv ?_
    simp only [velocity]
    push_cast
    ring
  cases e
  · have hH : HasDerivAt (fun t => heightNum b ⟨c t, s t, 1⟩)
        (ω * heightSpeed b ⟨c t, s t, 1⟩) t := by
      cases b <;> simp only [heightNum, heightSpeed]
      · refine ((hs.const_mul _).mul (((hs.mul hs).const_mul _).sub_const _)).congr_deriv ?_
        simp only [Pi.mul_apply]
        push_cast
        ring
      · exact ((hs.const_mul _).mul_const _).congr_deriv (by ring)
    have hP := fun n => hL (planeNum_linear b n r)
    simp only [coordNum, speedNum]
    refine (((((hH.const_mul _).add_const _).const_mul _).add ((hP _).const_mul _)).add
      (((hH.add_const _).const_mul _).mul (hP _))).congr_deriv ?_
    push_cast
    ring
  · obtain ⟨x, y, z, h⟩ := coordNum_linear b m
    exact hL ⟨x, y, z, h r⟩

private theorem hasDerivAt_moveCoord {c s : ℝ → ℝ} {t ω : ℝ} (hc : HasDerivAt c (-(ω * s t)) t)
    (hs : HasDerivAt s (ω * c t) t) (u : ℝ) (b : Bool) (m : Fin 3) :
    HasDerivAt (fun t => moveCoord u b m (c t, s t)) (ω * moveSpeed u b m (c t, s t)) t := by
  refine ((((hasDerivAt_coordNum hc hs false b m _).div_const _).const_mul _).add
    (((hasDerivAt_coordNum hc hs true b m _).div_const _).const_mul _)).congr_deriv ?_
  rw [moveSpeed]
  ring

/-! ### The three facts -/

private theorem exists_arc (t : ℝ) : ∃ i < 8, Covers (node i) (node (i + 1)) (cos t, sin t) :=
  exists_covers rfl rfl (by decide) (cos_sq_add_sin_sq t)

/-- The straight move stays inside the handlebody. -/
theorem straightFamily_mem (c : Bool × Fin 3) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    straightFamily c u t ∈ Canon.yGraphDomain := by
  obtain ⟨b, k⟩ := c
  rintro j ⟨h1, h2⟩
  obtain ⟨i, hi, hp⟩ := exists_arc t
  obtain ⟨f, -, hf⟩ := check_line b (j - k) i hi
  have h := lt_of_above hf hp hu
  rw [straightFamily_apply] at h1 h2
  rw [add_sub_right_comm] at h2
  generalize j - k = m at h h1 h2
  match m with
  | 0 | 1 | 2 =>
    simp only [Fin.reduceAdd] at h2
    simp [lineForm, h1, h2] at h
    linarith

/-- The straight move never stops. -/
theorem deriv_straightFamily_ne_zero (c : Bool × Fin 3) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (straightFamily c u) t ≠ 0 := by
  obtain ⟨b, k⟩ := c
  intro h0
  obtain ⟨i, hi, hp⟩ := exists_arc t
  have hw : ∀ i < 8, within (node i) (node (i + 1)) (node i) (node (i + 2)) = true := by decide
  have hc : HasDerivAt cos (-(1 * sin t)) t := by simpa using hasDerivAt_cos t
  have hs : HasDerivAt sin (1 * cos t) t := by simpa using hasDerivAt_sin t
  have hd := hasDerivAt_moveCoord hc hs u b
  have hm : DifferentiableAt ℝ (straightFamily (b, k) u) t := by
    refine differentiableAt_euclidean.2 fun m => ?_
    simp only [straightFamily_apply]
    exact (hd _).differentiableAt
  have h : ∀ m, moveSpeed u b m (cos t, sin t) = 0 := fun m => by
    have h' := (PiLp.hasFDerivAt_apply (p := 2) (straightFamily (b, k) u t)
      (m + k)).comp_hasDerivAt t hm.hasDerivAt
    rw [h0] at h'
    have h'' : HasDerivAt (fun t => moveCoord u b m (cos t, sin t)) 0 t := by
      simpa [Function.comp_def, straightFamily_apply] using h'
    simpa using (hd m).unique h''
  simpa [h] using pos_of_rising (check_rising b i hi).1 (hp.of_within (hw i hi)) hu

/-- Arcs separated by a plane do not meet. -/
private theorem false_of_apart {a b : Bool} {k : Fin 3} {i j : ℕ} (h : apart a b k i j = true)
    {p q : ℝ × ℝ} (hp : Covers (node i) (node (i + 1)) p) (hq : Covers (node j) (node (j + 1)) q)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (he : ∀ m, moveCoord u a m p = moveCoord u b (m - k) q) :
    False := by
  obtain ⟨f, -, hf⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true] at hf
  have h1 := lt_of_above hf.1 hp hu
  have h2 := lt_of_above hf.2 hq hu
  simp only [sub_zero, he] at h1
  simp only [Plane.neg, Int.cast_neg] at h2
  linarith

/-- A curve does not meet itself over neighbouring arcs. -/
private theorem eq_of_near {b : Bool} {i j : ℕ} (h : near i j = true) {p q : ℝ × ℝ}
    (hp : Covers (node i) (node (i + 1)) p) (hq : Covers (node j) (node (j + 1)) q) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (he : ∀ m, moveCoord u b m p = moveCoord u b m q) : p = q := by
  obtain ⟨l, hl, hw⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true] at hw
  obtain ⟨hr, hdet⟩ := check_rising b l (List.mem_range.1 hl)
  let P : ℝ → ℝ × ℝ := fun x => ((arcPoint (node l) (node (l + 2)) x).c /
    (arcPoint (node l) (node (l + 2)) x).d, (arcPoint (node l) (node (l + 2)) x).s /
      (arcPoint (node l) (node (l + 2)) x).d)
  have hP : ∀ {p}, Covers (node l) (node (l + 2)) p → ∃ x ∈ Ici (0 : ℝ), P x = p := by
    rintro p ⟨x, hx, hd, hc, hs⟩
    exact ⟨x, hx, by simp only [P, hc, hs, mul_div_cancel_left₀ _ hd.ne']⟩
  have hm : StrictMonoOn (fun x => (risingForm b l).x * moveCoord u b 0 (P x) +
      (risingForm b l).y * moveCoord u b 1 (P x) + (risingForm b l).z * moveCoord u b 2 (P x))
      (Ici 0) := by
    have hd : ∀ x ∈ Ici (0 : ℝ), ∃ a, 0 < a ∧ HasDerivAt (fun x =>
        (risingForm b l).x * moveCoord u b 0 (P x) + (risingForm b l).y * moveCoord u b 1 (P x) +
          (risingForm b l).z * moveCoord u b 2 (P x)) a x := fun x hx => by
      have hd := arcPoint_d_pos hdet x
      obtain ⟨ω, hω, hc, hs⟩ := exists_hasDerivAt_arcPoint hdet x
      have h := hasDerivAt_moveCoord (c := fun x => (P x).1) (s := fun x => (P x).2) hc hs u b
      refine ⟨_, mul_pos hω (pos_of_rising hr (p := P x)
        ⟨x, hx, hd, (mul_div_cancel₀ _ hd.ne').symm, (mul_div_cancel₀ _ hd.ne').symm⟩ hu),
        ((((h 0).const_mul _).add ((h 1).const_mul _)).add ((h 2).const_mul _)).congr_deriv ?_⟩
      ring
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨a, -, h⟩ := hd x hx
      exact h.continuousAt.continuousWithinAt
    · obtain ⟨a, ha, h⟩ := hd x (interior_subset hx)
      rwa [h.deriv]
  obtain ⟨x, hx, rfl⟩ := hP (hp.of_within hw.1)
  obtain ⟨y, hy, rfl⟩ := hP (hq.of_within hw.2)
  rw [hm.injOn hx hy (by simp only [he])]

/-- The straight move stays an embedded link. -/
theorem eq_of_straightFamily_eq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (c d : Bool × Fin 3) (s t : ℝ)
    (h : straightFamily c u s = straightFamily d u t) :
    c = d ∧ Circle.exp s = Circle.exp t := by
  obtain ⟨a, j⟩ := c
  obtain ⟨b, k⟩ := d
  have he : ∀ m, moveCoord u a m (cos s, sin s) = moveCoord u b (m - (k - j)) (cos t, sin t) :=
    fun m => by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v (m + j)) h
      simp only [straightFamily_apply] at this
      convert this using 2 <;> abel
  obtain ⟨i, hi, hp⟩ := exists_arc s
  obtain ⟨i', hi', hq⟩ := exists_arc t
  rcases check_apart a b (k - j) i hi i' hi' with h | h | ⟨rfl, hk, h⟩
  · exact (false_of_apart h hp hq hu he).elim
  · refine (false_of_apart h hq hp hu fun m => ?_).elim
    rw [he]
    congr 1
    abel
  · rw [hk] at he
    obtain ⟨hc, hs⟩ := Prod.mk.inj (eq_of_near h hp hq hu (by simpa using he))
    exact ⟨by rw [sub_eq_zero.1 hk], Circle.ext (Complex.ext
      (by simp [Complex.exp_ofReal_mul_I_re, hc]) (by simp [Complex.exp_ofReal_mul_I_im, hs]))⟩

/-- **The two filtrations by Y-graphs agree.** -/
theorem map_yFiltration_eq (A : Type) [CommRing A] (d : ℕ) :
    (Manifold3.yFiltration A d).map
        (Finsupp.lmapDomain A A Manifold3.HomologySphereClass.otherEquiv) =
      Canon.yGraphFiltration A d :=
  map_yFiltration_eq_of_straightFamily straightFamily_mem deriv_straightFamily_ne_zero
    eq_of_straightFamily_eq A d

end Clasper

end
