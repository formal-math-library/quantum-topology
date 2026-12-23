import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Spread

/-!
# The transfer

A stable map that need not commute with the involution and its conjugate give an equivariant stable
map, on the two halves of a coordinate with sign. An equivariant stable map whose product with the
Euler class is null-homotopic arises in this way.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {g : Bool} {d e f : ℤ × ℤ} {F G K : BasedMap Coordinates Coordinates}
  {T : Type*} [TopologicalSpace T]

/-! ### Conjugation with the involution -/

lemma flip_tail_flip (P : ℕ × ℕ) (K : BasedMap Coordinates Coordinates) :
    flip * tail P K * flip = tail P (flip * K * flip) := by
  refine ext_places P fun l l' h1 h2 => ?_
  have h (K : BasedMap Coordinates Coordinates) (l' : List ℝ) (h2 : l'.length = P.2) :
      tail P K * places l l' = places l l' * K := by
    have := tail_mul_places K l l'
    rwa [h1, h2] at this
  rw [mul_assoc, flip_places, h _ _ h2, mul_assoc flip, ← mul_assoc (tail P K),
    h _ _ (by rwa [List.length_map]), ← mul_assoc, ← mul_assoc, flip_places]
  simp only [List.map_map, Function.comp_def, neg_neg, List.map_id', mul_assoc]

lemma conj_conj (K : BasedMap Coordinates Coordinates) : flip * (flip * K * flip) * flip = K := by
  rw [mul_assoc, mul_assoc, flip_mul_flip, mul_one, ← mul_assoc, flip_mul_flip, one_mul]

lemma isLevel_conj {P N : ℕ × ℕ} (h : IsLevel P N G) : IsLevel P N (flip * G * flip) := fun K => by
  have e (P : ℕ × ℕ) (K : BasedMap Coordinates Coordinates) :
      flip * tail P K = tail P (flip * K * flip) * flip := by
    rw [← flip_tail_flip, mul_assoc, flip_mul_flip, mul_one]
  calc flip * G * flip * tail P K = flip * (G * tail P (flip * K * flip)) * flip := by
        rw [mul_assoc, e]; simp only [mul_assoc]
    _ = flip * tail N (flip * K * flip) * G * flip := by rw [h]; simp only [mul_assoc]
    _ = tail N K * (flip * G * flip) := by rw [e, conj_conj]; simp only [mul_assoc]

lemma continuous_extend_flip : Continuous flip.extend :=
  continuous_extend_ofFun (f := fun e : Coordinates => (e.1, -e.2)) (g := fun e => (e.1, -e.2))
    (by fun_prop) (by fun_prop) fun e => by simp

lemma isStable_conj {H : T → BasedMap Coordinates Coordinates} (h : IsStable false d H) :
    IsStable false d fun t => flip * H t * flip where
  family := ((isFamily_const continuous_extend_flip).comp h.family).comp
    (isFamily_const continuous_extend_flip)
  level := by
    obtain ⟨P, N, hd, hP⟩ := h.level
    exact ⟨P, N, hd, fun t => isLevel_conj (hP t)⟩
  equivariant h := by cases h

/-- The reflection of the first `q` coordinates with sign. -/
def reflects : ℕ → BasedMap Coordinates Coordinates
  | 0 => 1
  | q + 1 => reflects q * tail (0, q) (reflect true)

lemma tail_zero_succ (q : ℕ) (K : BasedMap Coordinates Coordinates) :
    tail (0, q + 1) K = tail (0, q) (tail (0, 1) K) := by
  rw [← tail_add]; rfl

lemma flip_eq_reflects (q : ℕ) : flip = reflects q * tail (0, q) flip := by
  induction q with
  | zero => exact ((one_mul _).trans (tail_zero flip)).symm
  | succ q ih =>
    rw [reflects, tail_zero_succ, mul_assoc, ← map_mul, tail_sign]
    have := flip_eq_sign
    change flip = reflect true * _ at this
    rw [← this]
    exact ih

lemma isLevel_tail {P N : ℕ × ℕ} (h : IsLevel P N G) (Q : ℕ × ℕ) :
    IsLevel (Q + P) (Q + N) (tail Q G) := fun K => by
  rw [tail_add, tail_add, ← map_mul, h, map_mul]

lemma isLevel_reflects (q : ℕ) : IsLevel (0, q) (0, q) (reflects q) := by
  induction q with
  | zero => exact isLevel_one 0
  | succ q ih =>
    have h : IsLevel (0, 1) (0, 1) (reflect true) := fun K => by
      rw [tail_sign]
      exact first_comm_shift signDir K _
    exact (ih.add (0, 1)).mul (isLevel_tail h (0, q))

lemma tail_flip (P : ℕ × ℕ) : tail P flip = tail (0, P.2) flip := by
  obtain ⟨p, q⟩ := P
  induction p with
  | zero => rfl
  | succ p ih =>
    have e : ((p + 1, q) : ℕ × ℕ) = (p, q) + (1, 0) := rfl
    rw [e, tail_add, tail_triv, ← flip_eq_shiftTriv]
    exact ih

/-- The conjugate of a map of a level differs from it by the reflections of the coordinates with
sign on which the map acts. -/
lemma conj_eq {P N : ℕ × ℕ} (h : IsLevel P N G) :
    flip * G * flip = reflects N.2 * G * reflects P.2 := by
  have e1 : flip = tail P flip * reflects P.2 := by
    rw [tail_flip, ← isLevel_reflects, ← flip_eq_reflects]
  have e2 : flip = reflects N.2 * tail N flip := by rw [tail_flip, ← flip_eq_reflects]
  calc flip * G * flip = reflects N.2 * tail N flip * G * (tail P flip * reflects P.2) := by
        rw [← e1, ← e2]
    _ = reflects N.2 * (tail N flip * (G * tail P flip)) * reflects P.2 := by
        simp only [mul_assoc]
    _ = reflects N.2 * (tail N (flip * flip) * G) * reflects P.2 := by
        rw [h, map_mul, mul_assoc (tail N flip)]
    _ = _ := by rw [flip_mul_flip, map_one, one_mul]

lemma htp_reflects (q : ℕ) : Htp g 0 (reflects q) (sgn true q) := by
  induction q with
  | zero =>
    have : sgn true ((0 : ℕ) : ℤ) = 1 := sgn_of_even ⟨0, rfl⟩
    rw [this]
    exact (isStable_one (T := Unit)).refl
  | succ q ih =>
    have h := htp_tail (isStable_reflect (g := g) (T := Unit) true) (0, q)
    have e : signs (((0, q) : ℕ × ℕ).1 * (0 : ℤ × ℤ).1,
        ((0, q) : ℕ × ℕ).2 * (0 : ℤ × ℤ).2) = 1 := by
      simp [signs, sgn_of_even]
    rw [e, mul_one] at h
    rw [Nat.cast_succ, sgn_add, reflects]
    have e' : sgn true 1 = reflect true := if_neg (by decide)
    rw [e']
    exact ih.mul (zero_add 0) h

/-- Up to homotopy, conjugation with the involution is composition with as many reflections as the
degree says. -/
lemma htp_conj (h : IsStableMap false d G) : Htp false d (flip * G * flip) (G * sgn true d.2) := by
  obtain ⟨P, N, ⟨-, h2⟩, hP⟩ := h.level
  have h1 := ((htp_reflects (g := false) N.2).mul (zero_add d) h.refl).mul (add_zero d)
    (htp_reflects P.2)
  have h3 := ((htp_sgn_comm (g := false) true N.2 h).symm).mul (add_zero d)
    (isStable_sgn true P.2).refl
  rw [conj_eq (hP ())]
  refine (h1.trans h3).trans ?_
  rw [mul_assoc, ← sgn_add, sgn_congr (n := d.2) ⟨N.2 + d.2, by rw [h2]; ring⟩]
  exact (h.mul (add_zero d) (isStable_sgn true d.2)).refl

/-! ### The transfer -/

/-- The first half of the pinch map on a coordinate with sign. -/
noncomputable def signPinch₁ : BasedMap Coordinates Coordinates := first signDir pinchRight

/-- The second half of the pinch map on a coordinate with sign. -/
noncomputable def signPinch₂ : BasedMap Coordinates Coordinates := first signDir pinchLeft

lemma signPinch_disj : Disj signPinch₁ signPinch₂ := first_disj signDir pinch_disj

lemma isStable_firstSign [T2Space T] [CompactSpace T] {k : T → BasedMap ℝ ℝ} (hk : IsFamily k) :
    IsStable false 0 fun t => first signDir (k t) where
  family := hk.first signDir
  level := ⟨(0, 1), (0, 1), ⟨rfl, rfl⟩, fun t K => by
    rw [tail_sign]
    exact first_comm_shift signDir K (k t)⟩
  equivariant h := by cases h

lemma htp_signPinch₁ : Htp false 0 signPinch₁ 1 :=
  Htp.symm ⟨fun t => first signDir (pinchRightHomotopy t),
    isStable_firstSign isFamily_pinchRightHomotopy,
    (congrArg (first signDir) pinchRightHomotopy_zero).trans (map_one _),
    congrArg (first signDir) pinchRightHomotopy_one⟩

lemma htp_signPinch₂ : Htp false 0 signPinch₂ 1 :=
  Htp.symm ⟨fun t => first signDir (pinchLeftHomotopy t),
    isStable_firstSign isFamily_pinchLeftHomotopy,
    (congrArg (first signDir) pinchLeftHomotopy_zero).trans (map_one _),
    congrArg (first signDir) pinchLeftHomotopy_one⟩

lemma neg_mul_pinchRight : (ofFun fun s => -s) * pinchRight = pinchLeft * ofFun fun s => -s := by
  rw [← ofInterval_neg, pinchRight, pinchLeft, ofInterval_mul, ofInterval_mul]
  · exact congrArg ofInterval (funext fun w => by simp only [Function.comp_apply]; ring)
  · intro w hw
    rcases le_abs.1 hw with h | h
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))
  · intro w hw
    rwa [abs_neg]

lemma flip_mul_signPinch₁ : flip * signPinch₁ = signPinch₂ * flip := by
  have h := flip_eq_sign
  change flip = reflect true * shift signDir flip at h
  calc flip * signPinch₁ = reflect true * (shift signDir flip * signPinch₁) := by
        rw [← mul_assoc, ← h]
    _ = reflect true * signPinch₁ * shift signDir flip := by
        rw [signPinch₁, ← first_comm_shift, mul_assoc]
    _ = signPinch₂ * reflect true * shift signDir flip := by
        rw [reflect, signPinch₁, signPinch₂]
        change first signDir _ * first signDir _ * _ = first signDir _ * first signDir _ * _
        rw [← map_mul, ← map_mul, neg_mul_pinchRight]
    _ = signPinch₂ * flip := by rw [mul_assoc, ← h]

lemma flip_mul_signPinch₂ : flip * signPinch₂ = signPinch₁ * flip := by
  have h := congrArg (fun K => flip * K * flip) flip_mul_signPinch₁
  simp only [← mul_assoc, flip_mul_flip, one_mul] at h
  rw [mul_assoc, flip_mul_flip, mul_one] at h
  exact h.symm

/-- The transfer of a stable map: the map on one half of a coordinate with sign, and its conjugate
on the other half. -/
noncomputable def transfer (G : BasedMap Coordinates Coordinates) :
    BasedMap Coordinates Coordinates :=
  sumAlong signPinch₁ signPinch₂ G (flip * G * flip)

lemma flip_transfer (G : BasedMap Coordinates Coordinates) :
    flip * transfer G = transfer G * flip := by
  have h1 : Disj (G * signPinch₁) (flip * G * flip * signPinch₂) := signPinch_disj.comp_left _ _
  rw [transfer, sumAlong, mul_union h1, union_mul]
  have e1 : flip * (flip * G * flip * signPinch₂) = G * signPinch₁ * flip := by
    simp only [← mul_assoc, flip_mul_flip, one_mul]
    rw [mul_assoc, flip_mul_signPinch₂, ← mul_assoc]
  have e2 : flip * (G * signPinch₁) = flip * G * flip * signPinch₂ * flip := by
    rw [mul_assoc _ signPinch₂, ← flip_mul_signPinch₁, mul_assoc (flip * G), ← mul_assoc flip flip,
      flip_mul_flip, one_mul, mul_assoc]
  rw [e1, e2]
  exact union_comm (h1.symm.comp_right flip)

lemma isStable_transfer [T2Space T] [CompactSpace T] {H : T → BasedMap Coordinates Coordinates}
    (h : IsStable false d H) : IsStable true d fun t => transfer (H t) := by
  have h1 := (h.mul (add_zero d) (htp_signPinch₁.left.reparam (u := fun _ : T => ())
    continuous_const)).union ((isStable_conj h).mul (add_zero d) (htp_signPinch₂.left.reparam
      (u := fun _ : T => ()) continuous_const)) fun t => signPinch_disj.comp_left _ _
  exact ⟨h1.family, h1.level, fun _ t => flip_transfer (H t)⟩

/-- The sum along two disjoint collapse maps that are homotopic to the identity does not depend on
them, if they commute with those of the other sum. -/
lemma Stem.addAlong_eq {p q p' q' : BasedMap Coordinates Coordinates} (hp : Htp g 0 p 1)
    (hq : Htp g 0 q 1) (h : Disj p q) (hp' : Htp g 0 p' 1) (hq' : Htp g 0 q' 1) (h' : Disj p' q')
    (h1 : p * p' = p' * p) (h2 : p * q' = q' * p) (h3 : q * p' = p' * q) (h4 : q * q' = q' * q)
    (x y : Stem g d) : addAlong hp.left hq.left h x y = addAlong hp'.left hq'.left h' x y := by
  refine congrFun (congrFun (EckmannHilton.mul (addAlong_isUnital hp hq h)
    (addAlong_isUnital hp' hq' h') ?_) x) y
  refine Stem.ind fun F hF => Stem.ind fun G hG => Stem.ind fun F' hF' => Stem.ind fun G' hG' => ?_
  exact congrArg (Quotient.mk _) (Subtype.ext
    (sumAlong_sumAlong h' h1.symm h3.symm h2.symm h4.symm F G F' G'))

namespace Stem

/-- The transfer of a class. -/
noncomputable def transfer : Stem false d → Stem true d :=
  Quotient.map (fun G => ⟨EquivariantStems.transfer G.1, isStable_transfer G.2⟩) fun _ _ h => by
    obtain ⟨H, hH, h0, h1⟩ := h
    exact ⟨fun t => EquivariantStems.transfer (H t), isStable_transfer hH, congrArg _ h0,
      congrArg _ h1⟩

/-- The underlying class of a transfer is the sum of the class and its conjugate. -/
theorem forget_transfer (x : Stem false d) : (transfer x).forget = x + twist (0, d.2) x := by
  have hc (k l : BasedMap ℝ ℝ) :
      first signDir k * first trivDir l = first trivDir l * first signDir k := by
    have h : first trivDir l = shift signDir (first trivDir l) := by
      refine Eq.symm ((shift_not_along false l 1).trans ?_)
      rw [map_one]
      rfl
    rw [h]
    exact first_comm_shift signDir _ k
  induction x using Stem.ind with | h G hG => ?_
  have h := addAlong_eq (d := d) htp_signPinch₁ htp_signPinch₂ signPinch_disj htp_pinch₁ htp_pinch₂
    pinch_disj' (hc _ _) (hc _ _) (hc _ _) (hc _ _) (mk G hG) (mk _ (isStable_conj hG))
  refine h.trans (congrArg (mk G hG + ·) (mk_eq_iff.2 ?_))
  have e : signs (0, d.2) = sgn true d.2 := by simp [signs, sgn_of_even]
  rw [e]
  exact htp_conj hG

end Stem

/-! ### Maps whose product with the Euler class vanishes -/

/-- A point of the line in the closed interval, the nearest one if it lies outside. -/
noncomputable def clamp (w : ℝ) : Interval := projIcc (-1) 1 (by norm_num) w

lemma continuous_clamp : Continuous clamp := continuous_projIcc (h := by norm_num)

lemma clamp_coe (w : Interval) : clamp w = w := projIcc_val _ w

lemma clamp_of_le {w : ℝ} (h : w ≤ -1) : clamp w = ⟨-1, by norm_num⟩ := projIcc_of_le_left _ h

lemma clamp_of_ge {w : ℝ} (h : 1 ≤ w) : clamp w = ⟨1, by norm_num⟩ := projIcc_of_right_le _ h

lemma first_mul_place_eq_slice (φ : ℝ → ℝ) (s : ℝ) :
    first signDir (ofInterval φ) * place true s = slice (clamp (φ (squash s))) := by
  by_cases h : |φ (squash s)| < 1
  · have h1 : clamp (φ (squash s)) = ⟨φ (squash s), abs_le.1 h.le⟩ := clamp_coe ⟨_, abs_le.1 h.le⟩
    rw [h1, slice, if_pos h]
    exact BasedMap.ext fun e => first_coe (ofInterval_of_lt h) e
  · have h1 : |(clamp (φ (squash s)) : ℝ)| = 1 := by
      rcases le_abs.1 (not_lt.1 h) with h | h
      · rw [clamp_of_ge h]; simp
      · rw [clamp_of_le (by linarith)]; simp
    rw [slice_of_eq h1]
    refine BasedMap.ext fun e => ?_
    change first signDir (ofInterval φ) (signDir (s, e)) = ∞
    exact first_infty (c := signDir) (x := s) (ofInterval_of_le (not_lt.1 h)) e

lemma flip_mul_slice (w : ℝ) : flip * slice (clamp w) = slice (clamp (-w)) * flip := by
  by_cases h : |w| < 1
  · have h1 : clamp w = ⟨w, abs_le.1 h.le⟩ := clamp_coe ⟨_, abs_le.1 h.le⟩
    have h' : |-w| < 1 := by rwa [abs_neg]
    have h2 : clamp (-w) = ⟨-w, abs_le.1 h'.le⟩ := clamp_coe ⟨_, abs_le.1 h'.le⟩
    rw [h1, h2, slice, slice, if_pos h, if_pos h', flip_place_true]
    congr 2
    simp [unsquash, neg_div]
  · have key (w : ℝ) (h : ¬|w| < 1) : slice (clamp w) = 0 := slice_of_eq (by
      rcases le_abs.1 (not_lt.1 h) with h | h
      · rw [clamp_of_ge h]; simp
      · rw [clamp_of_le (by linarith)]; simp)
    rw [key w h, key (-w) (by rwa [abs_neg]), mul_def, mul_def, comp_zero, zero_comp]

/-- A transfer on the slices. -/
lemma transfer_spread_mul_place {Q : Interval → BasedMap Coordinates Coordinates}
    (hQ : ∀ w : Interval, |(w : ℝ)| = 1 → Q w = 0) (s : ℝ) :
    transfer (spread Q) * place true s = (Q (clamp (2 * squash s - 1))).union
      (flip * Q (clamp (-(2 * squash s + 1))) * flip) := by
  have h (w : Interval) : spread Q * slice w = Q w := by
    by_cases hw : |(w : ℝ)| = 1
    · rw [slice_of_eq hw, hQ w hw]; rfl
    · have hw' : |(w : ℝ)| < 1 := lt_of_le_of_ne (abs_le.2 w.2) hw
      rw [slice, if_pos hw', spread_mul_place]
      exact congrArg Q (Subtype.ext (squash_unsquash hw'))
  rw [transfer, sumAlong, union_mul, mul_assoc, mul_assoc _ signPinch₂, signPinch₁, signPinch₂,
    pinchRight, pinchLeft, first_mul_place_eq_slice, first_mul_place_eq_slice, h, mul_assoc _ flip,
    flip_mul_slice, ← mul_assoc _ _ flip, mul_assoc flip, h]

lemma zero_union (F : BasedMap Coordinates Coordinates) : (0 : BasedMap _ _).union F = F :=
  BasedMap.ext fun _ => union_of_left rfl

lemma union_zero (F : BasedMap Coordinates Coordinates) : F.union 0 = F :=
  BasedMap.ext fun _ => union_of_right rfl

lemma flip_mul_zero_mul : flip * 0 * flip = 0 := by
  rw [mul_def, mul_def, comp_zero, zero_comp]

/-- **Exactness.** An equivariant stable map whose product with the Euler class is null-homotopic is
homotopic to a transfer. -/
theorem exists_htp_transfer (hF : IsStableMap true d F) (he : e + (0, 1) = d)
    (h : Htp true e (F * place true 0) 0) :
    ∃ G, IsStableMap false d G ∧ Htp true d F (transfer G) := by
  obtain ⟨N, hN, h0, h1⟩ := h
  -- the map on the upper half of the interval, the null-homotopy on the lower half
  let n : Interval → unitInterval := fun w => projIcc 0 1 zero_le_one (-w : ℝ)
  let Q : Interval → BasedMap Coordinates Coordinates := fun w =>
    if (w : ℝ) ≤ 0 then N (n w) else F * slice w
  have hQ : IsStable false e Q := by
    refine IsStable.ite (hN.forget.reparam (u := n) (continuous_projIcc.comp (by fun_prop)))
      ((hF.forget.reparam (u := fun _ => ()) continuous_const).mul ?_ isStable_slice)
      (by fun_prop) continuous_const fun w hw => ?_
    · rw [← he, add_assoc]; simp
    · have h2 : n w = 0 := by simp [n, hw]
      have h3 : w = squashI 0 := Subtype.ext (by simp [squashI, squash, hw])
      rw [h2, h0, h3, slice_squashI]
  have hQ1 (w : Interval) (hw : |(w : ℝ)| = 1) : Q w = 0 := by
    rcases (abs_eq zero_le_one).1 hw with h2 | h2
    · exact (if_neg (by rw [h2]; norm_num)).trans (by rw [slice_of_eq hw]; rfl)
    · have h3 : n w = 1 := by simp [n, h2]
      exact (if_pos (by rw [h2]; norm_num)).trans (by rw [h3, h1])
  have hQ0 (w : Interval) (hw : 0 ≤ (w : ℝ)) : Q w = F * slice w := by
    rcases hw.eq_or_lt with h2 | h2
    · have h3 : w = squashI 0 := Subtype.ext (by simp [squashI, squash, ← h2])
      have h4 : n w = 0 := by simp [n, ← h2]
      exact (if_pos h2.ge).trans (by rw [h4, h0, h3, slice_squashI])
    · exact if_neg h2.not_ge
  have hQn (t : unitInterval) : Q (clamp (-t)) = N t := by
    have h2 : (clamp (-t) : ℝ) = -t := by
      refine congrArg Subtype.val (clamp_coe ⟨-t, ?_, ?_⟩)
      · linarith [t.2.2]
      · linarith [t.2.1]
    have h3 : n (clamp (-t)) = t := by
      change projIcc 0 1 _ (-(clamp (-t) : ℝ)) = t
      rw [h2, neg_neg]
      exact projIcc_val _ t
    exact (if_pos (by rw [h2]; linarith [t.2.1])).trans (congrArg N h3)
  let K : unitInterval → Interval → BasedMap Coordinates Coordinates := fun t w =>
    if (w : ℝ) ≤ 0 then flip * Q (clamp ((1 + t) * -w - t)) * flip else Q (clamp ((1 + t) * w - t))
  have hN' (t : unitInterval) : flip * N t * flip = N t := by
    rw [hN.equivariant rfl, mul_assoc, flip_mul_flip, mul_one]
  have hK : IsStable false e fun p : unitInterval × Interval => K p.1 p.2 := by
    refine IsStable.ite (isStable_conj (hQ.reparam (u := fun p : unitInterval × Interval =>
      clamp ((1 + p.1) * -p.2 - p.1)) (continuous_clamp.comp (by fun_prop))))
      (hQ.reparam (u := fun p : unitInterval × Interval => clamp ((1 + p.1) * p.2 - p.1))
        (continuous_clamp.comp (by fun_prop))) (by fun_prop) continuous_const fun p hp => ?_
    have h2 : (1 + (p.1 : ℝ)) * -p.2 - p.1 = -p.1 := by rw [hp]; ring
    have h3 : (1 + (p.1 : ℝ)) * p.2 - p.1 = -p.1 := by rw [hp]; ring
    rw [h2, h3, hQn, hN']
  have hQc {w : ℝ} (hw : 1 ≤ |w|) : Q (clamp w) = 0 := hQ1 _ (by
    rcases le_abs.1 hw with h | h
    · rw [clamp_of_ge h]; simp
    · rw [clamp_of_le (by linarith)]; simp)
  have hK1 (t : unitInterval) (w : Interval) (hw : |(w : ℝ)| = 1) : K t w = 0 := by
    rcases (abs_eq zero_le_one).1 hw with h2 | h2
    · refine (if_neg (by rw [h2]; norm_num)).trans (hQc ?_)
      rw [h2]; simp
    · refine (if_pos (by rw [h2]; norm_num)).trans ?_
      rw [h2, hQc (by simp), flip_mul_zero_mul]
  have hKf (t : unitInterval) (s : ℝ) :
      flip * K t (squashI s) = K t (squashI (-s)) * flip := by
    have hs : (squashI (-s) : ℝ) = -squashI s := squash_neg s
    simp only [K, hs]
    rcases lt_trichotomy (squashI s : ℝ) 0 with h2 | h2 | h2
    · rw [if_pos h2.le, if_neg (by linarith), ← mul_assoc, ← mul_assoc, flip_mul_flip, one_mul]
    · have h3 : (1 + (t : ℝ)) * 0 - t = -t := by ring
      rw [h2, if_pos le_rfl, if_pos (by simp)]
      simp only [neg_zero, h3, hQn]
      rw [hN', hN.equivariant rfl]
    · rw [if_neg h2.not_ge, if_pos (by linarith), neg_neg, mul_assoc, flip_mul_flip, mul_one]
  have h2 : IsStableMap false d (spread Q) :=
    isStable_spread (T := Unit) (H := fun _ => Q) (hQ.reparam continuous_snd) he (fun _ => hQ1)
      fun h => Bool.noConfusion h
  refine ⟨spread Q, h2, fun t => spread (K t), isStable_spread hK he hK1 fun _ => hKf, ?_, ?_⟩
  · refine ext_place true fun s => ?_
    have h3 : clamp (squashI s) = squashI s := clamp_coe _
    have h4 (w : ℝ) : (1 + ((0 : unitInterval) : ℝ)) * w - ((0 : unitInterval) : ℝ) = w := by simp
    rw [spread_mul_place]
    simp only [K, h4]
    split_ifs with h5
    · have h6 : clamp (-squashI s) = ⟨-squashI s, abs_le.1 (by
          rw [abs_neg]; exact (abs_squash_lt s).le)⟩ := clamp_coe ⟨-squashI s, _⟩
      rw [hQ0 _ (by rw [h6]; exact neg_nonneg.2 h5), ← mul_assoc, hF.equivariant rfl (),
        mul_assoc F, flip_mul_slice, neg_neg, h3, slice_squashI, mul_assoc, mul_assoc,
        flip_mul_flip, mul_one]
    · rw [h3, hQ0 _ (not_le.1 h5).le, slice_squashI]
  · refine ext_place true fun s => ?_
    rw [spread_mul_place, transfer_spread_mul_place hQ1]
    have h3 (w : ℝ) :
        (1 + ((1 : unitInterval) : ℝ)) * w - ((1 : unitInterval) : ℝ) = 2 * w - 1 := by
      rw [Set.Icc.coe_one]; ring
    have h4 : (squashI s : ℝ) = squash s := rfl
    simp only [K, h3, h4]
    split_ifs with h5
    · rw [hQc (w := 2 * squash s - 1) (by rw [abs_of_neg] <;> linarith), zero_union]
      congr 4
      ring
    · push Not at h5
      rw [hQc (w := -(2 * squash s + 1)) (by rw [abs_of_neg] <;> linarith), flip_mul_zero_mul,
        union_zero]

namespace Stem

/-- The Euler class of the sign representation. -/
noncomputable def euler : Stem g (0, -1) := mk (place true 0) isStable_euler

/-- A class whose product with the Euler class vanishes is a transfer. -/
theorem exists_transfer (h : d + (0, -1) = e) (x : Stem true d) (hx : comp h x euler = 0) :
    ∃ z, transfer z = x := by
  induction x using Stem.ind with | h F hF => ?_
  obtain ⟨G, hG, h'⟩ := exists_htp_transfer hF (by rw [← h, add_assoc]; simp) (mk_eq_iff.1 hx)
  exact ⟨mk G hG, mk_eq_iff.2 h'.symm⟩

end Stem

end ComplementaryLemmas.EquivariantStems
