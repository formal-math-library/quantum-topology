import Canon.Lemmas.Braid.Homological.Rel.CoverPoint
import Canon.Lemmas.SingularHomology.GroupRingTorsion

/-!
# Circle actions on thin parts of the Lawrence–Krammer cover

On three kinds of parts of the configuration space of pairs of points of the punctured disc a
circle acts, and the orbits of the action lift to paths in the Lawrence–Krammer cover from a
point to its image under a covering transformation.  Hence that covering transformation,
restricted to the part of the cover over an invariant set of pairs, is homotopic to the identity.
The three actions, for a radius `ε` that is small for the set of marked points:

* one point of the pair is within `ε` of a marked point `p` and strictly nearer to `p` than the
  other point: rotate the nearer point about `p`; the covering transformation is `q`;
* both points are within `4 ε` of a marked point `p`: rotate both about `p`; the covering
  transformation is `q² t²`;
* half the distance of the two points is less than the distance of their midpoint from every
  marked point: turn the pair about its midpoint by a half turn, after shrinking it so that it
  stays in the disc; the covering transformation is `t`.

The homotopies are written down in the coordinates of
`Canon.Lemmas.Braid.Homological.Rel.CoverPoint`: the pair of points and the two logarithms.

## Main definitions and results

* `Braid.LKCover.IsThinRadius`, `Braid.LKCover.exists_isThinRadius`: small radii.
* `Braid.LKCover.homotopic_of_pairData`: a homotopy of self-maps of a part of the cover from a
  continuous family of pairs with logarithms.
* `Braid.LKCover.homotopic_deck_of_rotNear`, `Braid.LKCover.homotopic_deck_of_rotBoth`,
  `Braid.LKCover.homotopic_deck_of_shrinkTurn`: the three homotopies.
-/

open Real

namespace Braid

namespace LKCover

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- A radius `ε` that is small for the set `P` of marked points: it is positive, the discs of
radius `4 ε` about the marked points lie in the closed unit disc, and two distinct marked points
are at least `16 ε` apart. -/
structure IsThinRadius (ε : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < ε
  /-- The disc of radius `4 ε` about a marked point lies in the closed unit disc. -/
  norm_add_le : ∀ p ∈ P, ‖(p : ℂ)‖ + 4 * ε ≤ 1
  /-- Two distinct marked points are at least `16 ε` apart. -/
  le_norm_sub : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 16 * ε ≤ ‖(p : ℂ) - (p' : ℂ)‖

/-- Every finite set of marked points has a small radius. -/
theorem exists_isThinRadius : ∃ ε, IsThinRadius P ε := by
  classical
  have h1 : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ p ∈ P, ‖(p : ℂ)‖ + 4 * ε₁ ≤ 1 := by
    induction P using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    | insert q s _ ih =>
      obtain ⟨ε₁, h0, h⟩ := ih
      have hq : ‖(q : ℂ)‖ < 1 := mem_ball_zero_iff.1 q.2
      refine ⟨min ε₁ ((1 - ‖(q : ℂ)‖) / 4), lt_min h0 (by linarith), fun p hp => ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · have := min_le_right ε₁ ((1 - ‖(p : ℂ)‖) / 4)
        linarith
      · have := min_le_left ε₁ ((1 - ‖(q : ℂ)‖) / 4)
        have := h p hp
        linarith
  have h2 : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 16 * ε₂ ≤ ‖(p : ℂ) - (p' : ℂ)‖ := by
    have key : ∀ s t : Finset (Metric.ball (0 : ℂ) 1), ∃ ε₂ : ℝ, 0 < ε₂ ∧
        ∀ p ∈ s, ∀ p' ∈ t, p ≠ p' → 16 * ε₂ ≤ ‖(p : ℂ) - (p' : ℂ)‖ := by
      intro s t
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_pos, fun p hp => absurd hp (Finset.notMem_empty p)⟩
      | insert q s _ ih =>
        obtain ⟨ε₂, h0, h⟩ := ih
        have hq : ∃ ε₃ : ℝ, 0 < ε₃ ∧ ∀ p' ∈ t, q ≠ p' → 16 * ε₃ ≤ ‖(q : ℂ) - (p' : ℂ)‖ := by
          induction t using Finset.induction_on with
          | empty => exact ⟨1, one_pos, fun p hp => absurd hp (Finset.notMem_empty p)⟩
          | insert r t _ ih' =>
            obtain ⟨ε₃, h0', h'⟩ :=
              ih' (fun p hp p' hp' => h p hp p' (Finset.mem_insert_of_mem hp'))
            by_cases hqr : q = r
            · exact ⟨ε₃, h0', fun p' hp' hne => by
                rcases Finset.mem_insert.1 hp' with rfl | hp'
                · exact absurd hqr hne
                · exact h' p' hp' hne⟩
            · have hpos : 0 < ‖(q : ℂ) - (r : ℂ)‖ :=
                norm_pos_iff.2 (sub_ne_zero.2 fun hh => hqr (Subtype.ext hh))
              refine ⟨min ε₃ (‖(q : ℂ) - (r : ℂ)‖ / 16), lt_min h0' (by linarith),
                fun p' hp' hne => ?_⟩
              rcases Finset.mem_insert.1 hp' with rfl | hp'
              · have := min_le_right ε₃ (‖(q : ℂ) - (p' : ℂ)‖ / 16)
                linarith
              · have := min_le_left ε₃ (‖(q : ℂ) - (r : ℂ)‖ / 16)
                have := h' p' hp' hne
                linarith
        obtain ⟨ε₃, h0', h'⟩ := hq
        refine ⟨min ε₂ ε₃, lt_min h0 h0', fun p hp p' hp' hne => ?_⟩
        rcases Finset.mem_insert.1 hp with rfl | hp
        · have := min_le_right ε₂ ε₃
          have := h' p' hp' hne
          linarith
        · have := min_le_left ε₂ ε₃
          have := h p hp p' hp' hne
          linarith
    exact key P P
  obtain ⟨ε₁, h0, h⟩ := h1
  obtain ⟨ε₂, h0', h'⟩ := h2
  refine ⟨min ε₁ ε₂, lt_min h0 h0', fun p hp => ?_, fun p hp p' hp' hne => ?_⟩
  · have := min_le_left ε₁ ε₂
    have := h p hp
    linarith
  · have := min_le_right ε₁ ε₂
    have := h' p hp p' hp' hne
    linarith

variable {P}

namespace IsThinRadius

variable {ε : ℝ} (hε : IsThinRadius P ε) {p p' : Metric.ball (0 : ℂ) 1}

include hε

/-- A point within `4 ε` of a marked point lies in the closed unit disc. -/
theorem norm_le_one (hp : p ∈ P) {a : ℂ} (ha : ‖a - (p : ℂ)‖ ≤ 4 * ε) : ‖a‖ ≤ 1 := by
  have h1 : ‖a‖ ≤ ‖a - (p : ℂ)‖ + ‖(p : ℂ)‖ := by
    have := _root_.norm_add_le (a - (p : ℂ)) (p : ℂ)
    rwa [sub_add_cancel] at this
  have := hε.norm_add_le p hp
  linarith

/-- A point within `4 ε` of a marked point is at least `12 ε` away from every other marked
point. -/
theorem le_norm_sub_of_near (hp : p ∈ P) (hp' : p' ∈ P) (hne : p' ≠ p) {a : ℂ}
    (ha : ‖a - (p : ℂ)‖ ≤ 4 * ε) : 12 * ε ≤ ‖a - (p' : ℂ)‖ := by
  have h1 : ‖(p' : ℂ) - (p : ℂ)‖ ≤ ‖a - (p : ℂ)‖ + ‖a - (p' : ℂ)‖ := by
    have h := norm_sub_le (a - (p : ℂ)) (a - (p' : ℂ))
    rwa [show a - (p : ℂ) - (a - (p' : ℂ)) = (p' : ℂ) - (p : ℂ) by ring] at h
  have := hε.le_norm_sub p' hp' p hp hne
  linarith

/-- A point within `4 ε` of a marked point differs from every other marked point. -/
theorem sub_ne_zero_of_near (hp : p ∈ P) (hp' : p' ∈ P) (hne : p' ≠ p) {a : ℂ}
    (ha : ‖a - (p : ℂ)‖ ≤ 4 * ε) : a - (p' : ℂ) ≠ 0 := by
  have h1 := hε.le_norm_sub_of_near hp hp' hne ha
  have h2 := hε.pos
  intro h
  rw [h, norm_zero] at h1
  linarith

/-- A point within `4 ε` of a marked point, other than that point, is not marked. -/
theorem notMem_punctures (hp : p ∈ P) {a : ℂ} (ha : ‖a - (p : ℂ)‖ ≤ 4 * ε) (hap : a ≠ (p : ℂ)) :
    a ∉ punctures P := by
  rintro ⟨p', hp', rfl⟩
  by_cases hne : p' = p
  · exact hap (by rw [hne])
  · exact hε.sub_ne_zero_of_near hp hp' hne ha (sub_self _)

/-- For two points `a`, `a'` within `4 ε` of a marked point `p` and another marked point `p'`,
the quotient `(a' - (p' : ℂ)) / (a - (p' : ℂ))` is not a negative real number or zero. -/
theorem div_mem_slitPlane (hp : p ∈ P) (hp' : p' ∈ P) (hne : p' ≠ p) {a a' : ℂ}
    (ha : ‖a - (p : ℂ)‖ ≤ 4 * ε) (ha' : ‖a' - (p : ℂ)‖ ≤ 4 * ε) :
    (a' - (p' : ℂ)) / (a - (p' : ℂ)) ∈ Complex.slitPlane := by
  have h0 := hε.sub_ne_zero_of_near hp hp' hne ha
  have h1 := hε.le_norm_sub_of_near hp hp' hne ha
  have h2 := hε.pos
  have e : (a' - (p' : ℂ)) / (a - (p' : ℂ)) = 1 + (a' - a) / (a - (p' : ℂ)) := by
    field_simp
    ring
  rw [e]
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_div, div_lt_one (by linarith)]
  have h3 : ‖a' - a‖ ≤ ‖a' - (p : ℂ)‖ + ‖a - (p : ℂ)‖ := by
    have h := norm_sub_le (a' - (p : ℂ)) (a - (p : ℂ))
    rwa [show a' - (p : ℂ) - (a - (p : ℂ)) = a' - a by ring] at h
  linarith

end IsThinRadius

/-- If `exp u` is a product of non-zero factors `f p` and `exp (ℓ p) = g p / f p`, then
`exp (u + ∑ p, ℓ p)` is the product of the `g p`. -/
theorem exp_add_sum_eq_prod {ι : Type*} (s : Finset ι) {u : ℂ} {f g ℓ : ι → ℂ}
    (hu : Complex.exp u = ∏ p ∈ s, f p) (hf : ∀ p ∈ s, f p ≠ 0)
    (hℓ : ∀ p ∈ s, Complex.exp (ℓ p) = g p / f p) :
    Complex.exp (u + ∑ p ∈ s, ℓ p) = ∏ p ∈ s, g p := by
  rw [Complex.exp_add, Complex.exp_sum, hu, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [hℓ p hp, mul_div_cancel₀ _ (hf p hp)]

/-- **Homotopies of self-maps of a part of the cover, from data.**  Let `W` be the part of the
cover given by a symmetric condition `S` on the pair of points.  A continuous family of data
`(a, b, u, v)` of points of the cover with `S a b`, parametrised by the unit interval and `W`,
whose members at the times `0` and `1` are the data of the values of two self-maps of `W`, is a
homotopy between these self-maps. -/
theorem homotopic_of_pairData {S : ℂ → ℂ → Prop} (hS : ∀ a b, S a b → S b a)
    (f₀ f₁ : C(pairSet P S, pairSet P S)) (a b u v : unitInterval × pairSet P S → ℂ)
    (ha : Continuous a) (hb : Continuous b) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ z, IsPairData P (a z) (b z) (u z) (v z)) (hmem : ∀ z, S (a z) (b z))
    (h0 : ∀ e, a (0, e) + b (0, e) = PairConfig.pairSum P (f₀ e : LKCover P).1.1 ∧
      u (0, e) = (f₀ e : LKCover P).1.2.1 ∧ v (0, e) = (f₀ e : LKCover P).1.2.2)
    (h1 : ∀ e, a (1, e) + b (1, e) = PairConfig.pairSum P (f₁ e : LKCover P).1.1 ∧
      u (1, e) = (f₁ e : LKCover P).1.2.1 ∧ v (1, e) = (f₁ e : LKCover P).1.2.2) :
    f₀.Homotopic f₁ :=
  ⟨{ toFun := fun z => ⟨ofPair (h z), ofPair_mem_pairSet hS (h z) (hmem z)⟩
     continuous_toFun := (continuous_ofPair ha hb hu hv h).subtype_mk _
     map_zero_left := fun e => Subtype.ext
       (ext_of_pairSum (h0 e).1 (h0 e).2.1 (h0 e).2.2)
     map_one_left := fun e => Subtype.ext
       (ext_of_pairSum (h1 e).1 (h1 e).2.1 (h1 e).2.2) }⟩

/-! ### Rotations about a marked point -/

/-- The rotation of the plane about the point `p` by the angle `2 π θ`. -/
noncomputable def rot (p : ℂ) (θ : ℝ) (a : ℂ) : ℂ :=
  p + Complex.exp ((θ : ℂ) * (2 * π * Complex.I)) * (a - p)

/-- The number `exp (2 π i θ)` has norm `1`. -/
theorem norm_exp_mul_two_pi_I (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * (2 * π * Complex.I))‖ = 1 := by
  rw [show (θ : ℂ) * (2 * π * Complex.I) = ((θ * (2 * π) : ℝ) : ℂ) * Complex.I by
    push_cast
    ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The rotation about `p` multiplies the difference to `p` by `exp (2 π i θ)`. -/
theorem rot_sub (p : ℂ) (θ : ℝ) (a : ℂ) :
    rot p θ a - p = Complex.exp ((θ : ℂ) * (2 * π * Complex.I)) * (a - p) := by
  unfold rot
  ring

/-- A rotation about `p` preserves the distance to `p`. -/
theorem norm_rot_sub (p : ℂ) (θ : ℝ) (a : ℂ) : ‖rot p θ a - p‖ = ‖a - p‖ := by
  rw [rot_sub, norm_mul, norm_exp_mul_two_pi_I, one_mul]

/-- The rotation by the angle `0` is the identity. -/
@[simp]
theorem rot_zero (p a : ℂ) : rot p 0 a = a := by
  simp [rot]

/-- The rotation by the full angle `2 π` is the identity. -/
@[simp]
theorem rot_one (p a : ℂ) : rot p 1 a = a := by
  simp [rot, Complex.exp_two_pi_mul_I]

/-- A rotation about `p` moves no point onto `p`. -/
theorem rot_ne (p : ℂ) (θ : ℝ) {a : ℂ} (ha : a ≠ p) : rot p θ a ≠ p := by
  intro h
  have h1 := norm_rot_sub p θ a
  rw [h, sub_self, norm_zero] at h1
  exact ha (sub_eq_zero.1 (norm_eq_zero.1 h1.symm))

/-- The rotation about `p` is continuous in the angle and the point. -/
theorem continuous_rot (p : ℂ) {Z : Type*} [TopologicalSpace Z] {θ : Z → ℝ} {a : Z → ℂ}
    (hθ : Continuous θ) (ha : Continuous a) : Continuous fun z => rot p (θ z) (a z) := by
  unfold rot
  fun_prop

/-- A marked point is not one of the two points under a point of the cover. -/
theorem firstPt_ne (e : LKCover P) {p : Metric.ball (0 : ℂ) 1} (hp : p ∈ P) :
    firstPt P e ≠ (p : ℂ) := fun h =>
  firstPt_not_mem P e ⟨p, hp, h.symm⟩

/-- A marked point is not the second of the two points under a point of the cover. -/
theorem secondPt_ne (e : LKCover P) {p : Metric.ball (0 : ℂ) 1} (hp : p ∈ P) :
    secondPt P e ≠ (p : ℂ) := fun h =>
  secondPt_not_mem P e ⟨p, hp, h.symm⟩

open scoped Classical in
/-- **Rotating both points about a marked point.**  For a point `(c, u, v)` of the cover whose
two points `x`, `y` lie within `4 ε` of the marked point `p`, the pair rotated about `p` by the
angle `2 π θ` carries the logarithms `u + 4 π i θ + ∑ (log ((x' - p') / (x - p')) + log ((y' -
p') / (y - p')))`, the sum over the other marked points `p'`, and `v + 4 π i θ`. -/
theorem isPairData_rotBoth {ε : ℝ} (hε : IsThinRadius P ε) {p : Metric.ball (0 : ℂ) 1}
    (hp : p ∈ P) (e : LKCover P) (hx : ‖firstPt P e - (p : ℂ)‖ < 4 * ε)
    (hy : ‖secondPt P e - (p : ℂ)‖ < 4 * ε) (θ : ℝ) :
    IsPairData P (rot p θ (firstPt P e)) (rot p θ (secondPt P e))
      (e.1.2.1 + ∑ p' ∈ P, if p' = p then 2 * ((θ : ℂ) * (2 * π * Complex.I)) else
        Complex.log ((rot p θ (firstPt P e) - (p' : ℂ)) / (firstPt P e - (p' : ℂ))) +
          Complex.log ((rot p θ (secondPt P e) - (p' : ℂ)) / (secondPt P e - (p' : ℂ))))
      (e.1.2.2 + 2 * ((θ : ℂ) * (2 * π * Complex.I))) := by
  have hx' : ‖rot p θ (firstPt P e) - (p : ℂ)‖ ≤ 4 * ε := by
    rw [norm_rot_sub]
    exact hx.le
  have hy' : ‖rot p θ (secondPt P e) - (p : ℂ)‖ ≤ 4 * ε := by
    rw [norm_rot_sub]
    exact hy.le
  have hxP : ∀ p' ∈ P, firstPt P e - (p' : ℂ) ≠ 0 := fun p' hp' =>
    sub_ne_zero.2 (firstPt_ne e hp')
  have hyP : ∀ p' ∈ P, secondPt P e - (p' : ℂ) ≠ 0 := fun p' hp' =>
    sub_ne_zero.2 (secondPt_ne e hp')
  refine ⟨hε.norm_le_one hp hx', hε.norm_le_one hp hy',
    hε.notMem_punctures hp hx' (rot_ne _ θ (firstPt_ne e hp)),
    hε.notMem_punctures hp hy' (rot_ne _ θ (secondPt_ne e hp)), ?_, ?_⟩
  · refine exp_add_sum_eq_prod P (f := fun p' => (firstPt P e - (p' : ℂ)) *
      (secondPt P e - (p' : ℂ))) (exp_fst P e) (fun p' hp' => mul_ne_zero (hxP p' hp') (hyP p' hp'))
      fun p' hp' => ?_
    by_cases h : p' = p
    · subst h
      rw [if_pos rfl, rot_sub, rot_sub, two_mul, Complex.exp_add]
      have h1 := hxP p' hp'
      have h2 := hyP p' hp'
      field_simp
    · rw [if_neg h, Complex.exp_add, Complex.exp_log, Complex.exp_log, div_mul_div_comm]
      · exact div_ne_zero (hε.sub_ne_zero_of_near hp hp' h hy') (hyP p' hp')
      · exact div_ne_zero (hε.sub_ne_zero_of_near hp hp' h hx') (hxP p' hp')
  · rw [Complex.exp_add, exp_snd P e, two_mul, Complex.exp_add]
    unfold rot
    ring

open scoped Classical in
/-- **The circle action by rotation of both points about a marked point.**  Let `W` be a part
of the cover given by a symmetric condition `S` on the pair of points such that both points of a
pair in `S` lie within `4 ε` of the marked point `p`, and such that `S` is invariant under the
rotations about `p`.  Then the covering transformation `q² t²` of `W` is homotopic to the
identity of `W`. -/
theorem homotopic_deck_of_rotBoth {ε : ℝ} (hε : IsThinRadius P ε) {p : Metric.ball (0 : ℂ) 1}
    (hp : p ∈ P) {S : ℂ → ℂ → Prop} (hS : ∀ a b, S a b → S b a)
    (hsub : ∀ a b, S a b → ‖a - (p : ℂ)‖ < 4 * ε ∧ ‖b - (p : ℂ)‖ < 4 * ε)
    (hrot : ∀ a b θ, S a b → S (rot p θ a) (rot p θ b)) :
    (ContinuousMap.id (pairSet P S)).Homotopic
      (SingularHomology.restrictAct (deck P) (mapsTo_deck_pairSet hS)
        (Multiplicative.ofAdd ((2 : ℤ), (2 : ℤ)))) := by
  have hθ : Continuous fun z : unitInterval × pairSet P S => ((z.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have hθ' : Continuous fun z : unitInterval × pairSet P S => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous fun z : unitInterval × pairSet P S => firstPt P (z.2 : LKCover P) :=
    (continuous_firstPt P).comp (continuous_subtype_val.comp continuous_snd)
  have hy : Continuous fun z : unitInterval × pairSet P S => secondPt P (z.2 : LKCover P) :=
    (continuous_secondPt P).comp (continuous_subtype_val.comp continuous_snd)
  have hval : Continuous fun e : LKCover P => e.1 := continuous_subtype_val
  have he : Continuous fun z : unitInterval × pairSet P S => (z.2 : LKCover P) :=
    continuous_subtype_val.comp continuous_snd
  have hu : Continuous fun z : unitInterval × pairSet P S => (z.2 : LKCover P).1.2.1 :=
    (continuous_fst.comp (continuous_snd.comp hval)).comp he
  have hv : Continuous fun z : unitInterval × pairSet P S => (z.2 : LKCover P).1.2.2 :=
    (continuous_snd.comp (continuous_snd.comp hval)).comp he
  have hnear : ∀ z : unitInterval × pairSet P S,
      ‖firstPt P (z.2 : LKCover P) - (p : ℂ)‖ < 4 * ε ∧
        ‖secondPt P (z.2 : LKCover P) - (p : ℂ)‖ < 4 * ε := fun z => hsub _ _ z.2.2
  refine homotopic_of_pairData hS _ _
    (fun z => rot p (z.1 : ℝ) (firstPt P (z.2 : LKCover P)))
    (fun z => rot p (z.1 : ℝ) (secondPt P (z.2 : LKCover P)))
    (fun z => (z.2 : LKCover P).1.2.1 + ∑ p' ∈ P,
      if p' = p then 2 * (((z.1 : ℝ) : ℂ) * (2 * π * Complex.I)) else
        Complex.log ((rot p (z.1 : ℝ) (firstPt P (z.2 : LKCover P)) - (p' : ℂ)) /
            (firstPt P (z.2 : LKCover P) - (p' : ℂ))) +
          Complex.log ((rot p (z.1 : ℝ) (secondPt P (z.2 : LKCover P)) - (p' : ℂ)) /
            (secondPt P (z.2 : LKCover P) - (p' : ℂ))))
    (fun z => (z.2 : LKCover P).1.2.2 + 2 * (((z.1 : ℝ) : ℂ) * (2 * π * Complex.I)))
    (continuous_rot _ hθ' hx) (continuous_rot _ hθ' hy) ?_ ?_
    (fun z => isPairData_rotBoth hε hp _ (hnear z).1 (hnear z).2 _)
    (fun z => hrot _ _ _ z.2.2) (fun e => ⟨?_, ?_, ?_⟩) (fun e => ⟨?_, ?_, ?_⟩)
  · refine hu.add (continuous_finsetSum _ fun p' hp' => ?_)
    by_cases h : p' = p
    · simp only [if_pos h]
      fun_prop
    · simp only [if_neg h]
      refine Continuous.add (Continuous.clog ?_ fun z => ?_) (Continuous.clog ?_ fun z => ?_)
      · exact ((continuous_rot _ hθ' hx).sub continuous_const).div (hx.sub continuous_const)
          fun z => sub_ne_zero.2 (firstPt_ne _ hp')
      · exact hε.div_mem_slitPlane hp hp' h (hnear z).1.le
          (by rw [norm_rot_sub]; exact (hnear z).1.le)
      · exact ((continuous_rot _ hθ' hy).sub continuous_const).div (hy.sub continuous_const)
          fun z => sub_ne_zero.2 (secondPt_ne _ hp')
      · exact hε.div_mem_slitPlane hp hp' h (hnear z).2.le
          (by rw [norm_rot_sub]; exact (hnear z).2.le)
  · exact hv.add (by fun_prop)
  · show rot p ((0 : unitInterval) : ℝ) _ + rot p ((0 : unitInterval) : ℝ) _ = _
    rw [Set.Icc.coe_zero, rot_zero, rot_zero]
    exact firstPt_add_secondPt P _
  · show (e : LKCover P).1.2.1 + _ = (e : LKCover P).1.2.1
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun p' hp' => ?_
    by_cases h : p' = p
    · rw [if_pos h]
      simp
    · rw [if_neg h, Set.Icc.coe_zero, rot_zero, rot_zero,
        div_self (sub_ne_zero.2 (firstPt_ne _ hp')),
        div_self (sub_ne_zero.2 (secondPt_ne _ hp')), Complex.log_one, add_zero]
  · show (e : LKCover P).1.2.2 + _ = (e : LKCover P).1.2.2
    simp
  · show rot p ((1 : unitInterval) : ℝ) _ + rot p ((1 : unitInterval) : ℝ) _ = _
    rw [Set.Icc.coe_one, rot_one, rot_one]
    exact firstPt_add_secondPt P _
  · show (e : LKCover P).1.2.1 + _ =
      (e : LKCover P).1.2.1 + (((2 : ℤ) : ℂ)) * ((2 : ℂ) * π * Complex.I)
    congr 1
    rw [Finset.sum_eq_single p]
    · rw [if_pos rfl, Set.Icc.coe_one]
      push_cast
      ring
    · intro p' hp' h
      rw [if_neg h, Set.Icc.coe_one, rot_one, rot_one,
        div_self (sub_ne_zero.2 (firstPt_ne _ hp')),
        div_self (sub_ne_zero.2 (secondPt_ne _ hp')), Complex.log_one, add_zero]
    · exact fun h => absurd hp h
  · show (e : LKCover P).1.2.2 + _ =
      (e : LKCover P).1.2.2 + (((2 : ℤ) : ℂ)) * ((2 : ℂ) * π * Complex.I)
    rw [Set.Icc.coe_one]
    push_cast
    ring

/-! ### Rotating the point that is nearer to a marked point -/

variable (P) in
/-- The point under a point of the cover that is nearer to `p`: the first point if it is
strictly nearer to `p` than the second point, and the second point otherwise. -/
noncomputable def nearPt (p : ℂ) (e : LKCover P) : ℂ :=
  if ‖firstPt P e - p‖ < ‖secondPt P e - p‖ then firstPt P e else secondPt P e

variable (P) in
/-- The point under a point of the cover that is farther from `p`: the second point if the first
point is strictly nearer to `p`, and the first point otherwise. -/
noncomputable def farPt (p : ℂ) (e : LKCover P) : ℂ :=
  if ‖firstPt P e - p‖ < ‖secondPt P e - p‖ then secondPt P e else firstPt P e

/-- The nearer and the farther point are the two points under a point of the cover. -/
theorem nearPt_farPt_cases (p : ℂ) (e : LKCover P) :
    (nearPt P p e = firstPt P e ∧ farPt P p e = secondPt P e) ∨
      (nearPt P p e = secondPt P e ∧ farPt P p e = firstPt P e) := by
  unfold nearPt farPt
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- If one of the two points under a point of the cover is within `ε` of `p` and strictly nearer
to `p` than the other, then it is the nearer point. -/
theorem norm_nearPt_sub_lt {p : ℂ} {ε : ℝ} {e : LKCover P}
    (h : (‖firstPt P e - p‖ < ε ∧ ‖firstPt P e - p‖ < ‖secondPt P e - p‖) ∨
      (‖secondPt P e - p‖ < ε ∧ ‖secondPt P e - p‖ < ‖firstPt P e - p‖)) :
    ‖nearPt P p e - p‖ < ε ∧ ‖nearPt P p e - p‖ < ‖farPt P p e - p‖ := by
  unfold nearPt farPt
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h2, if_pos h2]
    exact ⟨h1, h2⟩
  · rw [if_neg (not_lt.2 h2.le), if_neg (not_lt.2 h2.le)]
    exact ⟨h1, h2⟩

/-- The nearer point depends continuously on the point of the cover, where the two points are
not equally far from `p`. -/
theorem continuous_nearPt {Z : Type*} [TopologicalSpace Z] {f : Z → LKCover P}
    (hf : Continuous f) (p : ℂ)
    (hne : ∀ z, ‖firstPt P (f z) - p‖ ≠ ‖secondPt P (f z) - p‖) :
    Continuous fun z => nearPt P p (f z) := by
  have h1 : Continuous fun z => ‖firstPt P (f z) - p‖ :=
    (((continuous_firstPt P).comp hf).sub continuous_const).norm
  have h2 : Continuous fun z => ‖secondPt P (f z) - p‖ :=
    (((continuous_secondPt P).comp hf).sub continuous_const).norm
  exact Continuous.if (fun z hz => absurd (frontier_lt_subset_eq h1 h2 hz) (hne z))
    ((continuous_firstPt P).comp hf) ((continuous_secondPt P).comp hf)

/-- The farther point depends continuously on the point of the cover, where the two points are
not equally far from `p`. -/
theorem continuous_farPt {Z : Type*} [TopologicalSpace Z] {f : Z → LKCover P}
    (hf : Continuous f) (p : ℂ)
    (hne : ∀ z, ‖firstPt P (f z) - p‖ ≠ ‖secondPt P (f z) - p‖) :
    Continuous fun z => farPt P p (f z) := by
  have h1 : Continuous fun z => ‖firstPt P (f z) - p‖ :=
    (((continuous_firstPt P).comp hf).sub continuous_const).norm
  have h2 : Continuous fun z => ‖secondPt P (f z) - p‖ :=
    (((continuous_secondPt P).comp hf).sub continuous_const).norm
  exact Continuous.if (fun z hz => absurd (frontier_lt_subset_eq h1 h2 hz) (hne z))
    ((continuous_secondPt P).comp hf) ((continuous_firstPt P).comp hf)

open scoped Classical in
/-- **Rotating the nearer point about a marked point.**  Let `n`, `f` be the two points under a
point `(c, u, v)` of the cover, with `n` within `ε` of the marked point `p` and strictly nearer
to `p` than `f`.  The pair of `n` rotated about `p` by the angle `2 π θ` and of `f` carries the
logarithms `u + 2 π i θ + ∑ log ((n' - p') / (n - p'))`, the sum over the other marked points
`p'`, and `v + 2 (log (1 - exp (2 π i θ) w) - log (1 - w))` with `w = (n - p) / (f - p)`. -/
theorem isPairData_rotNear {ε : ℝ} (hε : IsThinRadius P ε) {p : Metric.ball (0 : ℂ) 1}
    (hp : p ∈ P) (e : LKCover P) {n f : ℂ}
    (hnf : (n = firstPt P e ∧ f = secondPt P e) ∨ (n = secondPt P e ∧ f = firstPt P e))
    (hn : ‖n - (p : ℂ)‖ < ε) (hlt : ‖n - (p : ℂ)‖ < ‖f - (p : ℂ)‖) (θ : ℝ) :
    IsPairData P (rot p θ n) f
      (e.1.2.1 + ∑ p' ∈ P, if p' = p then (θ : ℂ) * (2 * π * Complex.I) else
        Complex.log ((rot p θ n - (p' : ℂ)) / (n - (p' : ℂ))))
      (e.1.2.2 + 2 * (Complex.log (1 - Complex.exp ((θ : ℂ) * (2 * π * Complex.I)) *
          ((n - (p : ℂ)) / (f - (p : ℂ)))) - Complex.log (1 - (n - (p : ℂ)) / (f - (p : ℂ))))) := by
  have h0 := hε.pos
  have hnP : ∀ p' ∈ P, n - (p' : ℂ) ≠ 0 := fun p' hp' => by
    rcases hnf with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact sub_ne_zero.2 (firstPt_ne e hp')
    · exact sub_ne_zero.2 (secondPt_ne e hp')
  have hfP : ∀ p' ∈ P, f - (p' : ℂ) ≠ 0 := fun p' hp' => by
    rcases hnf with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact sub_ne_zero.2 (secondPt_ne e hp')
    · exact sub_ne_zero.2 (firstPt_ne e hp')
  have hf1 : ‖f‖ ≤ 1 := by
    rcases hnf with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact norm_secondPt_le P e
    · exact norm_firstPt_le P e
  have hfm : f ∉ punctures P := by
    rcases hnf with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact secondPt_not_mem P e
    · exact firstPt_not_mem P e
  have hprod : Complex.exp e.1.2.1 = ∏ p' ∈ P, ((n - (p' : ℂ)) * (f - (p' : ℂ))) := by
    rcases hnf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact exp_fst P e
    · rw [exp_fst P e]
      exact Finset.prod_congr rfl fun _ _ => mul_comm _ _
  have hsq : Complex.exp e.1.2.2 = (n - f) ^ 2 := by
    rcases hnf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact exp_snd P e
    · rw [exp_snd P e]
      ring
  have hn' : ‖rot p θ n - (p : ℂ)‖ ≤ 4 * ε := by
    rw [norm_rot_sub]
    linarith
  have hn4 : ‖n - (p : ℂ)‖ ≤ 4 * ε := by linarith
  have hnp : n ≠ (p : ℂ) := sub_ne_zero.1 (hnP p hp)
  have hfp : f - (p : ℂ) ≠ 0 := hfP p hp
  set ζ := Complex.exp ((θ : ℂ) * (2 * π * Complex.I)) with hζ
  have hζ1 : ‖ζ‖ = 1 := norm_exp_mul_two_pi_I θ
  have hw : ‖(n - (p : ℂ)) / (f - (p : ℂ))‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hfp)]
    exact hlt
  have hw1 : 1 - (n - (p : ℂ)) / (f - (p : ℂ)) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hw
    exact lt_irrefl _ hw
  have hw2 : 1 - ζ * ((n - (p : ℂ)) / (f - (p : ℂ))) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    have h' := congrArg norm h
    rw [norm_one, norm_mul, hζ1, one_mul] at h'
    rw [← h'] at hw
    exact lt_irrefl _ hw
  refine ⟨hε.norm_le_one hp hn', hf1, hε.notMem_punctures hp hn' (rot_ne _ θ hnp), hfm, ?_, ?_⟩
  · refine exp_add_sum_eq_prod P (f := fun p' => (n - (p' : ℂ)) * (f - (p' : ℂ))) hprod
      (fun p' hp' => mul_ne_zero (hnP p' hp') (hfP p' hp')) fun p' hp' => ?_
    by_cases h : p' = p
    · subst h
      rw [if_pos rfl, rot_sub]
      have h1 := hnP p' hp'
      field_simp
    · rw [if_neg h, Complex.exp_log
        (div_ne_zero (hε.sub_ne_zero_of_near hp hp' h hn') (hnP p' hp'))]
      have h1 := hnP p' hp'
      have h2 := hfP p' hp'
      field_simp
  · rw [Complex.exp_add, hsq, two_mul, Complex.exp_add, Complex.exp_sub, Complex.exp_log hw2,
      Complex.exp_log hw1]
    have hnf' : f - n ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [h] at hlt
      exact lt_irrefl _ hlt
    have e1 : 1 - (n - (p : ℂ)) / (f - (p : ℂ)) = (f - n) / (f - (p : ℂ)) := by
      field_simp
      ring
    have e2 : 1 - ζ * ((n - (p : ℂ)) / (f - (p : ℂ))) = (f - rot p θ n) / (f - (p : ℂ)) := by
      unfold rot
      rw [← hζ]
      field_simp
      ring
    rw [e1, e2]
    field_simp
    ring

open scoped Classical in
/-- **The circle action by rotation of the nearer point about a marked point.**  Let `W` be a
part of the cover given by a symmetric condition `S` on the pair of points such that one point
of a pair in `S` lies within `ε` of the marked point `p` and is strictly nearer to `p` than the
other, and such that `S` is invariant under the rotations of the nearer point about `p`.  Then
the covering transformation `q` of `W` is homotopic to the identity of `W`. -/
theorem homotopic_deck_of_rotNear {ε : ℝ} (hε : IsThinRadius P ε) {p : Metric.ball (0 : ℂ) 1}
    (hp : p ∈ P) {S : ℂ → ℂ → Prop} (hS : ∀ a b, S a b → S b a)
    (hsub : ∀ a b, S a b → (‖a - (p : ℂ)‖ < ε ∧ ‖a - (p : ℂ)‖ < ‖b - (p : ℂ)‖) ∨
      (‖b - (p : ℂ)‖ < ε ∧ ‖b - (p : ℂ)‖ < ‖a - (p : ℂ)‖))
    (hrot : ∀ a b θ, ‖a - (p : ℂ)‖ < ε → ‖a - (p : ℂ)‖ < ‖b - (p : ℂ)‖ → S a b →
      S (rot p θ a) b) :
    (ContinuousMap.id (pairSet P S)).Homotopic
      (SingularHomology.restrictAct (deck P) (mapsTo_deck_pairSet hS)
        (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))) := by
  have h0 := hε.pos
  have hθ : Continuous fun z : unitInterval × pairSet P S => ((z.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have hθ' : Continuous fun z : unitInterval × pairSet P S => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hval : Continuous fun e : LKCover P => e.1 := continuous_subtype_val
  have he : Continuous fun z : unitInterval × pairSet P S => (z.2 : LKCover P) :=
    continuous_subtype_val.comp continuous_snd
  have hu : Continuous fun z : unitInterval × pairSet P S => (z.2 : LKCover P).1.2.1 :=
    (continuous_fst.comp (continuous_snd.comp hval)).comp he
  have hv : Continuous fun z : unitInterval × pairSet P S => (z.2 : LKCover P).1.2.2 :=
    (continuous_snd.comp (continuous_snd.comp hval)).comp he
  have hA : ∀ z : unitInterval × pairSet P S,
      (‖firstPt P (z.2 : LKCover P) - (p : ℂ)‖ < ε ∧
        ‖firstPt P (z.2 : LKCover P) - (p : ℂ)‖ < ‖secondPt P (z.2 : LKCover P) - (p : ℂ)‖) ∨
      (‖secondPt P (z.2 : LKCover P) - (p : ℂ)‖ < ε ∧
        ‖secondPt P (z.2 : LKCover P) - (p : ℂ)‖ < ‖firstPt P (z.2 : LKCover P) - (p : ℂ)‖) :=
    fun z => hsub _ _ z.2.2
  have hne : ∀ z : unitInterval × pairSet P S,
      ‖firstPt P (z.2 : LKCover P) - (p : ℂ)‖ ≠ ‖secondPt P (z.2 : LKCover P) - (p : ℂ)‖ :=
    fun z => by
      rcases hA z with ⟨-, h⟩ | ⟨-, h⟩
      · exact h.ne
      · exact h.ne'
  have hn : Continuous fun z : unitInterval × pairSet P S => nearPt P p (z.2 : LKCover P) :=
    continuous_nearPt he p hne
  have hf : Continuous fun z : unitInterval × pairSet P S => farPt P p (z.2 : LKCover P) :=
    continuous_farPt he p hne
  have hnear := fun z : unitInterval × pairSet P S => norm_nearPt_sub_lt (hA z)
  have hcases := fun z : unitInterval × pairSet P S => nearPt_farPt_cases (p : ℂ) (z.2 : LKCover P)
  have hnP : ∀ (z : unitInterval × pairSet P S) (p' : Metric.ball (0 : ℂ) 1), p' ∈ P →
      nearPt P p (z.2 : LKCover P) - (p' : ℂ) ≠ 0 := fun z p' hp' => by
    rcases hcases z with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
      exact sub_ne_zero.2 (firstPt_ne _ hp')
    · rw [h]
      exact sub_ne_zero.2 (secondPt_ne _ hp')
  have hfp : ∀ z : unitInterval × pairSet P S, farPt P p (z.2 : LKCover P) - (p : ℂ) ≠ 0 :=
    fun z h => by
      have h1 := (hnear z).2
      rw [h, norm_zero] at h1
      exact absurd h1 (not_lt.2 (norm_nonneg _))
  have hw : Continuous fun z : unitInterval × pairSet P S =>
      (nearPt P p (z.2 : LKCover P) - (p : ℂ)) / (farPt P p (z.2 : LKCover P) - (p : ℂ)) :=
    (hn.sub continuous_const).div (hf.sub continuous_const) hfp
  have hw1 : ∀ z : unitInterval × pairSet P S,
      ‖(nearPt P p (z.2 : LKCover P) - (p : ℂ)) / (farPt P p (z.2 : LKCover P) - (p : ℂ))‖ < 1 :=
    fun z => by
      rw [norm_div, div_lt_one (norm_pos_iff.2 (hfp z))]
      exact (hnear z).2
  have hSnf : ∀ z : unitInterval × pairSet P S,
      S (nearPt P p (z.2 : LKCover P)) (farPt P p (z.2 : LKCover P)) := fun z => by
    rcases hcases z with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact z.2.2
    · rw [h1, h2]
      exact hS _ _ z.2.2
  have hsum : ∀ z : unitInterval × pairSet P S,
      nearPt P p (z.2 : LKCover P) + farPt P p (z.2 : LKCover P) =
        PairConfig.pairSum P (z.2 : LKCover P).1.1 := fun z => by
    rw [← firstPt_add_secondPt]
    rcases hcases z with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  refine homotopic_of_pairData hS _ _
    (fun z => rot p (z.1 : ℝ) (nearPt P p (z.2 : LKCover P)))
    (fun z => farPt P p (z.2 : LKCover P))
    (fun z => (z.2 : LKCover P).1.2.1 + ∑ p' ∈ P,
      if p' = p then ((z.1 : ℝ) : ℂ) * (2 * π * Complex.I) else
        Complex.log ((rot p (z.1 : ℝ) (nearPt P p (z.2 : LKCover P)) - (p' : ℂ)) /
            (nearPt P p (z.2 : LKCover P) - (p' : ℂ))))
    (fun z => (z.2 : LKCover P).1.2.2 + 2 * (Complex.log (1 -
        Complex.exp (((z.1 : ℝ) : ℂ) * (2 * π * Complex.I)) *
          ((nearPt P p (z.2 : LKCover P) - (p : ℂ)) / (farPt P p (z.2 : LKCover P) - (p : ℂ)))) -
      Complex.log (1 - (nearPt P p (z.2 : LKCover P) - (p : ℂ)) /
        (farPt P p (z.2 : LKCover P) - (p : ℂ)))))
    (continuous_rot _ hθ' hn) hf ?_ ?_
    (fun z => isPairData_rotNear hε hp _ ((hcases z).imp id id) (hnear z).1 (hnear z).2 _)
    (fun z => hrot _ _ _ (hnear z).1 (hnear z).2 (hSnf z))
    (fun e => ⟨?_, ?_, ?_⟩) (fun e => ⟨?_, ?_, ?_⟩)
  · refine hu.add (continuous_finsetSum _ fun p' hp' => ?_)
    by_cases h : p' = p
    · simp only [if_pos h]
      fun_prop
    · simp only [if_neg h]
      refine Continuous.clog ?_ fun z => ?_
      · exact ((continuous_rot _ hθ' hn).sub continuous_const).div (hn.sub continuous_const)
          fun z => hnP z p' hp'
      · exact hε.div_mem_slitPlane hp hp' h (by linarith [(hnear z).1])
          (by rw [norm_rot_sub]; linarith [(hnear z).1])
  · refine hv.add (continuous_const.mul (Continuous.sub (Continuous.clog ?_ fun z => ?_)
      (Continuous.clog ?_ fun z => ?_)))
    · exact continuous_const.sub ((Complex.continuous_exp.comp (hθ.mul continuous_const)).mul hw)
    · rw [sub_eq_add_neg]
      apply Complex.mem_slitPlane_of_norm_lt_one
      rw [norm_neg, norm_mul, norm_exp_mul_two_pi_I, one_mul]
      exact hw1 z
    · exact continuous_const.sub hw
    · rw [sub_eq_add_neg]
      apply Complex.mem_slitPlane_of_norm_lt_one
      rw [norm_neg]
      exact hw1 z
  · show rot p ((0 : unitInterval) : ℝ) _ + _ = _
    rw [Set.Icc.coe_zero, rot_zero]
    exact hsum (0, e)
  · show (e : LKCover P).1.2.1 + _ = (e : LKCover P).1.2.1
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun p' hp' => ?_
    by_cases h : p' = p
    · rw [if_pos h]
      simp
    · rw [if_neg h, Set.Icc.coe_zero, rot_zero, div_self (hnP (0, e) p' hp'), Complex.log_one]
  · show (e : LKCover P).1.2.2 + _ = (e : LKCover P).1.2.2
    simp
  · show rot p ((1 : unitInterval) : ℝ) _ + _ = _
    rw [Set.Icc.coe_one, rot_one]
    exact hsum (1, e)
  · show (e : LKCover P).1.2.1 + _ =
      (e : LKCover P).1.2.1 + (((1 : ℤ) : ℂ)) * ((2 : ℂ) * π * Complex.I)
    congr 1
    rw [Finset.sum_eq_single p]
    · rw [if_pos rfl, Set.Icc.coe_one]
      push_cast
      ring
    · intro p' hp' h
      rw [if_neg h, Set.Icc.coe_one, rot_one, div_self (hnP (1, e) p' hp'), Complex.log_one]
    · exact fun h => absurd hp h
  · show (e : LKCover P).1.2.2 + _ =
      (e : LKCover P).1.2.2 + (((0 : ℤ) : ℂ)) * ((2 : ℂ) * π * Complex.I)
    rw [Set.Icc.coe_one]
    simp [Complex.exp_two_pi_mul_I]

/-! ### Shrinking and turning a pair of points about its midpoint -/

variable (P) in
/-- Half the distance of the two points `a`, `b` is less than the distance of their midpoint
from every marked point. -/
def IsApart (a b : ℂ) : Prop :=
  ∀ p ∈ P, ‖(a - b) / 2‖ < ‖(a + b) / 2 - (p : ℂ)‖

variable (P) in
/-- The midpoint of the two points under a point of the cover. -/
noncomputable def midPt (e : LKCover P) : ℂ :=
  (firstPt P e + secondPt P e) / 2

variable (P) in
/-- Half the difference of the two points under a point of the cover. -/
noncomputable def halfGap (e : LKCover P) : ℂ :=
  (firstPt P e - secondPt P e) / 2

variable (P) in
/-- The change of the first logarithm when the pair under a point of the cover is shrunk towards
its midpoint by the factor `c` and turned about it by the angle `π θ`. -/
noncomputable def turnLog (c θ : ℝ) (e : LKCover P) : ℂ :=
  ∑ p ∈ P, (Complex.log (1 - ((c : ℂ) * Complex.exp ((θ : ℂ) * (π * Complex.I))) ^ 2 *
      (halfGap P e / (midPt P e - (p : ℂ))) ^ 2) -
    Complex.log (1 - (halfGap P e / (midPt P e - (p : ℂ))) ^ 2))

/-- The number `exp (π i θ)` has norm `1`. -/
theorem norm_exp_mul_pi_I (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * (π * Complex.I))‖ = 1 := by
  rw [show (θ : ℂ) * (π * Complex.I) = ((θ * π : ℝ) : ℂ) * Complex.I by
    push_cast
    ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The midpoint of the two points is a continuous function on the cover. -/
theorem continuous_midPt : Continuous (midPt P) :=
  ((continuous_firstPt P).add (continuous_secondPt P)).div_const 2

/-- Half the difference of the two points is a continuous function on the cover. -/
theorem continuous_halfGap : Continuous (halfGap P) :=
  ((continuous_firstPt P).sub (continuous_secondPt P)).div_const 2

/-- Half the difference of the two points under a point of the cover is not zero. -/
theorem halfGap_ne_zero (e : LKCover P) : halfGap P e ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 (firstPt_ne_secondPt P e)) two_ne_zero

/-- The midpoint of a pair whose half distance is less than the distance of the midpoint from
the marked points is not marked. -/
theorem IsApart.midPt_sub_ne_zero {e : LKCover P}
    (h : IsApart P (firstPt P e) (secondPt P e)) {p : Metric.ball (0 : ℂ) 1} (hp : p ∈ P) :
    midPt P e - (p : ℂ) ≠ 0 := fun h0 => by
  have h1 : ‖halfGap P e‖ < ‖midPt P e - (p : ℂ)‖ := h p hp
  rw [h0, norm_zero] at h1
  exact absurd h1 (not_lt.2 (norm_nonneg _))

/-- The square of the quotient of half the difference by the difference of the midpoint and a
marked point has norm less than one, for a pair whose half distance is less than the distance
of the midpoint from the marked points. -/
theorem IsApart.norm_div_sq_lt {e : LKCover P}
    (h : IsApart P (firstPt P e) (secondPt P e)) {p : Metric.ball (0 : ℂ) 1} (hp : p ∈ P) :
    ‖(halfGap P e / (midPt P e - (p : ℂ))) ^ 2‖ < 1 := by
  have h1 : ‖halfGap P e‖ < ‖midPt P e - (p : ℂ)‖ := h p hp
  have h0 := norm_nonneg (halfGap P e)
  rw [norm_pow, norm_div]
  have h4 : ‖halfGap P e‖ / ‖midPt P e - (p : ℂ)‖ < 1 := by
    rw [div_lt_one (by linarith)]
    exact h1
  have h5 : 0 ≤ ‖halfGap P e‖ / ‖midPt P e - (p : ℂ)‖ := by positivity
  nlinarith

/-- The closed unit disc contains the points `m + c η d`, for the midpoint `m` and half the
difference `d` of two of its points, when `η = ± 1` and `0 ≤ c ≤ 1`, and when `|η| = 1` and
`0 ≤ c ≤ |d| / 2`. -/
theorem norm_midPt_add_le (e : LKCover P) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {η : ℂ}
    (hη : ‖η‖ = 1) (h : η = 1 ∨ η = -1 ∨ c ≤ ‖halfGap P e‖ / 2) :
    ‖midPt P e + (c : ℂ) * η * halfGap P e‖ ≤ 1 := by
  have hx := norm_firstPt_le P e
  have hy := norm_secondPt_le P e
  have hc : ‖(((1 + c) / 2 : ℝ) : ℂ)‖ = (1 + c) / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hc' : ‖(((1 - c) / 2 : ℝ) : ℂ)‖ = (1 - c) / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rcases h with rfl | rfl | h
  · have e1 : midPt P e + (c : ℂ) * 1 * halfGap P e =
        (((1 + c) / 2 : ℝ) : ℂ) * firstPt P e + (((1 - c) / 2 : ℝ) : ℂ) * secondPt P e := by
      unfold midPt halfGap
      push_cast
      ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hc, hc']
    nlinarith
  · have e1 : midPt P e + (c : ℂ) * (-1) * halfGap P e =
        (((1 - c) / 2 : ℝ) : ℂ) * firstPt P e + (((1 + c) / 2 : ℝ) : ℂ) * secondPt P e := by
      unfold midPt halfGap
      push_cast
      ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hc, hc']
    nlinarith
  · have hpar := parallelogram_law_with_norm ℝ (midPt P e) (halfGap P e)
    have e1 : midPt P e + halfGap P e = firstPt P e := by
      unfold midPt halfGap
      ring
    have e2 : midPt P e - halfGap P e = secondPt P e := by
      unfold midPt halfGap
      ring
    rw [e1, e2] at hpar
    have hm0 := norm_nonneg (midPt P e)
    have hd0 := norm_nonneg (halfGap P e)
    have hx2 : ‖firstPt P e‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    have hy2 : ‖secondPt P e‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
    have h1 : ‖midPt P e‖ ^ 2 + ‖halfGap P e‖ ^ 2 ≤ 1 := by linarith
    have h2 : ‖midPt P e‖ ≤ 1 := by nlinarith [sq_nonneg ‖halfGap P e‖]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hη, mul_one, Complex.norm_real, Real.norm_of_nonneg hc0]
    have h3 : c * ‖halfGap P e‖ ≤ ‖halfGap P e‖ / 2 * ‖halfGap P e‖ :=
      mul_le_mul_of_nonneg_right h hd0
    nlinarith [sq_nonneg (1 - ‖midPt P e‖)]

/-- The points `m + c η d` with `|η| = 1` and `0 ≤ c ≤ 1`, for the midpoint `m` and half the
difference `d` of a pair whose half distance is less than the distance of the midpoint from the
marked points, are not marked. -/
theorem IsApart.notMem_punctures {e : LKCover P}
    (h : IsApart P (firstPt P e) (secondPt P e)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {η : ℂ} (hη : ‖η‖ = 1) : midPt P e + (c : ℂ) * η * halfGap P e ∉ punctures P := by
  rintro ⟨p, hp, hpe⟩
  have h3 : ‖halfGap P e‖ < ‖midPt P e - (p : ℂ)‖ := h p hp
  have h4 : midPt P e - (p : ℂ) = -((c : ℂ) * η * halfGap P e) := by
    rw [hpe]
    ring
  rw [h4, norm_neg, norm_mul, norm_mul, hη, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hc0] at h3
  have h5 : c * ‖halfGap P e‖ ≤ 1 * ‖halfGap P e‖ :=
    mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
  linarith

/-- **Shrinking and turning a pair of points.**  Let `m` be the midpoint and `d` half the
difference of the two points under a point `(c₀, u, v)` of the cover, with `|d|` less than the
distance of `m` from every marked point.  The pair `m ± c exp (π i θ) d`, shrunk by the factor
`c` and turned by the angle `π θ`, carries the logarithms `u + turnLog` and
`v + 2 log c + 2 π i θ`; it lies in the disc when `θ = 0` or `c ≤ |d| / 2`. -/
theorem isPairData_shrinkTurn (e : LKCover P)
    (hT : IsApart P (firstPt P e) (secondPt P e)) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (θ : ℝ) (hcθ : θ = 0 ∨ c ≤ ‖halfGap P e‖ / 2) :
    IsPairData P
      (midPt P e + (c : ℂ) * Complex.exp ((θ : ℂ) * (π * Complex.I)) * halfGap P e)
      (midPt P e - (c : ℂ) * Complex.exp ((θ : ℂ) * (π * Complex.I)) * halfGap P e)
      (e.1.2.1 + turnLog P c θ e)
      (e.1.2.2 + 2 * (Real.log c : ℂ) + 2 * ((θ : ℂ) * (π * Complex.I))) := by
  set ζ := Complex.exp ((θ : ℂ) * (π * Complex.I)) with hζ
  have hζ1 : ‖ζ‖ = 1 := norm_exp_mul_pi_I θ
  have hζ1' : ‖-ζ‖ = 1 := by rw [norm_neg, hζ1]
  have hcase : ζ = 1 ∨ ζ = -1 ∨ c ≤ ‖halfGap P e‖ / 2 := by
    rcases hcθ with rfl | h
    · left
      simp [hζ]
    · exact Or.inr (Or.inr h)
  have hcase' : -ζ = 1 ∨ -ζ = -1 ∨ c ≤ ‖halfGap P e‖ / 2 := by
    rcases hcθ with rfl | h
    · right
      left
      simp [hζ]
    · exact Or.inr (Or.inr h)
  have eneg : midPt P e - (c : ℂ) * ζ * halfGap P e =
      midPt P e + (c : ℂ) * (-ζ) * halfGap P e := by ring
  refine ⟨norm_midPt_add_le e hc0.le hc1 hζ1 hcase, ?_, hT.notMem_punctures hc0.le hc1 hζ1,
    ?_, ?_, ?_⟩
  · rw [eneg]
    exact norm_midPt_add_le e hc0.le hc1 hζ1' hcase'
  · rw [eneg]
    exact hT.notMem_punctures hc0.le hc1 hζ1'
  · refine exp_add_sum_eq_prod P (f := fun p => (firstPt P e - (p : ℂ)) *
      (secondPt P e - (p : ℂ))) (exp_fst P e)
      (fun p hp => mul_ne_zero (sub_ne_zero.2 (firstPt_ne e hp))
        (sub_ne_zero.2 (secondPt_ne e hp))) fun p hp => ?_
    have hz := hT.norm_div_sq_lt hp
    have h1 : 1 - (halfGap P e / (midPt P e - (p : ℂ))) ^ 2 ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [← h, norm_one] at hz
      exact lt_irrefl _ hz
    have h2 : 1 - ((c : ℂ) * ζ) ^ 2 * (halfGap P e / (midPt P e - (p : ℂ))) ^ 2 ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      have h' := congrArg norm h
      rw [norm_one, norm_mul, norm_pow, norm_mul, hζ1, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hc0.le] at h'
      have h3 : c ^ 2 ≤ 1 := pow_le_one₀ hc0.le hc1
      have h4 := norm_nonneg ((halfGap P e / (midPt P e - (p : ℂ))) ^ 2)
      nlinarith
    have h3 := hT.midPt_sub_ne_zero hp
    have ef : (firstPt P e - (p : ℂ)) * (secondPt P e - (p : ℂ)) =
        (midPt P e - (p : ℂ)) ^ 2 * (1 - (halfGap P e / (midPt P e - (p : ℂ))) ^ 2) := by
      have ex : firstPt P e = midPt P e + halfGap P e := by
        unfold midPt halfGap
        ring
      have ey : secondPt P e = midPt P e - halfGap P e := by
        unfold midPt halfGap
        ring
      rw [ex, ey]
      field_simp
      ring
    have eg : (midPt P e + (c : ℂ) * ζ * halfGap P e - (p : ℂ)) *
        (midPt P e - (c : ℂ) * ζ * halfGap P e - (p : ℂ)) =
        (midPt P e - (p : ℂ)) ^ 2 *
          (1 - ((c : ℂ) * ζ) ^ 2 * (halfGap P e / (midPt P e - (p : ℂ))) ^ 2) := by
      field_simp
      ring
    show Complex.exp (Complex.log _ - Complex.log _) = _
    rw [Complex.exp_sub, Complex.exp_log h2, Complex.exp_log h1, ef, eg,
      mul_div_mul_left _ _ (pow_ne_zero 2 h3)]
  · rw [Complex.exp_add, Complex.exp_add, exp_snd P e, two_mul, Complex.exp_add, two_mul,
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hc0]
    unfold midPt halfGap
    ring

/-- The change of the first logarithm under shrinking and turning depends continuously on the
point of the cover, the factor and the angle. -/
theorem continuous_turnLog {Z : Type*} [TopologicalSpace Z]
    {f : Z → LKCover P} (hf : Continuous f)
    (hT : ∀ z, IsApart P (firstPt P (f z)) (secondPt P (f z))) {c θ : Z → ℝ}
    (hc : Continuous c) (hθ : Continuous θ) (hc0 : ∀ z, 0 ≤ c z) (hc1 : ∀ z, c z ≤ 1) :
    Continuous fun z => turnLog P (c z) (θ z) (f z) := by
  unfold turnLog
  refine continuous_finsetSum _ fun p hp => ?_
  have hq : Continuous fun z => (halfGap P (f z) / (midPt P (f z) - (p : ℂ))) ^ 2 :=
    (((continuous_halfGap.comp hf).div ((continuous_midPt.comp hf).sub continuous_const)
      fun z => (hT z).midPt_sub_ne_zero hp)).pow 2
  have hcc : Continuous fun z => ((c z : ℂ) * Complex.exp ((θ z : ℂ) * (π * Complex.I))) ^ 2 :=
    ((Complex.continuous_ofReal.comp hc).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp hθ).mul continuous_const))).pow 2
  refine Continuous.sub (Continuous.clog (continuous_const.sub (hcc.mul hq)) fun z => ?_)
    (Continuous.clog (continuous_const.sub hq) fun z => ?_)
  · rw [sub_eq_add_neg]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_neg, norm_mul, norm_pow, norm_mul, norm_exp_mul_pi_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hc0 z)]
    have h3 : c z ^ 2 ≤ 1 := pow_le_one₀ (hc0 z) (hc1 z)
    have h4 := norm_nonneg ((halfGap P (f z) / (midPt P (f z) - (p : ℂ))) ^ 2)
    have h5 := (hT z).norm_div_sq_lt hp
    nlinarith
  · rw [sub_eq_add_neg]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_neg]
    exact (hT z).norm_div_sq_lt hp

/-- **A family of shrunk and turned pairs.**  Let `S` be a symmetric condition on pairs of
points that implies that half the distance of the pair is less than the distance of the midpoint
from the marked points, and that is preserved when a pair is shrunk towards its midpoint and
turned about it.  For a continuous family of points of the cover over pairs in `S`, of factors
`c` in `(0, 1]` and of angles `π θ`, with `θ = 0` or `c ≤ |d| / 2` throughout, the points of the
cover obtained by shrinking the pair by `c` and turning it by `π θ` form a continuous family of
points over pairs in `S`. -/
theorem exists_shrinkTurn {S : ℂ → ℂ → Prop} (hS : ∀ a b, S a b → S b a)
    (hsub : ∀ a b, S a b → IsApart P a b)
    (hshrink : ∀ (a b : ℂ) (c : ℝ) (η : ℂ), 0 < c → c ≤ 1 → ‖η‖ = 1 → S a b →
      S ((a + b) / 2 + (c : ℂ) * η * ((a - b) / 2)) ((a + b) / 2 - (c : ℂ) * η * ((a - b) / 2)))
    {Z : Type*} [TopologicalSpace Z]
    (f : C(Z, pairSet P S)) {c θ : Z → ℝ} (hc : Continuous c)
    (hθ : Continuous θ) (hc0 : ∀ z, 0 < c z) (hc1 : ∀ z, c z ≤ 1)
    (hcθ : ∀ z, θ z = 0 ∨ c z ≤ ‖halfGap P (f z : LKCover P)‖ / 2) :
    ∃ K : C(Z, pairSet P S), ∀ z,
      PairConfig.pairSum P (K z : LKCover P).1.1 =
          PairConfig.pairSum P (f z : LKCover P).1.1 ∧
        (K z : LKCover P).1.2.1 =
          (f z : LKCover P).1.2.1 + turnLog P (c z) (θ z) (f z : LKCover P) ∧
        (K z : LKCover P).1.2.2 = (f z : LKCover P).1.2.2 + 2 * (Real.log (c z) : ℂ) +
          2 * ((θ z : ℂ) * (π * Complex.I)) := by
  have hval : Continuous fun e : LKCover P => e.1 := continuous_subtype_val
  have hf : Continuous fun z : Z => (f z : LKCover P) := continuous_subtype_val.comp f.continuous
  have hm : Continuous fun z : Z => midPt P (f z : LKCover P) := continuous_midPt.comp hf
  have hd : Continuous fun z : Z => halfGap P (f z : LKCover P) := continuous_halfGap.comp hf
  have hcζ : Continuous fun z : Z =>
      (c z : ℂ) * Complex.exp ((θ z : ℂ) * (π * Complex.I)) :=
    (Complex.continuous_ofReal.comp hc).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp hθ).mul continuous_const))
  have hT : ∀ z : Z, IsApart P (firstPt P (f z : LKCover P)) (secondPt P (f z : LKCover P)) :=
    fun z => hsub _ _ (f z).2
  have hdata := fun z : Z => isPairData_shrinkTurn (f z : LKCover P) (hT z) (hc0 z) (hc1 z)
    (θ z) (hcθ z)
  have hmem : ∀ z : Z, S
      (midPt P (f z : LKCover P) +
        (c z : ℂ) * Complex.exp ((θ z : ℂ) * (π * Complex.I)) * halfGap P (f z : LKCover P))
      (midPt P (f z : LKCover P) -
        (c z : ℂ) * Complex.exp ((θ z : ℂ) * (π * Complex.I)) * halfGap P (f z : LKCover P)) :=
    fun z => hshrink _ _ (c z) _ (hc0 z) (hc1 z) (norm_exp_mul_pi_I (θ z)) (f z).2
  refine ⟨⟨fun z => ⟨ofPair (hdata z), ofPair_mem_pairSet hS (hdata z) (hmem z)⟩,
    Continuous.subtype_mk (continuous_ofPair (hm.add (hcζ.mul hd))
      (hm.sub (hcζ.mul hd)) ?_ ?_ hdata) _⟩, fun z => ⟨?_, rfl, rfl⟩⟩
  · exact ((continuous_fst.comp (continuous_snd.comp hval)).comp hf).add
      (continuous_turnLog hf hT hc hθ (fun z => (hc0 z).le) hc1)
  · exact (((continuous_snd.comp (continuous_snd.comp hval)).comp hf).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (hc.log fun z => (hc0 z).ne')))).add
      (continuous_const.mul ((Complex.continuous_ofReal.comp hθ).mul continuous_const))
  · show midPt P (f z : LKCover P) + _ + (midPt P (f z : LKCover P) - _) = _
    rw [← firstPt_add_secondPt]
    unfold midPt
    ring

/-- Without shrinking and turning the first logarithm does not change. -/
theorem turnLog_one_zero (e : LKCover P) : turnLog P 1 0 e = 0 := by
  unfold turnLog
  simp

/-- The half turn changes the first logarithm as much as no turn: the change of the first
logarithm depends on the square of the turning factor only. -/
theorem turnLog_one (c : ℝ) (e : LKCover P) : turnLog P c 1 e = turnLog P c 0 e := by
  unfold turnLog
  simp [Complex.exp_pi_mul_I]

/-- **The half turn of a pair of points about its midpoint.**  Let `W` be a part of the cover
given by a symmetric condition `S` on the pair of points that implies that half the distance of
the pair is less than the distance of its midpoint from the marked points, and that is preserved
when a pair is shrunk towards its midpoint and turned about it.  Then the covering
transformation `t` of `W` is homotopic to the identity of `W`: shrink the pair towards its
midpoint until the circle through its two points about the midpoint lies in the disc, turn it by
a half turn, and undo the shrinking. -/
theorem homotopic_deck_of_shrinkTurn {S : ℂ → ℂ → Prop} (hS : ∀ a b, S a b → S b a)
    (hsub : ∀ a b, S a b → IsApart P a b)
    (hshrink : ∀ (a b : ℂ) (c : ℝ) (η : ℂ), 0 < c → c ≤ 1 → ‖η‖ = 1 → S a b →
      S ((a + b) / 2 + (c : ℂ) * η * ((a - b) / 2))
        ((a + b) / 2 - (c : ℂ) * η * ((a - b) / 2))) :
    (ContinuousMap.id (pairSet P S)).Homotopic
      (SingularHomology.restrictAct (deck P) (mapsTo_deck_pairSet hS)
        (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)))) := by
  have hc₀ : Continuous fun e : pairSet P S => ‖halfGap P (e : LKCover P)‖ / 2 :=
    ((continuous_halfGap.comp continuous_subtype_val).norm).div_const 2
  have hc₀pos : ∀ e : pairSet P S, 0 < ‖halfGap P (e : LKCover P)‖ / 2 :=
    fun e => half_pos (norm_pos_iff.2 (halfGap_ne_zero _))
  have hc₀le : ∀ e : pairSet P S, ‖halfGap P (e : LKCover P)‖ / 2 ≤ 1 :=
    fun e => by
      have h1 : ‖halfGap P (e : LKCover P)‖ ≤ 1 := by
        unfold halfGap
        rw [norm_div, Complex.norm_ofNat]
        have h2 := norm_sub_le (firstPt P (e : LKCover P)) (secondPt P (e : LKCover P))
        have h3 := norm_firstPt_le P (e : LKCover P)
        have h4 := norm_secondPt_le P (e : LKCover P)
        linarith
      linarith
  obtain ⟨H₁, hH₁⟩ := exists_shrinkTurn hS hsub hshrink
    (Z := unitInterval × pairSet P S) ⟨fun z => z.2, continuous_snd⟩
    (c := fun z => 1 - (z.1 : ℝ) * (1 - ‖halfGap P (z.2 : LKCover P)‖ / 2)) (θ := fun _ => 0)
    (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.sub (hc₀.comp continuous_snd)))) continuous_const
    (fun z => by
      have h1 := z.1.2.1
      have h2 := z.1.2.2
      have h3 := hc₀pos z.2
      have h4 := hc₀le z.2
      nlinarith)
    (fun z => by
      have h1 := z.1.2.1
      have h4 := hc₀le z.2
      nlinarith)
    (fun z => Or.inl rfl)
  obtain ⟨s, hs⟩ := exists_shrinkTurn hS hsub hshrink (ContinuousMap.id (pairSet P S))
    (c := fun e => ‖halfGap P (e : LKCover P)‖ / 2) (θ := fun _ => 0) hc₀ continuous_const
    hc₀pos hc₀le (fun z => Or.inl rfl)
  obtain ⟨H₂, hH₂⟩ := exists_shrinkTurn hS hsub hshrink
    (Z := unitInterval × pairSet P S) ⟨fun z => z.2, continuous_snd⟩
    (c := fun z => ‖halfGap P (z.2 : LKCover P)‖ / 2) (θ := fun z => (z.1 : ℝ))
    (hc₀.comp continuous_snd) (continuous_subtype_val.comp continuous_fst)
    (fun z => hc₀pos z.2) (fun z => hc₀le z.2) (fun z => Or.inr le_rfl)
  have h1 : (ContinuousMap.id (pairSet P S)).Homotopic s := by
    refine ⟨{ toFun := H₁
              continuous_toFun := H₁.continuous
              map_zero_left := fun e => Subtype.ext (ext_of_pairSum ?_ ?_ ?_)
              map_one_left := fun e => Subtype.ext (ext_of_pairSum ?_ ?_ ?_) }⟩
    · exact (hH₁ (0, e)).1
    · rw [(hH₁ (0, e)).2.1]
      simp [turnLog_one_zero]
    · rw [(hH₁ (0, e)).2.2]
      simp
    · exact (hH₁ (1, e)).1.trans (hs e).1.symm
    · rw [(hH₁ (1, e)).2.1, (hs e).2.1]
      simp
    · rw [(hH₁ (1, e)).2.2, (hs e).2.2]
      simp
  have h2 : s.Homotopic ((SingularHomology.restrictAct (deck P)
      (mapsTo_deck_pairSet hS) (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)))).comp s) := by
    refine ⟨{ toFun := H₂
              continuous_toFun := H₂.continuous
              map_zero_left := fun e => Subtype.ext (ext_of_pairSum ?_ ?_ ?_)
              map_one_left := fun e => Subtype.ext (ext_of_pairSum ?_ ?_ ?_) }⟩
    · exact (hH₂ (0, e)).1.trans (hs e).1.symm
    · rw [(hH₂ (0, e)).2.1, (hs e).2.1]
      simp
    · rw [(hH₂ (0, e)).2.2, (hs e).2.2]
      simp
    · exact (hH₂ (1, e)).1.trans (hs e).1.symm
    · rw [(hH₂ (1, e)).2.1]
      show _ = (s e : LKCover P).1.2.1 + (((0 : ℤ) : ℂ)) * ((2 : ℂ) * π * Complex.I)
      rw [(hs e).2.1]
      simp [turnLog_one]
    · rw [(hH₂ (1, e)).2.2]
      show _ = (s e : LKCover P).1.2.2 + (((1 : ℤ) : ℂ)) * ((2 : ℂ) * π * Complex.I)
      rw [(hs e).2.2]
      simp only [Set.Icc.coe_one, ContinuousMap.coe_mk, ContinuousMap.id_apply]
      push_cast
      ring
  have h3 := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl
    (SingularHomology.restrictAct (deck P) (mapsTo_deck_pairSet hS)
      (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))))) h1.symm
  rw [ContinuousMap.comp_id] at h3
  exact h1.trans (h2.trans h3)

end LKCover

end Braid
