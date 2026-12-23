/-
Three framed links of `ℝ³` which look like a skein triple, with a flap in the place of a strand.
-/
import Canon.Lemmas.Skein.HonestCube
import Canon.Skein.HonestTriple

/-!
# Three framed links with a flap in the place of a strand

A framed link is a union of annuli, and a skein triple is a set of three framed links which
coincide outside a cube and are a crossing and its two smoothings inside.  If only the ribbons are
compared, as subsets, a strip of the crossing can be a flap at the side of an annulus instead of a
piece of a strand.  This file contains such an example in `ℝ³`.

The annuli are images of the rectangle `[-1, 7] × [-1, 1]` without a small square, which surrounds
the hole outside the cube and then runs through the cube as a long tongue.  Outside the cube the
three links consist of a square with a hole, at the end `(1, 1/2, 0)` of the pictures, and of the
return at the height `-1/2` of `Canon.Skein.HonestTriple`.  At the end `(-1, 1/2, 0)` the tongue
stops at the wall of the cube.

* `ComplementaryLemmas.SkeinFlap.crossing`, `aSmoothing`, `bSmoothing`: the three framed links.
* `ComplementaryLemmas.SkeinFlap.ribbon_diff_cube_eq`: they coincide outside the cube.
* `ComplementaryLemmas.SkeinFlap.preimage_ribbon`, `ComplementaryLemmas.SkeinFlap.cube_inter_ribbon_eq`: inside
  they are the three pictures of the skein relation.
* `ComplementaryLemmas.SkeinFlap.not_isFibredTriple`: they do not satisfy the fibre clause of
  `Canon.Skein.FibreClause`.
-/

noncomputable section

namespace ComplementaryLemmas.SkeinFlap

open Canon.Skein Canon.Skein.Kauffman Canon.Skein.HonestPort Set Topology Real

open Circuit (widths)

/-! ### A rectangle with a square hole is an annulus -/

/-- The rectangle `[-1, 7] × [-1, 1]` without the open square `(-1/2, 1/2)²`. -/
def punched : Set (ℝ × ℝ) :=
  {p | -1 ≤ p.1 ∧ p.1 ≤ 7 ∧ |p.2| ≤ 1 ∧ (1 / 2 ≤ |p.1| ∨ 1 / 2 ≤ |p.2|)}

/-- The gauge of the rectangle `[-1, 7] × [-1, 1]`. -/
def outer (p : ℝ × ℝ) : ℝ := max (max (-p.1) (p.1 / 7)) |p.2|

/-- The gauge of the square `[-1/2, 1/2]²`. -/
def inner (p : ℝ × ℝ) : ℝ := 2 * max |p.1| |p.2|

/-- The gauge of the rectangle is continuous. -/
theorem continuous_outer : Continuous outer := by
  unfold outer; fun_prop

/-- The gauge of the square is continuous. -/
theorem continuous_inner : Continuous inner := by
  unfold inner; fun_prop

/-- The gauge of the rectangle is homogeneous. -/
theorem outer_smul {r : ℝ} (hr : 0 ≤ r) (p : ℝ × ℝ) : outer (r • p) = r * outer p := by
  simp only [outer, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg hr,
    mul_max_of_nonneg _ _ hr, mul_neg, mul_div_assoc]

/-- The gauge of the square is homogeneous. -/
theorem inner_smul {r : ℝ} (hr : 0 ≤ r) (p : ℝ × ℝ) : inner (r • p) = r * inner p := by
  simp only [inner, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg hr,
    ← mul_max_of_nonneg _ _ hr]
  ring

/-- The square lies inside the rectangle. -/
theorem outer_bounds {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < outer p ∧ outer p < inner p := by
  have h0 : 0 < outer p := by
    by_contra! h
    obtain ⟨h1, h2⟩ := max_le_iff.1 h
    obtain ⟨h3, h4⟩ := max_le_iff.1 h1
    exact hp (Prod.ext (le_antisymm (show p.1 ≤ 0 by linarith) (by simpa using h3))
      (abs_nonpos_iff.1 h2))
  have h : outer p ≤ max |p.1| |p.2| := by
    refine max_le (max_le ((neg_le_abs _).trans (le_max_left _ _)) ?_) (le_max_right _ _)
    exact le_trans (by linarith [le_abs_self p.1, abs_nonneg p.1]) (le_max_left _ _)
  exact ⟨h0, by unfold inner; linarith⟩

/-- The rectangle without the open square, by the two gauges. -/
theorem mem_punched_iff (p : ℝ × ℝ) : p ∈ punched ↔ outer p ≤ 1 ∧ 1 ≤ inner p := by
  have h1 : (1 / 2 ≤ |p.1| ∨ 1 / 2 ≤ |p.2|) ↔ 1 ≤ inner p := by
    rw [← le_max_iff, inner]
    constructor <;> intro h <;> linarith
  simp only [punched, mem_ofPred_eq, h1, outer, max_le_iff]
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨⟨by linarith, by linarith⟩, c⟩, d⟩
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨by linarith, by linarith, c, d⟩

/-- A point of the unit circle as a vector of the plane. -/
def vec (z : Circle) : ℝ × ℝ := ((z : ℂ).re, (z : ℂ).im)

/-- The vectors of the unit circle are not zero. -/
theorem vec_ne_zero (z : Circle) : vec z ≠ 0 := fun h =>
  z.coe_ne_zero (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- The point of the rectangle with a hole on the ray through `z`, at the hole for `t = 0` and at
the outer boundary for `t = 1`. -/
def polar (x : Circle × unitInterval) : ℝ × ℝ :=
  ((1 - (x.2 : ℝ)) / inner (vec x.1) + x.2 / outer (vec x.1)) • vec x.1

/-- The polar coordinates are continuous. -/
theorem continuous_polar : Continuous polar := by
  have h1 : ∀ x : Circle × unitInterval, inner (vec x.1) ≠ 0 := fun x =>
    ((outer_bounds (vec_ne_zero _)).1.trans (outer_bounds (vec_ne_zero _)).2).ne'
  have h2 : ∀ x : Circle × unitInterval, outer (vec x.1) ≠ 0 := fun x =>
    (outer_bounds (vec_ne_zero _)).1.ne'
  have h3 : Continuous vec := by unfold vec; fun_prop
  have h4 := continuous_inner
  have h5 := continuous_outer
  unfold polar
  refine Continuous.smul (Continuous.add (Continuous.div ?_ ?_ h1) (Continuous.div ?_ ?_ h2)) ?_
  all_goals fun_prop

/-- The radius in the polar coordinates is positive. -/
theorem radius_pos (x : Circle × unitInterval) :
    0 < (1 - (x.2 : ℝ)) / inner (vec x.1) + x.2 / outer (vec x.1) := by
  obtain ⟨h1, h2⟩ := outer_bounds (vec_ne_zero x.1)
  have h3 : 0 < inner (vec x.1) := h1.trans h2
  rcases x.2.2.1.eq_or_lt with h | h
  · rw [← h]; simpa using h3
  · exact add_pos_of_nonneg_of_pos (div_nonneg (by linarith [x.2.2.2]) h3.le) (div_pos h h1)

/-- The polar coordinates are injective. -/
theorem injective_polar : Function.Injective polar := by
  rintro ⟨z, t⟩ ⟨z', t'⟩ h
  have hr := radius_pos (z, t)
  have hr' := radius_pos (z', t')
  simp only [polar] at h hr hr'
  set r := (1 - (t : ℝ)) / inner (vec z) + t / outer (vec z) with hrdef
  set r' := (1 - (t' : ℝ)) / inner (vec z') + t' / outer (vec z') with hrdef'
  have h1 : r * (z : ℂ).re = r' * (z' : ℂ).re := congrArg Prod.fst h
  have h2 : r * (z : ℂ).im = r' * (z' : ℂ).im := congrArg Prod.snd h
  have hz := re_sq_add_im_sq z
  have hz' := re_sq_add_im_sq z'
  have hrr : r = r' := by
    have : r ^ 2 = r' ^ 2 := by
      linear_combination (r * (z : ℂ).re + r' * (z' : ℂ).re) * h1 +
        (r * (z : ℂ).im + r' * (z' : ℂ).im) * h2 - r ^ 2 * hz + r' ^ 2 * hz'
    exact (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 this
  obtain rfl : z = z' := by
    rw [← hrr] at h1 h2
    exact Circle.ext (Complex.ext (mul_left_cancel₀ hr.ne' h1) (mul_left_cancel₀ hr.ne' h2))
  obtain ⟨ho, hi⟩ := outer_bounds (vec_ne_zero z)
  have hlt : (inner (vec z))⁻¹ < (outer (vec z))⁻¹ := inv_strictAnti₀ ho hi
  rw [hrdef, hrdef'] at hrr
  simp only [div_eq_mul_inv] at hrr
  have : ((t : ℝ) - t') * ((outer (vec z))⁻¹ - (inner (vec z))⁻¹) = 0 := by linear_combination hrr
  rcases mul_eq_zero.1 this with h | h
  · rw [show t = t' from Subtype.ext (by linarith)]
  · linarith

/-- The gauge of the square in the polar coordinates. -/
theorem inner_polar (x : Circle × unitInterval) :
    inner (polar x) = (1 - x.2) + x.2 * (inner (vec x.1) / outer (vec x.1)) := by
  obtain ⟨ho, hi⟩ := outer_bounds (vec_ne_zero x.1)
  have hi0 := ho.trans hi
  rw [polar, inner_smul (radius_pos x).le]
  field_simp

/-- The polar coordinates fill the rectangle without the open square. -/
theorem range_polar : range polar = punched := by
  refine (range_subset_iff.2 fun x => ?_).antisymm fun p hp => ?_
  · obtain ⟨ho, hi⟩ := outer_bounds (vec_ne_zero x.1)
    have hi0 := ho.trans hi
    have h1 : outer (vec x.1) / inner (vec x.1) < 1 := (div_lt_one hi0).2 hi
    have h2 : 1 < inner (vec x.1) / outer (vec x.1) := (one_lt_div ho).2 hi
    have h3 : outer (polar x) = (1 - x.2) * (outer (vec x.1) / inner (vec x.1)) + x.2 := by
      rw [polar, outer_smul (radius_pos x).le]
      field_simp
    rw [mem_punched_iff, h3, inner_polar]
    constructor <;> nlinarith [x.2.2.1, x.2.2.2]
  · obtain ⟨h1, h2⟩ := (mem_punched_iff p).1 hp
    have hp0 : p ≠ 0 := by
      rintro rfl
      norm_num [inner] at h2
    set w : ℂ := ⟨p.1, p.2⟩ with hw
    have hw0 : w ≠ 0 := fun h => hp0 (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hpw : p = ‖w‖ • vec (Circle.exp (Complex.arg w)) := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      refine Prod.ext ?_ ?_
      · exact (congrArg Complex.re h).symm.trans (by simp [vec, Circle.coe_exp])
      · exact (congrArg Complex.im h).symm.trans (by simp [vec, Circle.coe_exp])
    set z := Circle.exp (Complex.arg w)
    obtain ⟨ho, hi⟩ := outer_bounds (vec_ne_zero z)
    have hi0 := ho.trans hi
    rw [hpw, outer_smul hn.le] at h1
    rw [hpw, inner_smul hn.le] at h2
    have hlt : (inner (vec z))⁻¹ < (outer (vec z))⁻¹ := inv_strictAnti₀ ho hi
    have h3 : ‖w‖ ≤ (outer (vec z))⁻¹ := by rwa [← one_div, le_div_iff₀ ho]
    have h4 : (inner (vec z))⁻¹ ≤ ‖w‖ := by rwa [← one_div, div_le_iff₀ hi0]
    have h5 : 0 < (outer (vec z))⁻¹ - (inner (vec z))⁻¹ := by linarith
    refine ⟨(z, ⟨(‖w‖ - (inner (vec z))⁻¹) / ((outer (vec z))⁻¹ - (inner (vec z))⁻¹),
      div_nonneg (by linarith) h5.le, (div_le_one h5).2 (by linarith)⟩), ?_⟩
    rw [hpw, polar]
    congr 1
    have h6 := div_mul_cancel₀ (‖w‖ - (inner (vec z))⁻¹) h5.ne'
    simp only [div_eq_mul_inv] at h6 ⊢
    linear_combination h6

/-- The boundary at `t = 0` is that of the hole. -/
theorem polar_zero_fst (z : Circle) : (polar (z, 0)).1 < 1 := by
  have h := inner_polar (z, 0)
  simp only [inner, Icc.coe_zero, zero_mul, sub_zero, add_zero] at h
  linarith [le_abs_self (polar (z, 0)).1, le_max_left |(polar (z, 0)).1| |(polar (z, 0)).2|]

/-! ### Framed links from annuli with disjoint dilations -/

/-- The annuli `F` and their dilations, by factors near one, are embedded. -/
def DilInjective {n : ℕ} (F : Fin n × Circle × unitInterval → R3) : Prop :=
  ∀ x x' c c', c ∈ collarScales → c' ∈ collarScales → dil c (F x) = dil c' (F x') →
    x = x' ∧ c = c'

/-- The framed link of annuli whose dilations are embedded. -/
@[reducible] def ofDil {n : ℕ} (F : Fin n × Circle × unitInterval → R3) (hF : Continuous F)
    (inj : DilInjective F) : FramedLink R3 ∅ where
  n := n
  toFun := ⟨F, hF⟩
  isEmbedding := (hF.isClosedEmbedding fun x x' h =>
    (inj x x' 1 1 (by norm_num) (by norm_num) (by simpa using h)).1).isEmbedding
  notMem := fun _ h => h
  tame := by
    have hc : Continuous fun x : Fin n × Circle × unitInterval × TrackInterval =>
        dil (1 - x.2.2.2 / 16) (F (x.1, x.2.1, x.2.2.1)) := by
      unfold dil; fun_prop
    refine ⟨⟨_, hc⟩, (hc.isClosedEmbedding fun x x' h => ?_).isEmbedding, fun x u hu => ?_⟩
    · obtain ⟨h1, h2⟩ := inj _ _ _ _ (Circuit.scale_mem _) (Circuit.scale_mem _) h
      simp only [Prod.mk.injEq] at h1
      exact Prod.ext h1.1 (Prod.ext h1.2.1 (Prod.ext h1.2.2 (Subtype.ext (by linarith))))
    · simp [hu]

/-! ### What lies outside the cube -/

/-- A square outside the cube, with one side on the end at `(1, 1/2, 0)`. -/
def start (x : ℝ × ℝ) : R3 := ret (7 / 8 + x.1 / 8) (1 / 2 + x.2 / 8)

/-- The side of the square on the wall of the cube. -/
theorem start_of_eq {x : ℝ × ℝ} (h : x.1 = 1) : start x = (1, 1 / 2 + x.2 / 8, 0) := by
  rw [start, h, show (7 : ℝ) / 8 + 1 / 8 = 1 by norm_num, ret_one]

/-- The square is a continuous image of the rectangle. -/
theorem continuous_start : Continuous start := by unfold start ret; fun_prop

/-- The square without its side on the wall, and the return at the height `-1/2`. -/
def outside : Set R3 :=
  start '' {x | x ∈ punched ∧ x.1 < 1} ∪
    {p | ∃ v ∈ Ioo (-1 : ℝ) 1, ∃ d ∈ widths, ret v (-1 / 2 + d) = p}

/-- The square lies outside the cube, apart from its side on the wall. -/
theorem start_mem {x : ℝ × ℝ} (hx : x ∈ punched) (h : x.1 < 1) :
    7 / 8 + x.1 / 8 ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [hx.1], by linarith⟩

/-- Nothing of `outside` is in the cube. -/
theorem outside_disjoint {p : R3} (hp : p ∈ outside) : p ∉ range β := by
  rcases hp with ⟨x, ⟨hx, h⟩, rfl⟩ | ⟨v, hv, d, -, rfl⟩
  · exact ret_notMem_range_β (start_mem hx h) _
  · exact ret_notMem_range_β hv _

/-- A ribbon made of `outside` and of a picture in the cube. -/
theorem of_ribbon_eq {R : Set R3} {S : Set StandardBall} (h : R = outside ∪ β '' S) :
    R \ range β = outside ∧ β ⁻¹' R = S := by
  subst h
  refine ⟨?_, ?_⟩
  · rw [union_sdiff_distrib, sdiff_eq_empty.2 (image_subset_range β S), union_empty]
    exact sdiff_eq_left.2 (Set.disjoint_left.2 fun p hp => outside_disjoint hp)
  · ext p
    refine ⟨?_, fun hp => Or.inr ⟨p, hp, rfl⟩⟩
    rintro (hp | ⟨q, hq, hqp⟩)
    · exact absurd ⟨p, rfl⟩ (outside_disjoint hp)
    · exact isEmbedding_β.injective hqp ▸ hq

/-! ### Two strips in the cube, joined outside -/

/-- The place on the rectangle of the place `s` of the strip `i`. -/
def place (i : Fin 2) (s : ℝ) : ℝ := if i = 0 then 2 - s else 6 + s

/-- Two strips in the cube: the first runs from the end at `(1, 1/2, 0)` to an end at the height
`-1/2`, the second from the other end at this height to the end at `(-1, 1/2, 0)`. -/
structure Track where
  /-- The side on which the second strip enters the cube. -/
  ε : ℝ
  /-- The two strips, by the place along them and the place across. -/
  f : Fin 2 → ℝ → ℝ → R3
  /-- The side is `x = 1` or `x = -1`. -/
  eps : ε = 1 ∨ ε = -1
  /-- The strips are continuous. -/
  cont : ∀ i, Continuous fun x : ℝ × ℝ => f i x.1 x.2
  /-- The first strip starts at `(1, 1/2, 0)`. -/
  f_zero_one : ∀ d, f 0 1 d = (1, 1 / 2 + d, 0)
  /-- The first strip ends at the height `-1/2`. -/
  f_zero_neg_one : ∀ d, f 0 (-1) d = (-ε, -1 / 2 + ε * d, 0)
  /-- The second strip starts at the height `-1/2`. -/
  f_one_neg_one : ∀ d, f 1 (-1) d = (ε, -1 / 2 + ε * d, 0)
  /-- The strips lie in the cone about the axis of the dilations. -/
  inCone : ∀ i s d, |s| ≤ 1 → |d| ≤ 1 / 4 → InCone (f i s d)
  /-- The strips and their dilations are embedded. -/
  inj : ∀ i i' s s' d d' c c', |s| ≤ 1 → |s'| ≤ 1 → |d| ≤ 1 / 4 → |d'| ≤ 1 / 4 →
    c ∈ collarScales → c' ∈ collarScales → dil c (f i s d) = dil c' (f i' s' d') →
      i = i' ∧ s = s' ∧ d = d' ∧ c = c'

namespace Track

variable (T : Track)

/-- The return starts and ends on the walls of the cube. -/
theorem ret_eps {ε : ℝ} (h : ε = 1 ∨ ε = -1) (y : ℝ) : ret ε y = (ε, y, 0) := by
  rcases h with rfl | rfl
  · exact ret_one y
  · exact ret_neg_one y

/-- The square outside the cube, the first strip, the return at the height `-1/2`, and the second
strip. -/
def strip (x : ℝ × ℝ) : R3 :=
  if x.1 ≤ 1 then start x else if x.1 ≤ 3 then T.f 0 (2 - x.1) (x.2 / 8)
  else if x.1 ≤ 5 then ret (T.ε * (x.1 - 4)) (-1 / 2 + T.ε * (x.2 / 8))
  else T.f 1 (x.1 - 6) (x.2 / 8)

/-- The pieces fit together. -/
theorem continuous_strip : Continuous T.strip := by
  have h0 : Continuous fun x : ℝ × ℝ => T.f 0 (2 - x.1) (x.2 / 8) :=
    (T.cont 0).comp (f := fun x : ℝ × ℝ => (2 - x.1, x.2 / 8)) (by fun_prop)
  have h1 : Continuous fun x : ℝ × ℝ => T.f 1 (x.1 - 6) (x.2 / 8) :=
    (T.cont 1).comp (f := fun x : ℝ × ℝ => (x.1 - 6, x.2 / 8)) (by fun_prop)
  refine Continuous.if_le continuous_start (h0.if_le (Continuous.if_le (by unfold ret; fun_prop) h1
      continuous_fst continuous_const fun x hx => ?_) continuous_fst continuous_const
        fun x hx => ?_) continuous_fst continuous_const fun x hx => ?_
  · rw [hx, show (5 : ℝ) - 4 = 1 by norm_num, mul_one, ret_eps T.eps,
      show (5 : ℝ) - 6 = -1 by norm_num, T.f_one_neg_one]
  · rw [hx, if_pos (by norm_num), show (2 : ℝ) - 3 = -1 by norm_num, T.f_zero_neg_one,
      show (3 : ℝ) - 4 = -1 by norm_num, mul_neg_one,
      ret_eps (T.eps.symm.imp (by rintro h; rw [h, neg_neg]) (by rintro h; rw [h]))]
  · rw [start_of_eq hx, hx, if_pos (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, T.f_zero_one]

/-- The strips in the cube. -/
theorem strip_place (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (d : ℝ) :
    T.strip (place i s, 8 * d) = T.f i s d := by
  obtain ⟨h1, h2⟩ := hs
  have hd : 8 * d / 8 = d := by ring
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
  · rw [place, if_pos rfl]
    rcases h2.eq_or_lt with rfl | h2
    · rw [strip, if_pos (by norm_num), start_of_eq (by norm_num), T.f_zero_one, hd]
    · rw [strip, if_neg (by linarith), if_pos (by linarith), hd]
      ring_nf
  · rw [place, if_neg (by norm_num)]
    rcases h1.eq_or_lt with rfl | h1
    · rw [strip, if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num), hd,
        T.f_one_neg_one, show (6 : ℝ) + -1 - 4 = 1 by norm_num, mul_one, ret_eps T.eps]
    · rw [strip, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), hd]
      ring_nf

/-- The return. -/
theorem strip_back {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) (d : ℝ) :
    T.strip (4 + T.ε * v, 8 * (T.ε * d)) = ret v (-1 / 2 + d) := by
  have h : |T.ε * v| < 1 := by
    rcases T.eps with h | h <;> rw [h] <;> simpa [abs_lt, and_comm, neg_lt] using hv
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have he : T.ε * T.ε = 1 := by rcases T.eps with h | h <;> rw [h] <;> norm_num
  rw [strip, if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
  congr 1
  · linear_combination v * he
  · linear_combination d * he

/-- The parts of the rectangle. -/
theorem cases {p : ℝ × ℝ} (hp : p ∈ punched) :
    p.1 < 1 ∨ (∃ v ∈ Ioo (-1 : ℝ) 1, ∃ d ∈ widths, p = (4 + T.ε * v, 8 * (T.ε * d))) ∨
      ∃ i, ∃ s ∈ Icc (-1 : ℝ) 1, ∃ d ∈ widths, p = (place i s, 8 * d) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨h1, h2, h3, -⟩ := hp
  obtain ⟨h3, h4⟩ := abs_le.1 h3
  dsimp only at h1 h2 h3 h4 ⊢
  have hd : b / 8 ∈ widths := ⟨by linarith, by linarith⟩
  rcases lt_or_ge a 1 with h | h
  · exact Or.inl h
  rcases le_or_gt a 3 with h' | h'
  · exact Or.inr (Or.inr ⟨0, 2 - a, ⟨by linarith, by linarith⟩, b / 8, hd,
      Prod.ext (by simp [place]) (by ring)⟩)
  rcases lt_or_ge a 5 with h'' | h''
  · refine Or.inr (Or.inl ?_)
    rcases T.eps with h | h <;> rw [h]
    · exact ⟨a - 4, ⟨by linarith, by linarith⟩, b / 8, hd, Prod.ext (by ring) (by ring)⟩
    · exact ⟨4 - a, ⟨by linarith, by linarith⟩, -(b / 8),
        ⟨by linarith, by linarith⟩, Prod.ext (by ring) (by ring)⟩
  · exact Or.inr (Or.inr ⟨1, a - 6, ⟨by linarith, by linarith⟩, b / 8, hd,
      Prod.ext (by simp [place]) (by ring)⟩)

/-- The return comes from the rectangle. -/
theorem back_mem {v d : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) (hd : d ∈ widths) :
    (4 + T.ε * v, 8 * (T.ε * d)) ∈ punched := by
  obtain ⟨h1, h2⟩ := hv
  obtain ⟨h3, h4⟩ := hd
  have h5 : 1 / 2 ≤ 4 + T.ε * v := by rcases T.eps with h | h <;> rw [h] <;> linarith
  refine ⟨by linarith, ?_, abs_le.2 ?_, Or.inl (h5.trans (le_abs_self _))⟩ <;>
    rcases T.eps with h | h <;> rw [h] <;> first | linarith | constructor <;> linarith

/-- The strips come from the rectangle. -/
theorem place_mem (i : Fin 2) {s d : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hd : d ∈ widths) :
    (place i s, 8 * d) ∈ punched := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h3, h4⟩ := hd
  have h5 : 1 ≤ place i s ∧ place i s ≤ 7 := by
    unfold place; split_ifs <;> constructor <;> linarith
  exact ⟨by linarith, h5.2, abs_le.2 ⟨by linarith, by linarith⟩,
    Or.inl ((by linarith : (1 : ℝ) / 2 ≤ place i s).trans (le_abs_self _))⟩

/-- The image of the rectangle. -/
theorem image_strip : T.strip '' punched =
    outside ∪ {p | ∃ i, ∃ s ∈ Icc (-1 : ℝ) 1, ∃ d ∈ widths, T.f i s d = p} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases T.cases hp with h | ⟨v, hv, d, hd, rfl⟩ | ⟨i, s, hs, d, hd, rfl⟩
    · exact Or.inl (Or.inl ⟨p, ⟨hp, h⟩, (if_pos h.le).symm⟩)
    · exact Or.inl (Or.inr ⟨v, hv, d, hd, (T.strip_back hv d).symm⟩)
    · exact Or.inr ⟨i, s, hs, d, hd, (T.strip_place i hs d).symm⟩
  · rintro ((⟨p, ⟨hp, h⟩, rfl⟩ | ⟨v, hv, d, hd, rfl⟩) | ⟨i, s, hs, d, hd, rfl⟩)
    · exact ⟨p, hp, if_pos h.le⟩
    · exact ⟨_, T.back_mem hv hd, T.strip_back hv d⟩
    · exact ⟨_, place_mem i hs hd, T.strip_place i hs d⟩

/-- The rectangle and its dilations are embedded. -/
theorem strip_inj {p p' : ℝ × ℝ} (hp : p ∈ punched) (hp' : p' ∈ punched) {c c' : ℝ}
    (hc : c ∈ collarScales) (hc' : c' ∈ collarScales)
    (h : dil c (T.strip p) = dil c' (T.strip p')) : p = p' ∧ c = c' := by
  have hk := inCone_iff_of_dil_eq hc hc' h
  have hw : ∀ {d : ℝ}, d ∈ widths → |d| ≤ 1 / 4 := fun hd =>
    abs_le.2 ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hb := fun q (hq : q ∈ punched) => abs_le.1 hq.2.2.1
  have hst : ∀ {q : ℝ × ℝ}, q.1 < 1 → T.strip q = start q := fun h => if_pos h.le
  rcases T.cases hp with h1 | ⟨v, hv, d, hd, rfl⟩ | ⟨i, s, hs, d, hd, rfl⟩ <;>
    rcases T.cases hp' with h1' | ⟨v', hv', d', hd', rfl⟩ | ⟨i', s', hs', d', hd', rfl⟩
  · rw [hst h1, hst h1'] at h
    obtain ⟨rfl, hx, hy⟩ := ret_inj hc hc' (start_mem hp h1) (start_mem hp' h1') h
    exact ⟨Prod.ext (by linarith) (by linarith), rfl⟩
  · rw [hst h1, T.strip_back hv'] at h
    linarith [(ret_inj hc hc' (start_mem hp h1) hv' h).2.2, hd'.1, hd'.2, hb p hp]
  · rw [hst h1, T.strip_place i' hs'] at hk
    exact absurd (hk.2 (T.inCone _ _ _ (abs_le.2 hs') (hw hd')))
      (not_inCone_ret (start_mem hp h1) _)
  · rw [hst h1', T.strip_back hv] at h
    linarith [(ret_inj hc hc' hv (start_mem hp' h1') h).2.2, hd.1, hd.2, hb p' hp']
  · rw [T.strip_back hv, T.strip_back hv'] at h
    obtain ⟨rfl, rfl, hy⟩ := ret_inj hc hc' hv hv' h
    rw [add_left_cancel hy]
    exact ⟨rfl, rfl⟩
  · rw [T.strip_back hv, T.strip_place i' hs'] at hk
    exact absurd (hk.2 (T.inCone _ _ _ (abs_le.2 hs') (hw hd'))) (not_inCone_ret hv _)
  · rw [hst h1', T.strip_place i hs] at hk
    exact absurd (hk.1 (T.inCone _ _ _ (abs_le.2 hs) (hw hd)))
      (not_inCone_ret (start_mem hp' h1') _)
  · rw [T.strip_back hv', T.strip_place i hs] at hk
    exact absurd (hk.1 (T.inCone _ _ _ (abs_le.2 hs) (hw hd))) (not_inCone_ret hv' _)
  · rw [T.strip_place i hs, T.strip_place i' hs'] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := T.inj _ _ _ _ _ _ _ _ (abs_le.2 hs) (abs_le.2 hs') (hw hd)
      (hw hd') hc hc' h
    exact ⟨rfl, rfl⟩

/-- The framed knot which is the image of the rectangle with a hole. -/
def link : FramedLink R3 ∅ :=
  ofDil (n := 1) (fun x => T.strip (polar x.2)) (T.continuous_strip.comp
    (continuous_polar.comp continuous_snd)) fun x x' c c' hc hc' h => by
      obtain ⟨h1, h2⟩ := T.strip_inj (range_polar.subset ⟨x.2, rfl⟩)
        (range_polar.subset ⟨x'.2, rfl⟩) hc hc' h
      exact ⟨Prod.ext (Subsingleton.elim _ _) (injective_polar h1), h2⟩

/-- The ribbon of the knot. -/
theorem ribbon_link : T.link.ribbon = T.strip '' punched := by
  rw [← range_polar, ← range_comp]
  ext p
  exact ⟨fun ⟨x, hx⟩ => ⟨x.2, hx⟩, fun ⟨x, hx⟩ => ⟨((0 : Fin 1), x), hx⟩⟩

end Track

/-- The two strips of the crossing. -/
def crossTrack : Track where
  ε := 1
  f i s d := if i = 0 then HonestPort.over s d else under (-s) d
  eps := Or.inl rfl
  cont i := by
    split_ifs
    · unfold HonestPort.over; fun_prop
    · unfold under; fun_prop
  f_zero_one d := by norm_num [HonestPort.over]
  f_zero_neg_one d := by norm_num [HonestPort.over]
  f_one_neg_one d := by norm_num [under]
  inCone i s d hs _ := by
    split_ifs
    · exact inCone_over hs d
    · exact inCone_under (by rwa [abs_neg]) d
  inj i i' s s' d d' c c' hs hs' hd hd' hc hc' h := by
    have hn : ∀ {s : ℝ}, |s| ≤ 1 → |-s| ≤ 1 := fun h => by rwa [abs_neg]
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨i', rfl⟩ with rfl | rfl <;>
      simp only [if_true, one_ne_zero, if_false] at h
    · obtain ⟨rfl, rfl, rfl⟩ := over_inj hc hc' h
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact absurd h (over_ne_under hc hc' hs (hn hs') hd hd')
    · exact absurd h.symm (over_ne_under hc' hc hs' (hn hs) hd' hd)
    · obtain ⟨rfl, he, rfl⟩ := under_inj hc hc' h
      exact ⟨rfl, neg_injective he, rfl, rfl⟩

/-- The two caps of the first smoothing. -/
def capsTrack : Track where
  ε := -1
  f i s d := cap (if i = 0 then 1 else -1) s d
  eps := Or.inr rfl
  cont i := by unfold cap capX capY; fun_prop
  f_zero_one d := by rw [if_pos rfl, cap_one]
  f_zero_neg_one d := by rw [if_pos rfl, cap_neg_one, neg_neg, neg_one_mul, sub_eq_add_neg]
  f_one_neg_one d := by rw [if_neg one_ne_zero, cap_neg_one, neg_one_mul, sub_eq_add_neg]
  inCone i s d hs hd := inCone_cap (by split_ifs <;> simp) hs hd
  inj i i' s s' d d' c c' hs hs' hd hd' hc hc' h := by
    have hσ : ∀ i : Fin 2, (if i = 0 then (1 : ℝ) else -1) = 1 ∨
        (if i = 0 then (1 : ℝ) else -1) = -1 := fun i => by split_ifs <;> simp
    obtain ⟨rfl, he, rfl, rfl⟩ := cap_inj (hσ i) (hσ i') hc hc' hs hs' hd hd' h
    refine ⟨?_, rfl, rfl, rfl⟩
    clear h
    revert he
    fin_cases i <;> fin_cases i' <;> norm_num

/-- A crossing link with a flap: it meets the cube in the crossing. -/
def crossing : FramedLink R3 ∅ := crossTrack.link

/-- The first smoothing of the crossing link with a flap. -/
def aSmoothing : FramedLink R3 ∅ := capsTrack.link

/-- The ribbon of the crossing link with a flap. -/
theorem ribbon_crossing : crossing.ribbon = outside ∪ β '' crossingRibbon := by
  refine crossTrack.ribbon_link.trans (crossTrack.image_strip.trans (congrArg _ ?_))
  rw [crossingRibbon_eq, image_union, image_overStrip, image_underStrip]
  ext p
  constructor
  · rintro ⟨i, s, hs, d, hd, rfl⟩
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · exact Or.inl ⟨(s, d), ⟨hs, hd⟩, rfl⟩
    · exact Or.inr ⟨(-s, d), ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, hd⟩, rfl⟩
  · rintro (⟨⟨s, d⟩, ⟨hs, hd⟩, rfl⟩ | ⟨⟨s, d⟩, ⟨hs, hd⟩, rfl⟩)
    · exact ⟨0, s, hs, d, hd, rfl⟩
    · refine ⟨1, -s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, d, hd, ?_⟩
      simp [crossTrack]

/-- The ribbon of its first smoothing. -/
theorem ribbon_aSmoothing : aSmoothing.ribbon = outside ∪ β '' aSmoothingRibbon := by
  refine capsTrack.ribbon_link.trans (capsTrack.image_strip.trans (congrArg _ ?_))
  rw [aSmoothingRibbon_eq, image_union, image_leftCap, image_rightCap]
  ext p
  constructor
  · rintro ⟨i, s, hs, d, hd, rfl⟩
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · exact Or.inr ⟨(s, d), ⟨hs, hd⟩, rfl⟩
    · exact Or.inl ⟨(s, d), ⟨hs, hd⟩, rfl⟩
  · rintro (⟨⟨s, d⟩, ⟨hs, hd⟩, rfl⟩ | ⟨⟨s, d⟩, ⟨hs, hd⟩, rfl⟩)
    · exact ⟨1, s, hs, d, hd, rfl⟩
    · exact ⟨0, s, hs, d, hd, rfl⟩

/-! ### The second smoothing -/

/-- The square outside the cube, then the band at the height `1/2`, which ends on the wall. -/
def upper (x : ℝ × ℝ) : R3 :=
  if x.1 ≤ 1 then start x else flat ((4 - x.1) / 3) (1 / 2 + x.2 / 8)

/-- The square and the band fit together. -/
theorem continuous_upper : Continuous upper := by
  refine continuous_start.if_le (by unfold flat; fun_prop) continuous_fst continuous_const
    fun x hx => ?_
  rw [start_of_eq hx, hx]
  norm_num [flat]

/-- The height of a point of `upper`. -/
theorem upper_snd (x : ℝ × ℝ) : (upper x).2.1 = 1 / 2 + x.2 / 8 := by
  unfold upper; split_ifs <;> rfl

/-- The band at the height `1/2`, with its end at `(1, 1/2, 0)`. -/
theorem upper_of_le {x : ℝ × ℝ} (h : 1 ≤ x.1) :
    upper x = flat ((4 - x.1) / 3) (1 / 2 + x.2 / 8) := by
  rcases h.eq_or_lt with h | h
  · rw [upper, if_pos h.symm.le, start_of_eq h.symm, ← h]
    norm_num [flat]
  · exact if_neg h.not_ge

/-- The square with the band and its dilations are embedded. -/
theorem upper_inj {p p' : ℝ × ℝ} (hp : p ∈ punched) (hp' : p' ∈ punched) {c c' : ℝ}
    (hc : c ∈ collarScales) (hc' : c' ∈ collarScales)
    (h : dil c (upper p) = dil c' (upper p')) : p = p' ∧ c = c' := by
  have hk := inCone_iff_of_dil_eq hc hc' h
  have hst : ∀ {q : ℝ × ℝ}, q.1 < 1 → upper q = start q := fun h => if_pos h.le
  have hco : ∀ {q : ℝ × ℝ}, q ∈ punched → 1 ≤ q.1 → InCone (upper q) := fun hq h => by
    rw [upper_of_le h]
    exact inCone_flat (abs_le.2 ⟨by linarith [hq.2.1], by linarith⟩) _
  rcases lt_or_ge p.1 1 with h1 | h1 <;> rcases lt_or_ge p'.1 1 with h1' | h1'
  · rw [hst h1, hst h1'] at h
    obtain ⟨rfl, hx, hy⟩ := ret_inj hc hc' (start_mem hp h1) (start_mem hp' h1') h
    exact ⟨Prod.ext (by linarith) (by linarith), rfl⟩
  · exact absurd (hst h1 ▸ hk.2 (hco hp' h1')) (not_inCone_ret (start_mem hp h1) _)
  · exact absurd (hst h1' ▸ hk.1 (hco hp h1)) (not_inCone_ret (start_mem hp' h1') _)
  · rw [upper_of_le h1, upper_of_le h1'] at h
    simp only [dil, flat, Prod.mk.injEq] at h
    obtain ⟨hx, hy, hz⟩ := h
    obtain rfl : c = c' := by linarith
    have := mul_left_cancel₀ (show c ≠ 0 by linarith [hc.1]) hx
    exact ⟨Prod.ext (by linarith) (by linarith), rfl⟩

/-- The lower component of the second smoothing of `Canon.Skein.HonestTriple`, and the annulus of
`upper`. -/
def bands (x : Fin 2 × Circle × unitInterval) : R3 :=
  if x.1 = 0 then Lb.toFun ((0 : Fin 2), x.2) else upper (polar x.2)

/-- The two annuli of the second smoothing are continuous. -/
theorem continuous_bands : Continuous bands := by
  refine continuous_prod_of_discrete_left.2 fun i => ?_
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
  · exact Lb.toFun.continuous.comp (f := fun x : Circle × unitInterval => ((0 : Fin 2), x))
      (by fun_prop)
  · exact continuous_upper.comp continuous_polar

/-- The two annuli of the second smoothing and their dilations are embedded. -/
theorem bands_inj : DilInjective bands := by
  rintro ⟨i, z, t⟩ ⟨i', z', t'⟩ c c' hc hc' h
  have hp : ∀ x, polar x ∈ punched := fun x => range_polar.subset ⟨x, rfl⟩
  have h0 : ∀ z : Circle, ∀ t : unitInterval, (bands (0, z, t)).2.1 ≤ -3 / 8 := fun z t =>
    (Lb_apply_snd 0 z t).trans_le (by rw [lev_zero]; linarith [t.2.2])
  have h1 : ∀ x : Circle × unitInterval, 3 / 8 ≤ (bands (1, x)).2.1 := fun x =>
    le_of_le_of_eq (by linarith [(abs_le.1 (hp x).2.2.1).1]) (upper_snd (polar x)).symm
  have hy : (bands (i, z, t)).2.1 = (bands (i', z', t')).2.1 :=
    (congrArg (fun p : R3 => p.2.1) h :)
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨i', rfl⟩ with rfl | rfl
  · have hl : ∀ (z : Circle) (t : unitInterval), bands (0, z, t) =
        bandsCircuit.q (0 : Fin 2) (turn z) (((t : ℝ) - 1 / 2) / 4) := bandsCircuit.link_apply _
    have hw : ∀ t : unitInterval, |((t : ℝ) - 1 / 2) / 4| ≤ 1 / 4 := fun t =>
      abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    rw [hl, hl] at h
    obtain ⟨-, hu, hd, rfl⟩ := bandsCircuit.inj _ _ _ (turn_mem z) _ (turn_mem z') _ _ (hw t)
      (hw t') _ hc _ hc' h
    rw [show z = z' by rw [← exp_turn z, hu, exp_turn], show t = t' from Subtype.ext (by linarith)]
    exact ⟨rfl, rfl⟩
  · linarith [h0 z t, h1 (z', t')]
  · linarith [h0 z' t', h1 (z, t)]
  · obtain ⟨h2, h3⟩ := upper_inj (hp (z, t)) (hp (z', t')) hc hc' h
    exact ⟨Prod.ext rfl (injective_polar h2), h3⟩

/-- The second smoothing of the crossing link with a flap. -/
def bSmoothing : FramedLink R3 ∅ := ofDil bands continuous_bands bands_inj

/-- The ribbon of the second smoothing. -/
theorem ribbon_bSmoothing : bSmoothing.ribbon = outside ∪ β '' bSmoothingRibbon := by
  have htop : β '' topBand = (fun x : ℝ × ℝ => flat x.1 (1 / 2 + x.2)) '' (Icc (-1) 1 ×ˢ widths) :=
    image_bandStrip (by norm_num [abs_le]) fun p => Iff.rfl
  have hbot : β '' bottomBand =
      (fun x : ℝ × ℝ => flat x.1 (-1 / 2 + x.2)) '' (Icc (-1) 1 ×ˢ widths) :=
    image_bandStrip (by norm_num [abs_le]) fun p => by simp [bottomBand, neg_div]
  rw [bSmoothingRibbon_eq, image_union, htop, hbot]
  have hlev : lev 0 + 1 / 8 = -1 / 2 := by norm_num [lev_zero]
  have hLb : ∀ z t, bands (0, z, t) = bandsQ 0 (turn z) (((t : ℝ) - 1 / 2) / 4) := fun z t =>
    bandsCircuit.link_apply (0 : Fin 2) z t
  have hring : ∀ u ∈ Ico (0 : ℝ) 4, ∀ d ∈ widths, bandsQ 0 u d ∈ range bands := fun u hu d hd => by
    obtain ⟨t, rfl⟩ := Circuit.exists_width hd
    exact ⟨(0, Circle.exp (π / 2 * u), t), by rw [hLb, turn_exp hu]⟩
  have hup : ∀ p ∈ punched, upper p ∈ range bands := fun p hp => by
    obtain ⟨x, rfl⟩ := range_polar.symm.subset hp
    exact ⟨(1, x), rfl⟩
  ext q
  constructor
  · rintro ⟨⟨i, z, t⟩, rfl⟩
    change bands (i, z, t) ∈ _
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · rw [hLb]
      have hd := Circuit.width_mem_widths t
      rcases bandsQ_cases 0 (turn_mem z) (((t : ℝ) - 1 / 2) / 4) with ⟨w, e⟩ | ⟨w, e⟩ <;>
        rw [e, hlev]
      · exact Or.inr (Or.inl ⟨(_, _), ⟨⟨by linarith [w.1], by linarith [w.2]⟩, hd⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨_, ⟨by linarith [w.2], by linarith [w.1]⟩, _, hd, rfl⟩)
    · have hp : polar (z, t) ∈ punched := range_polar.subset ⟨_, rfl⟩
      change upper (polar (z, t)) ∈ _
      obtain ⟨h3, h4⟩ := abs_le.1 hp.2.2.1
      rcases lt_or_ge (polar (z, t)).1 1 with h | h
      · exact Or.inl (Or.inl ⟨_, ⟨hp, h⟩, (if_pos h.le).symm⟩)
      · rw [upper_of_le h]
        exact Or.inr (Or.inr ⟨(_, _), ⟨⟨by linarith [hp.2.1], by linarith⟩,
          ⟨by linarith, by linarith⟩⟩, rfl⟩)
  · rintro ((⟨p, ⟨hp, h⟩, rfl⟩ | ⟨v, hv, d, hd, rfl⟩) | ⟨⟨s, d⟩, ⟨hs, hd⟩, rfl⟩ |
      ⟨⟨s, d⟩, ⟨hs, hd⟩, rfl⟩)
    · exact (if_pos h.le : upper p = _) ▸ hup p hp
    · have := hring ((5 - 3 * v) / 2) ⟨by linarith [hv.2], by linarith [hv.1]⟩ d hd
      rwa [bandsQ, if_neg (by linarith [hv.2]), hlev,
        show (5 - 2 * ((5 - 3 * v) / 2)) / 3 = v by ring] at this
    · have := hring ((s + 1) / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩ d hd
      rwa [bandsQ, if_pos (by linarith [hs.2]), hlev,
        show 2 * ((s + 1) / 2) - 1 = s by ring] at this
    · have h1 : (1 : ℝ) ≤ 4 - 3 * s := by linarith [hs.2]
      have := hup (4 - 3 * s, 8 * d) ⟨by linarith, by linarith [hs.1],
        abs_le.2 ⟨by linarith [hd.1], by linarith [hd.2]⟩, Or.inl (by
          rw [abs_of_nonneg (by linarith)]; linarith)⟩
      rwa [upper_of_le h1, show (4 - (4 - 3 * s)) / 3 = s by ring,
        show 8 * d / 8 = d by ring] at this

/-! ### The three links together -/

/-- Outside the cube the three links coincide. -/
theorem ribbon_diff_cube_eq :
    crossing.ribbon \ Icc (-1 : ℝ × ℝ × ℝ) 1 = aSmoothing.ribbon \ Icc (-1 : ℝ × ℝ × ℝ) 1 ∧
      crossing.ribbon \ Icc (-1 : ℝ × ℝ × ℝ) 1 = bSmoothing.ribbon \ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
  rw [← range_β, (of_ribbon_eq ribbon_crossing).1, (of_ribbon_eq ribbon_aSmoothing).1,
    (of_ribbon_eq ribbon_bSmoothing).1]
  exact ⟨rfl, rfl⟩

/-- In the cube the three links are the crossing and its two smoothings. -/
theorem preimage_ribbon :
    β ⁻¹' crossing.ribbon = crossingRibbon ∧ β ⁻¹' aSmoothing.ribbon = aSmoothingRibbon ∧
      β ⁻¹' bSmoothing.ribbon = bSmoothingRibbon :=
  ⟨(of_ribbon_eq ribbon_crossing).2, (of_ribbon_eq ribbon_aSmoothing).2,
    (of_ribbon_eq ribbon_bSmoothing).2⟩

/-- In the cube the three links are those of `Canon.Skein.HonestTriple`. -/
theorem cube_inter_ribbon_eq :
    Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ crossing.ribbon = Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ LxFull.ribbon ∧
      Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ aSmoothing.ribbon = Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ La.ribbon ∧
        Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ bSmoothing.ribbon = Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ Lb.ribbon := by
  obtain ⟨-, -, -, -, -, -, h1, h2, h3⟩ := honest_triple_facts
  simp only [cube_inter_eq_image, preimage_ribbon, h1, h2, h3, and_self]

/-- Every annulus fibre of a track leaves the cube. -/
theorem Track.not_subset_range (T : Track) (i : Fin T.link.n) (θ : ℝ) :
    ¬ T.link.toFun '' arcFibre i θ ⊆ range β := fun h => by
  have h1 : T.strip (polar (Circle.exp θ, 0)) ∈ range β :=
    h ⟨(i, Circle.exp θ, 0), ⟨rfl, rfl⟩, rfl⟩
  have h2 := polar_zero_fst (Circle.exp θ)
  rw [strip, if_pos h2.le] at h1
  exact ret_notMem_range_β (start_mem (range_polar.subset ⟨_, rfl⟩) h2) _ h1

/-- A link with no fibre in the cube does not satisfy the fibre clause. -/
theorem not_fibreClause {L : FramedLink R3 ∅}
    (h : ∀ i θ, ¬ L.toFun '' arcFibre i θ ⊆ range β) {S₁ E₁ E₁' S₂ E₂ E₂' : Set StandardBall} :
    ¬ L.FibreClause β S₁ E₁ E₁' S₂ E₂ E₂' := by
  rintro ⟨i, _, a, _, _, _, -, -, -, -, -, -, ⟨-, h1⟩, -⟩
  rcases h1 with h1 | h1 <;> exact h i a (h1.1.trans_subset (image_subset_range _ _))

/-- The crossing link with a flap is not part of a fibred triple: its flap is not a strand. -/
theorem not_isFibredTriple (L₀ Linf : FramedLink R3 ∅) : ¬ IsFibredTriple β crossing L₀ Linf :=
  fun h => not_fibreClause crossTrack.not_subset_range h.1

end ComplementaryLemmas.SkeinFlap
