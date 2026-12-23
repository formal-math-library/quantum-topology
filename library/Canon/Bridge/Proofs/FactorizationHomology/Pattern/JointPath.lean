/-
From the joint of the collar to the marked interval of the glued pieces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.CollarJoint

/-!
# The path from the collar to the marked interval

The joint of the collar is moved to the marked disc with its push in four parts: the pressed surface
is squeezed to the left of the marked disc, the box is carried down along the right and turned to
the marked disc, the pressing becomes the upward push, and the squeeze is undone.  All joints on the
way are tidy.

## Main definitions

* `FactorizationHomology.Bridge.jointPath`: the path of joints.

## Main results

* `FactorizationHomology.Bridge.isTidy_jointPath`: it runs through tidy joints.
* `FactorizationHomology.Bridge.locallyCompactSpace_surface`: the surface is locally compact.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

variable {n : ℕ}

/-- An odd increasing map of the line with slope `1/2` at `0`, bounded by `1 / (2 s)`. -/
def boundedMap (s : I) (x : ℝ) : ℝ :=
  x / (2 * (1 + s * |x|))

theorem two_mul_one_add_pos (s : I) (x : ℝ) : 0 < 2 * (1 + (s : ℝ) * |x|) := by
  have := mul_nonneg s.2.1 (abs_nonneg x)
  linarith

theorem continuous_boundedMap : Continuous fun q : I × ℝ => boundedMap q.1 q.2 :=
  continuous_snd.div (by fun_prop) fun q => (two_mul_one_add_pos q.1 q.2).ne'

theorem strictMono_boundedMap (s : I) : StrictMono (boundedMap s) := fun x y h => by
  have hs := s.2.1
  rw [boundedMap, boundedMap, div_lt_div_iff₀ (two_mul_one_add_pos s x) (two_mul_one_add_pos s y)]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_pos (hx.trans_lt h)]
    nlinarith
  · rcases le_or_gt 0 y with hy | hy
    · have := mul_nonneg (mul_nonneg hs (abs_nonneg x)) hy
      have := mul_nonneg (mul_nonneg hs (abs_nonneg y)) (neg_nonneg.2 hx.le)
      nlinarith
    · rw [abs_of_neg hx, abs_of_neg hy]
      nlinarith

theorem abs_boundedMap_le (s : I) (x : ℝ) : |boundedMap s x| ≤ |x| / 2 := by
  rw [boundedMap, abs_div, abs_of_pos (two_mul_one_add_pos s x)]
  refine div_le_div_of_nonneg_left (abs_nonneg x) two_pos ?_
  linarith [mul_nonneg s.2.1 (abs_nonneg x)]

theorem mul_abs_boundedMap_lt (s : I) (x : ℝ) : (s : ℝ) * |boundedMap s x| < 1 / 2 := by
  rw [boundedMap, abs_div, abs_of_pos (two_mul_one_add_pos s x), mul_div_assoc',
    div_lt_iff₀ (two_mul_one_add_pos s x)]
  linarith

theorem abs_boundedMap_one_lt (x : ℝ) : |boundedMap 1 x| < 1 / 2 := by
  simpa using mul_abs_boundedMap_lt 1 x

/-- A stage of the slides: squeezed by `s` to the left, pressed and pushed up in the proportion
`u`. -/
def moveSlide (n : ℕ) (s u : I) : Slide n where
  column := Canon.squeezeRight (4 * n + 1) s
  height x y := (1 - (u : ℝ)) * pressHeight y + u * (y + max 0 (x - 4 * n))
  continuous_column := by
    unfold Canon.squeezeRight
    refine (continuous_const.mul continuous_id).add (continuous_const.mul
      (Continuous.add (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_)))
    exact ne_of_gt (by linarith [le_max_left 0 (x - (4 * n + 1 : ℝ))])
  continuous_height := by
    have := continuous_pressHeight
    fun_prop
  strictMono_column := Canon.strictMono_squeezeRight _ s.2.1 s.2.2
  strictMono_height x y y' h := by
    rcases u.2.2.eq_or_lt with h1 | h1
    · simp [h1, h]
    · exact add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left (strictMono_pressHeight h) (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) u.2.1)
  column_le x := Canon.squeezeRight_le _ x s.2.1
  column_eq h := Canon.squeezeRight_of_le _ (by linarith)
  height_eq hx hy := by
    rw [pressHeight_of_le (hy.trans two_pos.le), max_eq_left (by linarith)]
    ring
  height_pos {x y} hy := by
    rcases u.2.2.eq_or_lt with h1 | h1
    · have := le_max_left 0 (x - 4 * (n : ℝ))
      simp only [h1, sub_self, zero_mul, one_mul, zero_add]
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (pressHeight_pos hy))
        (mul_nonneg u.2.1 (by linarith [le_max_left 0 (x - 4 * (n : ℝ))]))

theorem moveSlide_one_re_lt (n : ℕ) (u : I) (z : ℂ) :
    ((moveSlide n 1 u).plane z).re < 4 * n + 2 := by
  have := Canon.squeezeRight_one_lt (4 * (n : ℝ) + 1) z.re
  simp only [Slide.plane, moveSlide, Icc.coe_one]
  linarith

theorem moveSlide_zero_im_lt (n : ℕ) (s : I) (z : ℂ) :
    ((moveSlide n s 0).plane z).im < 1 + 2 * Real.exp 2 := by
  simpa [Slide.plane, moveSlide] using pressHeight_lt (y := z.im)

theorem continuous_moveSlide_plane {X : Type*} [TopologicalSpace X] {f g : X → I}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun q : X × ℂ => (moveSlide n (f q.1) (g q.1)).plane q.2 := by
  have hs : Continuous fun q : X × ℂ => ((f q.1 : I) : ℝ) :=
    continuous_subtype_val.comp (hf.comp continuous_fst)
  have hu : Continuous fun q : X × ℂ => ((g q.1 : I) : ℝ) :=
    continuous_subtype_val.comp (hg.comp continuous_fst)
  have h1 : Continuous fun q : X × ℂ =>
      Canon.squeezeRight (4 * n + 1) (f q.1) q.2.re := by
    unfold Canon.squeezeRight
    refine ((continuous_const.sub hs).mul (Complex.continuous_re.comp continuous_snd)).add (hs.mul
      (Continuous.add (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun q => ?_)))
    exact ne_of_gt (by linarith [le_max_left 0 (q.2.re - (4 * n + 1 : ℝ))])
  have h2 : Continuous fun q : X × ℂ => (1 - (g q.1 : ℝ)) * pressHeight q.2.im +
      (g q.1 : ℝ) * (q.2.im + max 0 (q.2.re - 4 * n)) := by
    have := continuous_pressHeight
    fun_prop
  simp only [Slide.plane_eq, moveSlide]
  exact (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp h2).mul continuous_const)

/-- The box of a stage carried to the right. -/
def rightBox (n : ℕ) (t : I) : Box where
  centre := ⟨(1 - (t : ℝ)) * (-1 / 2) + t * (4 * n + 4), 0⟩
  angle := Real.pi / 2
  strength := 0
  along x := 1 + 2 * Real.exp (IncreasingMap.beyond x)
  across y := (1 - (t : ℝ)) * (2 * y) + t * boundedMap 1 y
  continuous_along := collarBox.continuous_along
  continuous_across := by
    have := continuous_boundedMap.comp (Continuous.prodMk_right (1 : I))
    fun_prop
  strictMono_along := collarBox.strictMono_along
  strictMono_across x y h := by
    rcases t.2.2.eq_or_lt with h1 | h1
    · simp [h1, strictMono_boundedMap 1 h]
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith) (by linarith))
        (mul_le_mul_of_nonneg_left (strictMono_boundedMap 1 h).le t.2.1)

/-- The box of a stage carried down. -/
def downBox (n : ℕ) (t : I) : Box where
  centre := ⟨4 * n + 4, 2 * t⟩
  angle := Real.pi / 2
  strength := 0
  along x := (1 - (t : ℝ)) * (1 + 2 * Real.exp (IncreasingMap.beyond x)) + t * boundedMap 1 x
  across := boundedMap 1
  continuous_along := by
    have := collarBox.continuous_along
    have := continuous_boundedMap.comp (Continuous.prodMk_right (1 : I))
    have := IncreasingMap.beyond.contDiff.continuous
    fun_prop
  continuous_across := continuous_boundedMap.comp (Continuous.prodMk_right (1 : I))
  strictMono_along x y h := by
    rcases t.2.2.eq_or_lt with h1 | h1
    · simp [h1, strictMono_boundedMap 1 h]
    · exact add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left (collarBox.strictMono_along h) (by linarith))
        (mul_le_mul_of_nonneg_left (strictMono_boundedMap 1 h).le t.2.1)
  strictMono_across := strictMono_boundedMap 1

/-- The box of a stage turned; at `0` the marked disc. -/
def turnBox (n : ℕ) (s : I) : Box where
  centre := ⟨4 * n + 3 + s, 1 + s⟩
  angle := s * (Real.pi / 2)
  strength := √(1 - (s : ℝ) ^ 2)
  along := boundedMap s
  across := boundedMap s
  continuous_along := continuous_boundedMap.comp (Continuous.prodMk_right s)
  continuous_across := continuous_boundedMap.comp (Continuous.prodMk_right s)
  strictMono_along := strictMono_boundedMap s
  strictMono_across := strictMono_boundedMap s

theorem rightBox_plane (t : I) (v : ℂ) : (rightBox n t).plane v =
    ⟨(1 - (t : ℝ)) * (-1 / 2) + t * (4 * n + 4) -
        ((1 - (t : ℝ)) * (2 * v.im) + t * boundedMap 1 v.im),
      1 + 2 * Real.exp (IncreasingMap.beyond v.re)⟩ := by
  apply Complex.ext <;>
    simp [Box.plane, rightBox, squeeze_zero_left, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, -Complex.ofReal_div]
  all_goals first | ring | exact Complex.exp_ofReal_re _

theorem downBox_plane (t : I) (v : ℂ) : (downBox n t).plane v =
    ⟨4 * n + 4 - boundedMap 1 v.im, 2 * t +
      ((1 - (t : ℝ)) * (1 + 2 * Real.exp (IncreasingMap.beyond v.re)) +
        t * boundedMap 1 v.re)⟩ := by
  apply Complex.ext <;>
    simp [Box.plane, downBox, squeeze_zero_left, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, -Complex.ofReal_div]
  all_goals first | exact Or.inl (Complex.exp_ofReal_re _) | ring

theorem lt_rightBox_im (t : I) (v : ℂ) :
    1 + 2 * Real.exp 2 < ((rightBox n t).plane v).im := by
  rw [rightBox_plane]
  have := Real.exp_lt_exp.2 (IncreasingMap.two_lt_beyond v.re)
  linarith

theorem downBox_bounds (t : I) (v : ℂ) :
    4 * (n : ℝ) + 2 < ((downBox n t).plane v).re ∧ 0 < ((downBox n t).plane v).im := by
  rw [downBox_plane]
  have h1 := abs_lt.1 (abs_boundedMap_one_lt v.im)
  have h2 := abs_lt.1 (abs_boundedMap_one_lt v.re)
  have := Real.exp_pos (IncreasingMap.beyond v.re)
  refine ⟨by linarith, ?_⟩
  simp only
  nlinarith [t.2.1, t.2.2]

theorem turnBox_bounds (s : I) (v : ℂ) :
    4 * (n : ℝ) + 2 < ((turnBox n s).plane v).re ∧ 0 < ((turnBox n s).plane v).im := by
  set u := squeeze √(1 - (s : ℝ) ^ 2) v
  set w : ℂ := ((boundedMap s u.re : ℝ) : ℂ) + ((boundedMap s u.im : ℝ) : ℂ) * Complex.I
  have hs := s.2.1
  have hs' := s.2.2
  have hk : (√(1 - (s : ℝ) ^ 2)) ^ 2 = 1 - (s : ℝ) ^ 2 := Real.sq_sqrt (by nlinarith)
  have hsum : |boundedMap s u.re| + |boundedMap s u.im| < 1 + s := by
    rcases le_or_gt (s : ℝ) (2 / 3) with h | h
    · have hu : ‖√(1 - (s : ℝ) ^ 2) • u‖ < 1 := by
        have e : √(1 - (s : ℝ) ^ 2) • u = squeeze 1 (√(1 - (s : ℝ) ^ 2) • v) := by
          simp only [u, squeeze, one_smul]
          rw [smul_comm]
        rw [e]
        exact norm_squeeze_one_lt _
      have hu2 : (1 - (s : ℝ) ^ 2) * (u.re ^ 2 + u.im ^ 2) < 1 := by
        have h2 := pow_lt_pow_left₀ hu (norm_nonneg _) two_ne_zero
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hk, Complex.sq_norm,
          Complex.normSq_apply, one_pow] at h2
        linarith [show u.re * u.re + u.im * u.im = u.re ^ 2 + u.im ^ 2 by ring]
      have ha := abs_boundedMap_le s u.re
      have hb := abs_boundedMap_le s u.im
      have h59 : (5 : ℝ) / 9 ≤ 1 - (s : ℝ) ^ 2 := by nlinarith
      have hr : u.re ^ 2 + u.im ^ 2 < 9 / 5 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
      nlinarith [sq_abs u.re, sq_abs u.im, sq_nonneg (|u.re| - |u.im|), abs_nonneg u.re,
        abs_nonneg u.im]
    · have ha := mul_abs_boundedMap_lt s u.re
      have hb := mul_abs_boundedMap_lt s u.im
      nlinarith
  have hw : ‖Complex.exp (((turnBox n s).angle : ℂ) * Complex.I) * w‖ < 1 + s := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (Complex.norm_le_abs_re_add_abs_im w).trans_lt ?_
    simpa [w] using hsum
  have h1 := abs_le.1 (Complex.abs_re_le_norm
    (Complex.exp (((turnBox n s).angle : ℂ) * Complex.I) * w))
  have h2 := abs_le.1 (Complex.abs_im_le_norm
    (Complex.exp (((turnBox n s).angle : ℂ) * Complex.I) * w))
  rw [show (turnBox n s).plane v = (⟨4 * n + 3 + s, 1 + s⟩ : ℂ) +
    Complex.exp (((turnBox n s).angle : ℂ) * Complex.I) * w from rfl]
  constructor <;> simp only [Complex.add_re, Complex.add_im] <;> linarith

theorem cos_mul_pi_div_two_nonneg (s : I) : 0 ≤ Real.cos (s * (Real.pi / 2)) :=
  Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos, s.2.1], by nlinarith [Real.pi_pos, s.2.1, s.2.2]⟩

theorem turnBox_zero_plane (v : ℂ) :
    (turnBox n 0).plane v = 4 * n + 3 + Complex.I + 1 / 2 * squeeze 1 v := by
  apply Complex.ext <;> simp [Box.plane, turnBox, boundedMap]
  all_goals ring

theorem moveSlide_one_ne_marked (s : I) {z : ℂ} (hz : 0 < z.im) (v : ℂ) :
    (moveSlide n s 1).plane z ≠ (turnBox n 0).plane v := fun h => by
  rw [turnBox_zero_plane] at h
  have h1 := norm_squeeze_one_lt v
  have hr := abs_le.1 (Complex.abs_re_le_norm (squeeze 1 v))
  have hi := abs_le.1 (Complex.abs_im_le_norm (squeeze 1 v))
  have hc : ((moveSlide n s 1).plane z).re ≤ z.re := (moveSlide n s 1).column_le _
  have hh : ((moveSlide n s 1).plane z).im = z.im + max 0 (z.re - 4 * n) := by
    simp [Slide.plane, moveSlide]
  rw [h] at hc hh
  simp at hc hh
  linarith [le_max_right 0 (z.re - 4 * (n : ℝ))]

section Joined

variable (Q : Canon.GluingPattern n)

/-- Two joints are joined by a path of tidy joints. -/
def TidyJoined (J K : Joint Q.orientation) : Prop :=
  ∃ γ : Path J K, ∀ t, IsTidy Q (γ t)

variable {Q}

theorem TidyJoined.trans {J K L : Joint Q.orientation} (h : TidyJoined Q J K)
    (h' : TidyJoined Q K L) : TidyJoined Q J L :=
  have ⟨γ, hγ⟩ := h
  have ⟨δ, hδ⟩ := h'
  ⟨γ.trans δ, Canon.forall_path_trans (Q := IsTidy Q) γ δ hγ hδ⟩

theorem TidyJoined.symm {J K : Joint Q.orientation} (h : TidyJoined Q J K) : TidyJoined Q K J :=
  have ⟨γ, hγ⟩ := h
  ⟨γ.symm, fun _ => hγ _⟩

theorem jointOfBox_congr {B B' : Box} {S S' : Slide n} (hB : B.plane = B'.plane)
    (hS : S.plane = S'.plane) (hpos hmiss hpos' hmiss') :
    jointOfBox Q B S hpos hmiss = jointOfBox Q B' S' hpos' hmiss' := by
  refine Joint.ext (fun z => congrArg Q.discMap (Subtype.ext (congrFun hB _))) fun x => ?_
  rcases Q.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · exact congrArg Q.discMap (Subtype.ext (congrFun hS _))
  · rfl

/-- A continuous family of stages joins its ends. -/
theorem tidyJoined_stages (B : I → Box) (S : I → Slide n)
    (hpos : ∀ t v, 0 < ((B t).plane v).im)
    (hmiss : ∀ t z v, 0 < z.im → (S t).plane z ≠ (B t).plane v)
    (hcos : ∀ t, 0 ≤ Real.cos (B t).angle)
    (hB : Continuous fun q : I × ℂ => (B q.1).plane q.2)
    (hS : Continuous fun q : I × ℂ => (S q.1).plane q.2) :
    TidyJoined Q (jointOfBox Q (B 0) (S 0) (hpos 0) (hmiss 0))
      (jointOfBox Q (B 1) (S 1) (hpos 1) (hmiss 1)) :=
  ⟨⟨⟨fun t => jointOfBox Q (B t) (S t) (hpos t) (hmiss t),
    continuous_jointOfBox Q B S hpos hmiss hB hS⟩, rfl, rfl⟩,
    fun t => isTidy_jointOfBox Q _ _ (hpos t) (hmiss t) (hcos t)⟩

end Joined

variable (Q : Canon.GluingPattern n)

theorem rightBox_zero_plane : (rightBox n 0).plane = collarBox.plane := funext fun v => by
  rw [rightBox_plane, collarBox_plane]
  exact Complex.ext (by simp [collarPoint]; ring) (by simp [collarPoint])

theorem rightBox_one_plane : (rightBox n 1).plane = (downBox n 0).plane := funext fun v => by
  rw [rightBox_plane, downBox_plane]
  exact Complex.ext (by simp) (by simp)

theorem downBox_one_plane : (downBox n 1).plane = (turnBox n 1).plane := funext fun v => by
  rw [downBox_plane]
  apply Complex.ext <;>
    simp [Box.plane, turnBox, squeeze_zero_left, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, -Complex.ofReal_div]
  all_goals ring

theorem collar_miss (s : I) (z v : ℂ) :
    (moveSlide n s 0).plane z ≠ collarBox.plane v := fun h =>
  lt_irrefl _ ((lt_collarBox_plane_im v).trans_le
    ((congrArg Complex.im h).symm.trans_le (moveSlide_zero_im_lt n s z).le))

theorem right_miss (t : I) (z v : ℂ) : (moveSlide n 1 0).plane z ≠ (rightBox n t).plane v :=
  fun h => lt_irrefl _ ((lt_rightBox_im t v).trans_le
    ((congrArg Complex.im h).symm.trans_le (moveSlide_zero_im_lt n 1 z).le))

theorem squeezed_miss {B : Box} (u : I) (hB : ∀ v, 4 * (n : ℝ) + 2 < (B.plane v).re) (z v : ℂ) :
    (moveSlide n 1 u).plane z ≠ B.plane v := fun h =>
  lt_irrefl _ ((hB v).trans_le ((congrArg Complex.re h).symm.trans_le
    (moveSlide_one_re_lt n u z).le))

/-- The marked disc and its push are a stage. -/
theorem jointOfBox_turnBox_zero :
    jointOfBox Q (turnBox n 0) (moveSlide n 0 1) (fun v => (turnBox_bounds 0 v).2)
        (fun _ v hz => moveSlide_one_ne_marked 0 hz v) =
      Joint.ofMarked Q.markedInterval := by
  refine Joint.ext (fun z => ?_) fun x => ?_
  · refine congrArg Q.discMap (Subtype.ext ?_)
    change (turnBox n 0).plane (spreadDisc z) = _
    rw [turnBox_zero_plane, squeeze_spreadDisc]
    rfl
  · rcases Q.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
    · refine congrArg Q.discMap (Subtype.ext ?_)
      change (moveSlide n 0 1).plane z = _
      apply Complex.ext <;>
        simp [Slide.plane, moveSlide, Canon.squeezeRight,
          Canon.GluingPattern.shearDisc, Canon.GluingPattern.shearPlane_apply,
          Canon.GluingPattern.rampHeight]
    · rfl

variable (P : Surface.GluingPattern n)

/-- The collar is joined to the marked interval through tidy joints. -/
theorem tidyJoined_collarJoint :
    TidyJoined (ofPattern P) (collarJoint P) (Joint.ofMarked (ofPattern P).markedInterval) := by
  have hc : Continuous fun t : I => unitInterval.symm t := unitInterval.continuous_symm
  have h1 := tidyJoined_stages (Q := ofPattern P) (fun _ => collarBox) (fun t => moveSlide n t 0)
    (fun _ => collarBox_plane_im_pos) (fun t z v _ => collar_miss t z v)
    (fun _ => by simp [collarBox])
    (collarBox.continuous_plane.comp continuous_snd)
    (continuous_moveSlide_plane continuous_id continuous_const)
  have h2 := tidyJoined_stages (Q := ofPattern P) (rightBox n) (fun _ => moveSlide n 1 0)
    (fun t v => lt_trans (by positivity) (lt_rightBox_im t v)) (fun t z v _ => right_miss t z v)
    (fun _ => by simp [rightBox])
    (Box.continuous_plane_family _ (by simp only [rightBox, Complex.mk_eq_add_mul_I]; fun_prop)
      (by simp only [rightBox]; fun_prop) (by simp only [rightBox]; fun_prop)
      (by
        have := IncreasingMap.beyond.contDiff.continuous
        simp only [rightBox]
        fun_prop)
      (by
        have := continuous_boundedMap.comp (Continuous.prodMk_right (1 : I))
        simp only [rightBox]
        fun_prop))
    (continuous_moveSlide_plane continuous_const continuous_const)
  have h3 := tidyJoined_stages (Q := ofPattern P) (downBox n) (fun _ => moveSlide n 1 0)
    (fun t v => (downBox_bounds t v).2)
    (fun t z v _ => squeezed_miss 0 (fun v => (downBox_bounds t v).1) z v)
    (fun _ => by simp [downBox])
    (Box.continuous_plane_family _ (by simp only [downBox, Complex.mk_eq_add_mul_I]; fun_prop)
      (by simp only [downBox]; fun_prop) (by simp only [downBox]; fun_prop)
      (by
        have := IncreasingMap.beyond.contDiff.continuous
        have := continuous_boundedMap.comp (Continuous.prodMk_right (1 : I))
        simp only [downBox]
        fun_prop)
      (by
        have := continuous_boundedMap.comp (Continuous.prodMk_right (1 : I))
        simp only [downBox]
        fun_prop))
    (continuous_moveSlide_plane continuous_const continuous_const)
  have h4 := (tidyJoined_stages (Q := ofPattern P) (turnBox n) (fun _ => moveSlide n 1 0)
    (fun s v => (turnBox_bounds s v).2)
    (fun s z v _ => squeezed_miss 0 (fun v => (turnBox_bounds s v).1) z v)
    cos_mul_pi_div_two_nonneg
    (Box.continuous_plane_family _ (by simp only [turnBox, Complex.mk_eq_add_mul_I]; fun_prop)
      (by simp only [turnBox]; fun_prop) (by simp only [turnBox]; fun_prop)
      continuous_boundedMap continuous_boundedMap)
    (continuous_moveSlide_plane continuous_const continuous_const)).symm
  have h5 := tidyJoined_stages (Q := ofPattern P) (fun _ => turnBox n 0) (fun u => moveSlide n 1 u)
    (fun _ v => (turnBox_bounds 0 v).2)
    (fun u z v _ => squeezed_miss u (fun v => (turnBox_bounds 0 v).1) z v)
    (fun _ => cos_mul_pi_div_two_nonneg 0)
    ((turnBox n 0).continuous_plane.comp continuous_snd)
    (continuous_moveSlide_plane continuous_const continuous_id)
  have h6 := tidyJoined_stages (Q := ofPattern P) (fun _ => turnBox n 0)
    (fun t => moveSlide n (unitInterval.symm t) 1)
    (fun _ v => (turnBox_bounds 0 v).2) (fun t z v hz => moveSlide_one_ne_marked _ hz v)
    (fun _ => cos_mul_pi_div_two_nonneg 0)
    ((turnBox n 0).continuous_plane.comp continuous_snd)
    (continuous_moveSlide_plane hc continuous_const)
  have hstart : collarJoint P =
      jointOfBox (ofPattern P) collarBox (moveSlide n 0 0) collarBox_plane_im_pos
        (fun z v _ => collar_miss 0 z v) :=
    jointOfBox_congr rfl (funext fun z => Complex.ext
      (by simp [Slide.plane, moveSlide, pressSlide, Canon.squeezeRight])
      (by simp [Slide.plane, moveSlide, pressSlide])) _ _ _ _
  rw [hstart, ← jointOfBox_turnBox_zero]
  refine h1.trans ?_
  rw [jointOfBox_congr rightBox_zero_plane.symm rfl _ _
    (fun v => lt_trans (by positivity) (lt_rightBox_im 0 v)) (fun z v _ => right_miss 0 z v)]
  refine h2.trans ?_
  rw [jointOfBox_congr rightBox_one_plane rfl _ _ (fun v => (downBox_bounds 0 v).2)
    (fun z v _ => squeezed_miss 0 (fun v => (downBox_bounds 0 v).1) z v)]
  refine h3.trans ?_
  rw [jointOfBox_congr downBox_one_plane rfl _ _ (fun v => (turnBox_bounds 1 v).2)
    (fun z v _ => squeezed_miss 0 (fun v => (turnBox_bounds 1 v).1) z v)]
  refine h4.trans (h5.trans ?_)
  simpa only [unitInterval.symm_zero, unitInterval.symm_one] using h6

/-- The glued pieces of the plane form a locally compact space. -/
theorem locallyCompactSpace_surface : LocallyCompactSpace (ofPattern P).Surface := by
  refine ⟨fun x U hU => ?_⟩
  rcases (ofPattern P).exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · have : LocallyCompactSpace (Canon.gluingDisc n) :=
      (Canon.isOpen_gluingDisc n).locallyCompactSpace
    have h := (ofPattern P).isOpenEmbedding_discMap
    obtain ⟨K, hK, hKU, hKc⟩ := LocallyCompactSpace.local_compact_nhds z _
      (h.continuous.continuousAt.preimage_mem_nhds hU)
    exact ⟨_, h.isOpenMap.image_mem_nhds hK, image_subset_iff.2 hKU, hKc.image h.continuous⟩
  · have : LocallyCompactSpace Canon.handleBand := Canon.isOpen_handleBand.locallyCompactSpace
    have h := (ofPattern P).isOpenEmbedding_band i
    obtain ⟨K, hK, hKU, hKc⟩ := LocallyCompactSpace.local_compact_nhds w _
      (h.continuous.continuousAt.preimage_mem_nhds hU)
    exact ⟨_, h.isOpenMap.image_mem_nhds hK, image_subset_iff.2 hKU, hKc.image h.continuous⟩

/-- The path from the joint of the collar to the marked interval. -/
def jointPath : Path (collarJoint P) (Joint.ofMarked (ofPattern P).markedInterval) :=
  (tidyJoined_collarJoint P).choose

/-- The path from the collar to the marked interval runs through tidy joints. -/
theorem isTidy_jointPath (t : I) : IsTidy (ofPattern P) (jointPath P t) :=
  (tidyJoined_collarJoint P).choose_spec t

end FactorizationHomology.Bridge

end
