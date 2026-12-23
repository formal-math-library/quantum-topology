/-
The smoothings of a crossing are pictures without holes.
-/
import Canon.BarNatan.Bracket.DiskCrossing
import Canon.Lemmas.BarNatan.ArcPicture.ClosedArcs
import Canon.Lemmas.BarNatan.ArcPicture.Invariance

/-!
# The smoothings of a crossing as pictures

Each of the two smoothings of a crossing consists of two arcs, and each of these is the arc in the
right half of the disc, turned by a multiple of a right angle.

## Main definitions

* `BarNatan.DiskCob3.crossingPicture t`: the smoothing `t` of a crossing, a picture without holes.

## Main results

* `BarNatan.DiskCob3.sUnion_crossingPicture`: it consists of the points of the smoothing.
* `BarNatan.DiskCob3.pair_crossingPicture`, `BarNatan.DiskCob3.loops_crossingPicture`: its wiring.
-/

open Set Metric Topology
open scoped Real

noncomputable section

namespace Jordan

/-- A compact set with a continuous injective function onto an interval is an arc. -/
theorem IsArc.of_isCompact {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X}
    (hA : IsCompact A) {f : X → ℝ} (hf : ContinuousOn f A) (hinj : InjOn f A) {p q : X}
    (hp : p ∈ A) (hq : q ∈ A) (hpq : f p < f q) (h : f '' A = Icc (f p) (f q)) : IsArc A p q := by
  have := isCompact_iff_compactSpace.1 hA
  have hbij : BijOn f A (Icc (f p) (f q)) := h ▸ hinj.bijOn_image
  let e : A ≃ₜ Icc (f p) (f q) := Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv f)
    (hf.domRestrict.subtype_mk _)
  have he : ∀ x (hx : x ∈ A) (hx' : f x ∈ Icc (f p) (f q)), (e.symm ⟨f x, hx'⟩ : X) = x :=
    fun x hx hx' => congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  have key := IsArc.of_Icc hpq (γ := fun t => (e.symm (projIcc _ _ hpq.le t) : X))
    (continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc)).continuousOn
    fun s hs t ht hst => by
      have := e.symm.injective (Subtype.ext hst)
      rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at this
      exact congrArg Subtype.val this
  rw [projIcc_left, projIcc_right, he p hp, he q hq] at key
  convert key
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have hx' := hbij.mapsTo hx
    exact ⟨f x, hx', (congrArg (fun t => (e.symm t : X)) (projIcc_of_mem _ hx')).trans
      (he x hx hx')⟩
  · rintro _ ⟨t, -, rfl⟩
    exact (e.symm _).2

end Jordan

namespace BarNatan.DiskCob3

open Real (smoothTransition)

theorem crossingLevel_not (o b : Bool) : crossingLevel o (!b) = -crossingLevel o b := by
  cases o <;> cases b <;> norm_num [crossingLevel]

/-- The arc of the curve `Re z² = β(z)` in the right half of the disc. -/
def rightArc : Set ℂ := {z | ‖z‖ ≤ 1 ∧ crossingFun 1 z = 0 ∧ 0 ≤ z.re}

theorem crossingFun_eq (c : ℝ) (z : ℂ) : crossingFun c z =
    z.re ^ 2 - z.im ^ 2 - c * smoothTransition (1 - 2 * (z.re ^ 2 + z.im ^ 2)) := by
  rw [crossingFun, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two z, Complex.mul_re]
  ring_nf

theorem re_pos_of_mem_rightArc {z : ℂ} (hz : z ∈ rightArc) : 0 < z.re := by
  refine hz.2.2.lt_of_ne fun h => ?_
  have h1 := hz.2.1
  rw [crossingFun_eq, ← h] at h1
  have h2 := smoothTransition.nonneg (1 - 2 * ((0 : ℝ) ^ 2 + z.im ^ 2))
  have h3 : z.im ^ 2 = 0 := by nlinarith [sq_nonneg z.im]
  rw [h3, smoothTransition.one_of_one_le (by norm_num)] at h1
  norm_num at h1

theorem isCompact_rightArc : IsCompact rightArc := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_
    fun z hz => mem_closedBall_zero_iff.2 hz.1
  exact (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_eq (contDiff_crossingFun.comp (contDiff_prodMk_right _)).continuous
      continuous_const).inter (isClosed_le continuous_const Complex.continuous_re))

theorem injOn_im_rightArc : InjOn Complex.im rightArc := by
  have key : ∀ z ∈ rightArc, ∀ w ∈ rightArc, z.im = w.im → ¬z.re < w.re := fun z hz w hw h hlt => by
    have h1 := hz.2.1
    have h2 := hw.2.1
    rw [crossingFun_eq] at h1 h2
    have h3 : z.re ^ 2 < w.re ^ 2 := pow_lt_pow_left₀ hlt hz.2.2 two_ne_zero
    have h4 : smoothTransition (1 - 2 * (w.re ^ 2 + w.im ^ 2)) ≤
        smoothTransition (1 - 2 * (z.re ^ 2 + z.im ^ 2)) :=
      smoothTransition.monotone (by rw [h]; linarith)
    rw [h] at h1 h4
    linarith
  exact fun z hz w hw h => Complex.ext (le_antisymm (not_lt.1 (key w hw z hz h.symm))
    (not_lt.1 (key z hz w hw h))) h

theorem im_image_rightArc : Complex.im '' rightArc = Icc (-(√2 / 2)) (√2 / 2) := by
  have h2 : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt two_pos.le]
    norm_num
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    have h3 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have := pow_le_one₀ (n := 2) (norm_nonneg z) hz.1
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← pow_two, ← pow_two] at this
    have h4 := hz.2.1
    rw [crossingFun_eq] at h4
    have h5 := smoothTransition.nonneg (1 - 2 * (z.re ^ 2 + z.im ^ 2))
    exact abs_le.1 (abs_le_of_sq_le_sq (by linarith) (by positivity))
  · have hy2 : y ^ 2 ≤ 1 / 2 := h2 ▸ sq_le_sq' hy.1 hy.2
    have h3 : |y| ≤ √(1 - y ^ 2) := Real.abs_le_sqrt (by linarith)
    have hcont : Continuous fun x : ℝ => crossingFun 1 ⟨x, y⟩ := by
      simp only [crossingFun_eq]
      exact (((continuous_pow 2).sub continuous_const).sub (continuous_const.mul
        (smoothTransition.continuous.comp (by fun_prop))))
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc h3 hcont.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by
        rw [crossingFun_eq]
        have := smoothTransition.nonneg (1 - 2 * (|y| ^ 2 + y ^ 2))
        simp only [sq_abs] at this ⊢
        linarith, by
        rw [crossingFun_eq]
        simp only
        rw [Real.sq_sqrt (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
        linarith⟩)
    have hx0 := (abs_nonneg y).trans hx.1
    refine ⟨⟨x, y⟩, ⟨?_, hx', hx0⟩, rfl⟩
    rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_mk, ← pow_two, ← pow_two]
    have := pow_le_pow_left₀ hx0 hx.2 2
    rw [Real.sq_sqrt (by linarith)] at this
    linarith

theorem isArc_rightArc :
    Jordan.IsArc rightArc (Circle.exp (-(π / 4))) (Circle.exp (π / 4)) := by
  have hre : ∀ θ : ℝ, (Circle.exp θ : ℂ).re = Real.cos θ := fun θ => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ∀ θ : ℝ, (Circle.exp θ : ℂ).im = Real.sin θ := fun θ => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hmem : ∀ θ : ℝ, Real.cos θ = √2 / 2 → Real.sin θ ^ 2 = 1 / 2 →
      (Circle.exp θ : ℂ) ∈ rightArc := fun θ hc hs => by
    refine ⟨(Circle.norm_coe _).le, ?_, ?_⟩
    · rw [crossingFun_eq, hre, him, hc, hs, div_pow, Real.sq_sqrt two_pos.le,
        smoothTransition.zero_of_nonpos (by norm_num)]
      norm_num
    · rw [hre, hc]
      positivity
  have h2 : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt two_pos.le]
    norm_num
  refine .of_isCompact isCompact_rightArc Complex.continuous_im.continuousOn injOn_im_rightArc
    (hmem _ (by rw [Real.cos_neg, Real.cos_pi_div_four]) (by
      rw [Real.sin_neg, Real.sin_pi_div_four, neg_sq, h2]))
    (hmem _ Real.cos_pi_div_four (by rw [Real.sin_pi_div_four, h2])) ?_ ?_
  · rw [him, him, Real.sin_neg, Real.sin_pi_div_four]
    linarith [Real.sqrt_pos.2 (two_pos (α := ℝ))]
  · rw [him, him, Real.sin_neg, Real.sin_pi_div_four, im_image_rightArc]

/-- The right arc, turned by `q` right angles. -/
def turnedArc (q : ℕ) : Set ℂ := (Complex.I ^ q * ·) '' rightArc

theorem I_pow_mul_exp (q : ℕ) (θ : ℝ) :
    Complex.I ^ q * (Circle.exp θ : ℂ) = Circle.exp (q * (π / 2) + θ) := by
  have h : Complex.I = (Circle.exp (π / 2) : ℂ) := by
    rw [Circle.coe_exp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I.symm
  rw [h, ← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul, ← Circle.coe_mul, ← Circle.exp_add]

theorem I_pow_mul_exp_neg (q : Fin 4) :
    Complex.I ^ (q : ℕ) * (Circle.exp (-(π / 4)) : ℂ) = Circle.exp (markAngle 4 (q - 1)) := by
  rw [I_pow_mul_exp]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((q - 1 : Fin 4) : ℕ) + 1 = q + 4 * m := by
    have : ∀ q : Fin 4, ((q - 1 : Fin 4) : ℕ) + 1 = q + 4 * if q = 0 then 1 else 0 := by decide
    exact ⟨_, this q⟩
  have hm' : (((q - 1 : Fin 4) : ℕ) : ℝ) = q + 4 * m - 1 :=
    eq_sub_of_add_eq (by exact_mod_cast hm)
  refine congrArg _ (Circle.exp_eq_exp.2 ⟨-m, ?_⟩)
  rw [markAngle, hm']
  push_cast
  ring

theorem I_pow_mul_exp_pos (q : Fin 4) :
    Complex.I ^ (q : ℕ) * (Circle.exp (π / 4) : ℂ) = Circle.exp (markAngle 4 q) := by
  rw [I_pow_mul_exp, markAngle]
  push_cast
  ring_nf

/-- The turned arc joins two neighbouring darts. -/
theorem isArc_turnedArc (q : Fin 4) :
    Jordan.IsArc (turnedArc q) (Circle.exp (markAngle 4 (q - 1))) (Circle.exp (markAngle 4 q)) := by
  have h := isArc_rightArc.image (f := (Complex.I ^ (q : ℕ) * ·)) (by fun_prop)
    (mul_right_injective₀ (pow_ne_zero _ Complex.I_ne_zero)).injOn
  rwa [I_pow_mul_exp_neg, I_pow_mul_exp_pos] at h

/-- Only the ends of a turned arc lie on the circle. -/
theorem turnedArc_subset (q : Fin 4) : turnedArc q \ {(Circle.exp (markAngle 4 (q - 1)) : ℂ),
    (Circle.exp (markAngle 4 q) : ℂ)} ⊆ ball 0 1 := by
  rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
  rw [mem_ball_zero_iff, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  refine hz.1.lt_of_ne fun h1 => hz' ?_
  rw [← I_pow_mul_exp_neg, ← I_pow_mul_exp_pos]
  have h2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [← one_pow 2, ← h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two, pow_two]
  have h3 := hz.2.1
  rw [crossingFun_eq, h2, smoothTransition.zero_of_nonpos (by norm_num)] at h3
  have h4 : (√2 / 2) ^ 2 = z.im ^ 2 := by
    rw [div_pow, Real.sq_sqrt two_pos.le]
    linarith
  have him : ∀ θ : ℝ, (Circle.exp θ : ℂ).im = Real.sin θ := fun θ => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h | h
  · exact Or.inr (congrArg _ (injOn_im_rightArc hz isArc_rightArc.right_mem (by
      rw [him, Real.sin_pi_div_four, h])))
  · exact Or.inl (congrArg _ (injOn_im_rightArc hz isArc_rightArc.left_mem (by
      rw [him, Real.sin_neg, Real.sin_pi_div_four, h, neg_neg])))

/-- Two opposite turned arcs are disjoint. -/
theorem disjoint_turnedArc (q : ℕ) : Disjoint (turnedArc q) (turnedArc (q + 2)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
  have h1 : z = -w := by
    refine mul_left_cancel₀ (pow_ne_zero q Complex.I_ne_zero) (h.symm.trans ?_)
    simp only [pow_add, Complex.I_sq]
    ring
  have h2 := re_pos_of_mem_rightArc hz
  rw [h1, Complex.neg_re] at h2
  linarith [re_pos_of_mem_rightArc hw]

/-- The unit disc without holes. -/
def fullDisc : HoledDisc (Fin 0) where
  centre := Fin.elim0
  radius := Fin.elim0
  radius_pos i := i.elim0
  closedBall_subset i := i.elim0
  pairwise_disjoint i := i.elim0
  start _ := 1

theorem fullDisc_point (θ : ℝ) : fullDisc.point none θ = Circle.exp θ := by
  simp [HoledDisc.point, fullDisc]

theorem fullDisc_inner : fullDisc.inner = ball 0 1 := by
  simp [HoledDisc.inner]

/-- The smoothing `t` of a crossing, as a picture without holes. -/
def crossingPicture (t : Bool) : ArcPicture (Fin 0) (fun _ => 4) 4 where
  toHoledDisc := fullDisc
  angle := Sum.elim (markAngle 4) fun y => y.1.elim0
  angle_mem := by
    rintro (q | ⟨i, -⟩)
    exacts [markAngle_mem q, i.elim0]
  angle_outer := strictMono_markAngle 4
  angle_hole i := i.elim0
  arcs := turnedArc '' {q | q % 2 = (!t).toNat ∧ q < 4}
  finite_arcs := ((finite_lt_nat 4).subset fun _ h => h.2).image _
  disjoint_arcs := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    have h : q = p + 2 ∨ p = q + 2 := by
      have : p ≠ q := fun h => hne (by rw [h])
      have := hp.1.trans hq.1.symm
      have := hp.2
      have := hq.2
      omega
    rcases h with rfl | rfl
    exacts [disjoint_turnedArc p, (disjoint_turnedArc q).symm]
  closed_or_ends := by
    rintro _ ⟨q, hq, rfl⟩
    refine Or.inr ⟨Sum.inl (⟨q, hq.2⟩ - 1), Sum.inl ⟨q, hq.2⟩, ?_⟩
    simp only [ArcDiagram.circle, Sum.elim_inl, fullDisc_point, fullDisc_inner]
    exact ⟨isArc_turnedArc ⟨q, hq.2⟩, turnedArc_subset ⟨q, hq.2⟩⟩
  exists_arc := by
    rintro (q | ⟨i, -⟩)
    · simp only [ArcDiagram.circle, Sum.elim_inl, fullDisc_point]
      by_cases h : (q : ℕ) % 2 = (!t).toNat
      · exact ⟨_, ⟨q, ⟨h, q.2⟩, rfl⟩, (isArc_turnedArc q).right_mem⟩
      · refine ⟨_, ⟨(q + 1 : Fin 4), ⟨?_, Fin.isLt _⟩, rfl⟩, ?_⟩
        · decide +revert
        · have := (isArc_turnedArc (q + 1)).left_mem
          rwa [add_sub_cancel_right] at this
    · exact i.elim0

theorem mem_turnedArc {q : ℕ} {z : ℂ} : z ∈ turnedArc q ↔
    ‖z‖ ≤ 1 ∧ crossingFun ((-1) ^ q) z = 0 ∧ 0 ≤ ((-Complex.I) ^ q * z).re := by
  have h1 : (-Complex.I) ^ q * Complex.I ^ q = 1 := by
    rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  have h2 : z ∈ turnedArc q ↔ (-Complex.I) ^ q * z ∈ rightArc := by
    refine ⟨?_, fun h => ⟨_, h, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩
      rwa [← mul_assoc, h1, one_mul]
    · simp only [← mul_assoc]
      rw [mul_comm (Complex.I ^ q), h1, one_mul]
  have h3 : ‖(-Complex.I) ^ q * z‖ = ‖z‖ := by simp
  have h4 : ((-1 : ℝ) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; norm_num
  have h5 : crossingFun 1 ((-Complex.I) ^ q * z) = (-1) ^ q * crossingFun ((-1) ^ q) z := by
    have h6 : ((-Complex.I) ^ q * z) ^ 2 = ((-1 : ℝ) ^ q : ℝ) * z ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm q, pow_mul, neg_sq, Complex.I_sq]
      push_cast
      rfl
    rw [crossingFun, crossingFun, h3, h6, Complex.re_ofReal_mul, mul_sub, ← mul_assoc, h4]
  have h7 : (-1 : ℝ) ^ q ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [h2]
  change _ ∧ _ ∧ _ ↔ _
  rw [h3, h5, mul_eq_zero, or_iff_right h7]

/-- The picture consists of the points of the smoothing. -/
theorem sUnion_crossingPicture (t : Bool) :
    ⋃₀ (crossingPicture t).arcs = (crossing true t).curve := by
  ext z
  change z ∈ ⋃₀ (turnedArc '' {q | q % 2 = (!t).toNat ∧ q < 4}) ↔
    ‖z‖ ≤ 1 ∧ crossingFun (crossingLevel true t) z = 0
  have h1 : ∀ q : ℕ, ((-Complex.I) ^ (q + 2) * z).re = -((-Complex.I) ^ q * z).re := fun q => by
    simp [pow_add]
  have h2 : ∀ q : ℕ, q % 2 = (!t).toNat → (-1 : ℝ) ^ q = crossingLevel true t := fun q hq => by
    cases t
    · exact Odd.neg_one_pow (Nat.odd_iff.2 hq)
    · exact Even.neg_one_pow (Nat.even_iff.2 hq)
  simp only [mem_sUnion, exists_mem_image, mem_turnedArc]
  refine ⟨fun ⟨q, hq, h, h', _⟩ => ⟨h, h2 q hq.1 ▸ h'⟩, fun ⟨h, h'⟩ => ?_⟩
  have h3 : (!t).toNat < 2 ∧ (!t).toNat % 2 = (!t).toNat := by cases t <;> decide
  rcases le_total 0 ((-Complex.I) ^ (!t).toNat * z).re with h4 | h4
  · exact ⟨(!t).toNat, ⟨h3.2, by omega⟩, h, (h2 _ h3.2).symm ▸ h', h4⟩
  · have h5 : ((!t).toNat + 2) % 2 = (!t).toNat := by omega
    exact ⟨(!t).toNat + 2, ⟨h5, by omega⟩, h, (h2 _ h5).symm ▸ h', by rw [h1]; linarith⟩

theorem isCollared_crossingPicture (t : Bool) : (crossingPicture t).IsCollared where
  start_none := rfl
  exists_collar := by
    obtain ⟨r, hr, h⟩ := exists_radial (crossing true t)
    refine ⟨min (1 - r) 1 / 2, by have := lt_min (sub_pos.2 hr) one_pos; linarith,
      fun z hz hz' => ?_, fun i => i.elim0⟩
    have h1 := min_le_left (1 - r) 1
    have h2 := min_le_right (1 - r) 1
    have h3 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    rw [sUnion_crossingPicture, h z (by linarith [lt_min (sub_pos.2 hr) one_pos]) hz']
    constructor
    · rintro ⟨b, hb, h4⟩
      rwa [div_eq_iff_mul_eq h3 |>.2 ((mul_comm _ _).trans h4.symm)]
    · exact fun h4 => ⟨_, h4, (mul_div_cancel₀ _ h3).symm⟩

/-- The wiring of the picture. -/
theorem pair_crossingPicture {t : Bool} {c : PlanarArcCode (Fin 0) (fun _ => 4) 4}
    (h : (crossingPicture t).IsRecord c) (q : Fin 4) :
    c.toArcDiagram.pair (Sum.inl q) = Sum.inl (if t then q.rev else ![1, 0, 3, 2] q) := by
  have key : ∀ (t : Bool) (q : Fin 4),
      ((q : ℕ) % 2 = (!t).toNat → q - 1 = if t then q.rev else ![1, 0, 3, 2] q) ∧
      ((q : ℕ) % 2 ≠ (!t).toNat → ((q + 1 : Fin 4) : ℕ) % 2 = (!t).toNat ∧
        q + 1 = if t then q.rev else ![1, 0, 3, 2] q) := by decide
  obtain ⟨L, R, h⟩ := h
  obtain ⟨A, hA, hx⟩ := h.pair (Sum.inl q)
  have hm : ∀ p : Fin 4, (crossingPicture t).mark (Sum.inl p) = Circle.exp (markAngle 4 p) :=
    fun p => fullDisc_point _
  by_cases h : (q : ℕ) % 2 = (!t).toNat
  · refine (ArcPicture.partner_unique (y' := Sum.inl (q - 1)) hA ⟨q, ⟨h, q.2⟩, rfl⟩ hx ?_).trans
      (congrArg _ ((key t q).1 h))
    rw [hm, hm]
    exact (isArc_turnedArc q).symm
  · obtain ⟨h', h''⟩ := (key t q).2 h
    refine (ArcPicture.partner_unique (y' := Sum.inl (q + 1)) hA ⟨_, ⟨h', Fin.isLt _⟩, rfl⟩ hx
      ?_).trans (congrArg _ h'')
    rw [hm, hm]
    have := isArc_turnedArc (q + 1)
    rwa [add_sub_cancel_right] at this

/-- The picture has no closed arcs. -/
theorem loops_crossingPicture {t : Bool} {c : PlanarArcCode (Fin 0) (fun _ => 4) 4}
    (h : (crossingPicture t).IsRecord c) : c.toArcDiagram.loops = 0 := by
  obtain ⟨L, R, h⟩ := h
  refine Nat.eq_zero_of_not_pos fun hl => ?_
  obtain ⟨⟨q, hq, hL⟩, hJ⟩ := h.closed_arcs.mapsTo (mem_univ ⟨0, hl⟩)
  rw [← hL] at hJ
  exact hJ.not_isArc _ _ (isArc_turnedArc ⟨q, hq.2⟩)

end BarNatan.DiskCob3
