/-
The model for small heights read in the turned rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndModels
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurn

/-!
# Small heights as large ones

Let `k` be large and `h` its dual height.  In the turned coordinates the flipped model at the
height `h` of the triangle families `F₃` and `F₄` is, above the height `T + 1`, the family `F₄`
read through the cyclic automorphism and moved up by `k`, exactly, and below the height
`k - T - 1` the family `F₃` read through `turnedLowerPoint k`, an automorphism of the disc that
fixes `-i` and `-1` and tends uniformly to the identity.  So the degeneration `h → 0` is one of
large height with structures close to those of two triangles, the tori renamed cyclically
(Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.turnedFamily`: a family over rectangles in the turned coordinates.
* `FloerAnalysis.turnedLowerPoint`: the automorphism below the neck.

## Main results

* `FloerAnalysis.contMDiffOn_turnedFamily`: the turned family is smooth.
* `FloerAnalysis.flippedFamily_turn_lower`, `FloerAnalysis.flippedFamily_turn_upper`: the model.
* `FloerAnalysis.tendstoUniformlyOn_turnedLowerPoint`: the automorphism tends to the identity.
-/

open Complex Set Metric Function Filter HeegaardFloer
open scoped Real Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

open StripDisc (halfPlanePoint_ne_zero)

/-! ### Turned families -/

/-- A family over rectangles in the turned coordinates. -/
def turnedFamily {α : Type*} (J : ℝ × ℂ → α) (p : ℝ × ℂ) : α :=
  J (dualHeight p.1, rectangleTurn p.1 p.2)

/-- The turn of all rectangles at once is smooth. -/
theorem contDiffOn_turn :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (dualHeight p.1, rectangleTurn p.1 p.2)) rectangleDomain :=
  (ContDiffOn.comp (g := dualHeight) (f := Prod.fst) contDiffOn_dualHeight contDiff_fst.contDiffOn
    fun _ hp => hp.1).prodMk
    (contDiffOn_rectangleTurn.mono fun _ hp => ⟨mem_univ _, hp.2.1⟩)

/-- A smooth family over rectangles, turned, is smooth. -/
theorem contMDiffOn_turnedFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I' : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {Φ : ℝ × ℂ → M → N}
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod I') J' ∞ (fun q : (ℝ × ℂ) × M => Φ q.1 q.2)
      (rectangleDomain ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod I') J' ∞ (fun q : (ℝ × ℂ) × M => turnedFamily Φ q.1 q.2)
      (rectangleDomain ×ˢ univ) :=
  hΦ.comp (contDiffOn_turn.contMDiffOn.prodMap contMDiffOn_id
    (f := fun p : ℝ × ℂ => (dualHeight p.1, rectangleTurn p.1 p.2)))
    fun _ hq => ⟨rectangleTurn_mem_domain hq.1, mem_univ _⟩

/-! ### The point below the neck -/

/-- The point of the lower triangle of the flipped model at a point of the turned rectangle. -/
def turnedLowerPoint (k : ℝ) (z : ℂ) : ℂ :=
  stripShift (2 * dualModulus (dualHeight k / 2)) (I * rectangleTurn k z)

/-- A point of the closed disc turned by `i` has the point `(1 + ζ) / (1 - ζ)` of the half
plane. -/
theorem halfPlanePoint_I_mul {w : ℂ} (h₁ : w ≠ -I) (h₂ : w ≠ -1) :
    I * w ≠ -I ∧ halfPlanePoint (I * w) = (1 + halfPlanePoint w) / (1 - halfPlanePoint w) := by
  have hd := one_sub_I_mul_ne_zero h₁
  have hw : I * w ≠ -I := fun e => h₂ (mul_left_cancel₀ I_ne_zero (e.trans (mul_neg_one I).symm))
  have hd' := one_sub_I_mul_ne_zero hw
  have h2 : (1 : ℂ) - I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have h1w : 1 + w ≠ 0 := fun h => h₂ (by linear_combination h)
  refine ⟨hw, ?_⟩
  have ep : 1 + halfPlanePoint w = (1 + I) * (1 - w) / (1 - I * w) := by
    rw [halfPlanePoint, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]
    linear_combination w * I_mul_I
  have em : 1 - halfPlanePoint w = (1 - I) * (1 + w) / (1 - I * w) := by
    rw [halfPlanePoint, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    linear_combination (-w) * I_mul_I
  rw [halfPlanePoint, ep, em, div_div_div_cancel_right₀ hd,
    div_eq_div_iff hd' (mul_ne_zero h2 h1w)]
  have e1 : 1 + I * (I * w) = 1 - w := by linear_combination w * I_mul_I
  have e2 : 1 - I * (I * w) = 1 + w := by linear_combination (-w) * I_mul_I
  rw [e1, e2]
  linear_combination (-(1 + w) * (1 - w)) * I_mul_I

/-- With `a = e^{-πk}` the translation of the flipped model is by the factor `a / (2 - a)`. -/
theorem exp_neg_dualModulus_dualHeight {k : ℝ} (hk : 0 < k) :
    Real.exp (-(2 * π * dualModulus (dualHeight k / 2))) =
      Real.exp (-(π * k)) / (2 - Real.exp (-(π * k))) := by
  rw [exp_neg_dualModulus (half_pos (dualHeight_pos hk)), tanh_eq_one_sub_exp,
    show 2 * (π * (dualHeight k / 2)) = π * dualHeight k by ring, exp_neg_dualHeight hk]
  congr 1 <;> ring

/-- **Below the neck the map is `ζ ↦ ζ + t (ζ - 1)` in the half plane**, with
`t = e^{-2πR'}` at the modulus `R'` of the flipped model. -/
theorem halfPlanePoint_turnedLowerPoint {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hne : z ≠ -I) :
    turnedLowerPoint k z ≠ -I ∧ halfPlanePoint (turnedLowerPoint k z) =
      halfPlanePoint z + (Real.exp (-(2 * π * dualModulus (dualHeight k / 2))) : ℂ) *
        (halfPlanePoint z - 1) := by
  set a := Real.exp (-(π * k)) with hadef
  set R' := dualModulus (dualHeight k / 2)
  have hI : ‖I * rectangleTurn k z‖ ≤ 1 := by
    rw [norm_mul, norm_I, one_mul]
    exact norm_rectangleTurn_le k hz
  obtain ⟨t1, -, -, t4⟩ := rectangleTurn_vertices hk
  have hback : ∀ w, stripShift (2 * R') w = -I → ‖w‖ ≤ 1 → w = -I := fun w e hw => by
    rw [← stripShift_neg_stripShift (2 * R') hw, e, stripShift_neg_I]
  have hexp : Real.exp (-(π * (2 * R'))) = Real.exp (-(2 * π * R')) := by ring_nf
  by_cases hzI : z = I
  · have h1 : halfPlanePoint 1 = -1 := by
      rw [halfPlanePoint, div_eq_iff (one_sub_I_mul_ne_zero fun e => by
        simpa using congrArg Complex.re e)]
      linear_combination I_mul_I
    have e : I * rectangleTurn k I = 1 := by rw [t4]; linear_combination (-1 : ℂ) * I_mul_I
    have hsh : turnedLowerPoint k z = stripShift (2 * R') 1 := by
      rw [turnedLowerPoint, hzI, e]
    refine ⟨fun h => ?_, ?_⟩
    · have := hback 1 (hsh ▸ h) (by simp)
      simpa using congrArg Complex.re this
    · rw [hsh, halfPlanePoint_stripShift _ (by simp), h1, hexp, hzI]
      simp [halfPlanePoint]
  obtain ⟨g1, g2⟩ := halfPlanePoint_rectangleTurn k hz hne hzI
  have hH : halfPlanePoint z ≠ 0 := halfPlanePoint_ne_zero hzI hne
  have hn1 : rectangleTurn k z ≠ -1 := fun e => hne (by
    rw [← stripShift_vertexShiftFun_rectangleTurn k hz, e, vertexShiftFun_vertices.2.1,
      stripShift_neg_I])
  obtain ⟨i1, i2⟩ := halfPlanePoint_I_mul g1 hn1
  refine ⟨fun e => i1 (hback _ e hI), ?_⟩
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have h2a : (2 : ℂ) - (a : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith [exp_neg_pi_mul_lt_one hk] : (2 : ℝ) - a ≠ 0)
  rw [turnedLowerPoint, halfPlanePoint_stripShift _ hI, hexp, i2, g2,
    exp_neg_dualModulus_dualHeight hk, ← hadef, sub_sub_cancel]
  push_cast
  field_simp
  ring

/-- The imaginary part of the point of the half plane is non-negative, so adding `i` gives a
number of modulus at least one. -/
theorem one_le_norm_halfPlanePoint_add_I {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1 ≤ ‖halfPlanePoint w + I‖ := by
  refine le_trans ?_ (abs_im_le_norm _)
  rw [add_im, I_im]
  exact le_trans (by linarith [im_halfPlanePoint_nonneg hw]) (le_abs_self _)

/-- The map below the neck is within `6 e^{-πk}` of the identity. -/
theorem norm_turnedLowerPoint_sub_le {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖turnedLowerPoint k z - z‖ ≤ 6 * Real.exp (-(π * k)) := by
  by_cases hne : z = -I
  · rw [hne, turnedLowerPoint, (rectangleTurn_vertices hk).1, mul_neg_one, stripShift_neg_I,
      sub_self, norm_zero]
    positivity
  obtain ⟨g1, g2⟩ := halfPlanePoint_turnedLowerPoint hk hz hne
  set t := Real.exp (-(2 * π * dualModulus (dualHeight k / 2))) with ht
  have ha := exp_neg_pi_mul_lt_one hk
  have htle : t ≤ Real.exp (-(π * k)) := by
    rw [ht, exp_neg_dualModulus_dualHeight hk]
    exact div_le_self (Real.exp_pos _).le (by linarith)
  have hI : ‖I * rectangleTurn k z‖ ≤ 1 := by
    rw [norm_mul, norm_I, one_mul]; exact norm_rectangleTurn_le k hz
  set A := halfPlanePoint (turnedLowerPoint k z)
  set B := halfPlanePoint z
  have hA : 1 ≤ ‖A + I‖ :=
    one_le_norm_halfPlanePoint_add_I (norm_stripShift_le (2 * dualModulus (dualHeight k / 2)) hI)
  have hB : 1 ≤ ‖B + I‖ := one_le_norm_halfPlanePoint_add_I hz
  have hA0 : A + I ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hA)
  have hB0 : B + I ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hB)
  have hd : turnedLowerPoint k z - z = 2 * ((t : ℂ) * (B - 1)) / ((A + I) * (B + I)) := by
    rw [show turnedLowerPoint k z - z = -I * (A - I) / (A + I) - -I * (B - I) / (B + I) by
      rw [← eq_of_halfPlanePoint g1, ← eq_of_halfPlanePoint hne],
      div_sub_div _ _ hA0 hB0, show (t : ℂ) * (B - 1) = A - B by rw [g2]; ring]
    congr 1
    linear_combination (-2 * (A - B)) * I_mul_I
  have h3 : ‖B - 1‖ ≤ 3 * ‖B + I‖ := by
    have := norm_sub_le (B + I) (1 + I)
    rw [show B + I - (1 + I) = B - 1 by ring] at this
    have h2 := norm_add_le (1 : ℂ) I
    rw [norm_one, norm_I] at h2
    linarith
  rw [hd, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, div_le_iff₀ (by positivity)]
  have h6 := Real.exp_pos (-(π * k))
  calc 2 * (t * ‖B - 1‖) ≤ 2 * (Real.exp (-(π * k)) * (3 * ‖B + I‖)) := by gcongr
    _ = 6 * Real.exp (-(π * k)) * (1 * ‖B + I‖) := by ring
    _ ≤ 6 * Real.exp (-(π * k)) * (‖A + I‖ * ‖B + I‖) := by gcongr

/-- **The map below the neck tends uniformly to the identity.** -/
theorem tendstoUniformlyOn_turnedLowerPoint :
    TendstoUniformlyOn turnedLowerPoint id atTop (closedBall 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h : Tendsto (fun k : ℝ => 6 * Real.exp (-(π * k))) atTop (𝓝 0) := by
    have h' := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul 6
    rw [mul_zero] at h'
    exact h'
  filter_upwards [h.eventually_lt_const hε, eventually_gt_atTop 0] with k hk hk0 z hz
  rw [id, dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (norm_turnedLowerPoint_sub_le hk0 (mem_closedBall_zero_iff.1 hz)) hk

/-! ### The model -/

/-- An incoming end in the half plane. -/
theorem mem_incomingEnd_iff_halfPlanePoint {K : ℝ} {w : ℂ} (hw : w ≠ -I) :
    w ∈ incomingEnd K ↔ Real.exp (π * K) < ‖halfPlanePoint w‖ := by
  rw [halfPlanePoint, norm_div, norm_mul, norm_I, one_mul,
    lt_div_iff₀ (norm_pos_iff.2 (one_sub_I_mul_ne_zero hw))]
  rfl

/-- An outgoing end in the half plane. -/
theorem mem_outgoingEnd_iff_halfPlanePoint {K : ℝ} {w : ℂ} (hw : w ≠ -I) :
    w ∈ outgoingEnd K ↔ ‖halfPlanePoint w‖ < Real.exp (-(π * K)) := by
  rw [halfPlanePoint, norm_div, norm_mul, norm_I, one_mul,
    div_lt_iff₀ (norm_pos_iff.2 (one_sub_I_mul_ne_zero hw)), Real.exp_neg, inv_mul_eq_div,
    lt_div_iff₀' (Real.exp_pos _)]
  rfl

variable {α : Type*} {T : ℝ} {F₃ F₄ : ℂ → α} {P : ℝ → α} {k : ℝ} {z : ℂ}

/-- **Below the height `k - T - 1`** the flipped model is the lower triangle at the point below
the neck. -/
theorem flippedFamily_turn_lower (hT : 1 ≤ T) (hdual : T < dualModulus (dualHeight k / 2))
    (hp : IsPlumbable T puncturedTriangle ((fun ζ => -I * ζ) ⁻¹' puncturedTriangle) F₃
      (fun ζ => F₄ (-I * ζ)) P)
    (hz : (k, z) ∈ rectangleDomain) (hlow : z ∈ incomingEnd (T + 1 - k)) :
    flippedFamily (dualHeight k) F₃ F₄ (rectangleTurn k z) = F₃ (turnedLowerPoint k z) ∧
      turnedLowerPoint k z ∈ puncturedTriangle := by
  set R' := dualModulus (dualHeight k / 2) with hR'
  have hq := rectangleTurn_mem_domain hz
  have hn : ‖I * rectangleTurn k z‖ ≤ 1 := by
    rw [norm_mul, norm_I, one_mul]
    exact mem_closedBall_zero_iff.1 hq.2.1
  have hzn : z ≠ -I := fun e => hz.2.2 (e ▸ Or.inl rfl)
  obtain ⟨g1, g2⟩ := halfPlanePoint_turnedLowerPoint hz.1 (mem_closedBall_zero_iff.1 hz.2.1) hzn
  have ht : Real.exp (-(2 * π * R')) ≤ Real.exp (-(π * k)) := by
    rw [exp_neg_dualModulus_dualHeight hz.1]
    exact div_le_self (Real.exp_pos _).le (by linarith [exp_neg_pi_mul_lt_one hz.1])
  have hval : Real.exp (π * (T - 2 * R')) < ‖halfPlanePoint (turnedLowerPoint k z)‖ := by
    have hB := (mem_incomingEnd_iff_halfPlanePoint hzn).1 hlow
    set B := halfPlanePoint z
    set t := Real.exp (-(2 * π * R'))
    have ht0 : 0 < t := Real.exp_pos _
    rw [g2, show Real.exp (π * (T - 2 * R')) = Real.exp (π * T) * t by
      rw [← Real.exp_add]; ring_nf]
    have e : Real.exp (π * (T + 1 - k)) =
        Real.exp (π * T) * (Real.exp π * Real.exp (-(π * k))) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [e] at hB
    have hpi : 3 ≤ Real.exp π := by linarith [Real.add_one_le_exp π, Real.pi_gt_three]
    have h1T : 1 ≤ Real.exp (π * T) := Real.one_le_exp (by positivity)
    have h3 : Real.exp (π * T) * (3 * t) < ‖B‖ := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hB
      exact mul_le_mul hpi ht ht0.le (Real.exp_pos _).le
    have h4 : (1 + t) * ‖B‖ - t ≤ ‖B + (t : ℂ) * (B - 1)‖ := by
      have := norm_sub_norm_le ((1 + t : ℝ) * B) (t : ℂ)
      rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg ht0.le] at this
      rw [show B + (t : ℂ) * (B - 1) = ((1 + t : ℝ) : ℂ) * B - t by push_cast; ring]
      exact this
    nlinarith [mul_nonneg ht0.le (norm_nonneg B), mul_le_mul_of_nonneg_right h1T ht0.le]
  have hu : turnedLowerPoint k z = stripShift R' (stripShift R' (I * rectangleTurn k z)) := by
    rw [turnedLowerPoint, stripShift_add _ _ hn, two_mul]
  have hb : Real.exp (π * (T - R')) * ‖1 - I * stripShift R' (I * rectangleTurn k z)‖ <
      ‖1 + I * stripShift R' (I * rectangleTurn k z)‖ := by
    have h := (mem_incomingEnd_iff_halfPlanePoint g1).2 hval
    rw [hu] at h
    have := (incoming_stripShift_iff R' (T - 2 * R') (norm_stripShift_le R' hn)).1 h
    rwa [show T - 2 * R' + R' = T - R' by ring] at this
  have hdom := flipped_mem_plumbDomain T hq
  exact ⟨(plumb_eq_left hdual hp hdom hb).trans (congrArg F₃ hu.symm), hu ▸ hdom.2.1 hb⟩

/-- **Above the height `T + 1`** the flipped model is the upper triangle at the turned point. -/
theorem flippedFamily_turn_upper (hT : 1 ≤ T) (hdual : T < dualModulus (dualHeight k / 2))
    (hp : IsPlumbable T puncturedTriangle ((fun ζ => -I * ζ) ⁻¹' puncturedTriangle) F₃
      (fun ζ => F₄ (-I * ζ)) P)
    (hz : (k, z) ∈ rectangleDomain) (hup : z ∈ outgoingEnd (T + 1)) :
    flippedFamily (dualHeight k) F₃ F₄ (rectangleTurn k z) = F₄ (rectangleTurn k z) ∧
      rectangleTurn k z ∈ puncturedTriangle := by
  set R' := dualModulus (dualHeight k / 2) with hR'
  have hq := rectangleTurn_mem_domain hz
  have hn : ‖I * rectangleTurn k z‖ ≤ 1 := by
    rw [norm_mul, norm_I, one_mul]
    exact mem_closedBall_zero_iff.1 hq.2.1
  have hzn : z ≠ -I := fun e => hz.2.2 (e ▸ Or.inl rfl)
  obtain ⟨g1, g2⟩ := halfPlanePoint_turnedLowerPoint hz.1 (mem_closedBall_zero_iff.1 hz.2.1) hzn
  have hval : ‖halfPlanePoint (turnedLowerPoint k z)‖ < Real.exp (-(π * T)) := by
    have hB := (mem_outgoingEnd_iff_halfPlanePoint hzn).1 hup
    set B := halfPlanePoint z
    set t := Real.exp (-(2 * π * R'))
    have ht0 : 0 < t := Real.exp_pos _
    rw [g2]
    set u := Real.exp (-(π * T))
    have hu0 : 0 < u := Real.exp_pos _
    have e : Real.exp (-(π * (T + 1))) = u * Real.exp (-π) := by
      rw [← Real.exp_add]; ring_nf
    have hπ : Real.exp (-π) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by linarith [Real.add_one_le_exp π, Real.pi_gt_three])
    have hu4 : u ≤ 1 / 4 := le_trans (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])) hπ
    have htu : t < u * u := by
      rw [← Real.exp_add]
      exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    have hB' : ‖B‖ < u / 4 := by
      rw [e] at hB
      nlinarith
    have h4 : ‖B + (t : ℂ) * (B - 1)‖ ≤ (1 + t) * ‖B‖ + t := by
      have := norm_sub_le ((1 + t : ℝ) * B) (t : ℂ)
      rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg ht0.le] at this
      rw [show B + (t : ℂ) * (B - 1) = ((1 + t : ℝ) : ℂ) * B - t by push_cast; ring]
      exact this
    nlinarith [norm_nonneg B]
  have hu : turnedLowerPoint k z = stripShift R' (stripShift R' (I * rectangleTurn k z)) := by
    rw [turnedLowerPoint, stripShift_add _ _ hn, two_mul]
  have ha : Real.exp (π * (T - R')) * ‖1 + I * stripShift R' (I * rectangleTurn k z)‖ <
      ‖1 - I * stripShift R' (I * rectangleTurn k z)‖ := by
    have h := (mem_outgoingEnd_iff_halfPlanePoint g1).2 hval
    rw [hu] at h
    exact (outgoing_stripShift_iff R' T (norm_stripShift_le R' hn)).1 h
  have hdom := flipped_mem_plumbDomain T hq
  have e : -I * stripShift (-R') (stripShift R' (I * rectangleTurn k z)) = rectangleTurn k z := by
    rw [stripShift_neg_stripShift _ hn]
    linear_combination (-(rectangleTurn k z)) * I_mul_I
  refine ⟨(plumb_eq_right hdual hp hdom ha).trans (congrArg F₄ e), ?_⟩
  have hmem := hdom.2.2 ha
  rwa [mem_preimage, e] at hmem

end FloerAnalysis
