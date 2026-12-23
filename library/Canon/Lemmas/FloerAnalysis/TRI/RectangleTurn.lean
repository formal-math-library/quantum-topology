/-
The automorphism that turns a rectangle of small height into one of large height.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCorners
import Canon.Lemmas.FloerAnalysis.TRI.TriangleVertices
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurn.Core

/-!
# Turning a rectangle

The rectangle of height `h` with the vertices `-i`, `-1`, `heightPoint h`, `i` is, by one
automorphism of the disc, the rectangle of the height `k` with `e^{-πh} + e^{-πk} = 1` with the
vertices renamed cyclically: `-i`, `-1`, `heightPoint k`, `i` go to `-1`, `heightPoint h`, `i`,
`-i`.  It reads `ζ ↦ 1 - e^{-πk} / ζ` on the half plane.  So statements about large heights are
statements about small ones, the tori renamed cyclically (Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.dualHeight`: the height `k`, an involution of the positive reals.
* `FloerAnalysis.rectangleTurn`: the automorphism, from the rectangle of height `k`.

## Main results

* `FloerAnalysis.halfPlanePoint_rectangleTurn`: its reading in the half plane.
* `FloerAnalysis.rectangleTurn_mem_domain`: it carries the vertices to the vertices.
* `FloerAnalysis.IsHolomorphicRectangle.turn`: holomorphic rectangles are carried along.
-/

open Complex Set Metric Filter HeegaardFloer
open scoped Real Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

open StripDisc (halfPlanePoint_ne_zero)

/-! ### The dual height -/

/-- The height `k` with `e^{-πh} + e^{-πk} = 1`. -/
def dualHeight (h : ℝ) : ℝ :=
  -Real.log (1 - Real.exp (-(π * h))) / π

/-- At a positive height `e^{-πh}` is less than one. -/
theorem exp_neg_pi_mul_lt_one {h : ℝ} (hh : 0 < h) : Real.exp (-(π * h)) < 1 :=
  Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos Real.pi_pos hh))

/-- The dual height is given by its exponential. -/
theorem exp_neg_dualHeight {h : ℝ} (hh : 0 < h) :
    Real.exp (-(π * dualHeight h)) = 1 - Real.exp (-(π * h)) := by
  have e : -(π * dualHeight h) = Real.log (1 - Real.exp (-(π * h))) := by
    rw [dualHeight]
    field_simp
  rw [e, Real.exp_log (sub_pos.2 (exp_neg_pi_mul_lt_one hh))]

/-- The dual height is positive. -/
theorem dualHeight_pos {h : ℝ} (hh : 0 < h) : 0 < dualHeight h :=
  div_pos (neg_pos.2 (Real.log_neg (sub_pos.2 (exp_neg_pi_mul_lt_one hh))
    (by linarith [Real.exp_pos (-(π * h))]))) Real.pi_pos

/-- The dual of the dual is the height. -/
theorem dualHeight_dualHeight {h : ℝ} (hh : 0 < h) : dualHeight (dualHeight h) = h := by
  rw [dualHeight, exp_neg_dualHeight hh, sub_sub_cancel, Real.log_exp]
  field_simp

/-- The dual height is smooth on the positive reals. -/
theorem contDiffOn_dualHeight : ContDiffOn ℝ ∞ dualHeight (Ioi 0) := fun _ hh =>
  ((((contDiffAt_const.sub ((contDiff_const.mul contDiff_id).neg.exp).contDiffAt).log
    (sub_pos.2 (exp_neg_pi_mul_lt_one hh)).ne').neg).div_const π).contDiffWithinAt

/-- The dual height tends to infinity at zero. -/
theorem tendsto_dualHeight_nhdsGT : Tendsto dualHeight (𝓝[>] 0) atTop := by
  refine (Tendsto.atTop_div_const Real.pi_pos) (tendsto_neg_atBot_atTop.comp
    (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)))
  · have h : Continuous fun h : ℝ => 1 - Real.exp (-(π * h)) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact sub_pos.2 (exp_neg_pi_mul_lt_one hh)

/-! ### The cyclic automorphism in the half plane -/

/-- Numerator and denominator of the cyclic automorphism differ in square modulus by a multiple of
`1 - |z|²`. -/
theorem normSq_vertexShift_num_sub_den (z : ℂ) :
    normSq (I + (1 + 2 * I) * z) - normSq (1 - 2 * I - I * z) = 4 * (normSq z - 1) := by
  simp [normSq_apply]
  ring

/-- It keeps the circle and the open disc. -/
theorem norm_vertexShiftFun {z : ℂ} :
    (‖z‖ = 1 → ‖vertexShiftFun z‖ = 1) ∧ (‖z‖ < 1 → ‖vertexShiftFun z‖ < 1) := by
  have key := normSq_vertexShift_num_sub_den z
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq] at key
  constructor <;> intro hz <;>
    have hd := norm_pos_iff.2 (vertexShift_den_ne_zero (z := z) hz.le) <;>
    rw [vertexShiftFun, norm_div]
  · rw [div_eq_one_iff_eq hd.ne']
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by rw [hz] at key; linarith)
  · rw [div_lt_one hd]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by nlinarith [norm_nonneg z])

/-- It has a complex derivative, not zero. -/
theorem exists_hasDerivAt_vertexShiftFun {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt vertexShiftFun c z := by
  have hd := vertexShift_den_ne_zero hz
  refine ⟨4 / (1 - 2 * I - I * z) ^ 2, div_ne_zero (by norm_num) (pow_ne_zero 2 hd), ?_⟩
  have hn : HasDerivAt (fun z : ℂ => I + (1 + 2 * I) * z) (1 + 2 * I) z := by
    simpa using ((hasDerivAt_id z).const_mul (1 + 2 * I)).const_add I
  have hden : HasDerivAt (fun z : ℂ => 1 - 2 * I - I * z) (-I) z := by
    simpa using ((hasDerivAt_id z).const_mul I).const_sub (1 - 2 * I)
  have h := hn.div hden hd
  refine h.congr_deriv ?_
  congr 1
  linear_combination (-3 : ℂ) * I_mul_I

/-- In the half plane it is `ζ ↦ 1 / (1 - ζ)`. -/
theorem halfPlanePoint_vertexShiftFun {z : ℂ} (hz : ‖z‖ ≤ 1) (h₁ : z ≠ -I) (h₂ : z ≠ -1) :
    vertexShiftFun z ≠ -I ∧
      halfPlanePoint (vertexShiftFun z) = 1 / (1 - halfPlanePoint z) := by
  have hd := vertexShift_den_ne_zero hz
  have h1z : 1 + z ≠ 0 := fun h => h₂ (by linear_combination h)
  have hu := one_sub_I_mul_ne_zero h₁
  have h2 : (1 : ℂ) - I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hp : 1 + I * vertexShiftFun z = -2 * (I + z) / (1 - 2 * I - I * z) := by
    rw [vertexShiftFun, eq_div_iff hd, add_mul, mul_assoc, div_mul_cancel₀ _ hd]
    linear_combination (1 + 2 * z) * I_mul_I
  have hm : 1 - I * vertexShiftFun z = (2 - 2 * I) * (1 + z) / (1 - 2 * I - I * z) := by
    rw [vertexShiftFun, eq_div_iff hd, sub_mul, mul_assoc, div_mul_cancel₀ _ hd]
    linear_combination (-(1 + 2 * z)) * I_mul_I
  have h22 : (2 : ℂ) - 2 * I ≠ 0 := fun h => h2 (by linear_combination h / 2)
  refine ⟨fun e => div_ne_zero (mul_ne_zero h22 h1z) hd ?_, ?_⟩
  · rw [← hm, e]
    linear_combination I_mul_I
  · have e1 : 1 - halfPlanePoint z = (1 - I) * (1 + z) / (1 - I * z) := by
      rw [halfPlanePoint, eq_div_iff hu, sub_mul, div_mul_cancel₀ _ hu]
      linear_combination (-z) * I_mul_I
    rw [halfPlanePoint, hp, hm, mul_div_assoc', div_div_div_cancel_right₀ hd, e1, one_div_div,
      div_eq_div_iff (mul_ne_zero h22 h1z) (mul_ne_zero h2 h1z)]
    linear_combination (-2 * (1 - I) * (1 + z)) * I_mul_I

/-- In the half plane a translation of the strip is multiplication by `e^{-πr}`. -/
theorem halfPlanePoint_stripShift (r : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    halfPlanePoint (stripShift r z) = (Real.exp (-(π * r)) : ℂ) * halfPlanePoint z := by
  have hlt : |-Real.tanh (π * r / 2)| < 1 := abs_neg_tanh_lt_one _
  rw [stripShift, halfPlanePoint_diskTranslationFun hlt (one_add_I_mul_ne_zero hlt hz)]
  congr 2
  rw [tanh_eq_one_sub_exp, show 2 * (π * r / 2) = π * r by ring]
  have := Real.exp_pos (-(π * r))
  field_simp
  ring

/-! ### The turn -/

/-- The automorphism from the rectangle of height `k` to that of the dual height: in the half
plane `ζ ↦ 1 - e^{-πk} / ζ`. -/
def rectangleTurn (k : ℝ) (z : ℂ) : ℂ :=
  vertexShiftFun (vertexShiftFun (stripShift (-k) z))

/-- It keeps the closed disc. -/
theorem norm_rectangleTurn_le (k : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖rectangleTurn k z‖ ≤ 1 :=
  norm_vertexShiftFun_le (norm_vertexShiftFun_le (norm_stripShift_le _ hz))

/-- It keeps the open disc. -/
theorem norm_rectangleTurn_lt (k : ℝ) {z : ℂ} (hz : ‖z‖ < 1) : ‖rectangleTurn k z‖ < 1 :=
  norm_vertexShiftFun.2 (norm_vertexShiftFun.2 (norm_stripShift_lt _ hz))

/-- It keeps the circle. -/
theorem norm_rectangleTurn_eq (k : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : ‖rectangleTurn k z‖ = 1 :=
  norm_vertexShiftFun.1 (norm_vertexShiftFun.1 (norm_stripShift_eq _ hz))

/-- Its inverse. -/
theorem stripShift_vertexShiftFun_rectangleTurn (k : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    stripShift k (vertexShiftFun (rectangleTurn k z)) = z := by
  rw [rectangleTurn, vertexShiftFun_iterate_three (norm_stripShift_le _ hz), stripShift_add _ _ hz,
    add_neg_cancel, stripShift_zero]

/-- It is inverse on the other side too. -/
theorem rectangleTurn_stripShift_vertexShiftFun (k : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    rectangleTurn k (stripShift k (vertexShiftFun z)) = z := by
  rw [rectangleTurn, stripShift_neg_stripShift _ (norm_vertexShiftFun_le hz),
    vertexShiftFun_iterate_three hz]

/-- It is smooth in the height and the point. -/
theorem contDiffOn_rectangleTurn :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => rectangleTurn p.1 p.2) (univ ×ˢ closedBall 0 1) := by
  have h : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => stripShift (-p.1) p.2) (univ ×ˢ closedBall 0 1) :=
    ContDiffOn.comp (g := fun r : ℝ × ℂ => stripShift r.1 r.2)
      (f := fun p : ℝ × ℂ => (-p.1, p.2)) contDiffOn_stripShift_prod
      (contDiff_fst.neg.contDiffOn.prodMk contDiff_snd.contDiffOn) fun p hp => ⟨mem_univ _, hp.2⟩
  have hm : MapsTo (fun p : ℝ × ℂ => stripShift (-p.1) p.2) (univ ×ˢ closedBall 0 1)
      (closedBall 0 1) := fun p hp =>
    mem_closedBall_zero_iff.2 (norm_stripShift_le _ (mem_closedBall_zero_iff.1 hp.2))
  exact ContDiffOn.comp (g := vertexShiftFun)
    (f := fun p : ℝ × ℂ => vertexShiftFun (stripShift (-p.1) p.2)) contDiffOn_vertexShiftFun
    (ContDiffOn.comp (g := vertexShiftFun) (f := fun p : ℝ × ℂ => stripShift (-p.1) p.2)
      contDiffOn_vertexShiftFun h hm)
    fun p hp => mem_closedBall_zero_iff.2
      (norm_vertexShiftFun_le (mem_closedBall_zero_iff.1 (hm hp)))

/-- It has a complex derivative, not zero. -/
theorem exists_hasDerivAt_rectangleTurn (k : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (rectangleTurn k) c z := by
  obtain ⟨a, ha, hA⟩ := exists_hasDerivAt_stripShift (-k) hz
  obtain ⟨b, hb, hB⟩ := exists_hasDerivAt_vertexShiftFun (norm_stripShift_le (-k) hz)
  obtain ⟨c, hc, hC⟩ :=
    exists_hasDerivAt_vertexShiftFun (norm_vertexShiftFun_le (norm_stripShift_le (-k) hz))
  exact ⟨c * (b * a), mul_ne_zero hc (mul_ne_zero hb ha), hC.comp z (hB.comp z hA)⟩

/-- In the half plane it is `ζ ↦ 1 - e^{-πk} / ζ`. -/
theorem halfPlanePoint_rectangleTurn (k : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) (h₁ : z ≠ -I)
    (h₂ : z ≠ I) :
    rectangleTurn k z ≠ -I ∧
      halfPlanePoint (rectangleTurn k z) = 1 - (Real.exp (-(π * k)) : ℂ) / halfPlanePoint z := by
  have hs : stripShift (-k) z ≠ -I := fun e => h₁ (by
    rw [← stripShift_neg_stripShift (-k) hz, neg_neg, e, stripShift_neg_I])
  have hn := norm_stripShift_le (-k) hz
  have hX := halfPlanePoint_stripShift (-k) hz
  have hH : halfPlanePoint z ≠ 0 := halfPlanePoint_ne_zero h₂ h₁
  have hE : (Real.exp (-(π * -k)) : ℂ) * (Real.exp (-(π * k)) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add]
    simp
  have hX0 : halfPlanePoint (stripShift (-k) z) ≠ 0 := by
    rw [hX]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hE) hH
  have hval : 1 - 1 / halfPlanePoint (stripShift (-k) z) =
      1 - (Real.exp (-(π * k)) : ℂ) / halfPlanePoint z := by
    rw [hX]
    congr 1
    rw [div_eq_div_iff (mul_ne_zero (left_ne_zero_of_mul_eq_one hE) hH) hH]
    linear_combination (-halfPlanePoint z) * hE
  rw [← hval, rectangleTurn]
  generalize stripShift (-k) z = w at hs hn hX0
  obtain ⟨v1, v2, v3⟩ := vertexShiftFun_vertices
  by_cases hw : w = -1
  · rw [hw, v2, v3]
    refine ⟨fun e => by norm_num [Complex.ext_iff] at e, ?_⟩
    have e1 : halfPlanePoint (-1) = 1 := by
      rw [halfPlanePoint, div_eq_one_iff_eq (one_sub_I_mul_ne_zero fun e => by
        simpa using congrArg Complex.im e)]
      linear_combination -I_mul_I
    rw [e1]
    simp [halfPlanePoint]
  obtain ⟨f1, f2⟩ := halfPlanePoint_vertexShiftFun hn hs hw
  have h3 : vertexShiftFun w ≠ -1 := fun e => by
    have : halfPlanePoint (vertexShiftFun (vertexShiftFun (vertexShiftFun w))) = 0 := by
      rw [e, v2, v3]
      simp [halfPlanePoint]
    rw [vertexShiftFun_iterate_three hn] at this
    exact hX0 this
  obtain ⟨g1, g2⟩ := halfPlanePoint_vertexShiftFun (norm_vertexShiftFun_le hn) f1 h3
  refine ⟨g1, ?_⟩
  rw [g2, f2]
  have h1X : 1 - halfPlanePoint w ≠ 0 := fun e => hw (eq_of_halfPlanePoint_eq hs
    (fun e => by simpa using congrArg Complex.im e) ((sub_eq_zero.1 e).symm.trans (by
      rw [halfPlanePoint, eq_comm, div_eq_one_iff_eq (one_sub_I_mul_ne_zero fun e => by
        simpa using congrArg Complex.im e)]
      linear_combination -I_mul_I)))
  rw [one_sub_div h1X, one_sub_div hX0, one_div_div,
    show 1 - halfPlanePoint w - 1 = -halfPlanePoint w by ring]
  field_simp
  ring

/-- At the vertices. -/
theorem rectangleTurn_vertices {k : ℝ} (hk : 0 < k) :
    rectangleTurn k (-I) = -1 ∧ rectangleTurn k (-1) = (heightPoint (dualHeight k) : ℂ) ∧
      rectangleTurn k (heightPoint k) = I ∧ rectangleTurn k I = -I := by
  obtain ⟨v1, v2, v3⟩ := vertexShiftFun_vertices
  refine ⟨by rw [rectangleTurn, stripShift_neg_I, v3, v1], ?_, ?_,
    by rw [rectangleTurn, stripShift_I, v1, v2]⟩
  · have hne : (-1 : ℂ) ≠ -I ∧ (-1 : ℂ) ≠ I :=
      ⟨fun e => by simpa using congrArg Complex.im e, fun e => by simpa using congrArg Complex.im e⟩
    obtain ⟨g1, g2⟩ := halfPlanePoint_rectangleTurn k (z := -1) (by simp) hne.1 hne.2
    have e1 : halfPlanePoint (-1) = 1 := by
      rw [halfPlanePoint, div_eq_one_iff_eq (one_sub_I_mul_ne_zero hne.1)]
      linear_combination -I_mul_I
    have hh : (heightPoint (dualHeight k) : ℂ) ≠ -I := by
      rw [heightPoint_eq_stripShift]
      intro e
      have := stripShift_neg_stripShift (dualHeight k) (z := -1) (by simp)
      rw [e, stripShift_neg_I] at this
      exact hne.1 this.symm
    refine eq_of_halfPlanePoint_eq g1 hh ?_
    rw [g2, e1, heightPoint_eq_stripShift, halfPlanePoint_stripShift _ (by simp), e1, mul_one,
      div_one, exp_neg_dualHeight hk]
    push_cast
    ring
  · rw [rectangleTurn, heightPoint_eq_stripShift, stripShift_neg_stripShift _ (by simp), v2, v3]

/-- It carries a point off the vertices to a point off the vertices. -/
theorem rectangleTurn_mem_domain {k : ℝ} {z : ℂ} (hp : (k, z) ∈ rectangleDomain) :
    (dualHeight k, rectangleTurn k z) ∈ rectangleDomain := by
  obtain ⟨hk, hz, hv⟩ := hp
  change 0 < k at hk
  change z ∈ closedBall (0 : ℂ) 1 at hz
  change z ∉ rectangleCorners k at hv
  have hzc := mem_closedBall_zero_iff.1 hz
  obtain ⟨t1, t2, t3, t4⟩ := rectangleTurn_vertices hk
  refine ⟨dualHeight_pos hk, mem_closedBall_zero_iff.2 (norm_rectangleTurn_le k hzc), fun hm => ?_⟩
  have hinj : ∀ v, ‖v‖ ≤ 1 → rectangleTurn k z = rectangleTurn k v → z = v := fun v hv e => by
    rw [← stripShift_vertexShiftFun_rectangleTurn k hzc, e,
      stripShift_vertexShiftFun_rectangleTurn k hv]
  simp only [rectangleCorners, coe_heightPoint_zero, mem_insert_iff, mem_singleton_iff,
    not_or] at hv hm
  rcases hm with e | e | e | e
  · exact hv.2.2.2 (hinj I (by simp) (by rw [t4]; exact e))
  · exact hv.1 (hinj (-I) (by simp) (by rw [t1]; exact e))
  · exact hv.2.1 (hinj (-1) (by simp) (by rw [t2]; exact e))
  · exact hv.2.2.1 (hinj _ (mem_closedBall_zero_iff.1 (heightPoint k).2) (by rw [t3]; exact e))

/-! ### Turning holomorphic rectangles -/

/-- On the left edge the point of the half plane is `e^{-πt}`. -/
theorem halfPlanePoint_stripMap_mul_I (t : ℝ) :
    stripMap (t * I) ≠ -I ∧ stripMap (t * I) ≠ I ∧
      halfPlanePoint (stripMap (t * I)) = (Real.exp (-(π * t)) : ℂ) := by
  have hE := exp_pi_I_mul_add_I_ne_zero (w := (t : ℂ) * I) (by simp) (by simp)
  refine ⟨stripMap_ne_neg_I hE, stripMap_ne_I (by simp), ?_⟩
  rw [halfPlanePoint_stripMap hE, ofReal_exp]
  congr 1
  push_cast
  linear_combination ((π : ℂ) * t) * I_mul_I

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {Ta Tb Tc Td : Set X} {h : ℝ}
  {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {f : ℂ → X}

/-- **A holomorphic rectangle of height `h`, turned, is one of the dual height** for the tori
renamed cyclically and the turned structures. -/
theorem IsHolomorphicRectangle.turn (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f) (hh : 0 < h)
    (hbot : f (-I) ∈ Tb) (htop : f I ∈ Td) :
    IsHolomorphicRectangle Tb Tc Td Ta (dualHeight h)
      (fun z => J (rectangleTurn (dualHeight h) z))
      (f ∘ rectangleTurn (dualHeight h)) := by
  set k := dualHeight h with hkdef
  have hk : 0 < k := dualHeight_pos hh
  have hdual : dualHeight k = h := dualHeight_dualHeight hh
  have hq : Real.exp (-(π * h)) = 1 - Real.exp (-(π * k)) := by
    rw [hkdef, exp_neg_dualHeight hh]; ring
  have ha := exp_neg_pi_mul_lt_one hk
  have ha0 := Real.exp_pos (-(π * k))
  obtain ⟨t1, t2, t3, t4⟩ := rectangleTurn_vertices hk
  set a := Real.exp (-(π * k)) with hadef
  have hleft : ∀ t : ℝ, rectangleTurn k (stripMap (t * I)) ≠ -I ∧
      halfPlanePoint (rectangleTurn k (stripMap (t * I))) =
        ((1 - a * Real.exp (π * t) : ℝ) : ℂ) := fun t => by
    obtain ⟨n1, n2, e⟩ := halfPlanePoint_stripMap_mul_I t
    obtain ⟨g1, g2⟩ := halfPlanePoint_rectangleTurn k
      (norm_stripMap_le (by simp) (by simp)) n1 n2
    refine ⟨g1, ?_⟩
    rw [g2, e, show Real.exp (-(π * t)) = (Real.exp (π * t))⁻¹ from Real.exp_neg _, ofReal_inv,
      div_inv_eq_mul, hadef]
    push_cast
    ring
  refine ⟨hk.le, fun z hz x v => hf.sq _ (mem_ball_zero_iff.2
    (norm_rectangleTurn_lt k (mem_ball_zero_iff.1 hz))) x v, ?_, fun z hz => ?_,
    fun z hn hre => ?_, fun t ht => ?_, fun t ht0 htk => ?_, fun t ht => ?_⟩
  · refine hf.smooth.comp (ContDiffOn.contMDiffOn ((ContDiffOn.comp
      (g := fun p : ℝ × ℂ => rectangleTurn p.1 p.2) (f := fun z : ℂ => (k, z))
      contDiffOn_rectangleTurn (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => ⟨mem_univ _, hz.1⟩)))) fun z hz => ?_
    have := rectangleTurn_mem_domain (show (k, z) ∈ rectangleDomain from ⟨hk, hz⟩)
    rw [hdual] at this
    exact this.2
  · have hzc := mem_ball_zero_iff.1 hz
    have hmem := norm_rectangleTurn_lt k hzc
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_rectangleTurn k hzc.le
    have hsub : ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ rectangleCorners h := fun y hy =>
      ⟨ball_subset_closedBall hy, disjoint_left.1 (disjoint_ball_rectangleCorners h) hy⟩
    exact mfderiv_comp_I_eq (fun v => hf.sq _ (mem_ball_zero_iff.2 hmem) _ v)
      (((hf.smooth.mono hsub).contMDiffAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 hmem))).mdifferentiableAt (by simp)) hc
      (hf.holomorphic _ (mem_ball_zero_iff.2 hmem))
  · -- the right side goes to the lower edge
    show f (rectangleTurn k z) ∈ Tb
    by_cases e1 : z = -I
    · rw [e1, t1, ← coe_heightPoint_zero]
      exact hf.edge_lower 0 le_rfl
    by_cases e2 : z = I
    · rw [e2, t4]
      exact hbot
    obtain ⟨g1, g2⟩ := halfPlanePoint_rectangleTurn k hn.le e1 e2
    have hH0 : halfPlanePoint z ≠ 0 := halfPlanePoint_ne_zero e2 e1
    have him : (halfPlanePoint z).im = 0 := by
      rw [im_halfPlanePoint, normSq_eq_norm_sq z, hn]
      simp
    have hre' : (halfPlanePoint z).re < 0 := by
      refine lt_of_le_of_ne ?_ fun e => hH0 (Complex.ext e him)
      rw [re_halfPlanePoint]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (normSq_nonneg _)
    set r := (halfPlanePoint z).re with hr
    have hHr : halfPlanePoint z = (r : ℂ) := Complex.ext rfl (by simpa using him)
    have hpos : 1 < 1 - a / r := by
      have := div_neg_of_pos_of_neg ha0 hre'
      linarith
    rw [hHr, ← ofReal_div, ← ofReal_one, ← ofReal_sub] at g2
    rw [eq_stripMap_of_halfPlanePoint g1 (zero_lt_one.trans hpos) g2]
    exact hf.edge_lower _ (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (Real.log_nonneg hpos.le)) Real.pi_pos.le)
  · -- the lower edge goes to the middle
    show f (rectangleTurn k (stripMap (t * I))) ∈ Tc
    obtain ⟨g1, g2⟩ := hleft t
    have hle : Real.exp (π * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ht)
    have hlo : Real.exp (-(π * h)) ≤ 1 - a * Real.exp (π * t) := by
      rw [hq]
      linarith [mul_le_of_le_one_right ha0.le hle]
    have hpos := (Real.exp_pos _).trans_le hlo
    rw [eq_stripMap_of_halfPlanePoint g1 hpos g2]
    refine hf.edge_middle _ (div_nonneg (neg_nonneg.2 (Real.log_nonpos hpos.le ?_))
      Real.pi_pos.le) ((div_le_iff₀ Real.pi_pos).2 ?_)
    · linarith [mul_pos ha0 (Real.exp_pos (π * t))]
    · have := (Real.le_log_iff_exp_le hpos).2 hlo
      linarith
  · -- the middle goes to the upper edge
    show f (rectangleTurn k (stripMap (t * I))) ∈ Td
    rcases htk.eq_or_lt with rfl | hlt
    · rw [show stripMap ((k : ℂ) * I) = (heightPoint k : ℂ) from rfl, t3]
      exact htop
    obtain ⟨g1, g2⟩ := hleft t
    have hlt' : a * Real.exp (π * t) < 1 := by
      rw [hadef, ← Real.exp_add]
      exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    have hup : 1 - a * Real.exp (π * t) ≤ Real.exp (-(π * h)) := by
      rw [hq]
      linarith [le_mul_of_one_le_right ha0.le
        (Real.one_le_exp (mul_nonneg Real.pi_pos.le ht0))]
    have hpos : 0 < 1 - a * Real.exp (π * t) := sub_pos.2 hlt'
    rw [eq_stripMap_of_halfPlanePoint g1 hpos g2]
    refine hf.edge_upper _ ((le_div_iff₀ Real.pi_pos).2 ?_)
    have := (Real.log_le_iff_le_exp hpos).2 hup
    linarith
  · -- the upper edge goes to the right side
    show f (rectangleTurn k (stripMap (t * I))) ∈ Ta
    obtain ⟨g1, g2⟩ := hleft t
    refine hf.edge_right _ (norm_rectangleTurn_eq k (norm_stripMap_of_re_eq_zero (by simp))) ?_
    have h0 : (halfPlanePoint (rectangleTurn k (stripMap (t * I)))).re ≤ 0 := by
      rw [g2, ofReal_re, sub_nonpos, hadef, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    rw [re_halfPlanePoint, div_nonpos_iff] at h0
    rcases h0 with ⟨-, h'⟩ | ⟨h', -⟩
    · exact absurd h' (not_le.2 (normSq_pos.2 (one_sub_I_mul_ne_zero g1)))
    · linarith

end FloerAnalysis
