/-
A positive piecewise-linear map near a point keeps the cyclic order of the rays there.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Value.Ccw
import Canon.Lemmas.PL.AffineGerm
import Canon.PL.Orientable
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Separation.Lemmas

/-!
# The rays at a point under a positive piecewise-linear map

Near a point, an injective map of the plane which is a selection among affine maps of positive
determinant is a translate of a positively homogeneous map, and this map carries vectors which
follow each other counterclockwise to vectors which do.

## Main results

* `BordismPresentation.StringNets.exists_rayMap`: the homogeneous map at a point.
* `BordismPresentation.StringNets.exists_rayMap_ccwVec`: it keeps the counterclockwise order.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology

/-- A linear map of the plane of positive determinant keeps the counterclockwise order. -/
theorem CcwVec.map_linear {L : ℂ →ₗ[ℝ] ℂ} (hL : 0 < LinearMap.det L) {u v w : ℂ}
    (h : CcwVec u v w) : CcwVec (L u) (L v) (L w) := by
  have key : ∀ x y : ℂ, cross (L x) (L y) = LinearMap.det L * cross x y := by
    intro x y
    have hx : ∀ z : ℂ, L z = z.re • L 1 + z.im • L Complex.I := fun z => by
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg L (Complex.ext (by simp) (by simp))
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, hx x, hx y]
    simp [LinearMap.toMatrix_apply, cross]
    ring
  simp only [CcwVec, key, mul_pos_iff_of_pos_left hL]
  exact h

/-- **The homogeneous map at a point.**  Near `m`, a continuous selection among affine maps of
positive determinant is a translate of a positively homogeneous map which at each vector is one of
finitely many linear maps of positive determinant. -/
theorem exists_rayMap {f : ℂ → ℂ} {m : ℂ}
    (hf : PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) f m) {s : Set ℂ} (hs : s ∈ 𝓝 m)
    (hc : ContinuousOn f s) :
    ∃ (ε : ℝ) (F : ℂ → ℂ) (A : Finset (ℂ →ₗ[ℝ] ℂ)), 0 < ε ∧ Metric.ball m ε ⊆ s ∧
      (∀ L ∈ A, 0 < LinearMap.det L) ∧ (∀ v, ∃ L ∈ A, F v = L v) ∧
      (∀ v, ∀ t : ℝ, 0 < t → F (t • v) = t • F v) ∧ ∀ v, ‖v‖ < ε → f (m + v) = f m + F v := by
  classical
  obtain ⟨u, hu, A, hdet, hA⟩ := hf
  have hcm : ContinuousAt f m := hc.continuousAt hs
  -- the affine maps without the value `f m` at `m` are not used near `m`
  have hB : ∀ᶠ y in 𝓝 m, ∀ a ∈ A.filter (fun a => a m ≠ f m), f y ≠ a y := by
    rw [Finset.eventually_all]
    intro a ha
    have hne : f m ≠ a m := Ne.symm (Finset.mem_filter.1 ha).2
    exact (hcm.ne_iff_eventually_ne a.continuous_of_finiteDimensional.continuousAt).1 hne
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hu hs) hB)
  let B := (A.filter fun a => a m = f m).image fun a => a.linear
  have hsel : ∀ v : ℂ, ‖v‖ < ε → ∃ L ∈ B, f (m + v) = f m + L v := fun v hv => by
    obtain ⟨⟨hu', -⟩, hB'⟩ := hball (show m + v ∈ Metric.ball m ε by
      simpa [dist_eq_norm] using hv)
    obtain ⟨a, ha, he⟩ := hA _ hu'
    have ham : a m = f m := by
      by_contra h
      exact hB' a (Finset.mem_filter.2 ⟨ha, h⟩) he
    refine ⟨a.linear, Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, ham⟩, rfl⟩, ?_⟩
    rw [he, id, ← ham, add_comm m v]
    exact (a.map_vadd m v).trans (add_comm _ _)
  -- along a ray one linear map is used
  have hray : ∀ v : ℂ, ∃ L ∈ B, ∀ t : ℝ, 0 < t → t * ‖v‖ < ε → f (m + t • v) = f m + t • L v := by
    intro v
    by_cases hv : v = 0
    · obtain ⟨L, hL, -⟩ := hsel 0 (by simpa using hε)
      exact ⟨L, hL, fun t _ _ => by simp [hv]⟩
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    let I : Set ℝ := Ioo 0 (ε / ‖v‖)
    let q : ℝ → ℂ := fun t => t⁻¹ • (f (m + t • v) - f m)
    have hmem : ∀ t ∈ I, ‖t • v‖ < ε := fun t ht => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, ← lt_div_iff₀ hv']
      exact ht.2
    have hq : ∀ t ∈ I, ∃ L ∈ B, q t = L v := fun t ht => by
      obtain ⟨L, hL, e⟩ := hsel _ (hmem t ht)
      refine ⟨L, hL, ?_⟩
      show t⁻¹ • (f (m + t • v) - f m) = _
      rw [e, add_sub_cancel_left, map_smul, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
    have hqc : ContinuousOn q I := by
      refine (continuousOn_inv₀.mono fun t ht => ht.1.ne').smul (ContinuousOn.sub ?_
        continuousOn_const)
      refine hc.comp (Continuous.continuousOn (by fun_prop)) fun t ht => ?_
      exact (hball (show m + t • v ∈ Metric.ball m ε by
        simpa [dist_eq_norm] using hmem t ht)).1.2
    obtain ⟨t₀, ht₀⟩ : I.Nonempty := nonempty_Ioo.2 (div_pos hε hv')
    obtain ⟨L, hL, e⟩ := hq t₀ ht₀
    refine ⟨L, hL, fun t ht htv => ?_⟩
    have htI : t ∈ I := ⟨ht, (lt_div_iff₀ hv').2 htv⟩
    have hfin : (q '' I).Finite :=
      (B.finite_toSet.image fun L : ℂ →ₗ[ℝ] ℂ => L v).subset fun _ ⟨t, ht, e⟩ => by
        obtain ⟨L, hL, h⟩ := hq t ht
        exact ⟨L, hL, h.symm.trans e⟩
    have := hfin.countable.isTotallyDisconnected _ Subset.rfl (isPreconnected_Ioo.image q hqc)
      (mem_image_of_mem q htI) (mem_image_of_mem q ht₀)
    rw [e] at this
    rw [← this]
    show _ = f m + t • t⁻¹ • _
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
  choose L hL hLt using hray
  refine ⟨ε, fun v => L v v, B, hε, fun y hy => (hball hy).1.2, fun L hL => ?_,
    fun v => ⟨L v, hL v, rfl⟩, fun v t ht => ?_, fun v hv => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hL
    simpa using hdet a (Finset.mem_filter.1 ha).1
  · obtain ⟨τ, hτ, hτv⟩ : ∃ τ : ℝ, 0 < τ ∧ τ * ‖t • v‖ < ε :=
      ⟨ε / (‖t • v‖ + 1), by positivity, by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith⟩
    have h1 := hLt (t • v) τ hτ hτv
    have h2 := hLt v (τ * t) (mul_pos hτ ht) (by
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← mul_assoc] at hτv)
    rw [smul_smul, h2, add_right_inj, mul_smul] at h1
    exact (smul_right_injective ℂ hτ.ne' h1).symm
  · simpa using hLt v 1 one_pos (by simpa using hv)

/-- Positive factors do not change the counterclockwise order. -/
theorem ccwVec_smul_iff {a b c : ℂ} {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    CcwVec (r • a) (s • b) (t • c) ↔ CcwVec a b c := by
  simp only [CcwVec, cross_smul_left, cross_smul_right, mul_pos_iff_of_pos_left hr,
    mul_pos_iff_of_pos_left hs, mul_pos_iff_of_pos_left ht]

/-- The vectors at the angles `θ`, `θ + α`, `θ + β`. -/
theorem ccwVec_circle {θ α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 2 * Real.pi) :
    CcwVec (Circle.exp θ : ℂ) (Circle.exp (θ + α) : ℂ) (Circle.exp (θ + β) : ℂ) := by
  have key : ∀ a b : ℝ, cross (Circle.exp a : ℂ) (Circle.exp b : ℂ) = Real.sin (b - a) := by
    intro a b
    simp only [cross, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.sin_sub]
    ring
  simp only [CcwVec, key, add_sub_cancel_left, show θ + β - (θ + α) = β - α by ring,
    show θ - (θ + β) = -β by ring, Real.sin_neg, neg_pos]
  have pos : ∀ x, 0 < x → x < Real.pi → 0 < Real.sin x := fun x => Real.sin_pos_of_pos_of_lt_pi
  have neg : ∀ x, Real.pi < x → x < 2 * Real.pi → Real.sin x < 0 := fun x h h' => by
    rw [show x = (x - Real.pi) + Real.pi by ring, Real.sin_add_pi, neg_lt_zero]
    exact pos _ (by linarith) (by linarith)
  rcases lt_or_ge α Real.pi with a | a
  · rcases lt_or_ge (β - α) Real.pi with b | b
    · exact .inl ⟨pos α hα a, pos _ (by linarith) b⟩
    · rcases eq_or_lt_of_le b with b | b
      · exact .inr (.inr ⟨neg β (by linarith) hβ, pos α hα a⟩)
      · exact .inr (.inr ⟨neg β (by linarith) hβ, pos α hα a⟩)
  · exact .inr (.inl ⟨pos (β - α) (by linarith) (by linarith), neg β (by linarith) hβ⟩)

/-- Counterclockwise vectors are positive multiples of three of those vectors. -/
theorem exists_angles {u v w : ℂ} (h : CcwVec u v w) : ∃ θ α β : ℝ, 0 < α ∧ α < β ∧
    β < 2 * Real.pi ∧ (∃ r : ℝ, 0 < r ∧ u = r • (Circle.exp θ : ℂ)) ∧
      (∃ r : ℝ, 0 < r ∧ v = r • (Circle.exp (θ + α) : ℂ)) ∧
      ∃ r : ℝ, 0 < r ∧ w = r • (Circle.exp (θ + β) : ℂ) := by
  have hu : u ≠ 0 := fun e => h.ne (e ▸ SameRay.zero_left v)
  have ang : ∀ x : ℂ, ¬ SameRay ℝ u x → ∃ γ : ℝ, 0 < γ ∧ γ < 2 * Real.pi ∧
      ∃ r : ℝ, 0 < r ∧ x = r • (Circle.exp (u.arg + γ) : ℂ) := by
    intro x hx
    have hx0 : x ≠ 0 := fun e => hx (e ▸ SameRay.zero_right u)
    let k : ℤ := if 0 < x.arg - u.arg then 0 else 1
    have hne : x.arg ≠ u.arg := fun e => hx (by
      rw [← Complex.norm_mul_exp_arg_mul_I u, ← Complex.norm_mul_exp_arg_mul_I x, e,
        ← Complex.real_smul, ← Complex.real_smul]
      exact (SameRay.sameRay_nonneg_smul_left _ (norm_nonneg u)).trans
        (SameRay.sameRay_nonneg_smul_right _ (norm_nonneg x))
        fun h => absurd h (Complex.exp_ne_zero _))
    have := Complex.arg_le_pi x
    have := Complex.arg_le_pi u
    have := Complex.neg_pi_lt_arg x
    have := Complex.neg_pi_lt_arg u
    refine ⟨x.arg - u.arg + k * (2 * Real.pi), ?_, ?_, ‖x‖, norm_pos_iff.2 hx0, ?_⟩
    · simp only [k]; split_ifs with h <;> push_cast <;> linarith [Real.pi_pos]
    · simp only [k]; split_ifs with h
      · push_cast; linarith
      · have := lt_of_le_of_ne (not_lt.1 h) (sub_ne_zero.2 hne)
        push_cast; linarith
    · rw [show u.arg + (x.arg - u.arg + k * (2 * Real.pi)) = x.arg + k * (2 * Real.pi) by ring,
        Circle.exp_add, show Circle.exp (k * (2 * Real.pi)) = 1 from Circle.exp_int_mul_two_pi k,
        mul_one, Circle.coe_exp, Complex.real_smul]
      exact (Complex.norm_mul_exp_arg_mul_I x).symm
  obtain ⟨α, hα, hα', r, hr, hv⟩ := ang v h.ne
  obtain ⟨β, hβ, hβ', s, hs, hw⟩ := ang w (fun e => h.rotate.rotate.ne e.symm)
  have hu' : u = ‖u‖ • (Circle.exp u.arg : ℂ) := by
    rw [Circle.coe_exp, Complex.real_smul]; exact (Complex.norm_mul_exp_arg_mul_I u).symm
  refine ⟨u.arg, α, β, hα, ?_, hβ', ⟨‖u‖, norm_pos_iff.2 hu, hu'⟩, ⟨r, hr, hv⟩, ⟨s, hs, hw⟩⟩
  rcases lt_trichotomy α β with e | e | e
  · exact e
  · exfalso
    refine h.rotate.ne ?_
    subst e
    rw [hv, hw]
    exact (SameRay.refl _).pos_smul_left hr |>.pos_smul_right hs
  · exfalso
    refine h.asymm ?_
    rw [hu', hv, hw]
    exact (ccwVec_smul_iff (norm_pos_iff.2 hu) hs hr).2 (ccwVec_circle hβ e hα')

/-- A positively homogeneous map which is injective near the origin keeps rays apart. -/
theorem not_sameRay_of_injOn {F : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hom : ∀ v, ∀ t : ℝ, 0 < t → F (t • v) = t • F v) (hinj : InjOn F (Metric.ball 0 ε))
    (h0 : F 0 = 0) {u v : ℂ} (h : ¬ SameRay ℝ u v) : ¬ SameRay ℝ (F u) (F v) := by
  obtain ⟨δ, hδ, hδu, hδv⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ‖u‖ < ε ∧ δ * ‖v‖ < ε := by
    refine ⟨ε / (‖u‖ + ‖v‖ + 1), by positivity, ?_, ?_⟩ <;>
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] <;>
      nlinarith [norm_nonneg u, norm_nonneg v]
  have mem : ∀ {x : ℂ} {t : ℝ}, 0 < t → t * ‖x‖ < ε → t • x ∈ Metric.ball (0 : ℂ) ε := by
    intro x t ht hx
    simpa [norm_smul, abs_of_pos ht] using hx
  have ne0 : ∀ {x : ℂ}, x ≠ 0 → δ * ‖x‖ < ε → F x ≠ 0 := fun hx hxδ hF => by
    have := hinj (mem hδ hxδ) (Metric.mem_ball_self hε) (by rw [hom _ _ hδ, hF, smul_zero, h0])
    simp [hδ.ne', hx] at this
  intro hs
  rcases hs with h' | h' | ⟨a, b, ha, hb, hab⟩
  · exact ne0 (fun e => h (by rw [e]; exact SameRay.zero_left v)) hδu h'
  · exact ne0 (fun e => h (by rw [e]; exact SameRay.zero_right u)) hδv h'
  · obtain ⟨c, hc, hc1, hca, hcb⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c * a ≤ 1 ∧ c * b ≤ 1 :=
      ⟨1 / (1 + a + b), by positivity, by rw [div_le_one (by positivity)]; linarith,
        by rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith,
        by rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith⟩
    have e : (δ * c * a) • u = (δ * c * b) • v := hinj
      (mem (by positivity) (lt_of_le_of_lt (by
        rw [mul_assoc δ c a]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ.le hca) (norm_nonneg u)) hδu))
      (mem (by positivity) (lt_of_le_of_lt (by
        rw [mul_assoc δ c b]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ.le hcb) (norm_nonneg v)) hδv))
      (by rw [hom _ _ (by positivity), hom _ _ (by positivity), mul_smul, mul_smul, hab,
        ← mul_smul, ← mul_smul])
    exact h (.inr (.inr ⟨_, _, by positivity, by positivity, e⟩))

/-- **A positive piecewise-linear map keeps the order of the rays at a point.**  Near `m` it is a
translate of a positively homogeneous map which carries counterclockwise vectors to counterclockwise
vectors. -/
theorem exists_rayMap_ccwVec {f : ℂ → ℂ} {m : ℂ}
    (hf : PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) f m) {s : Set ℂ} (hs : s ∈ 𝓝 m)
    (hc : ContinuousOn f s) (hinj : InjOn f s) :
    ∃ (ε : ℝ) (F : ℂ → ℂ), 0 < ε ∧ Metric.ball m ε ⊆ s ∧
      (∀ v, ∀ t : ℝ, 0 < t → F (t • v) = t • F v) ∧
      (∀ v, ‖v‖ < ε → f (m + v) = f m + F v) ∧ Continuous F ∧
      ∀ u v w, CcwVec u v w → CcwVec (F u) (F v) (F w) := by
  classical
  obtain ⟨ε, F, A, hε, hball, hdet, hsel, hom, hfF⟩ := exists_rayMap hf hs hc
  refine ⟨ε, F, hε, hball, hom, hfF, ?_⟩
  have hmem : ∀ {v : ℂ}, ‖v‖ < ε → m + v ∈ s := fun hv =>
    hball (by simpa [dist_eq_norm] using hv)
  have h0 : F 0 = 0 := by
    have := hfF 0 (by simpa using hε)
    rw [add_zero] at this
    exact (add_right_injective (f m) (by simpa using this)).symm
  have hinjF : InjOn F (Metric.ball 0 ε) := fun x hx y hy e => by
    rw [mem_ball_zero_iff] at hx hy
    exact add_left_cancel (hinj (hmem hx) (hmem hy) (by rw [hfF x hx, hfF y hy, e]))
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    obtain ⟨t, ht, htv⟩ : ∃ t : ℝ, 0 < t ∧ ‖t • v‖ < ε :=
      ⟨ε / (‖v‖ + 1), by positivity, by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
          div_lt_iff₀ (by positivity)]; nlinarith⟩
    have h1 : ContinuousAt (fun x => f (m + t • x)) v :=
      ContinuousAt.comp (g := f) (f := fun x => m + t • x) (hc.continuousAt (mem_of_superset
        (Metric.isOpen_ball.mem_nhds (by simpa [dist_eq_norm] using htv)) hball)) (by fun_prop)
    have hcont : ContinuousAt (fun x => t⁻¹ • (f (m + t • x) - f m)) v :=
      ((h1.sub continuousAt_const).const_smul t⁻¹ : _)
    refine hcont.congr ?_
    filter_upwards [((continuous_const_smul t).norm.continuousAt (x := v)).eventually_lt
      continuousAt_const htv] with x hx
    rw [hfF _ hx, add_sub_cancel_left, hom _ _ ht, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  refine ⟨hFc, ?_⟩
  -- triples of angles
  let D : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < 2 * Real.pi}
  have hD : IsPreconnected D := by
    refine Convex.isPreconnected fun p hp q hq a b ha hb hab => ?_
    obtain ⟨p1, p2, p3⟩ := hp
    obtain ⟨q1, q2, q3⟩ := hq
    refine ⟨?_, ?_, ?_⟩
    · exact (convex_Ioi (0 : ℝ)) p1 q1 ha hb hab
    · have := (convex_Ioi (0 : ℝ)) (sub_pos.2 p2) (sub_pos.2 q2) ha hb hab
      simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add, smul_eq_mul,
        mem_Ioi] at this ⊢
      linarith
    · exact (convex_Iio (2 * Real.pi)) p3 q3 ha hb hab
  let u₁ : ℝ × ℝ × ℝ → ℂ := fun p => F (Circle.exp p.1)
  let u₂ : ℝ × ℝ × ℝ → ℂ := fun p => F (Circle.exp (p.1 + p.2.1))
  let u₃ : ℝ × ℝ × ℝ → ℂ := fun p => F (Circle.exp (p.1 + p.2.2))
  have c₁ : Continuous u₁ := by fun_prop
  have c₂ : Continuous u₂ := by fun_prop
  have c₃ : Continuous u₃ := by fun_prop
  have hopen : ∀ {a b c : ℝ × ℝ × ℝ → ℂ}, Continuous a → Continuous b → Continuous c →
      IsOpen {p | CcwVec (a p) (b p) (c p)} := by
    intro a b c ha hb hc'
    have h : ∀ {a b : ℝ × ℝ × ℝ → ℂ}, Continuous a → Continuous b →
        IsOpen {p | 0 < cross (a p) (b p)} := fun ha hb =>
      isOpen_lt continuous_const (by unfold cross; fun_prop)
    simp only [CcwVec, ofPred_or, ofPred_and]
    exact ((h ha hb).inter (h hb hc')).union (((h hb hc').inter (h hc' ha)).union
      ((h hc' ha).inter (h ha hb)))
  have htot : ∀ p ∈ D, CcwVec (u₁ p) (u₂ p) (u₃ p) ∨ CcwVec (u₁ p) (u₃ p) (u₂ p) := by
    intro p hp
    have h := ccwVec_circle (θ := p.1) hp.1 hp.2.1 hp.2.2
    exact CcwVec.total (not_sameRay_of_injOn hε hom hinjF h0 h.ne)
      (not_sameRay_of_injOn hε hom hinjF h0 h.rotate.ne)
      (not_sameRay_of_injOn hε hom hinjF h0 fun e => h.rotate.rotate.ne e.symm)
  -- on some arc the map is linear
  obtain ⟨θ, δ, hδ, L, hL, hθ⟩ : ∃ θ δ : ℝ, 0 < δ ∧ ∃ L ∈ A,
      ∀ x ∈ Metric.ball θ δ, F (Circle.exp x) = L (Circle.exp x) := by
    have hclosed : ∀ L : A, IsClosed {x : ℝ | F (Circle.exp x) = L.1 (Circle.exp x)} := fun L =>
      isClosed_eq (by fun_prop) (L.1.continuous_of_finiteDimensional.comp (by fun_prop))
    have hcov : ⋃ L : A, {x : ℝ | F (Circle.exp x) = L.1 (Circle.exp x)} = univ :=
      eq_univ_of_forall fun x => by
        obtain ⟨L, hL, e⟩ := hsel (Circle.exp x)
        exact mem_iUnion.2 ⟨⟨L, hL⟩, e⟩
    obtain ⟨L, θ, hθ⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcov
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hθ)
    exact ⟨θ, δ, hδ, L.1, L.2, fun x hx => hb hx⟩
  obtain ⟨η, hη, hηδ, hηπ⟩ : ∃ η : ℝ, 0 < η ∧ η < δ / 2 ∧ η < Real.pi :=
    ⟨min (δ / 4) 1, lt_min (by linarith) one_pos, (min_le_left _ _).trans_lt (by linarith),
      (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])⟩
  have hp₀ : (θ, η, 2 * η) ∈ D := ⟨hη, by linarith, by linarith⟩
  have hpos : CcwVec (u₁ (θ, η, 2 * η)) (u₂ (θ, η, 2 * η)) (u₃ (θ, η, 2 * η)) := by
    simp only [u₁, u₂, u₃]
    rw [hθ θ (Metric.mem_ball_self hδ), hθ (θ + η) (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hη]; linarith),
      hθ (θ + 2 * η) (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
        linarith)]
    exact (ccwVec_circle hp₀.1 hp₀.2.1 hp₀.2.2).map_linear (hdet L hL)
  have hall : ∀ p ∈ D, CcwVec (u₁ p) (u₂ p) (u₃ p) := fun p hp =>
    hD.subset_left_of_subset_union (hopen c₁ c₂ c₃) (hopen c₁ c₃ c₂)
      (disjoint_left.2 fun q hq hq' => hq.asymm hq') htot ⟨_, hp₀, hpos⟩ hp
  intro u v w h
  obtain ⟨θ', α, β, hα, hαβ, hβ, ⟨r, hr, rfl⟩, ⟨r', hr', rfl⟩, r'', hr'', rfl⟩ := exists_angles h
  rw [hom _ _ hr, hom _ _ hr', hom _ _ hr'', ccwVec_smul_iff hr hr' hr'']
  exact hall (θ', α, β) ⟨hα, hαβ, hβ⟩

end BordismPresentation.StringNets
