import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.SolidTorusExtension
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Families of maps of the circle over a disc

A loop in the circle turns a whole number of times.  A loop of injective maps of the circle to
itself that turns no times extends over the disc as a family of bijections of the circle.

## Main results

* `Canon.ShadowRow.exists_circleTurning`: a loop in the circle turns a whole number of times;
* `Canon.ShadowRow.exists_discExtension`: the extension over the disc.
-/

noncomputable section

open Set Metric Function Topology
open scoped Real

namespace Canon.ShadowRow

/-- Whole turns are no turns. -/
theorem exp_turns_intCast (n : ℤ) : Circle.exp (2 * π * (n : ℝ)) = 1 := by
  rw [mul_comm (2 * π), ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_two_pi, one_zpow]

/-- Numbers of turns with one angle differ by a whole number. -/
theorem exists_int_of_exp_turns_eq {x y : ℝ}
    (h : Circle.exp (2 * π * x) = Circle.exp (2 * π * y)) : ∃ k : ℤ, x = y + k := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  exact ⟨k, mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by rw [hk]; ring)⟩

/-- Every point of the circle is the angle of a number of turns. -/
theorem exists_exp_turns (z : Circle) : ∃ x : ℝ, Circle.exp (2 * π * x) = z :=
  ⟨Complex.arg z / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩

/-- Two continuous numbers of turns with one angle differ by a constant. -/
theorem sub_eq_sub_of_exp_turns_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, Circle.exp (2 * π * f x) = Circle.exp (2 * π * g x)) (x y : X) :
    f x - g x = f y - g y := by
  choose k hk using fun x => exists_int_of_exp_turns_eq (h x)
  have hkc : Continuous k := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2
    ((hf.sub hg).congr fun x => by rw [Pi.sub_apply, hk x]; simp)
  rw [hk x, hk y, PreconnectedSpace.constant ‹_› hkc (x := x) (y := y)]
  ring

/-- A map of a simply connected, locally path connected space to the circle is the angle of a
continuous number of turns. -/
theorem exists_turns {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {f : X → Circle} (hf : Continuous f) :
    ∃ φ : X → ℝ, Continuous φ ∧ ∀ x, Circle.exp (2 * π * φ x) = f x := by
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, hf⟩ a _
    (Circle.exp_arg (f a))
  exact ⟨fun x => F x / (2 * π), F.continuous.div_const _, fun x => by
    rw [mul_div_cancel₀ _ (by positivity)]
    exact congrFun hF x⟩

/-- **A loop in the circle turns a whole number of times.** -/
theorem exists_circleTurning {f : ℝ → Circle} (hf : Continuous f) (hper : Periodic f 1) :
    ∃ (n : ℤ) (φ : ℝ → ℝ), Continuous φ ∧ (∀ t, Circle.exp (2 * π * φ t) = f t) ∧
      ∀ t, φ (t + 1) = φ t + n := by
  obtain ⟨φ, hφ, hexp⟩ := exists_turns hf
  obtain ⟨n, hn⟩ := exists_int_of_exp_turns_eq (x := φ 1) (y := φ 0)
    (by rw [hexp, hexp, ← hper 0, zero_add])
  refine ⟨n, φ, hφ, hexp, fun t => ?_⟩
  have h := sub_eq_sub_of_exp_turns_eq (f := fun t => φ (t + 1)) (by fun_prop) hφ
    (fun t => by rw [hexp, hexp, hper]) t 0
  simp only [zero_add, hn] at h
  linarith

/-- A continuous number of turns of an injective map of the circle is injective and rises by `1`
or `-1` in one turn, on the whole line as the sign says. -/
theorem strictMono_mul_turns {g : Circle → Circle} (hg : Injective g) {l : ℝ → ℝ}
    (hl : Continuous l) (hexp : ∀ x, Circle.exp (2 * π * l x) = g (Circle.exp (2 * π * x)))
    {d : ℤ} (hd : ∀ x, l (x + 1) = l x + d) :
    (d : ℝ) * d = 1 ∧ StrictMono fun x => (d : ℝ) * l x := by
  have hshift : ∀ (k : ℤ) (x : ℝ), l (x + k) = l x + k * d := fun k x => by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      push_cast at ih ⊢
      rw [← add_assoc, hd, ih]
      ring
    | pred n ih =>
      have := hd (x + (-(n : ℝ) - 1))
      push_cast at ih ⊢
      rw [show x + (-(n : ℝ) - 1) + 1 = x + -(n : ℝ) by ring, ih] at this
      linarith
  have heq : ∀ x y, Circle.exp (2 * π * l x) = Circle.exp (2 * π * l y) → ∃ k : ℤ, x = y + k :=
    fun x y h => exists_int_of_exp_turns_eq (hg (by rw [← hexp, ← hexp, h]))
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, add_zero, mul_zero] at hd hshift
    have key : ∀ x ∈ Ico (0 : ℝ) 1, ∀ y ∈ Ico (0 : ℝ) 1, l x = l y → x = y :=
      fun x hx y hy e => by
        obtain ⟨k, hk⟩ := heq x y (by rw [e])
        obtain rfl : k = 0 := by
          rcases lt_trichotomy k 0 with h | h | h
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
            linarith [hx.1, hy.2]
          · exact h
          · have : (1 : ℝ) ≤ k := by exact_mod_cast h
            linarith [hx.2, hy.1]
        simpa using hk
    have h01 : l 1 = l 0 := by simpa using hd 0
    -- a value between the two at `0` and `1 / 2` is taken on both sides of `1 / 2`
    obtain ⟨x, hx, hxv⟩ := intermediate_value_uIcc (a := 0) (b := 1 / 2) hl.continuousOn
      (show (l 0 + l (1 / 2)) / 2 ∈ uIcc (l 0) (l (1 / 2)) from by
        rcases le_total (l 0) (l (1 / 2)) with h | h
        · exact Icc_subset_uIcc ⟨by linarith, by linarith⟩
        · exact Icc_subset_uIcc' ⟨by linarith, by linarith⟩)
    obtain ⟨y, hy, hyv⟩ := intermediate_value_uIcc (a := 1 / 2) (b := 1) hl.continuousOn
      (show (l 0 + l (1 / 2)) / 2 ∈ uIcc (l (1 / 2)) (l 1) from by
        rw [h01]
        rcases le_total (l 0) (l (1 / 2)) with h | h
        · exact Icc_subset_uIcc' ⟨by linarith, by linarith⟩
        · exact Icc_subset_uIcc ⟨by linarith, by linarith⟩)
    rw [uIcc_of_le (by norm_num)] at hx hy
    have hne : l 0 ≠ l (1 / 2) := fun e => by
      linarith [key 0 (by norm_num) (1 / 2) (by norm_num) e]
    rcases hy.2.lt_or_eq with hy1 | rfl
    · obtain rfl := key x ⟨hx.1, by linarith [hx.2]⟩ y ⟨by linarith [hy.1], hy1⟩
        (hxv.trans hyv.symm)
      obtain rfl : x = 1 / 2 := le_antisymm hx.2 hy.1
      exact hne (by linarith)
    · exact hne (by linarith)
  have hinj : Injective l := fun x y e => by
    obtain ⟨k, rfl⟩ := heq x y (by rw [e])
    rw [hshift] at e
    simp [hd0] at e
    simp [e]
  have h1 := hd 0
  rw [zero_add] at h1
  have habs : d = 1 ∨ d = -1 := by
    by_contra hne
    have main : ∀ v ∈ Ioo (l 0) (l 1) ∪ Ioo (l 1) (l 0),
        Circle.exp (2 * π * v) ≠ Circle.exp (2 * π * l 0) := fun v hv e => by
      obtain ⟨x, hx, rfl⟩ : v ∈ l '' Ioo 0 1 := by
        rcases hv with hv | hv
        · exact intermediate_value_Ioo (by norm_num) hl.continuousOn hv
        · exact intermediate_value_Ioo' (by norm_num) hl.continuousOn hv
      obtain ⟨k, hk⟩ := heq x 0 e
      rw [zero_add] at hk
      rw [hk] at hx
      have h₁ : (0 : ℤ) < k := by exact_mod_cast hx.1
      have h₂ : k < (1 : ℤ) := by exact_mod_cast hx.2
      omega
    rcases lt_or_gt_of_ne hd0 with h | h
    · have : (d : ℝ) ≤ -2 := by exact_mod_cast (show d ≤ -2 by omega)
      exact main (l 0 + ((-1 : ℤ) : ℝ)) (.inr ⟨by push_cast; linarith, by push_cast; linarith⟩)
        (by rw [mul_add, Circle.exp_add, exp_turns_intCast, mul_one])
    · have : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
      exact main (l 0 + ((1 : ℤ) : ℝ)) (.inl ⟨by push_cast; linarith, by push_cast; linarith⟩)
        (by rw [mul_add, Circle.exp_add, exp_turns_intCast, mul_one])
  have hsq : (d : ℝ) * d = 1 := by rcases habs with rfl | rfl <;> norm_num
  refine ⟨hsq, ?_⟩
  rcases hl.strictMono_of_inj hinj with hm | hm <;> rcases habs with rfl | rfl <;>
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at h1 ⊢
  · exact hm
  · linarith [hm (zero_lt_one' ℝ)]
  · linarith [hm (zero_lt_one' ℝ)]
  · exact hm.neg

/-- **Extension over the disc.** A loop of injective maps of the circle, turning no times at one
point, extends to a family over the disc of bijections of the circle. -/
theorem exists_discExtension {G : Circle × Circle → Circle} (hG : Continuous G)
    (hi : ∀ a, Injective fun b => G (a, b)) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hexp : ∀ t, Circle.exp (2 * π * φ t) = G (Circle.exp (2 * π * t), 1))
    (hper : Periodic φ 1) :
    ∃ F : ℂ × Circle → Circle, ContinuousOn F (closedBall 0 1 ×ˢ univ) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Bijective fun b => F (z, b)) ∧
      ∀ a b : Circle, F (a, b) = G (a, b) := by
  obtain ⟨L, hL, hLexp⟩ := exists_turns (X := ℝ × ℝ)
    (f := fun p => G (Circle.exp (2 * π * p.1), Circle.exp (2 * π * p.2))) (by fun_prop)
  have hcst := sub_eq_sub_of_exp_turns_eq (f := fun t => L (t, 0)) (by fun_prop) hφ fun t => by
    rw [hLexp, hexp]; simp
  have hLt : ∀ t x, L (t + 1, x) = L (t, x) := fun t x => by
    have := sub_eq_sub_of_exp_turns_eq (f := fun x => L (t + 1, x)) (g := fun x => L (t, x))
      (by fun_prop) (by fun_prop) (fun x => by
        rw [hLexp, hLexp]
        simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]) x 0
    have h0 := hcst (t + 1) t
    simp only [hper t] at h0
    linarith
  obtain ⟨d, hd⟩ := exists_int_of_exp_turns_eq (x := L (0, 1)) (y := L (0, 0)) (by
    rw [hLexp, hLexp]
    simp [Circle.exp_two_pi])
  have hLx : ∀ t x, L (t, x + 1) = L (t, x) + d := fun t x => by
    have := sub_eq_sub_of_exp_turns_eq (f := fun p : ℝ × ℝ => L (p.1, p.2 + 1)) (g := L)
      (by fun_prop) hL (fun p => by
        rw [hLexp, hLexp]
        simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]) (t, x) (0, 0)
    simp only [zero_add, hd] at this
    linarith
  have hmono := fun t => strictMono_mul_turns (hi (Circle.exp (2 * π * t)))
    (show Continuous fun x => L (t, x) by fun_prop) (fun x => hLexp (t, x)) (hLx t)
  have hsq := (hmono 0).1
  let K : ℝ → ℝ → ℝ → ℝ := fun r t x => r * (d * L (t, x)) + (1 - r) * (d * L (0, x))
  have hKt : ∀ r x, Periodic (fun t => K r t x) 1 := fun r x t => by simp only [K, hLt]
  have hKx : ∀ r t, Periodic (fun x => K r t x - x) 1 := fun r t x => by
    simp only [K, hLx]
    linear_combination hsq
  have hKm : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, StrictMono (K r t) := fun r hr t x y hxy => by
    have h₁ := (hmono t).2 hxy
    have h₂ := (hmono 0).2 hxy
    simp only [K] at h₁ h₂ ⊢
    rcases hr.2.eq_or_lt with rfl | h
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left h₁.le hr.1, mul_lt_mul_of_pos_left h₂ (sub_pos.2 h)]
  let F : ℂ × Circle → Circle := fun p => Circle.exp (2 * π *
    (d * K ‖p.1‖ (Complex.arg p.1 / (2 * π)) (Complex.arg p.2 / (2 * π))))
  -- the value at polar coordinates
  have hF : ∀ r : ℝ, 0 ≤ r → ∀ t x : ℝ, F ((r : ℂ) * Circle.exp (2 * π * t), Circle.exp (2 * π * x)) =
      Circle.exp (2 * π * (d * K r t x)) := fun r hr t x => by
    set x' := Complex.arg (Circle.exp (2 * π * x) : ℂ) / (2 * π) with hx'
    obtain ⟨j, hj⟩ := exists_int_of_exp_turns_eq (x := x') (y := x)
      (by rw [hx', mul_div_cancel₀ _ (by positivity), Circle.exp_arg])
    have hx : ∀ s, Circle.exp (2 * π * (d * K r s x')) = Circle.exp (2 * π * (d * K r s x)) := by
      intro s
      have := (hKx r s).int_mul j x
      simp only [mul_one] at this
      rw [hj, show K r s (x + j) = K r s x + j by linarith,
        show (d : ℝ) * (K r s x + j) = d * K r s x + ((d * j : ℤ) : ℝ) by push_cast; ring,
        mul_add, Circle.exp_add, exp_turns_intCast, mul_one]
    have hn : ‖(r : ℂ) * (Circle.exp (2 * π * t) : ℂ)‖ = r := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
    show Circle.exp (2 * π * (d * K ‖(r : ℂ) * _‖ _ x')) = _
    rw [hn, hx]
    rcases hr.eq_or_lt with rfl | hr'
    · simp [K]
    · rw [Complex.arg_real_mul _ hr']
      obtain ⟨k, hk⟩ := exists_int_of_exp_turns_eq
        (x := Complex.arg (Circle.exp (2 * π * t) : ℂ) / (2 * π)) (y := t)
        (by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg])
      have := (hKt r x).int_mul k t
      simp only [mul_one] at this
      rw [hk, this]
  have hpolar : ∀ z : ℂ, ∃ t, (‖z‖ : ℂ) * (Circle.exp (2 * π * t) : ℂ) = z := fun z => by
    obtain ⟨t, ht⟩ := exists_exp_turns (Circle.exp z.arg)
    exact ⟨t, by rw [ht, CraneYetter.norm_mul_exp_arg]⟩
  have hcont : ContinuousOn F (closedBall 0 1 ×ˢ univ) := by
    let q : ℝ × ℝ × ℝ → ℂ × Circle := fun u =>
      ((u.1 : ℂ) * Circle.exp (2 * π * u.2.1), Circle.exp (2 * π * u.2.2))
    let S : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)
    have hred : ∀ t : ℝ, ∃ t' ∈ Icc (0 : ℝ) 1,
        Circle.exp (2 * π * t') = Circle.exp (2 * π * t) := fun t =>
      ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, by
        conv_rhs => rw [← Int.fract_add_floor t, mul_add, Circle.exp_add, exp_turns_intCast,
          mul_one]⟩
    have hq : q '' S = closedBall 0 1 ×ˢ univ := by
      refine Subset.antisymm (image_subset_iff.2 fun u hu => ⟨?_, trivial⟩) fun p hp => ?_
      · show (u.1 : ℂ) * _ ∈ closedBall (0 : ℂ) 1
        rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hu.1.1]
        exact hu.1.2
      · obtain ⟨t, ht⟩ := hpolar p.1
        obtain ⟨x, hx⟩ := exists_exp_turns p.2
        obtain ⟨t', ht', et⟩ := hred t
        obtain ⟨x', hx', ex⟩ := hred x
        exact ⟨(‖p.1‖, t', x'),
          ⟨⟨norm_nonneg _, mem_closedBall_zero_iff.1 hp.1⟩, ht', hx'⟩,
          Prod.ext (by simp only [q, et, ht]) (by simp only [q, ex, hx])⟩
    rw [← hq]
    refine CraneYetter.continuousOn_image_of_isCompact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) (by fun_prop) ?_
    refine ContinuousOn.congr (f := fun u : ℝ × ℝ × ℝ =>
      Circle.exp (2 * π * (d * K u.1 u.2.1 u.2.2))) ?_ fun u hu => hF u.1 hu.1.1 _ _
    exact (by fun_prop : Continuous _).continuousOn
  refine ⟨F, hcont, fun z hz => ?_, fun a b => ?_⟩
  · obtain ⟨t, ht⟩ := hpolar z
    have hr : ‖z‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hz⟩
    have hzF : ∀ x, F (z, Circle.exp (2 * π * x)) =
        Circle.exp (2 * π * (d * K ‖z‖ t x)) := fun x => by
      conv_lhs => rw [← ht]
      exact hF _ hr.1 t x
    have hinj : Injective fun b => F (z, b) := fun b b' e => by
      obtain ⟨x, rfl⟩ := exists_exp_turns b
      obtain ⟨y, rfl⟩ := exists_exp_turns b'
      simp only [hzF] at e
      obtain ⟨k, hk⟩ := exists_int_of_exp_turns_eq e
      have hy := (hKx ‖z‖ t).int_mul (d * k) y
      simp only [mul_one] at hy
      push_cast at hy
      obtain rfl : x = y + d * k := (hKm _ hr t).injective
        (by linear_combination (d : ℝ) * hk - hy - (K ‖z‖ t x - K ‖z‖ t y) * hsq)
      rw [mul_add, Circle.exp_add, ← Int.cast_mul, exp_turns_intCast, mul_one]
    refine ⟨hinj, surjective_of_injective_circle ?_ hinj⟩
    exact hcont.comp_continuous (continuous_const.prodMk continuous_id) fun b => ⟨hz, trivial⟩
  · obtain ⟨t, rfl⟩ := exists_exp_turns a
    obtain ⟨x, rfl⟩ := exists_exp_turns b
    have h := hF 1 zero_le_one t x
    rw [Complex.ofReal_one, one_mul] at h
    rw [h, show (d : ℝ) * K 1 t x = L (t, x) by
      simp only [K]; linear_combination L (t, x) * hsq]
    exact hLexp (t, x)

end Canon.ShadowRow

end
