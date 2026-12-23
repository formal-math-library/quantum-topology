import Canon.Lemmas.BraidGroup.LoopDegree
import Mathlib.Analysis.Complex.Convex

/-!
# The class of an exchange of the two base points does not depend on the arcs

In Bigelow's presentation of the fundamental group of the space of pairs of points of a disc
with punctures on the real axis, the generator `y` is the class of a loop of pairs along which
the two base points change places counterclockwise below the real axis.  This file proves that
all such pairs of arcs give one class, for any two points `d₁`, `d₂` of a disc with punctures on
the real axis and any loops of pairs `γ`, `γ'` along two pairs of arcs below the real axis that
the winding homomorphism sends to `t`:

* `BraidGroup.fromPath_pairPath_eq_of_im_neg`.

The lower half of the closed unit disc (`BraidGroup.lowerUnitDisc`) is convex and holds no
puncture.  Along an exchange the difference of the two points has a continuous logarithm whose
ends differ by `πi`, because the winding homomorphism sends the class to `t`
(`BraidGroup.exists_log_sub_of_windingHom_eq_t`).  Two exchanges whose logarithms have
the same ends are joined by exchanges with the same ends
(`BraidGroup.exists_homotopy_lowerUnitDisc`, `BraidGroup.homotopic_of_lowerUnitDisc`): each pair
is moved along straight segments onto the small pair `-i/2 ± e^{iθ}/4`, where `θ` is the angle
of the difference, and the angles of the two exchanges are interpolated.  Both exchanges are
first run through `BraidGroup.thirdRamp`, so that they are at rest near their ends, and the move
is damped there by `BraidGroup.thirdBump`: this keeps the ends fixed.
-/

namespace BraidGroup

open unitInterval

/-- The lower half of the closed unit disc: the points of norm at most `1` with negative imaginary
part.  It is convex and holds no real number. -/
def lowerUnitDisc : Set ℂ := Metric.closedBall 0 1 ∩ {z | z.im < 0}

/-- The lower half of the closed unit disc is convex. -/
theorem convex_lowerUnitDisc : Convex ℝ lowerUnitDisc :=
  (convex_closedBall 0 1).inter (convex_halfSpace_im_lt 0)

/-- The map of the unit interval onto itself that is `0` on the first third, `1` on the last
third and affine in between. -/
noncomputable def thirdRamp (x : I) : I := Set.projIcc 0 1 zero_le_one (3 * (x : ℝ) - 1)

/-- The function on the unit interval that is `1` on the middle third, `0` at the two ends and
affine on the first and on the last third. -/
noncomputable def thirdBump (x : I) : I :=
  Set.projIcc 0 1 zero_le_one (min (3 * (x : ℝ)) (3 - 3 * (x : ℝ)))

/-- The ramp is continuous. -/
@[fun_prop]
theorem continuous_thirdRamp : Continuous thirdRamp :=
  continuous_projIcc.comp (by fun_prop)

/-- The bump is continuous. -/
@[fun_prop]
theorem continuous_thirdBump : Continuous thirdBump :=
  continuous_projIcc.comp (by fun_prop)

/-- The ramp as a real number: `3x - 1` clamped to the unit interval. -/
theorem coe_thirdRamp (x : I) : (thirdRamp x : ℝ) = max 0 (min 1 (3 * (x : ℝ) - 1)) := rfl

/-- The bump as a real number: the smaller of `3x` and `3 - 3x`, clamped to the unit interval. -/
theorem coe_thirdBump (x : I) :
    (thirdBump x : ℝ) = max 0 (min 1 (min (3 * (x : ℝ)) (3 - 3 * (x : ℝ)))) := rfl

/-- The ramp starts at `0`. -/
theorem thirdRamp_zero : thirdRamp 0 = 0 :=
  Subtype.ext (by rw [coe_thirdRamp]; norm_num)

/-- The ramp ends at `1`. -/
theorem thirdRamp_one : thirdRamp 1 = 1 :=
  Subtype.ext (by rw [coe_thirdRamp]; norm_num)

/-- The bump vanishes at `0`. -/
theorem thirdBump_zero : thirdBump 0 = 0 :=
  Subtype.ext (by rw [coe_thirdBump]; norm_num)

/-- The bump vanishes at `1`. -/
theorem thirdBump_one : thirdBump 1 = 0 :=
  Subtype.ext (by rw [coe_thirdBump]; norm_num)

/-- Where the ramp is neither `0` nor `1`, the bump is `1`. -/
theorem thirdBump_eq_one {x : I} (h0 : thirdRamp x ≠ 0) (h1 : thirdRamp x ≠ 1) :
    thirdBump x = 1 := by
  have hx1 : 1 < 3 * (x : ℝ) := by
    by_contra hc
    exact h0 (Subtype.ext (by
      rw [coe_thirdRamp]
      exact max_eq_left ((min_le_right _ _).trans (by linarith [not_lt.1 hc]))))
  have hx2 : 3 * (x : ℝ) < 2 := by
    by_contra hc
    exact h1 (Subtype.ext (by
      rw [coe_thirdRamp, min_eq_left (by linarith [not_lt.1 hc]), max_eq_right zero_le_one]
      rfl))
  refine Subtype.ext ?_
  rw [coe_thirdBump, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
  rfl

/-- A positive combination of `exp ℓ` and of the unit vector in its direction is not zero. -/
theorem smul_exp_add_smul_exp_im_ne_zero {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (ℓ : ℂ) :
    (1 - u) • Complex.exp ℓ + (u / 2) • Complex.exp ((ℓ.im : ℂ) * Complex.I) ≠ 0 := by
  have h1 : Complex.exp ℓ = Real.exp ℓ.re • Complex.exp ((ℓ.im : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im ℓ, Complex.exp_add, ← Complex.ofReal_exp]
    rw [Complex.real_smul]
  rw [h1, smul_smul, ← add_smul]
  refine smul_ne_zero (ne_of_gt ?_) (Complex.exp_ne_zero _)
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · rw [← h0]
    simpa using Real.exp_pos ℓ.re
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) (Real.exp_pos _).le)
      (by positivity)

/-- Two exchanges of two points inside the lower half of the closed unit disc, with the same
ends and with logarithms of the difference of the two points that have the same ends, are joined
by a family of such exchanges with fixed ends, once both are run through `thirdRamp`. -/
theorem exists_homotopy_lowerUnitDisc (a b a' b' L L' : C(I, ℂ))
    (ha : ∀ s, a s ∈ lowerUnitDisc) (hb : ∀ s, b s ∈ lowerUnitDisc)
    (ha' : ∀ s, a' s ∈ lowerUnitDisc) (hb' : ∀ s, b' s ∈ lowerUnitDisc)
    (hL : ∀ s, Complex.exp (L s) = a s - b s) (hL' : ∀ s, Complex.exp (L' s) = a' s - b' s)
    (h0 : a 0 = a' 0 ∧ b 0 = b' 0 ∧ L 0 = L' 0)
    (h1 : a 1 = a' 1 ∧ b 1 = b' 1 ∧ L 1 = L' 1) :
    ∃ F G : C(I × I, ℂ),
      (∀ x, F x ∈ lowerUnitDisc ∧ G x ∈ lowerUnitDisc ∧ F x ≠ G x) ∧
      (∀ s, F (0, s) = a (thirdRamp s) ∧ G (0, s) = b (thirdRamp s)) ∧
      (∀ s, F (1, s) = a' (thirdRamp s) ∧ G (1, s) = b' (thirdRamp s)) ∧
      (∀ t, F (t, 0) = a 0 ∧ G (t, 0) = b 0) ∧ ∀ t, F (t, 1) = a 1 ∧ G (t, 1) = b 1 := by
  let E : I × I → ℂ := fun x => Complex.exp (((1 - (thirdRamp x.1 : ℝ)) *
    (L (thirdRamp x.2)).im + (thirdRamp x.1 : ℝ) * (L' (thirdRamp x.2)).im : ℝ) * Complex.I)
  let u : I × I → ℝ := fun x => (thirdBump x.2 : ℝ) * (thirdBump x.1 : ℝ)
  have hE : Continuous E := by fun_prop
  have hu : Continuous u := by fun_prop
  have hEn : ∀ x, ‖E x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I _
  have hu01 : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg (thirdBump x.2).2.1 (thirdBump x.1).2.1,
      mul_le_one₀ (thirdBump x.2).2.2 (thirdBump x.1).2.1 (thirdBump x.1).2.2⟩
  have hsafe : ∀ (x : I × I) (e : ℝ), |e| ≤ 1 / 4 →
      -(Complex.I / 2) + e • E x ∈ lowerUnitDisc := by
    intro x e he
    have him : |(E x).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (hEn x).le
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖-(Complex.I / 2) + e • E x‖
          ≤ ‖-(Complex.I / 2)‖ + ‖e • E x‖ := norm_add_le _ _
        _ = 1 / 2 + |e| := by
          rw [norm_neg, norm_div, Complex.norm_I, norm_smul, hEn x, Real.norm_eq_abs, mul_one]
          norm_num
        _ ≤ 1 := by linarith
    · have h2 : (-(Complex.I / 2) + e • E x).im = -(1 / 2) + e * (E x).im := by
        simp [Complex.real_smul]
      have h3 : e * (E x).im ≤ 1 / 4 * 1 :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul he him (abs_nonneg _) (by norm_num))
      change (-(Complex.I / 2) + e • E x).im < 0
      rw [h2]
      linarith
  have hne : ∀ x : I × I, (1 - u x) • ((1 - (thirdRamp x.1 : ℝ)) •
      Complex.exp (L (thirdRamp x.2)) +
      (thirdRamp x.1 : ℝ) • Complex.exp (L' (thirdRamp x.2))) + (u x / 2) • E x ≠ 0 := by
    intro x
    by_cases hr0 : thirdRamp x.1 = 0
    · have hEx : E x = Complex.exp (((L (thirdRamp x.2)).im : ℂ) * Complex.I) := by
        simp [E, hr0]
      rw [hEx, hr0]
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact smul_exp_add_smul_exp_im_ne_zero (hu01 x) _
    by_cases hr1 : thirdRamp x.1 = 1
    · have hEx : E x = Complex.exp (((L' (thirdRamp x.2)).im : ℂ) * Complex.I) := by
        simp [E, hr1]
      rw [hEx, hr1]
      simp only [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
      exact smul_exp_add_smul_exp_im_ne_zero (hu01 x) _
    have hb1 : thirdBump x.1 = 1 := thirdBump_eq_one hr0 hr1
    by_cases hs0 : thirdRamp x.2 = 0
    · have hEx : E x = Complex.exp (((L 0).im : ℂ) * Complex.I) := by
        have h2 : (1 - (thirdRamp x.1 : ℝ)) * (L 0).im + (thirdRamp x.1 : ℝ) * (L 0).im =
            (L 0).im := by ring
        simp only [E, hs0, ← h0.2.2, h2]
      rw [hEx, hs0, ← h0.2.2, ← add_smul, sub_add_cancel, one_smul]
      exact smul_exp_add_smul_exp_im_ne_zero (hu01 x) _
    by_cases hs1 : thirdRamp x.2 = 1
    · have hEx : E x = Complex.exp (((L 1).im : ℂ) * Complex.I) := by
        have h2 : (1 - (thirdRamp x.1 : ℝ)) * (L 1).im + (thirdRamp x.1 : ℝ) * (L 1).im =
            (L 1).im := by ring
        simp only [E, hs1, ← h1.2.2, h2]
      rw [hEx, hs1, ← h1.2.2, ← add_smul, sub_add_cancel, one_smul]
      exact smul_exp_add_smul_exp_im_ne_zero (hu01 x) _
    have hb2 : thirdBump x.2 = 1 := thirdBump_eq_one hs0 hs1
    have hu1 : u x = 1 := by simp [u, hb1, hb2]
    rw [hu1, sub_self, zero_smul, zero_add]
    exact smul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  refine ⟨⟨fun x => (1 - u x) • ((1 - (thirdRamp x.1 : ℝ)) • a (thirdRamp x.2) +
      (thirdRamp x.1 : ℝ) • a' (thirdRamp x.2)) +
      u x • (-(Complex.I / 2) + (1 / 4 : ℝ) • E x), by fun_prop⟩,
    ⟨fun x => (1 - u x) • ((1 - (thirdRamp x.1 : ℝ)) • b (thirdRamp x.2) +
      (thirdRamp x.1 : ℝ) • b' (thirdRamp x.2)) +
      u x • (-(Complex.I / 2) + (-(1 / 4) : ℝ) • E x), by fun_prop⟩,
    fun x => ⟨?_, ?_, ?_⟩, fun s => ?_, fun s => ?_, fun t => ?_, fun t => ?_⟩
  · exact convex_lowerUnitDisc (convex_lowerUnitDisc (ha _) (ha' _)
      (sub_nonneg.2 (thirdRamp x.1).2.2) (thirdRamp x.1).2.1 (sub_add_cancel _ _))
      (hsafe x _ (by norm_num))
      (sub_nonneg.2 (hu01 x).2) (hu01 x).1 (sub_add_cancel _ _)
  · exact convex_lowerUnitDisc (convex_lowerUnitDisc (hb _) (hb' _)
      (sub_nonneg.2 (thirdRamp x.1).2.2) (thirdRamp x.1).2.1 (sub_add_cancel _ _))
      (hsafe x _ (by norm_num))
      (sub_nonneg.2 (hu01 x).2) (hu01 x).1 (sub_add_cancel _ _)
  · refine sub_ne_zero.1 ?_
    have h2 := hne x
    rw [hL, hL'] at h2
    convert h2 using 1
    simp only [ContinuousMap.coe_mk]
    module
  · simp [u, thirdRamp_zero, thirdBump_zero]
  · simp [u, thirdRamp_one, thirdBump_one]
  · simp only [ContinuousMap.coe_mk, u, thirdRamp_zero, thirdBump_zero, Set.Icc.coe_zero, zero_mul,
      sub_zero, one_smul, zero_smul, add_zero, ← h0.1, ← h0.2.1, ← add_smul, sub_add_cancel,
      and_self]
  · simp only [ContinuousMap.coe_mk, u, thirdRamp_one, thirdBump_one, Set.Icc.coe_zero, zero_mul,
      sub_zero, one_smul, zero_smul, add_zero, ← h1.1, ← h1.2.1, ← add_smul, sub_add_cancel,
      and_self]

/-- Two paths of pairs of points of a disc whose punctures lie in the closed upper half plane
are homotopic as soon as both run below the real axis, have the same ends as paths of ordered
pairs, and have logarithms of the difference of the two points with the same ends. -/
theorem homotopic_of_lowerUnitDisc {P : Finset ℂ} (hP : ∀ p ∈ P, 0 ≤ p.im)
    {c c' : UnorderedConfigTwo (puncturedDisc P)} (γ γ' : Path c c')
    (x y x' y' : C(I, puncturedDisc P)) (h : ∀ s, x s ≠ y s) (h' : ∀ s, x' s ≠ y' s)
    (hγ : ∀ s, γ s = pairPath x y h s) (hγ' : ∀ s, γ' s = pairPath x' y' h' s)
    (him : ∀ s, (x s : ℂ).im < 0 ∧ (y s : ℂ).im < 0)
    (him' : ∀ s, (x' s : ℂ).im < 0 ∧ (y' s : ℂ).im < 0) (L L' : C(I, ℂ))
    (hL : ∀ s, Complex.exp (L s) = (x s : ℂ) - y s)
    (hL' : ∀ s, Complex.exp (L' s) = (x' s : ℂ) - y' s)
    (h0 : x 0 = x' 0 ∧ y 0 = y' 0 ∧ L 0 = L' 0)
    (h1 : x 1 = x' 1 ∧ y 1 = y' 1 ∧ L 1 = L' 1) :
    γ.Homotopic γ' := by
  have hmem : ∀ z ∈ lowerUnitDisc, z ∈ puncturedDisc P := fun z hz =>
    ⟨hz.1, fun hzP => (hP z hzP).not_gt hz.2⟩
  have hlow : ∀ (z : puncturedDisc P), (z : ℂ).im < 0 → (z : ℂ) ∈ lowerUnitDisc :=
    fun z hz => ⟨z.2.1, hz⟩
  have hmk : ∀ (p q p' q' : puncturedDisc P) (hpq : p ≠ q) (hpq' : p' ≠ q'),
      (p : ℂ) = p' → (q : ℂ) = q' →
      UnorderedConfigTwo.mk p q hpq = UnorderedConfigTwo.mk p' q' hpq' := by
    intro p q p' q' hpq hpq' hp hq
    obtain rfl := Subtype.ext hp
    obtain rfl := Subtype.ext hq
    rfl
  obtain ⟨F, G, hFG, hz, ho, hs0, hs1⟩ := exists_homotopy_lowerUnitDisc
    ⟨fun s => (x s : ℂ), by fun_prop⟩ ⟨fun s => (y s : ℂ), by fun_prop⟩
    ⟨fun s => (x' s : ℂ), by fun_prop⟩ ⟨fun s => (y' s : ℂ), by fun_prop⟩ L L'
    (fun s => hlow _ (him s).1) (fun s => hlow _ (him s).2) (fun s => hlow _ (him' s).1)
    (fun s => hlow _ (him' s).2) hL hL'
    ⟨congrArg Subtype.val h0.1, congrArg Subtype.val h0.2.1, h0.2.2⟩
    ⟨congrArg Subtype.val h1.1, congrArg Subtype.val h1.2.1, h1.2.2⟩
  have H : (γ.reparam thirdRamp continuous_thirdRamp thirdRamp_zero thirdRamp_one).Homotopy
      (γ'.reparam thirdRamp continuous_thirdRamp thirdRamp_zero thirdRamp_one) :=
    { toFun := fun z => UnorderedConfigTwo.mk ⟨F z, hmem _ (hFG z).1⟩
        ⟨G z, hmem _ (hFG z).2.1⟩ fun hh => (hFG z).2.2 (congrArg Subtype.val hh)
      continuous_toFun := continuous_quot_mk.comp
        (((F.continuous.subtype_mk _).prodMk (G.continuous.subtype_mk _)).subtype_mk _)
      map_zero_left := fun s => (hmk _ _ _ _ _ _ (hz s).1 (hz s).2).trans (hγ _).symm
      map_one_left := fun s => (hmk _ _ _ _ _ _ (ho s).1 (ho s).2).trans (hγ' _).symm
      prop' := fun t s hs => by
        rcases hs with rfl | hs
        · refine (hmk _ _ _ _ _ _ ((hs0 t).1.trans ?_) ((hs0 t).2.trans ?_)).trans (hγ _).symm
          · change (x 0 : ℂ) = x (thirdRamp 0)
            rw [thirdRamp_zero]
          · change (y 0 : ℂ) = y (thirdRamp 0)
            rw [thirdRamp_zero]
        · rw [Set.mem_singleton_iff] at hs
          subst hs
          refine (hmk _ _ _ _ _ _ ((hs1 t).1.trans ?_) ((hs1 t).2.trans ?_)).trans (hγ _).symm
          · change (x 1 : ℂ) = x (thirdRamp 1)
            rw [thirdRamp_one]
          · change (y 1 : ℂ) = y (thirdRamp 1)
            rw [thirdRamp_one] }
  exact (Path.Homotopic.trans
    ⟨Path.Homotopy.reparam γ _ continuous_thirdRamp thirdRamp_zero thirdRamp_one⟩ ⟨H⟩).trans
    ⟨(Path.Homotopy.reparam γ' _ continuous_thirdRamp thirdRamp_zero thirdRamp_one).symm⟩

/-- Along arcs that exchange two points of a punctured disc, the difference of the two points
has a continuous logarithm whose ends differ by `πi` as soon as the winding homomorphism sends
the class of the loop of pairs to `t`: the points make half a turn about each other. -/
theorem exists_log_sub_of_windingHom_eq_t (P : Finset ℂ) (d₁ d₂ : puncturedDisc P)
    (τ₁ : Path d₁ d₂) (τ₂ : Path d₂ d₁) (h : ∀ s, τ₁ s ≠ τ₂ s)
    (c₀ : UnorderedConfigTwo (puncturedDisc P)) (γ : Path c₀ c₀)
    (hγ : ∀ s, γ s = pairPath τ₁.toContinuousMap τ₂.toContinuousMap h s)
    (hφ : windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      LKMonomial.t) :
    ∃ L : C(I, ℂ), (∀ s, Complex.exp (L s) = (τ₁ s : ℂ) - τ₂ s) ∧
      L 1 = L 0 + Real.pi * Complex.I := by
  obtain ⟨Λ, hΛ⟩ := exists_lift_of_continuous
    ⟨fun s => ⟨(τ₁ s : ℂ) - τ₂ s, sub_ne_zero.2 fun hh => h s (Subtype.ext hh)⟩,
      by fun_prop⟩
  have hΛ' : ∀ s, Complex.exp (Λ s) = (τ₁ s : ℂ) - τ₂ s := hΛ
  obtain ⟨k, hk⟩ :
      ∃ k : ℤ, Λ 1 = Λ 0 + Real.pi * Complex.I + k * (2 * Real.pi * Complex.I) := by
    refine Complex.exp_eq_exp_iff_exists_int.1 ?_
    rw [Complex.exp_add, Complex.exp_pi_mul_I, hΛ' 1, hΛ' 0, τ₁.source, τ₁.target,
      τ₂.source, τ₂.target]
    ring
  obtain ⟨U, hU⟩ :=
    exists_lift_of_continuous (γ.map (punctureProduct P).continuous).toContinuousMap
  have hU' : ∀ s, Complex.exp (U s) = ∏ p ∈ P, ((τ₁ s : ℂ) - p) * ((τ₂ s : ℂ) - p) := by
    intro s
    rw [hU s]
    change (punctureProduct P (γ s) : ℂ) = _
    rw [hγ s]
    rfl
  obtain ⟨a, ha⟩ : ∃ a : ℤ, U 1 = U 0 + a * (2 * Real.pi * Complex.I) := by
    refine Complex.exp_eq_exp_iff_exists_int.1 ?_
    rw [hU' 1, hU' 0, τ₁.source, τ₁.target, τ₂.source, τ₂.target]
    exact Finset.prod_congr rfl fun p _ => mul_comm _ _
  have hw := windingHom_eq_ofAdd_of_lifts P c₀ γ τ₁.toContinuousMap
    τ₂.toContinuousMap h hγ U ⟨fun s => 2 * Λ s, by fun_prop⟩ a (2 * k + 1) hU'
    (by rw [ha]; ring)
    (fun s => by
      change Complex.exp (2 * Λ s) = _
      rw [two_mul, Complex.exp_add, hΛ' s, sq]
      rfl)
    (by
      change 2 * Λ 1 = 2 * Λ 0 + _
      rw [hk]
      push_cast
      ring)
  have hk0 : k = 0 := by
    have h2 : (Multiplicative.ofAdd (a, 2 * k + 1) : LKMonomial) = LKMonomial.t :=
      hw.symm.trans hφ
    have h3 : 2 * k + 1 = 1 :=
      congrArg (fun m : LKMonomial => (Multiplicative.toAdd m).2) h2
    omega
  refine ⟨Λ, hΛ', ?_⟩
  rw [hk, hk0]
  simp

/-- **The class of an exchange below the real axis does not depend on the arcs.**  In a disc with
punctures on the real axis, let two pairs of arcs exchange the points `d₁` and `d₂` below the
real axis, and let the winding homomorphism send the classes of the two loops of pairs to `t`.
Then the two loops give the same class in the fundamental group of the space of pairs of points
of the punctured disc. -/
theorem fromPath_pairPath_eq_of_im_neg (P : Finset ℂ) (hP : ∀ p ∈ P, p.im = 0)
    (d₁ d₂ : puncturedDisc P) (τ₁ τ₁' : Path d₁ d₂) (τ₂ τ₂' : Path d₂ d₁)
    (h : ∀ s, τ₁ s ≠ τ₂ s) (h' : ∀ s, τ₁' s ≠ τ₂' s)
    (him : ∀ s, (τ₁ s : ℂ).im < 0 ∧ (τ₂ s : ℂ).im < 0)
    (him' : ∀ s, (τ₁' s : ℂ).im < 0 ∧ (τ₂' s : ℂ).im < 0)
    (c₀ : UnorderedConfigTwo (puncturedDisc P)) (γ γ' : Path c₀ c₀)
    (hγ : ∀ s, γ s = pairPath τ₁.toContinuousMap τ₂.toContinuousMap h s)
    (hγ' : ∀ s, γ' s = pairPath τ₁'.toContinuousMap τ₂'.toContinuousMap h' s)
    (hφ : windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      LKMonomial.t)
    (hφ' : windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) =
      LKMonomial.t) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') := by
  obtain ⟨L, hL, hL1⟩ := exists_log_sub_of_windingHom_eq_t P d₁ d₂ τ₁ τ₂ h c₀ γ hγ hφ
  obtain ⟨Λ, hΛ, hΛ1⟩ := exists_log_sub_of_windingHom_eq_t P d₁ d₂ τ₁' τ₂' h' c₀ γ' hγ' hφ'
  obtain ⟨j, hj⟩ : ∃ j : ℤ, Λ 0 = L 0 + j * (2 * Real.pi * Complex.I) := by
    refine Complex.exp_eq_exp_iff_exists_int.1 ?_
    rw [hΛ 0, hL 0, τ₁.source, τ₁'.source, τ₂.source, τ₂'.source]
  have hhom := homotopic_of_lowerUnitDisc (fun p hp => (hP p hp).ge) γ γ'
    τ₁.toContinuousMap τ₂.toContinuousMap τ₁'.toContinuousMap τ₂'.toContinuousMap h h'
    hγ hγ' him him' L
    ⟨fun s => Λ s - j * (2 * Real.pi * Complex.I), by fun_prop⟩ hL
    (fun s => by
      change Complex.exp (Λ s - j * (2 * Real.pi * Complex.I)) = _
      rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, hΛ s]
      rfl)
    ⟨τ₁.source.trans τ₁'.source.symm, τ₂.source.trans τ₂'.source.symm, by
      change L 0 = Λ 0 - j * (2 * Real.pi * Complex.I)
      rw [hj]
      ring⟩
    ⟨τ₁.target.trans τ₁'.target.symm, τ₂.target.trans τ₂'.target.symm, by
      change L 1 = Λ 1 - j * (2 * Real.pi * Complex.I)
      rw [hL1, hΛ1, hj]
      ring⟩
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hhom)

end BraidGroup
