/-
Vector fields of the two-torus whose zeros lie in a square.
-/
import Canon.Lemmas.EulerStructure.TorusWinding
import Mathlib.Analysis.Complex.Tietze

/-!
# Vector fields of the two-torus whose zeros lie in a square

Let `V` be a continuous vector field on the torus `ℝ² / ℤ²`, given by its coefficients in the
coordinate frame, and let all its zeros lie in the image of an open square of half-side `r < 1 / 2`
about a point `c` of the plane.  Then `V` can be changed inside this square into a field without
zeros (`SmoothEulerStructure.exists_continuous_ne_zero_of_ne_zero_on_frame`).

No index is computed.  The boundary of the square of half-side `1 / 2` about `c` is a fundamental
square of the torus, and along it the field runs through the commutator of the two coordinate
loops: the field, read as a map to the punctured complex plane, has a continuous logarithm along
the bottom side and along the left side, and the sum of the two is a continuous function on the
plane which is a logarithm of the field on the whole boundary, since opposite sides are the same
points of the torus.  The logarithm is pushed along the rays issued from `c` into the frame
between the two squares, by the lifting of homotopies through the exponential map, and extended to
the plane by Tietze's theorem; its exponential is a field without zeros on the closed fundamental
square which agrees with `V` on the frame, hence descends to the torus.
-/

open scoped Manifold Topology
open Set Manifold Manifold.FlatTorus

noncomputable section

namespace SmoothEulerStructure

/-- The point of the bottom side of the square of half-side `1 / 2` about `c` with parameter
`s`. -/
def squareBottom (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  c + !₂[s - 1 / 2, -(1 / 2)]

/-- The point of the left side of the square of half-side `1 / 2` about `c` with parameter
`t`. -/
def squareLeft (c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  c + !₂[-(1 / 2), t - 1 / 2]

/-- The first coordinate of the point `squareBottom c s` is `c 0 + (s - 1 / 2)`. -/
theorem squareBottom_apply_zero (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    squareBottom c s 0 = c 0 + (s - 1 / 2) := rfl

/-- The second coordinate of the point `squareBottom c s` is `c 1 - 1 / 2`. -/
theorem squareBottom_apply_one (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    squareBottom c s 1 = c 1 + -(1 / 2) := rfl

/-- The first coordinate of the point `squareLeft c t` is `c 0 - 1 / 2`. -/
theorem squareLeft_apply_zero (c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    squareLeft c t 0 = c 0 + -(1 / 2) := rfl

/-- The second coordinate of the point `squareLeft c t` is `c 1 + (t - 1 / 2)`. -/
theorem squareLeft_apply_one (c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    squareLeft c t 1 = c 1 + (t - 1 / 2) := rfl

/-- The point `squareBottom c s` of the bottom side of the square depends continuously on the
parameter `s`. -/
theorem continuous_squareBottom (c : EuclideanSpace ℝ (Fin 2)) : Continuous (squareBottom c) := by
  unfold squareBottom
  refine continuous_const.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  · exact continuous_id.sub continuous_const
  · exact continuous_const

/-- The point `squareLeft c t` of the left side of the square depends continuously on the parameter
`t`. -/
theorem continuous_squareLeft (c : EuclideanSpace ℝ (Fin 2)) : Continuous (squareLeft c) := by
  unfold squareLeft
  refine continuous_const.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  · exact continuous_const
  · exact continuous_id.sub continuous_const

/-- **A logarithm on the boundary of a fundamental square.**  Let `W` be a continuous function
on the plane, invariant under the translations by the two basis vectors, without zeros on the
boundary of the square of half-side `1 / 2` about `c`.  Then there is a continuous function on
the plane whose exponential is `W` on this boundary. -/
theorem exists_log_on_square_boundary {W : EuclideanSpace ℝ (Fin 2) → ℂ} (hW : Continuous W)
    (hper : ∀ (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2),
      W (x + EuclideanSpace.single j (1 : ℝ)) = W x)
    (c : EuclideanSpace ℝ (Fin 2))
    (h0 : ∀ x : EuclideanSpace ℝ (Fin 2), (∀ i, |x i - c i| ≤ 1 / 2) →
      (∃ i, |x i - c i| = 1 / 2) → W x ≠ 0) :
    ∃ G : C(EuclideanSpace ℝ (Fin 2), ℂ), ∀ x : EuclideanSpace ℝ (Fin 2),
      (∀ i, |x i - c i| ≤ 1 / 2) → (∃ i, |x i - c i| = 1 / 2) → Complex.exp (G x) = W x := by
  -- the clamp of the line to the unit interval
  have hcl : Continuous fun s : ℝ => max 0 (min 1 s) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hcl0 : ∀ s : ℝ, 0 ≤ max 0 (min 1 s) := fun s => le_max_left _ _
  have hcl1 : ∀ s : ℝ, max 0 (min 1 s) ≤ 1 := fun s => max_le zero_le_one (min_le_left _ _)
  have hclid : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → max 0 (min 1 s) = s := fun s h0 h1 => by
    rw [min_eq_right h1, max_eq_right h0]
  -- the two sides lie on the boundary
  have hA : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (∀ i, |squareBottom c s i - c i| ≤ 1 / 2) ∧
      ∃ i, |squareBottom c s i - c i| = 1 / 2 := fun s h0 h1 => by
    refine ⟨fun i => ?_, 1, ?_⟩
    · fin_cases i
      · show |squareBottom c s 0 - c 0| ≤ 1 / 2
        rw [squareBottom_apply_zero, add_sub_cancel_left, abs_le]
        constructor <;> linarith
      · show |squareBottom c s 1 - c 1| ≤ 1 / 2
        rw [squareBottom_apply_one, add_sub_cancel_left, abs_neg, abs_of_nonneg (by norm_num)]
    · rw [squareBottom_apply_one, add_sub_cancel_left, abs_neg, abs_of_nonneg (by norm_num)]
  have hB : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (∀ i, |squareLeft c t i - c i| ≤ 1 / 2) ∧
      ∃ i, |squareLeft c t i - c i| = 1 / 2 := fun t h0 h1 => by
    refine ⟨fun i => ?_, 0, ?_⟩
    · fin_cases i
      · show |squareLeft c t 0 - c 0| ≤ 1 / 2
        rw [squareLeft_apply_zero, add_sub_cancel_left, abs_neg, abs_of_nonneg (by norm_num)]
      · show |squareLeft c t 1 - c 1| ≤ 1 / 2
        rw [squareLeft_apply_one, add_sub_cancel_left, abs_le]
        constructor <;> linarith
    · rw [squareLeft_apply_zero, add_sub_cancel_left, abs_neg, abs_of_nonneg (by norm_num)]
  -- logarithms along the two sides
  obtain ⟨α, hα⟩ := exists_continuous_log (W := ℝ)
    ⟨fun s => ⟨W (squareBottom c (max 0 (min 1 s))),
      h0 _ (hA _ (hcl0 s) (hcl1 s)).1 (hA _ (hcl0 s) (hcl1 s)).2⟩,
      (hW.comp ((continuous_squareBottom c).comp hcl)).subtype_mk _⟩
  obtain ⟨β, hβ⟩ := exists_continuous_log (W := ℝ)
    ⟨fun t => ⟨W (squareLeft c (max 0 (min 1 t))),
      h0 _ (hB _ (hcl0 t) (hcl1 t)).1 (hB _ (hcl0 t) (hcl1 t)).2⟩,
      (hW.comp ((continuous_squareLeft c).comp hcl)).subtype_mk _⟩
  have hα' : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Complex.exp (α s) = W (squareBottom c s) := fun s h0 h1 => by
    have h := hα s
    simp only [ContinuousMap.coe_mk, hclid s h0 h1] at h
    exact h
  have hβ' : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Complex.exp (β t) = W (squareLeft c t) := fun t h0 h1 => by
    have h := hβ t
    simp only [ContinuousMap.coe_mk, hclid t h0 h1] at h
    exact h
  -- the corners are one point of the torus
  have c1 : squareBottom c 0 = squareLeft c 0 := by
    simp [squareBottom, squareLeft]
  have c2 : squareBottom c 1 = squareBottom c 0 + EuclideanSpace.single 0 (1 : ℝ) := by
    ext i
    fin_cases i
    · show squareBottom c 1 0 = squareBottom c 0 0 + (EuclideanSpace.single 0 (1 : ℝ)) 0
      rw [squareBottom_apply_zero, squareBottom_apply_zero]
      simp
      ring
    · show squareBottom c 1 1 = squareBottom c 0 1 + (EuclideanSpace.single 0 (1 : ℝ)) 1
      rw [squareBottom_apply_one, squareBottom_apply_one]
      simp
  have c3 : squareLeft c 1 = squareLeft c 0 + EuclideanSpace.single 1 (1 : ℝ) := by
    ext i
    fin_cases i
    · show squareLeft c 1 0 = squareLeft c 0 0 + (EuclideanSpace.single 1 (1 : ℝ)) 0
      rw [squareLeft_apply_zero, squareLeft_apply_zero]
      simp
    · show squareLeft c 1 1 = squareLeft c 0 1 + (EuclideanSpace.single 1 (1 : ℝ)) 1
      rw [squareLeft_apply_one, squareLeft_apply_one]
      simp
      ring
  have e1 : Complex.exp (α 0) = Complex.exp (β 0) := by
    rw [hα' 0 le_rfl zero_le_one, hβ' 0 le_rfl zero_le_one, c1]
  have e2 : Complex.exp (α 1) = Complex.exp (β 0) := by
    rw [hα' 1 zero_le_one le_rfl, c2, hper, ← hα' 0 le_rfl zero_le_one, e1]
  have e3 : Complex.exp (β 1) = Complex.exp (β 0) := by
    rw [hβ' 1 zero_le_one le_rfl, c3, hper, ← hβ' 0 le_rfl zero_le_one]
  have hne : Complex.exp (β 0) ≠ 0 := Complex.exp_ne_zero _
  have hx0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hx1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  refine ⟨⟨fun x => α (x 0 - c 0 + 1 / 2) + β (x 1 - c 1 + 1 / 2) - β 0,
    ((α.continuous.comp ((hx0.sub continuous_const).add continuous_const)).add
      (β.continuous.comp ((hx1.sub continuous_const).add continuous_const))).sub
        continuous_const⟩, fun x hx hb => ?_⟩
  have b0 := abs_le.1 (hx 0)
  have b1 := abs_le.1 (hx 1)
  have hs0 : 0 ≤ x 0 - c 0 + 1 / 2 := by linarith
  have hs1 : x 0 - c 0 + 1 / 2 ≤ 1 := by linarith
  have ht0 : 0 ≤ x 1 - c 1 + 1 / 2 := by linarith
  have ht1 : x 1 - c 1 + 1 / 2 ≤ 1 := by linarith
  show Complex.exp (α (x 0 - c 0 + 1 / 2) + β (x 1 - c 1 + 1 / 2) - β 0) = W x
  rw [Complex.exp_sub, Complex.exp_add]
  obtain ⟨i, hi⟩ := hb
  fin_cases i
  · -- on the left or on the right side
    have hi' : |x 0 - c 0| = 1 / 2 := hi
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 hi' with h | h
    · -- right side
      have hs : x 0 - c 0 + 1 / 2 = 1 := by linarith
      have hx' : x = squareLeft c (x 1 - c 1 + 1 / 2) + EuclideanSpace.single 0 (1 : ℝ) := by
        ext i
        fin_cases i
        · show x 0 = squareLeft c _ 0 + (EuclideanSpace.single 0 (1 : ℝ)) 0
          rw [squareLeft_apply_zero]
          simp
          linarith
        · show x 1 = squareLeft c _ 1 + (EuclideanSpace.single 0 (1 : ℝ)) 1
          rw [squareLeft_apply_one]
          simp
      rw [hs, e2, mul_div_cancel_left₀ _ hne, hβ' _ ht0 ht1]
      conv_rhs => rw [hx', hper]
    · -- left side
      have hs : x 0 - c 0 + 1 / 2 = 0 := by linarith
      have hx' : x = squareLeft c (x 1 - c 1 + 1 / 2) := by
        ext i
        fin_cases i
        · show x 0 = squareLeft c _ 0
          rw [squareLeft_apply_zero]
          linarith
        · show x 1 = squareLeft c _ 1
          rw [squareLeft_apply_one]
          ring
      rw [hs, e1, mul_div_cancel_left₀ _ hne, hβ' _ ht0 ht1]
      conv_rhs => rw [hx']
  · -- on the bottom or on the top side
    have hi' : |x 1 - c 1| = 1 / 2 := hi
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 hi' with h | h
    · -- top side
      have ht : x 1 - c 1 + 1 / 2 = 1 := by linarith
      have hx' : x = squareBottom c (x 0 - c 0 + 1 / 2) + EuclideanSpace.single 1 (1 : ℝ) := by
        ext i
        fin_cases i
        · show x 0 = squareBottom c _ 0 + (EuclideanSpace.single 1 (1 : ℝ)) 0
          rw [squareBottom_apply_zero]
          simp
        · show x 1 = squareBottom c _ 1 + (EuclideanSpace.single 1 (1 : ℝ)) 1
          rw [squareBottom_apply_one]
          simp
          linarith
      rw [ht, e3, mul_div_cancel_right₀ _ hne, hα' _ hs0 hs1]
      conv_rhs => rw [hx', hper]
    · -- bottom side
      have ht : x 1 - c 1 + 1 / 2 = 0 := by linarith
      have hx' : x = squareBottom c (x 0 - c 0 + 1 / 2) := by
        ext i
        fin_cases i
        · show x 0 = squareBottom c _ 0
          rw [squareBottom_apply_zero]
          ring
        · show x 1 = squareBottom c _ 1
          rw [squareBottom_apply_one]
          linarith
      rw [ht, mul_div_cancel_right₀ _ hne, hα' _ hs0 hs1]
      conv_rhs => rw [hx']

/-- **A logarithm on the frame between two squares.**  Let `W` be a continuous function on the
plane without zeros on the frame between the squares of half-sides `r` and `1 / 2` about `c`,
and let `G` be a continuous function whose exponential is `W` on the boundary of the larger
square.  Then `W` has a continuous logarithm on the frame: the logarithm `G` is pushed along
the rays issued from `c`, by the lifting of homotopies through the exponential map. -/
theorem exists_log_on_frame {W : EuclideanSpace ℝ (Fin 2) → ℂ} (hW : Continuous W)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2)
    (h0 : ∀ x : EuclideanSpace ℝ (Fin 2), (∀ i, |x i - c i| ≤ 1 / 2) →
      (∃ i, r ≤ |x i - c i|) → W x ≠ 0)
    (G : C(EuclideanSpace ℝ (Fin 2), ℂ))
    (hG : ∀ x : EuclideanSpace ℝ (Fin 2), (∀ i, |x i - c i| ≤ 1 / 2) →
      (∃ i, |x i - c i| = 1 / 2) → Complex.exp (G x) = W x) :
    ∃ Λ : C({x : EuclideanSpace ℝ (Fin 2) // (∀ i, |x i - c i| ≤ 1 / 2) ∧
        ∃ i, r ≤ |x i - c i|}, ℂ), ∀ x, Complex.exp (Λ x) = W x := by
  have cov := Complex.isCoveringMap_exp
  have hx0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hx1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  -- the distance to `c`, for the norm of the maximum
  let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => max |x 0 - c 0| |x 1 - c 1|
  have hρc : Continuous ρ :=
    ((hx0.sub continuous_const).abs).max ((hx1.sub continuous_const).abs)
  have hρi : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), |x i - c i| ≤ ρ x := fun x i => by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hρe : ∀ x : EuclideanSpace ℝ (Fin 2), ∃ i : Fin 2, |x i - c i| = ρ x := fun x => by
    rcases max_choice |x 0 - c 0| |x 1 - c 1| with h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
  have hρ1 : ∀ x : {x : EuclideanSpace ℝ (Fin 2) // (∀ i, |x i - c i| ≤ 1 / 2) ∧
      ∃ i, r ≤ |x i - c i|}, r ≤ ρ x.1 := fun x => by
    obtain ⟨i, hi⟩ := x.2.2
    exact hi.trans (hρi x.1 i)
  have hρ2 : ∀ x : {x : EuclideanSpace ℝ (Fin 2) // (∀ i, |x i - c i| ≤ 1 / 2) ∧
      ∃ i, r ≤ |x i - c i|}, ρ x.1 ≤ 1 / 2 := fun x => max_le (x.2.1 0) (x.2.1 1)
  -- the scale of the homotopy along the rays
  let μ : unitInterval × {x : EuclideanSpace ℝ (Fin 2) // (∀ i, |x i - c i| ≤ 1 / 2) ∧
      ∃ i, r ≤ |x i - c i|} → ℝ := fun p => (p.1 : ℝ) + (1 - (p.1 : ℝ)) / (2 * ρ p.2.1)
  have hτ : Continuous fun p : unitInterval × {x : EuclideanSpace ℝ (Fin 2) //
      (∀ i, |x i - c i| ≤ 1 / 2) ∧ ∃ i, r ≤ |x i - c i|} => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hμc : Continuous μ := by
    refine hτ.add (Continuous.div (continuous_const.sub hτ)
      (continuous_const.mul (hρc.comp (continuous_subtype_val.comp continuous_snd)))
      fun p => ?_)
    exact (mul_pos two_pos (lt_of_lt_of_le hr (hρ1 p.2))).ne'
  have hμρ : ∀ p, μ p * ρ p.2.1 = (p.1 : ℝ) * ρ p.2.1 + (1 - (p.1 : ℝ)) / 2 := fun p => by
    have hpos : 0 < ρ p.2.1 := lt_of_lt_of_le hr (hρ1 p.2)
    show ((p.1 : ℝ) + (1 - (p.1 : ℝ)) / (2 * ρ p.2.1)) * ρ p.2.1 = _
    field_simp
  have hμ0 : ∀ p, 0 ≤ μ p := fun p => by
    have hpos : 0 < ρ p.2.1 := lt_of_lt_of_le hr (hρ1 p.2)
    exact add_nonneg p.1.2.1 (div_nonneg (sub_nonneg.2 p.1.2.2) (by positivity))
  let z : unitInterval × {x : EuclideanSpace ℝ (Fin 2) // (∀ i, |x i - c i| ≤ 1 / 2) ∧
      ∃ i, r ≤ |x i - c i|} → EuclideanSpace ℝ (Fin 2) := fun p => c + μ p • (p.2.1 - c)
  have hzc : Continuous z :=
    continuous_const.add (hμc.smul ((continuous_subtype_val.comp continuous_snd).sub
      continuous_const))
  have hzi : ∀ p i, |z p i - c i| = μ p * |p.2.1 i - c i| := fun p i => by
    have h1 : z p i - c i = μ p * (p.2.1 i - c i) := by
      show (c + μ p • (p.2.1 - c)) i - c i = _
      simp
    rw [h1, abs_mul, abs_of_nonneg (hμ0 p)]
  have hz1 : ∀ p i, |z p i - c i| ≤ 1 / 2 := fun p i => by
    rw [hzi]
    have h1 := mul_le_mul_of_nonneg_left (hρi p.2.1 i) (hμ0 p)
    rw [hμρ] at h1
    have h2 := hρ2 p.2
    have h3 := p.1.2.1
    have h4 := p.1.2.2
    nlinarith
  have hz2 : ∀ p, ∃ i, r ≤ |z p i - c i| := fun p => by
    obtain ⟨i, hi⟩ := hρe p.2.1
    refine ⟨i, ?_⟩
    rw [hzi, hi, hμρ]
    have h2 := hρ1 p.2
    have h3 := p.1.2.1
    have h4 := p.1.2.2
    nlinarith
  let H : C(unitInterval × {x : EuclideanSpace ℝ (Fin 2) // (∀ i, |x i - c i| ≤ 1 / 2) ∧
      ∃ i, r ≤ |x i - c i|}, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨W (z p), h0 _ (hz1 p) (hz2 p)⟩, (hW.comp hzc).subtype_mk _⟩
  let f0 : C({x : EuclideanSpace ℝ (Fin 2) // (∀ i, |x i - c i| ≤ 1 / 2) ∧
      ∃ i, r ≤ |x i - c i|}, ℂ) :=
    ⟨fun x => G (z (0, x)), G.continuous.comp (hzc.comp (continuous_const.prodMk continuous_id))⟩
  have H0 : ∀ x, H (0, x) = (⟨_, Complex.exp_ne_zero (f0 x)⟩ : {z : ℂ // z ≠ 0}) := by
    intro x
    apply Subtype.ext
    show W (z (0, x)) = Complex.exp (G (z (0, x)))
    refine (hG _ (hz1 (0, x)) ?_).symm
    obtain ⟨i, hi⟩ := hρe x.1
    refine ⟨i, ?_⟩
    rw [hzi, hi, hμρ]
    simp
  refine ⟨⟨fun x => cov.liftHomotopy H f0 H0 (1, x),
    (cov.liftHomotopy H f0 H0).continuous.comp (by fun_prop)⟩, fun x => ?_⟩
  have h := congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H f0 H0) (1, x))
  have h1 : (H (1, x) : ℂ) = W x := by
    show W (z (1, x)) = W x
    congr 1
    show c + ((((1 : unitInterval) : ℝ)) + (1 - ((1 : unitInterval) : ℝ)) / (2 * ρ x.1)) •
      (x.1 - c) = x.1
    simp
  exact h.trans h1

/-- The coordinates of the lift of a point of the torus lie between `0` and `1`. -/
theorem lift_apply_mem_Ico {d : ℕ} (q : Manifold.FlatTorus d) (i : Fin d) :
    lift q i ∈ Ico (0 : ℝ) 1 := by
  have h := (AddCircle.equivIco (1 : ℝ) 0 (q i)).2
  have h2 : ((AddCircle.equivIco (1 : ℝ) 0 (q i) : ℝ)) < 1 := by
    have h3 := h.2
    linarith
  exact ⟨h.1, h2⟩

/-- **A field on the torus with zeros in a square.**  Let `V` be a continuous vector field on
the torus `ℝ² / ℤ²`, given by its coefficients in the coordinate frame, without zeros on the
image of the frame between the squares of half-sides `r` and `1 / 2` about a point `c` of the
plane.  Then there is a continuous field without zeros which agrees with `V` on the image of the
frame: the field `V` is changed only inside the smaller square. -/
theorem exists_continuous_ne_zero_of_ne_zero_on_frame
    {V : Manifold.FlatTorus 2 → EuclideanSpace ℝ (Fin 2)} (hV : Continuous V)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2)
    (h0 : ∀ x : EuclideanSpace ℝ (Fin 2), (∀ i, |x i - c i| ≤ 1 / 2) →
      (∃ i, r ≤ |x i - c i|) → V (proj x) ≠ 0) :
    ∃ U : Manifold.FlatTorus 2 → EuclideanSpace ℝ (Fin 2), Continuous U ∧ (∀ q, U q ≠ 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), (∀ i, |x i - c i| ≤ 1 / 2) →
        (∃ i, r ≤ |x i - c i|) → U (proj x) = V (proj x) := by
  -- the field as a periodic function to the complex plane
  have hW : Continuous fun x : EuclideanSpace ℝ (Fin 2) => planeComplex (V (proj x)) :=
    continuous_planeComplex.comp (hV.comp continuous_proj)
  have hper : ∀ (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2),
      planeComplex (V (proj (x + EuclideanSpace.single j (1 : ℝ)))) =
        planeComplex (V (proj x)) := fun x j => by
    rw [proj_add_single_one]
  have hW0 : ∀ x : EuclideanSpace ℝ (Fin 2), (∀ i, |x i - c i| ≤ 1 / 2) →
      (∃ i, r ≤ |x i - c i|) → planeComplex (V (proj x)) ≠ 0 := fun x h1 h2 =>
    planeComplex_ne_zero (h0 x h1 h2)
  obtain ⟨G, hG⟩ := exists_log_on_square_boundary hW hper c fun x h1 h2 => by
    obtain ⟨i, hi⟩ := h2
    exact hW0 x h1 ⟨i, by rw [hi]; exact hr2⟩
  obtain ⟨Λ, hΛ⟩ := exists_log_on_frame hW c hr hr2 hW0 G hG
  -- the logarithm on the frame is extended to the plane
  have hci : ∀ i : Fin 2, Continuous fun x : EuclideanSpace ℝ (Fin 2) => |x i - c i| := fun i =>
    (((EuclideanSpace.proj i).continuous).sub continuous_const).abs
  have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 2) | (∀ i, |x i - c i| ≤ 1 / 2) ∧
      ∃ i, r ≤ |x i - c i|} := by
    have e : {x : EuclideanSpace ℝ (Fin 2) | (∀ i, |x i - c i| ≤ 1 / 2) ∧
        ∃ i, r ≤ |x i - c i|} = (⋂ i, {x | |x i - c i| ≤ 1 / 2}) ∩ ⋃ i, {x | r ≤ |x i - c i|} := by
      ext x
      simp
    rw [e]
    exact (isClosed_iInter fun i => isClosed_le (hci i) continuous_const).inter
      (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (hci i))
  obtain ⟨Λ', hΛ'⟩ := Λ.exists_restrict_eq hcl
  have hΛ'' : ∀ x : EuclideanSpace ℝ (Fin 2), (∀ i, |x i - c i| ≤ 1 / 2) →
      (∃ i, r ≤ |x i - c i|) → Complex.exp (Λ' x) = planeComplex (V (proj x)) := fun x h1 h2 => by
    have h3 : Λ' x = Λ ⟨x, h1, h2⟩ := congrArg (fun f : C(_, ℂ) => f ⟨x, h1, h2⟩) hΛ'
    rw [h3]
    exact hΛ ⟨x, h1, h2⟩
  -- two points of the closed fundamental square over one point of the torus have one value
  have key : ∀ x x' : EuclideanSpace ℝ (Fin 2), (∀ i, |x i - c i| ≤ 1 / 2) →
      (∀ i, |x' i - c i| ≤ 1 / 2) → proj x = proj x' →
      Complex.exp (Λ' x) = Complex.exp (Λ' x') := by
    intro x x' hx hx' hp
    by_cases hxx : x = x'
    · rw [hxx]
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ x' i := by
        by_contra hall
        push Not at hall
        exact hxx (by ext i; exact hall i)
      obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 hp i
      have hn0 : n ≠ 0 := fun h => hi (by
        rw [h, Int.cast_zero] at hn
        linarith)
      have hn1 : (1 : ℝ) ≤ |x' i - x i| := by
        rw [hn]
        have h1 : ((1 : ℤ) : ℝ) ≤ ((|n| : ℤ) : ℝ) := Int.cast_le.2 (Int.one_le_abs hn0)
        rw [Int.cast_abs, Int.cast_one] at h1
        exact h1
      have a := abs_le.1 (hx i)
      have a' := abs_le.1 (hx' i)
      have e : |x i - c i| = 1 / 2 ∧ |x' i - c i| = 1 / 2 := by
        rcases le_abs.1 hn1 with h | h
        · constructor
          · rw [abs_of_nonpos (by linarith)]
            linarith
          · rw [abs_of_nonneg (by linarith)]
            linarith
        · constructor
          · rw [abs_of_nonneg (by linarith)]
            linarith
          · rw [abs_of_nonpos (by linarith)]
            linarith
      rw [hΛ'' x hx ⟨i, by rw [e.1]; exact hr2⟩, hΛ'' x' hx' ⟨i, by rw [e.2]; exact hr2⟩, hp]
  -- a section of the projection with values in the closed fundamental square
  let a : EuclideanSpace ℝ (Fin 2) := c - !₂[1 / 2, 1 / 2]
  have ha : ∀ i, a i = c i - 1 / 2 := fun i => by
    fin_cases i <;> simp [a]
  let σ : Manifold.FlatTorus 2 → EuclideanSpace ℝ (Fin 2) := fun q => a + lift (q - proj a)
  have hσp : ∀ q, proj (σ q) = q := fun q => by
    show proj (a + lift (q - proj a)) = q
    rw [proj_add, proj_lift]
    abel
  have hσQ : ∀ q i, |σ q i - c i| ≤ 1 / 2 := fun q i => by
    have h1 := lift_apply_mem_Ico (q - proj a) i
    have h2 : σ q i - c i = lift (q - proj a) i - 1 / 2 := by
      show (a + lift (q - proj a)) i - c i = _
      rw [PiLp.add_apply, ha]
      ring
    rw [h2, abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hcont : ∀ {X : Type} [TopologicalSpace X] {f : X → ℂ}, Continuous f →
      Continuous fun x => (!₂[(f x).re, (f x).im] : EuclideanSpace ℝ (Fin 2)) := by
    intro X _ f hf
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp hf
    · exact Complex.continuous_im.comp hf
  have hU : ∀ x : EuclideanSpace ℝ (Fin 2), (∀ i, |x i - c i| ≤ 1 / 2) →
      (!₂[(Complex.exp (Λ' (σ (proj x)))).re, (Complex.exp (Λ' (σ (proj x)))).im] :
        EuclideanSpace ℝ (Fin 2)) =
      !₂[(Complex.exp (Λ' x)).re, (Complex.exp (Λ' x)).im] := fun x hx => by
    rw [key (σ (proj x)) x (hσQ _) hx (hσp _)]
  refine ⟨fun q => !₂[(Complex.exp (Λ' (σ q))).re, (Complex.exp (Λ' (σ q))).im], ?_,
    fun q hq => ?_, fun x h1 h2 => ?_⟩
  · -- continuity, through the quotient map from the closed fundamental square
    have hQ : IsCompact {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i - c i| ≤ 1 / 2} := by
      have e : {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i - c i| ≤ 1 / 2} =
          (fun y : Fin 2 → ℝ => (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 2))) ''
            Set.pi univ fun i => Icc (c i - 1 / 2) (c i + 1 / 2) := by
        ext x
        constructor
        · intro hx
          refine ⟨fun i => x i, fun i _ => ?_, rfl⟩
          have := abs_le.1 (hx i)
          constructor <;> linarith
        · rintro ⟨y, hy, rfl⟩ i
          have := hy i (mem_univ i)
          rw [abs_le]
          constructor <;> linarith [this.1, this.2]
      rw [e]
      exact (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
    have : CompactSpace {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i - c i| ≤ 1 / 2} :=
      isCompact_iff_compactSpace.1 hQ
    have hπc : Continuous fun x : {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i - c i| ≤ 1 / 2} =>
        proj (x : EuclideanSpace ℝ (Fin 2)) := continuous_proj.comp continuous_subtype_val
    have hπ : Topology.IsQuotientMap
        fun x : {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i - c i| ≤ 1 / 2} =>
          proj (x : EuclideanSpace ℝ (Fin 2)) :=
      hπc.isClosedMap.isQuotientMap hπc fun q => ⟨⟨σ q, hσQ q⟩, hσp q⟩
    refine hπ.continuous_iff.2 ?_
    have e : ((fun q => (!₂[(Complex.exp (Λ' (σ q))).re, (Complex.exp (Λ' (σ q))).im] :
        EuclideanSpace ℝ (Fin 2))) ∘
        fun x : {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i - c i| ≤ 1 / 2} =>
          proj (x : EuclideanSpace ℝ (Fin 2))) =
        fun x : {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |x i - c i| ≤ 1 / 2} =>
          (!₂[(Complex.exp (Λ' (x : EuclideanSpace ℝ (Fin 2)))).re,
            (Complex.exp (Λ' (x : EuclideanSpace ℝ (Fin 2)))).im] : EuclideanSpace ℝ (Fin 2)) :=
      funext fun x => hU x x.2
    rw [e]
    exact hcont (Complex.continuous_exp.comp (Λ'.continuous.comp continuous_subtype_val))
  · -- no zeros
    have h3 := planeComplex_re_im (Complex.exp (Λ' (σ q)))
    have hq' : (!₂[(Complex.exp (Λ' (σ q))).re, (Complex.exp (Λ' (σ q))).im] :
        EuclideanSpace ℝ (Fin 2)) = 0 := hq
    rw [hq'] at h3
    refine Complex.exp_ne_zero (Λ' (σ q)) (h3.symm.trans ?_)
    simp [planeComplex]
  · -- on the frame the field is `V`
    show (!₂[(Complex.exp (Λ' (σ (proj x)))).re, (Complex.exp (Λ' (σ (proj x)))).im] :
      EuclideanSpace ℝ (Fin 2)) = V (proj x)
    rw [hU x h1, hΛ'' x h1 h2]
    exact re_im_planeComplex _

end SmoothEulerStructure
