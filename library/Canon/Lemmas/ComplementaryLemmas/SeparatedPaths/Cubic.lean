import Canon.Lemmas.ComplementaryLemmas.SeparatedPaths.Line

/-!
# Z-paths of a cubic function

The function `w³/3 - w²/2` on the fibres of the trivial line bundle has a maximum at `0` and a
minimum at `1`. A Z-path with vertical ends from the section of maxima to a point with `w < 1` over
another point of the base is unique up to equivalence, and so is an inverse Z-path to the section of
minima from a point with `0 < w`.
-/

open Set Bundle Manifold
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas

/-- The function `w³/3 - w²/2` on the fibres. -/
def cubic {B : Type*} : LineBundle B → ℝ := fun x ↦ x.2 ^ 3 / 3 - x.2 ^ 2 / 2

/-- The vertical gradient `w² - w` of `w³/3 - w²/2`. -/
def cubicField {B : Type*} : LineBundle B → ℝ := fun x ↦ x.2 ^ 2 - x.2

/-- The critical points lie on the sections `w = 0` and `w = 1`. -/
theorem mem_fiberwiseCriticalSet_cubic {B : Type*} [TopologicalSpace B] (x : LineBundle B) :
    x ∈ fiberwiseCriticalSet cubic ↔ (x.2 : ℝ) = 0 ∨ (x.2 : ℝ) = 1 := by
  have h : HasDerivAt (fun w : ℝ ↦ w ^ 3 / 3 - w ^ 2 / 2) ((x.2 : ℝ) ^ 2 - x.2) x.2 :=
    (((hasDerivAt_pow 3 (x.2 : ℝ)).div_const 3).sub
      ((hasDerivAt_pow 2 (x.2 : ℝ)).div_const 2)).congr_deriv (by push_cast; ring)
  show fderiv ℝ (fun w : ℝ ↦ w ^ 3 / 3 - w ^ 2 / 2) x.2 = 0 ↔ _
  rw [h.hasFDerivAt.fderiv, ← sub_eq_zero (a := (x.2 : ℝ)) (b := 1), ← mul_eq_zero,
    show (x.2 : ℝ) ^ 2 - x.2 = x.2 * (x.2 - 1) by ring]
  constructor
  · intro h
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h
  · intro h
    rw [h]
    ext
    simp

/-- The critical points of `-f` are those of `f`. -/
theorem mem_fiberwiseCriticalSet_neg {B : Type*} [TopologicalSpace B] {f : LineBundle B → ℝ}
    (x : LineBundle B) :
    x ∈ fiberwiseCriticalSet (fun x ↦ -f x) ↔ x ∈ fiberwiseCriticalSet f := by
  show fderiv ℝ (fun w ↦ -fiberRep f x.proj w) (trivializationCoord x) = 0 ↔
    fderiv ℝ (fiberRep f x.proj) (trivializationCoord x) = 0
  rw [fderiv_fun_neg, neg_eq_zero]

variable {h η : ℝ → ℝ} {x y : LineBundle ℝ} {a b w : ℝ}

/-- No flow-line of `-ξ` leaves a minimum. -/
theorem lo_eq_hi_of_minimum {B : Type*} [TopologicalSpace B] {σ : PathSegment (LineBundle B)}
    (hσ : σ.IsFlowLine cubicField) (h : ((σ.toFun σ.lo).2 : ℝ) = 1) : σ.lo = σ.hi := by
  refine lo_eq_hi_of_attracting (fun z hz ↦ ?_) hσ h
  have := (abs_lt.1 hz).1
  rw [show cubicField z * ((z.2 : ℝ) - 1) = z.2 * (z.2 - 1) ^ 2 by simp only [cubicField]; ring]
  exact mul_nonneg (by linarith) (sq_nonneg _)

/-- No flow-line of `ξ` leaves a maximum. -/
theorem lo_eq_hi_of_maximum {B : Type*} [TopologicalSpace B] {σ : PathSegment (LineBundle B)}
    (hσ : σ.IsFlowLine fun x ↦ -cubicField x) (h : ((σ.toFun σ.lo).2 : ℝ) = 0) : σ.lo = σ.hi := by
  refine lo_eq_hi_of_attracting (fun z hz ↦ ?_) hσ h
  have := (abs_lt.1 hz).2
  rw [show -cubicField z * ((z.2 : ℝ) - 0) = z.2 ^ 2 * (1 - z.2) by simp only [cubicField]; ring]
  exact mul_nonneg (sq_nonneg _) (by linarith)

/-- Z-paths with vertical ends from the section of maxima are unique. -/
theorem equivalent_cubic (hx : (x.2 : ℝ) = 0) (hy : (y.2 : ℝ) < 1) (hxy : x.proj ≠ y.proj)
    (γ γ' : ZPath 𝓘(ℝ) cubic cubicField h η x y) (h0 : γ.vertical ⟨0, γ.pos⟩ = true)
    (h1 : γ.vertical ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ = true)
    (h0' : γ'.vertical ⟨0, γ'.pos⟩ = true)
    (h1' : γ'.vertical ⟨γ'.n - 1, Nat.sub_lt γ'.pos one_pos⟩ = true) : γ.Equivalent γ' :=
  equivalent_of_verticalEnds (fun z hz ↦ (mem_fiberwiseCriticalSet_cubic z).1 hz)
    (fun _ hσ _ h ↦ lo_eq_hi_of_minimum hσ h) hx hy.ne hxy γ γ' h0 h1 h0' h1'

/-- Inverse Z-paths with vertical ends to the section of minima are unique. -/
theorem equivalent_neg_cubic (hx : (x.2 : ℝ) = 1) (hy : 0 < (y.2 : ℝ)) (hxy : x.proj ≠ y.proj)
    (γ γ' : ZPath 𝓘(ℝ) (fun x ↦ -cubic x) (fun x ↦ -cubicField x) h η x y)
    (h0 : γ.vertical ⟨0, γ.pos⟩ = true)
    (h1 : γ.vertical ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ = true)
    (h0' : γ'.vertical ⟨0, γ'.pos⟩ = true)
    (h1' : γ'.vertical ⟨γ'.n - 1, Nat.sub_lt γ'.pos one_pos⟩ = true) : γ.Equivalent γ' :=
  equivalent_of_verticalEnds (fun z hz ↦ ((mem_fiberwiseCriticalSet_cubic z).1
    ((mem_fiberwiseCriticalSet_neg z).1 hz)).symm)
    (fun _ hσ _ h ↦ lo_eq_hi_of_maximum hσ h) hx hy.ne' hxy γ γ' h0 h1 h0' h1'

/-- Between a maximum and a point with `w ≤ 1` the vertical gradient points to the maximum. -/
theorem cubicField_mul_sign_neg {B : Type*} (b : B) (hw : w ≤ 1) : ∀ t ∈ Ioo 0 |w - 0|,
    cubicField (⟨b, 0 + SignType.sign (w - 0) * t⟩ : LineBundle B) * SignType.sign (w - 0) < 0 := by
  intro t ht
  rw [sub_zero] at ht
  simp only [cubicField, sub_zero, zero_add]
  rcases lt_trichotomy w 0 with h | rfl | h
  · simp only [sign_neg h, SignType.coe_neg_one]
    nlinarith [ht.1]
  · simp at ht
  · rw [abs_of_pos h] at ht
    simp only [sign_pos h, SignType.coe_one, one_mul, mul_one]
    nlinarith [ht.1, ht.2]

/-- Between a minimum and a point with `0 ≤ w` the vertical gradient points away from the minimum.
-/
theorem neg_cubicField_mul_sign_neg {B : Type*} (b : B) (hw : 0 ≤ w) : ∀ t ∈ Ioo 0 |w - 1|,
    -cubicField (⟨b, 1 + SignType.sign (w - 1) * t⟩ : LineBundle B) *
      SignType.sign (w - 1) < 0 := by
  intro t ht
  simp only [cubicField]
  rcases lt_trichotomy w 1 with h | rfl | h
  · rw [abs_of_neg (sub_neg.2 h)] at ht
    simp only [sign_neg (sub_neg.2 h), SignType.coe_neg_one]
    nlinarith [ht.1, ht.2]
  · simp at ht
  · simp only [sign_pos (sub_pos.2 h), SignType.coe_one, one_mul, mul_one]
    nlinarith [ht.1]

/-- The value at a point with `w ≤ 1` is at most the one at a maximum. -/
theorem cubic_le {B : Type*} (b : B) (hw : w ≤ 1) :
    cubic (⟨b, w⟩ : LineBundle B) ≤ cubic (⟨b, 0⟩ : LineBundle B) := by
  simp only [cubic]
  nlinarith [sq_nonneg w]

/-- The value at a point with `0 ≤ w` is at least the one at a minimum. -/
theorem neg_cubic_le {B : Type*} (b : B) (hw : 0 ≤ w) :
    -cubic (⟨b, w⟩ : LineBundle B) ≤ -cubic (⟨b, 1⟩ : LineBundle B) := by
  simp only [cubic]
  nlinarith [mul_nonneg (sq_nonneg (w - 1)) (by linarith : 0 ≤ 2 * w + 1)]

/-- The Z-path from the section of maxima to a point with `w ≤ 1`. -/
def cubicZPath (hab : b < a) (hη : ∀ s ∈ Ioo b a, 0 < η s) (hw : w ≤ 1) :
    ZPath 𝓘(ℝ) cubic cubicField id η ⟨a, 0⟩ ⟨b, w⟩ :=
  lineZPath hab hη (fun _ ↦ (mem_fiberwiseCriticalSet_cubic _).2 (Or.inl rfl)) (cubic_le b hw)
    (cubicField_mul_sign_neg b hw)

/-- The Z-path of `-f` from the section of minima to a point with `0 ≤ w`. -/
def negCubicZPath (hab : b < a) (hη : ∀ s ∈ Ioo b a, 0 < η s) (hw : 0 ≤ w) :
    ZPath 𝓘(ℝ) (fun x ↦ -cubic x) (fun x ↦ -cubicField x) id η ⟨a, 1⟩ ⟨b, w⟩ :=
  lineZPath hab hη (fun _ ↦ (mem_fiberwiseCriticalSet_neg _).2
    ((mem_fiberwiseCriticalSet_cubic _).2 (Or.inr rfl))) (neg_cubic_le b hw)
    (neg_cubicField_mul_sign_neg b hw)

end ComplementaryLemmas
