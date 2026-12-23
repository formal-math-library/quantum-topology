import Canon.Geometry.Hyperbolic.IdealPolyhedron
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section

open scoped OnePoint Real
open Complex UpperHalfSpace

namespace UpperHalfSpace.IdealPolyhedronSanity

/-- The point `(x, y, z)` of `H³`. -/
def pt (x y z : ℝ) (hz : 0 < z) : UpperHalfSpace := ⟨!₂[x, y, z], by simpa using hz⟩

@[simp] theorem pt_zero (x y z : ℝ) (hz : 0 < z) : (pt x y z hz).1 0 = x := rfl
@[simp] theorem pt_one (x y z : ℝ) (hz : 0 < z) : (pt x y z hz).1 1 = y := rfl
@[simp] theorem pt_two (x y z : ℝ) (hz : 0 < z) : (pt x y z hz).1 2 = z := rfl

/-- Half-planes `{w | p re w + q im w ≤ r}` of `ℂ` are convex. -/
theorem convex_halfPlane (p q r : ℝ) : Convex ℝ {w : ℂ | w.re * p + w.im * q ≤ r} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, add_re, add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] at hx hy ⊢
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- The base triangle of `S_{α, π/2 - α, γ}` lies in the sector of angle `α` at `0` and left of
`x = cos γ`. -/
theorem convexHull_rightAngled_subset (α γ : ℝ) (hα : Real.cos α ≠ 0) (hγ : 0 ≤ Real.cos γ)
    (hs : 0 ≤ Real.sin α) :
    convexHull ℝ {0, (Real.cos γ : ℂ),
        ((Real.cos γ / Real.cos α : ℝ) : ℂ) * Complex.exp (α * Complex.I)} ⊆
      {w : ℂ | w.re * (-Real.sin α) + w.im * Real.cos α ≤ 0} ∩
        {w : ℂ | w.re * 1 + w.im * 0 ≤ Real.cos γ} := by
  refine convexHull_min ?_ ((convex_halfPlane _ _ _).inter (convex_halfPlane _ _ _))
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_inter_iff,
    Set.mem_ofPred_eq, zero_re, zero_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  refine ⟨⟨by simp, by simpa using hγ⟩, ⟨by nlinarith, by simp⟩, ?_, ?_⟩
  · have : Real.cos γ / Real.cos α * Real.cos α = Real.cos γ := div_mul_cancel₀ _ hα
    nlinarith
  · have : Real.cos γ / Real.cos α * Real.cos α = Real.cos γ := div_mul_cancel₀ _ hα
    linarith

/-- Characterisation (second ideal vertex): for `γ = α` the vertical line over `e^{iα}` lies in
`S_{α, π/2 - α, α}` at every height, so `e^{iα} ∈ ∂H³` is a vertex. -/
theorem rightAngledSimplex_idealVertex (α z : ℝ) (hα : Real.cos α ≠ 0) (hz : 0 < z) :
    pt (Real.cos α) (Real.sin α) z hz ∈ rightAngledSimplex α α := by
  refine ⟨subset_convexHull ℝ _ (Or.inr (Or.inr ?_)), ?_⟩
  · rw [div_self hα, ofReal_one, one_mul]
    apply Complex.ext <;> simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  · change 1 ≤ Real.cos α ^ 2 + Real.sin α ^ 2 + z ^ 2
    nlinarith [Real.cos_sq_add_sin_sq α, sq_nonneg z]

/-- Characterisation (base face the unit hemisphere, finite vertex `(0, 0, 1)`): the vertical
edge over `0` is the ray from `(0, 0, 1)` to `∞`. -/
theorem mem_rightAngledSimplex_axis (α γ z : ℝ) (hz : 0 < z) :
    pt 0 0 z hz ∈ rightAngledSimplex α γ ↔ 1 ≤ z := by
  constructor
  · rintro ⟨-, h⟩
    change 1 ≤ (0 : ℝ) ^ 2 + 0 ^ 2 + z ^ 2 at h
    nlinarith
  · intro h
    refine ⟨subset_convexHull ℝ _ (Or.inl (Complex.ext (by simp) (by simp))), ?_⟩
    change 1 ≤ (0 : ℝ) ^ 2 + 0 ^ 2 + z ^ 2
    nlinarith

/-- Non-instance: for `α = π/6`, `γ = π/3` the base triangle has angle `π/6` (not `π/3`) at `0`
and lies left of `x = cos (π/3) = 1/2` (not `sin (π/3)`): `(1/2, 1/2, 2)` and `(3/4, 0, 2)` are
not in `S_{π/6, π/3, π/3}`. -/
theorem not_mem_rightAngledSimplex :
    pt (1 / 2) (1 / 2) 2 two_pos ∉ rightAngledSimplex (π / 6) (π / 3) ∧
      pt (3 / 4) 0 2 two_pos ∉ rightAngledSimplex (π / 6) (π / 3) := by
  have hsub := convexHull_rightAngled_subset (π / 6) (π / 3)
    (by rw [Real.cos_pi_div_six]; positivity) (by rw [Real.cos_pi_div_three]; norm_num)
    (by rw [Real.sin_pi_div_six]; norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h3' := Real.sqrt_nonneg 3
  refine ⟨fun ⟨h, _⟩ => ?_, fun ⟨h, _⟩ => ?_⟩
  · have := (hsub h).1
    change (1 / 2 : ℝ) * -Real.sin (π / 6) + 1 / 2 * Real.cos (π / 6) ≤ 0 at this
    rw [Real.cos_pi_div_six, Real.sin_pi_div_six] at this
    nlinarith
  · have := (hsub h).2
    change (3 / 4 : ℝ) * 1 + 0 * 0 ≤ Real.cos (π / 3) at this
    rw [Real.cos_pi_div_three] at this
    norm_num at this

/-- Agreement: for the base `w, e^{iθ}, e^{-iθ}` the piece over the edge `e^{iθ} e^{-iθ}` at its
endpoint `e^{iθ}` is `S_{θ, π/2 - θ, θ}` itself (the midpoint of the chord is `cos θ`). -/
theorem idealSimplexPiece_eq_rightAngledSimplex (w : Circle) (θ : ℝ) (hθ : Real.cos θ ≠ 0) :
    idealSimplexPiece ![w, Circle.exp θ, Circle.exp (-θ)] 0 0 = rightAngledSimplex θ θ := by
  have h1 : ((Circle.exp θ : ℂ) + (Circle.exp (-θ) : ℂ)) / 2 = (Real.cos θ : ℂ) := by
    rw [Circle.coe_exp, Circle.coe_exp, ofReal_neg, ← two_cos, ofReal_cos]
    ring
  have h2 : ((Real.cos θ / Real.cos θ : ℝ) : ℂ) * Complex.exp (θ * Complex.I) =
      (Circle.exp θ : ℂ) := by
    rw [div_self hθ, ofReal_one, one_mul, Circle.coe_exp]
  ext p
  change (_ ∈ convexHull ℝ {0, ((Circle.exp θ : ℂ) + (Circle.exp (-θ) : ℂ)) / 2,
    (Circle.exp θ : ℂ)} ∧ _) ↔ _
  rw [h1, ← h2]
  rfl

/-- Non-instance (the two pieces over an edge are its two halves): `e^{-iθ}`, with every point
above it, lies in the piece at the endpoint `e^{-iθ}` and not in the piece at `e^{iθ}`. -/
theorem idealSimplexPiece_endpoint (w : Circle) (θ z : ℝ) (hθ : 0 < Real.sin θ) (hz : 1 ≤ z) :
    pt (Real.cos θ) (-Real.sin θ) z (by linarith) ∈
        idealSimplexPiece ![w, Circle.exp θ, Circle.exp (-θ)] 0 1 ∧
      pt (Real.cos θ) (-Real.sin θ) z (by linarith) ∉
        idealSimplexPiece ![w, Circle.exp θ, Circle.exp (-θ)] 0 0 := by
  have hn : 1 ≤ Real.cos θ ^ 2 + (-Real.sin θ) ^ 2 + z ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq θ]
  refine ⟨⟨subset_convexHull ℝ _ (Or.inr (Or.inr ?_)), hn⟩, fun ⟨h, _⟩ => ?_⟩
  · change (⟨Real.cos θ, -Real.sin θ⟩ : ℂ) = (Circle.exp (-θ) : ℂ)
    rw [Circle.coe_exp]
    apply Complex.ext
    · rw [exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [exp_ofReal_mul_I_im, Real.sin_neg]
  · change (⟨Real.cos θ, -Real.sin θ⟩ : ℂ) ∈ convexHull ℝ
      {0, ((Circle.exp θ : ℂ) + (Circle.exp (-θ) : ℂ)) / 2, (Circle.exp θ : ℂ)} at h
    have hsub : convexHull ℝ {0, ((Circle.exp θ : ℂ) + (Circle.exp (-θ) : ℂ)) / 2,
        (Circle.exp θ : ℂ)} ⊆ {w : ℂ | w.re * 0 + w.im * (-1) ≤ 0} := by
      refine convexHull_min ?_ (convex_halfPlane _ _ _)
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_ofPred_eq,
        Circle.coe_exp, div_ofNat_im, add_im, exp_ofReal_mul_I_im, zero_im, Real.sin_neg]
      refine ⟨by simp, by simp, by simp; linarith⟩
    have := hsub h
    change Real.cos θ * 0 + -Real.sin θ * -1 ≤ 0 at this
    linarith

/-- Degenerate check (the cone point is the circumcentre, not the barycentre): the foot
`(0, 0, 1)` of the perpendicular from `∞` lies in all six pieces, for every base. -/
theorem top_mem_idealSimplexPiece (v : Fin 3 → Circle) (i : Fin 3) (j : Fin 2) :
    pt 0 0 1 one_pos ∈ idealSimplexPiece v i j :=
  ⟨subset_convexHull ℝ _ (Or.inl (Complex.ext (by simp) (by simp))), by
    change (1 : ℝ) ≤ 0 ^ 2 + 0 ^ 2 + 1 ^ 2
    norm_num⟩

/-- The drum height satisfies the harmonic-side equation `(e^h - 1)² = 4 e^h sin² (π/k)`. -/
theorem exp_regularDrumHeight_sub_one_sq (k : ℕ) :
    (Real.exp (regularDrumHeight k) - 1) ^ 2 =
      4 * Real.exp (regularDrumHeight k) * Real.sin (π / k) ^ 2 := by
  rw [regularDrumHeight, two_mul, Real.exp_add, Real.exp_arsinh]
  have hq := Real.sq_sqrt (show 0 ≤ 1 + Real.sin (π / k) ^ 2 by positivity)
  generalize Real.sin (π / k) = s at hq ⊢
  generalize √(1 + s ^ 2) = q at hq ⊢
  have h1 : (s + q) * (s + q) - 1 = 2 * s * (s + q) := by linear_combination hq
  rw [h1]
  ring

/-- Test (Thurston's condition on the height): each rectangular side, with ideal vertices
`ζ₀ = 1, ζ₁ = e^{2πi/k}` on `P` and `e^h ζ₀, e^h ζ₁` on `P'`, is a harmonic quadrilateral,
`[ζ₀, e^h ζ₁; ζ₁, e^h ζ₀] = -1` (denominators cleared), so the reflection through its diagonal
`ζ₀ — e^h ζ₁` swaps the other two vertices and is an isometry of the drum. -/
theorem regularDrumVertex_harmonic (k : ℕ) (hk : 2 ≤ k) :
    (regularDrumVertex k 0 ⟨1, by omega⟩ - regularDrumVertex k 0 ⟨0, by omega⟩) *
        (regularDrumVertex k 1 ⟨0, by omega⟩ - regularDrumVertex k 1 ⟨1, by omega⟩) =
      -((regularDrumVertex k 0 ⟨1, by omega⟩ - regularDrumVertex k 1 ⟨1, by omega⟩) *
        (regularDrumVertex k 1 ⟨0, by omega⟩ - regularDrumVertex k 0 ⟨0, by omega⟩)) := by
  have hR := exp_regularDrumHeight_sub_one_sq k
  have hcs := Real.cos_sq_add_sin_sq (π / k)
  have hζ : Complex.exp (2 * π * Complex.I / k) =
      ((Real.cos (π / k) : ℂ) + (Real.sin (π / k) : ℂ) * Complex.I) ^ 2 := by
    rw [ofReal_cos, ofReal_sin, ← exp_mul_I, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [regularDrumVertex, Fin.val_zero, Fin.val_one, pow_zero, pow_one, ofReal_one,
    one_mul, mul_one]
  rw [hζ]
  generalize Real.exp (regularDrumHeight k) = R at hR ⊢
  generalize Real.cos (π / k) = c at hcs ⊢
  generalize Real.sin (π / k) = s at hR hcs ⊢
  have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hRC : ((R : ℂ) - 1) ^ 2 = 4 * R * s ^ 2 := by exact_mod_cast hR
  have hw : ((c : ℂ) + s * I) ^ 2 - 1 = 2 * s * I * (c + s * I) := by
    linear_combination hcs' - (s : ℂ) ^ 2 * I_sq
  linear_combination (-(R : ℂ) * (((c : ℂ) + s * I) ^ 2 - 1 + 2 * s * I * (c + s * I))) * hw +
    (-4 * (R : ℂ) * s ^ 2 * (c + s * I) ^ 2) * I_sq + (-((c : ℂ) + s * I) ^ 2) * hRC

/-- The top face is strictly above the bottom one for `k ≥ 2`. -/
theorem one_lt_exp_regularDrumHeight (k : ℕ) (hk : 2 ≤ k) :
    1 < Real.exp (regularDrumHeight k) := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 < Real.sin (π / k) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos hk')
  rw [Real.one_lt_exp_iff, regularDrumHeight]
  exact mul_pos two_pos (Real.arsinh_pos_iff.2 hs)

theorem normSq_regularDrumVertex (k : ℕ) (l : Fin 2) (j : Fin k) :
    normSq (regularDrumVertex k l j) = (Real.exp (regularDrumHeight k) ^ (l : ℕ)) ^ 2 := by
  have hζ : normSq (Complex.exp (2 * π * Complex.I / k)) = 1 := by
    rw [show (2 * π * Complex.I / k : ℂ) = ((2 * π / k : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [regularDrumVertex, map_mul, map_pow, hζ, one_pow, mul_one, Complex.normSq_ofReal, sq]

theorem sum_regularDrumVertex (k : ℕ) (hk : 2 ≤ k) (l : Fin 2) :
    ∑ j : Fin k, regularDrumVertex k l j = 0 := by
  have hsum : ∑ j : Fin k, Complex.exp (2 * π * Complex.I / k) ^ (j : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => Complex.exp (2 * π * Complex.I / k) ^ j) k]
    exact (Complex.isPrimitiveRoot_exp k (by omega)).geom_sum_eq_zero (by omega)
  simp only [regularDrumVertex]
  rw [← Finset.mul_sum, hsum, mul_zero]

theorem sum_smul_idealPointMatrix {ι : Type*} [Fintype ι] (c : ι → ℝ) (v : ι → ℂ) :
    ∑ i, c i • idealPointMatrix (v i : OnePoint ℂ) =
      !![((∑ i, c i * normSq (v i) : ℝ) : ℂ), ∑ i, (c i : ℂ) * v i;
        ∑ i, (c i : ℂ) * starRingEnd ℂ (v i), ((∑ i, c i : ℝ) : ℂ)] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.sum_apply, idealPointMatrix, Complex.real_smul]

theorem hermitianMatrix_axis (t : ℝ) (ht : 0 < t) :
    hermitianMatrix (pt 0 0 t ht) = !![((t : ℝ) : ℂ), 0; 0, ((t⁻¹ : ℝ) : ℂ)] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [hermitianMatrix, Complex.ext_iff, sq, ht.ne']

/-- Characterisation (the drum is the join of `P` at height `1` and `P'` at height `e^h`): it
meets its axis `0∞` exactly in the segment from the centre `(0, 0, 1)` of `P` to the centre
`(0, 0, e^h)` of `P'`, of hyperbolic length `h = regularDrumHeight k`. -/
theorem mem_regularDrum_axis (k : ℕ) (hk : 2 ≤ k) (t : ℝ) (ht : 0 < t) :
    pt 0 0 t ht ∈ regularDrum k ↔ 1 ≤ t ∧ t ≤ Real.exp (regularDrumHeight k) := by
  have hR1 := one_lt_exp_regularDrumHeight k hk
  generalize hRdef : Real.exp (regularDrumHeight k) = R at hR1 ⊢
  have hn : ∀ x : Fin 2 × Fin k, 1 ≤ normSq (regularDrumVertex k x.1 x.2) ∧
      normSq (regularDrumVertex k x.1 x.2) ≤ R ^ 2 := by
    rintro ⟨l, j⟩
    rw [normSq_regularDrumVertex, hRdef]
    have h1 : 1 ≤ R ^ (l : ℕ) := one_le_pow₀ hR1.le
    have h2 : R ^ (l : ℕ) ≤ R := by
      simpa using pow_le_pow_right₀ hR1.le (show (l : ℕ) ≤ 1 by omega)
    constructor <;> nlinarith
  have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  constructor
  · rintro ⟨c, hc, E⟩
    simp only [hermitianMatrix_axis, sum_smul_idealPointMatrix] at E
    have e00 : t = ∑ x, c x * normSq (regularDrumVertex k x.1 x.2) :=
      Complex.ofReal_injective (congrFun (congrFun E 0) 0)
    have e11 : t⁻¹ = ∑ x, c x := Complex.ofReal_injective (congrFun (congrFun E 1) 1)
    have hup : ∑ x, c x * normSq (regularDrumVertex k x.1 x.2) ≤ ∑ x, c x * R ^ 2 :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hn x).2 (hc x)
    have hlo : ∑ x, c x * 1 ≤ ∑ x, c x * normSq (regularDrumVertex k x.1 x.2) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hn x).1 (hc x)
    rw [← Finset.sum_mul, ← e11, ← e00] at hup
    rw [← Finset.sum_mul, ← e11, ← e00] at hlo
    have htt : t * t ≤ R ^ 2 := by nlinarith
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hR2 : R ^ 2 - 1 ≠ 0 := by nlinarith
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (t - t⁻¹) / (k * (R ^ 2 - 1)) := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (k * t)⁻¹ - b := ⟨_, rfl⟩
    have e1 : (k : ℝ) * b * (R ^ 2 - 1) = t - t⁻¹ := by
      rw [hb]
      field_simp
    have e2 : (k : ℝ) * (k * t)⁻¹ = t⁻¹ := by
      field_simp
    have hb0 : 0 ≤ b := by
      rw [hb]
      refine div_nonneg ?_ (mul_nonneg (Nat.cast_nonneg k) (by nlinarith))
      nlinarith
    have ha0 : 0 ≤ a := by
      have hkR : 0 < (k : ℝ) * (R ^ 2 - 1) := mul_pos (by positivity) (by nlinarith)
      have : (k : ℝ) * (R ^ 2 - 1) * a = (R ^ 2 - t ^ 2) * t⁻¹ := by
        rw [ha]
        linear_combination (R ^ 2 - 1) * e2 - e1 + t * hti
      have hpos : 0 ≤ (R ^ 2 - t ^ 2) * t⁻¹ :=
        mul_nonneg (by nlinarith) (inv_nonneg.2 ht.le)
      nlinarith
    refine ⟨fun x => ![a, b] x.1, fun x => ?_, ?_⟩
    · rcases x with ⟨l, j⟩
      fin_cases l
      · exact ha0
      · exact hb0
    simp only [hermitianMatrix_axis, sum_smul_idealPointMatrix]
    have s00 : ∑ x : Fin 2 × Fin k, ![a, b] x.1 * normSq (regularDrumVertex k x.1 x.2) = t := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, normSq_regularDrumVertex, hRdef,
        Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_pow, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [ha]
      linear_combination e1 + e2
    have s01 : ∑ x : Fin 2 × Fin k, ((![a, b] x.1 : ℝ) : ℂ) * regularDrumVertex k x.1 x.2 = 0 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.mul_sum, sum_regularDrumVertex k hk l, mul_zero]
    have s10 : ∑ x : Fin 2 × Fin k,
        ((![a, b] x.1 : ℝ) : ℂ) * starRingEnd ℂ (regularDrumVertex k x.1 x.2) = 0 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.mul_sum, ← map_sum, sum_regularDrumVertex k hk l, map_zero, mul_zero]
    have s11 : ∑ x : Fin 2 × Fin k, ![a, b] x.1 = t⁻¹ := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [ha]
      linear_combination e2
    rw [s00, s01, s10, s11]

end UpperHalfSpace.IdealPolyhedronSanity
