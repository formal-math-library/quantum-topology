/-
The joining term of two residual fields along a seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Seam
import Canon.Lemmas.FieldTheory.BVBFV.WedgeIntegralLinear
import Canon.Lemmas.Manifold.DeRhamHomotopy

/-!
# Residual fields joined along the seam

Contracting the action of the first piece on a residual field `v` with that of the second on a
residual field `w` through seam fields gives one order of the quadratic form of the seam: the
representatives of the classes are integrated against each other over the seam.

## Main results

* `BVBFV.BoundaryGluing.boundaryWedgeIntegral_seam₁`, `boundaryWedgeIntegral_seam₂`: integrals
  against seam fields.
* `BVBFV.BoundaryGluing.sum_seam_residual`: the joining term of two residual fields.
* `BVBFV.BoundaryGluing.seamData_glued_residual`: the glued exponent on residual fields of the two
  pieces is `i/ħ` times one order of the form of the seam.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)

/-- The boundary integral against a seam field of the first piece. -/
theorem boundaryWedgeIntegral_seam₁ {p r : ℕ} (β : formsOn P₁ (range G.seam₁) p)
    {φ : (x : P₁.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ} (hφ : IsSmoothForm (𝓡 n) φ) :
    boundaryWedgeIntegral β.1 φ = integral (𝓡 n) G.seamOrientation
      (wedgeForms (pullback (𝓡 n) (𝓡 n) G.seam₁ β.1) (pullback (𝓡 n) (𝓡 n) G.seam₁ φ)) := by
  rw [boundaryWedgeIntegral, ← WedgeAlgebra.pullback_wedgeForms]
  exact integral_eq_of_preserves_range G.seam₁_spec.1 G.seam₁_spec.2.1.injective
    G.seam₁_spec.2.2.1 (WedgeAlgebra.isSmoothForm_wedgeForms β.2.1 hφ)
    fun y hy => BoundaryKernel.wedgeForms_eq_zero_left (β.2.2 y hy)

/-- The boundary integral against a seam field of the second piece, which is oriented oppositely
to the seam. -/
theorem boundaryWedgeIntegral_seam₂ {p r : ℕ} (J : formsOn P₂ (range G.seam₂) r)
    {φ : (x : P₂.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ} (hφ : IsSmoothForm (𝓡 n) φ) :
    boundaryWedgeIntegral φ J.1 = -integral (𝓡 n) G.seamOrientation
      (wedgeForms (pullback (𝓡 n) (𝓡 n) G.seam₂ φ) (pullback (𝓡 n) (𝓡 n) G.seam₂ J.1)) := by
  rw [boundaryWedgeIntegral, ← WedgeAlgebra.pullback_wedgeForms]
  exact integral_eq_neg_of_reverses_range G.seam₂_spec.1 G.seam₂_spec.2.1.injective
    G.seam₂_spec.2.2.1 (WedgeAlgebra.isSmoothForm_wedgeForms hφ J.2.1)
    fun y hy => BoundaryKernel.wedgeForms_eq_zero_right (J.2.2 y hy)

/-- The action of the first piece on a seam field and a residual field, over the seam. -/
theorem effectiveAction_seamFieldB_residual {g : ℤ} {q : ℕ} (v : ResidualFields P₁ g)
    (β : formsOn P₁ (range G.seam₁) q) :
    effectiveAction G₁ [seamFieldB G β, leftPoint _ v] =
      ∑ᶠ k' : {k : ℕ // (k : ℤ) = 1 - g}, seamSign n q k'.1 *
        integral (𝓡 n) G.seamOrientation (wedgeForms (pullback (𝓡 n) (𝓡 n) G.seam₁ β.1)
          (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) (G₁.repA k'.1 (v.1 k')).1.1)) := by
  show orderedAction G₁ _ _ + _ * 0 = _
  rw [mul_zero, add_zero]
  refine finsum_congr fun k' => congrArg _ ?_
  rw [pullback_comp (P₁.smooth_incl.mdifferentiable (by simp))
    (G.seam₁_spec.1.mdifferentiable (by simp))]
  exact G.boundaryWedgeIntegral_seam₁ β
    ((G₁.repA k'.1 (v.1 k')).1.2.1.pullback P₁.smooth_incl)

/-- The inner sum of `orderedSeamForm`: a class of the second piece against a residual field of
the first. -/
theorem neg_boundaryWedgeIntegral_partner {g h : ℤ} (v : ResidualFields P₁ g)
    (w : ResidualFields P₂ h) (k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - h})
    (J : formsOn P₂ (range G.seam₂) (n - k.1))
    (hJ : ∀ β : formsOn P₁ (range G.seam₁) k.1,
      effectiveAction G₁ [seamFieldB G β, leftPoint _ v] = seamIntegral G β J) :
    -boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl (G₂.repB k.1 (w.2 k)).1.1) J.1 =
      ∑ᶠ k' : {k : ℕ // (k : ℤ) = 1 - g}, seamSign n k.1 k'.1 *
        integral (𝓡 n) G.seamOrientation (wedgeForms
          (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) (G₂.repB k.1 (w.2 k)).1.1)
          (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) (G₁.repA k'.1 (v.1 k')).1.1)) := by
  have hφ := (G₂.repB k.1 (w.2 k)).1.2.1.pullback P₂.smooth_incl
  obtain ⟨β, hβ⟩ := G.exists_formsOn_seam₁ (hφ.pullback G.seam₂_spec.1)
  rw [G.boundaryWedgeIntegral_seam₂ J hφ, neg_neg, ← hβ]
  refine ((hJ β).symm.trans (G.effectiveAction_seamFieldB_residual G₁ v β)).trans
    (finsum_congr fun k' => ?_)
  rw [hβ, ← pullback_comp (P₂.smooth_incl.mdifferentiable (by simp))
    (G.seam₂_spec.1.mdifferentiable (by simp))]

/-- The sign of a pair of seam fields against that of exchanging two opposite residual fields. -/
theorem seamPair_sign {q g h : ℕ} (hg : g + q = n) (hh : h = n + 1 + q) :
    (-1 : ℝ) ^ n * (-1) ^ (h * (1 + q)) * (-1) ^ h *
      ((-1) ^ h * ((-1) ^ (n + 1) * (-1) ^ (q * (1 + g)))) = -(-1) ^ h := by
  subst hg hh
  rcases Nat.even_or_odd g with hg | hg <;> rcases Nat.even_or_odd q with hq | hq <;>
    simp [pow_add, pow_mul, hg.neg_one_pow, hq.neg_one_pow]

/-- The Koszul sign of two opposite degrees. -/
theorem koszulSign_of_add_eq_zero {a b : ℤ} {m : ℕ} (hab : a + b = 0) (hm : Even (b + m)) :
    koszulSign ℝ a b = (-1) ^ m := by
  obtain rfl : a = -b := by omega
  rcases Int.even_or_odd b with hb | hb
  · have hm' : Even m := by exact_mod_cast (Int.even_add.1 hm).1 hb
    rw [hm'.neg_one_pow, koszulSign, Int.negOnePow_even _ (hb.neg.mul_right _)]
    simp
  · have hm' : Odd m := by
      rw [← Nat.not_even_iff_odd]
      exact fun h => Int.not_even_iff_odd.2 hb ((Int.even_add.1 hm).2 (by exact_mod_cast h))
    rw [hm'.neg_one_pow, koszulSign, Int.negOnePow_odd _ (hb.neg.mul hb)]
    simp

/-- **The joining term of two residual fields**: the seam fields `J` which represent the action
of the first piece on `v`, paired with the sign of a contraction against the action of the second
piece on `w`, give one order of the quadratic form of the seam. -/
theorem sum_seam_residual {g h : ℤ} (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h)
    (J : ∀ q : Fin (n + 1), formsOn P₂ (range G.seam₂) (n - (q : ℕ)))
    (hJ : ∀ (q : Fin (n + 1)) (β : formsOn P₁ (range G.seam₁) (q : ℕ)),
      effectiveAction G₁ [seamFieldB G β, leftPoint _ v.1] = seamIntegral G β (J q)) :
    ∑ q : Fin (n + 1), (-1) ^ n * (-1) ^ ((n + 1 + (q : ℕ)) * (1 + (q : ℕ))) *
        (-1) ^ (n + 1 + (q : ℕ)) *
        effectiveAction G₂ [seamFieldA G (J q), leftPoint _ w.2] =
      koszulSign ℝ g h * orderedSeamForm G G₁ G₂ w v := by
  set φ := fun k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - h} =>
    pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl (G₂.repB k.1 (w.2.2 k)).1.1
  have hterm : ∀ q : Fin (n + 1), effectiveAction G₂ [seamFieldA G (J q), leftPoint _ w.2] =
      koszulSign ℝ ((1 : ℤ) - (n - (q : ℕ) : ℕ)) h *
        ∑ᶠ k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - h}, (-1) ^ (n + 1) *
          (-1) ^ (k.1 * (1 + (n - (q : ℕ)))) * boundaryWedgeIntegral (φ k) (J q).1 := fun q => by
    show (0 : ℝ) + _ * orderedAction G₂ _ _ = _
    rw [zero_add]
    rfl
  simp only [hterm]
  rcases isEmpty_or_nonempty {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - h} with hE | ⟨⟨k⟩⟩
  · simp [orderedSeamForm, finsum_of_isEmpty]
  have huniq : ∀ k' : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - h}, k' = k :=
    fun k' => Subtype.ext (Nat.cast_injective (k'.2.trans k.2.symm))
  simp only [orderedSeamForm]
  rw [finsum_eq_single _ k fun k' hk' => absurd (huniq k') hk']
  simp only [fun q : Fin (n + 1) => finsum_eq_single
    (fun k' : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - h} => (-1 : ℝ) ^ (n + 1) *
      (-1) ^ (k'.1 * (1 + (n - (q : ℕ)))) * boundaryWedgeIntegral (φ k') (J q).1) k
    fun k' hk' => absurd (huniq k') hk']
  have hzero : ∀ q : Fin (n + 1), (q : ℕ) ≠ k.1 → boundaryWedgeIntegral (φ k) (J q).1 = 0 :=
    fun q hq => integral_wedgeForms_eq_zero_of_ne _ (by
      rw [finrank_euclideanSpace_fin]
      have := q.2
      omega)
  by_cases hk : k.1 < n + 1
  swap
  · rw [Finset.sum_eq_zero fun q _ => by rw [hzero q (by have := q.2; omega)]; ring,
      finsum_eq_zero_of_forall_eq_zero fun k' => ?_, mul_zero]
    rw [integral_wedgeForms_eq_zero_of_ne _ (by rw [finrank_euclideanSpace_fin]; omega), mul_zero]
  rw [Finset.sum_eq_single ⟨k.1, hk⟩
    (fun q _ hq => by rw [hzero q fun h' => hq (Fin.ext h')]; ring) (by simp)]
  have hin := neg_boundaryWedgeIntegral_partner G G₁ G₂ v.1 w.2 k (J ⟨k.1, hk⟩) (hJ ⟨k.1, hk⟩)
  by_cases hgh : g + h = 0
  · have hk2 := k.2
    rw [koszulSign_of_add_eq_zero hgh (m := n + 1 + k.1)
        ⟨(n : ℤ), by push_cast; omega⟩,
      koszulSign_of_add_eq_zero (a := (1 : ℤ) - (n - k.1 : ℕ)) (m := n + 1 + k.1)
        (by push_cast [Nat.lt_succ_iff.1 hk]; omega) ⟨(n : ℤ), by push_cast; omega⟩, ← hin]
    linear_combination boundaryWedgeIntegral (φ k) (J ⟨k.1, hk⟩).1 *
      seamPair_sign (n := n) (q := k.1) (g := n - k.1) (by omega) rfl
  · rw [finsum_eq_zero_of_forall_eq_zero fun k' => ?_] at hin
    · rw [finsum_eq_zero_of_forall_eq_zero fun k' => ?_, neg_eq_zero.1 hin]
      · ring
      · rw [integral_wedgeForms_eq_zero_of_ne _ (by
          rw [finrank_euclideanSpace_fin]; have := k.2; have := k'.2; omega), mul_zero]
    · rw [integral_wedgeForms_eq_zero_of_ne _ (by
        rw [finrank_euclideanSpace_fin]; have := k.2; have := k'.2; omega), mul_zero]

/-- **The joining term of the glued exponent on residual fields.** -/
theorem seamData_cross_residual {ħ : ℝ} (hħ : ħ ≠ 0) {g h : ℤ} (v : PairResidual P₁ P₂ g)
    (w : PairResidual P₁ P₂ h) :
    (G.seamData G₁ G₂ ħ hħ).cross (leftPoint _ v.1) (leftPoint _ w.2) =
      Complex.I / ħ * ((koszulSign ℝ g h * orderedSeamForm G G₁ G₂ w v : ℝ) : ℂ) := by
  rw [← G.sum_seam_residual G₁ G₂ v w _ fun q β =>
    (G.exists_seamPartner G₁ q (leftPoint _ v.1)).choose_spec β, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  show Complex.I * ħ * (-1) ^ (n + 1) * koszulSign ℂ ((n + 1 + (q : ℕ) : ℕ) : ℤ) (1 + (q : ℕ)) *
      koszulSign ℂ ((n + 1 + (q : ℕ) : ℕ) : ℤ) ((n + 1 + (q : ℕ) : ℕ) : ℤ) *
      (Complex.I / ħ) * (Complex.I / ħ * (effectiveAction G₂
        [seamFieldA G (G.exists_seamPartner G₁ q (leftPoint _ v.1)).choose, leftPoint _ w.2] : ℂ))
      = _
  have hk : ∀ a b : ℕ, koszulSign ℂ (a : ℤ) (b : ℤ) = (-1) ^ (a * b) := fun a b => by
    rcases Nat.even_or_odd (a * b) with hab | hab
    · rw [hab.neg_one_pow, koszulSign, Int.negOnePow_even _ (by exact_mod_cast hab)]
      simp
    · rw [hab.neg_one_pow, koszulSign, Int.negOnePow_odd _ (by exact_mod_cast hab)]
      simp
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  rw [show (1 : ℤ) + ((q : ℕ) : ℤ) = ((1 + (q : ℕ) : ℕ) : ℤ) by push_cast; rfl, hk, hk,
    pow_mul (-1 : ℂ) _ (n + 1 + (q : ℕ))]
  push_cast
  rcases Nat.even_or_odd (n + 1 + (q : ℕ)) with hπ | hπ <;>
    simp [hπ.neg_one_pow, pow_succ] <;> field_simp <;> simp [Complex.I_sq]

/-- **The glued exponent on two residual fields of the pieces** is `i/ħ` times the form of the
seam. -/
theorem seamData_glued_residual {ħ : ℝ} (hħ : ħ ≠ 0) {g h : ℤ} (v : PairResidual P₁ P₂ g)
    (w : PairResidual P₁ P₂ h) :
    (G.seamData G₁ G₂ ħ hħ).glued [leftEntry _ (leftPoint _ v.1), leftEntry _ (leftPoint _ w.1)] +
        (G.seamData G₁ G₂ ħ hħ).glued
          [leftEntry _ (leftPoint _ v.1), rightEntry _ (leftPoint _ w.2)] +
        (G.seamData G₁ G₂ ħ hħ).glued
          [rightEntry _ (leftPoint _ v.2), leftEntry _ (leftPoint _ w.1)] +
        (G.seamData G₁ G₂ ħ hħ).glued
          [rightEntry _ (leftPoint _ v.2), rightEntry _ (leftPoint _ w.2)] =
      Complex.I / ħ * (seamForm G G₁ G₂ g h v w : ℂ) := by
  rw [SeamData.glued_left_left, SeamData.glued_left_right, SeamData.glued_right_left,
    SeamData.glued_right_right, G.seamData_cross_residual G₁ G₂ hħ v w,
    G.seamData_cross_residual G₁ G₂ hħ w v]
  show Complex.I / ħ * (((0 : ℝ) + _ * (0 : ℝ) : ℝ) : ℂ) + _ + koszulSign ℂ g h * _ +
    Complex.I / ħ * (((0 : ℝ) + _ * (0 : ℝ) : ℝ) : ℂ) = _
  rw [show koszulSign ℂ g h = ((koszulSign ℝ g h : ℝ) : ℂ) by simp [koszulSign],
    koszulSign_comm h g]
  simp only [seamForm, mul_zero, add_zero, Complex.ofReal_zero, Complex.ofReal_add,
    Complex.ofReal_mul, zero_add]
  have hk : (koszulSign ℝ g h : ℂ) * (koszulSign ℝ g h : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, koszulSign_mul_self, Complex.ofReal_one]
  linear_combination Complex.I / ħ * (orderedSeamForm G G₁ G₂ v w : ℂ) * hk

end BVBFV.BoundaryGluing
