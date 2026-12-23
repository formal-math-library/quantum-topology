/-
Contraction along the seam as contraction of two Gaussians.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.ActionQuadratic
import Canon.Lemmas.FieldTheory.BVBFV.Glued.SeamForms
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Wick

/-!
# The seam as common fields of the two pieces

The fields on the seam are common fields of the two effective actions in the sense of Wick's
rule, and the contraction along the seam of the two exponentials exists, is unique, and is the
sum over all contractions.

## Main definitions and results

* `BVBFV.BoundaryGluing.seamData`: the seam as common fields.
* `BVBFV.BoundaryGluing.isSeamContraction_iff`: contraction along the seam.
-/

open scoped Manifold ContDiff
open Finset Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- A form on the seam of the second piece as an `𝔸`-field of that piece. -/
def seamInclusionA (q : ℕ) :
    formsOn P₂ (range G.seam₂) q →ₗ[ℝ] formsOn P₂ P₂.aPart q :=
  Submodule.inclusion fun _ h => ⟨h.1, fun y hy => h.2 y fun hr => hy (G.seam₂_spec.2.2.2.2 hr)⟩

/-- The inclusion gives the seam fields. -/
theorem seamInclusionA_point {q : ℕ} (J : formsOn P₂ (range G.seam₂) q) :
    (⟨Sum.inr (Sum.inl q), G.seamInclusionA q J⟩ : (stateFields P₂).Point) = seamFieldA G J :=
  rfl

/-- Degrees differing by an even number give the same signs. -/
theorem koszulSign_eq_of_even_sub {b d d' : ℤ} (h : Even (d - d')) :
    koszulSign ℂ b d = koszulSign ℂ b d' := by
  rw [show d = d' + (d - d') by ring, koszulSign_add_right, koszulSign_of_even b h, mul_one]

variable (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) (ħ : ℝ)

/-- The seam as common fields of the exponents of the two pieces, with the two-point value and
the signs of the contraction along the seam. -/
def seamData (hħ : ħ ≠ 0) : SeamData (stateFields P₁) (stateFields P₂) (Fin (n + 1)) where
  parity q := ((n + 1 + (q : ℕ) : ℕ) : ℤ)
  A q := formsOn P₁ (range G.seam₁) (q : ℕ)
  B q := formsOn P₂ (range G.seam₂) (n - (q : ℕ))
  P := G.seamPairing
  nondegenerate q := G.eq_zero_of_forall_seamIntegral_eq_zero
    (Nat.add_sub_of_le (Nat.lt_succ_iff.1 q.2))
  first q β := seamFieldB G β
  degree_first q β b := by
    refine koszulSign_eq_of_even_sub ?_
    show Even ((n : ℤ) - 1 - ((q : ℕ) : ℤ) - ((n + 1 + (q : ℕ) : ℕ) : ℤ))
    exact ⟨-1 - ((q : ℕ) : ℤ), by push_cast; ring⟩
  secondIndex q := Sum.inr (Sum.inl (n - (q : ℕ)))
  second q := G.seamInclusionA (n - (q : ℕ))
  degree_second q b := by
    refine koszulSign_eq_of_even_sub ?_
    show Even ((1 : ℤ) - ((n - (q : ℕ) : ℕ) : ℤ) - ((n + 1 + (q : ℕ) : ℕ) : ℤ))
    exact ⟨-(n : ℤ), by rw [Nat.cast_sub (Nat.lt_succ_iff.1 q.2)]; push_cast; ring⟩
  S₁ := (Complex.I / (ħ : ℂ)) • complexAction G₁
  quadratic₁ := isQuadratic_complexAction G₁ _
  isotropic₁ q q' a a' := by
    show Complex.I / (ħ : ℂ) * (((0 : ℝ) + _ * (0 : ℝ) : ℝ) : ℂ) = 0
    simp
  S₂ := (Complex.I / (ħ : ℂ)) • complexAction G₂
  quadratic₂ := isQuadratic_complexAction G₂ _
  isotropic₂ q q' a a' := by
    show Complex.I / (ħ : ℂ) * (((0 : ℝ) + _ * (0 : ℝ) : ℝ) : ℂ) = 0
    simp
  lam := Complex.I / (ħ : ℂ)
  lam_ne_zero := div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  ν := Complex.I * ħ * (-1) ^ (n + 1)
  ε q := koszulSign ℂ ((n + 1 + (q : ℕ) : ℕ) : ℤ) (1 + (q : ℕ))
  partner y q := (G.exists_seamPartner G₁ q y).choose
  partner_spec y q β := congrArg (fun r : ℝ => Complex.I / (ħ : ℂ) * (r : ℂ))
    ((G.exists_seamPartner G₁ q y).choose_spec β)

variable {ħ} (hħ : ħ ≠ 0)

/-- The exponential of the first exponent. -/
theorem exp_seamData_S₁ : exp (G.seamData G₁ G₂ ħ hħ).S₁ = actionExponential G₁ ħ :=
  (actionExponential_eq G₁ ħ).symm

/-- The exponential of the second exponent. -/
theorem exp_seamData_S₂ : exp (G.seamData G₁ G₂ ħ hħ).S₂ = actionExponential G₂ ħ :=
  (actionExponential_eq G₂ ħ).symm

/-- The sign of the contraction along the seam is that of Wick's rule. -/
theorem contractionSign_eq_crossSign {k : ℕ} (q : Fin k → Fin (n + 1)) (e : ℤ) :
    contractionSign n q e = (G.seamData G₁ G₂ ħ hħ).crossSign q e := by
  rw [SeamData.crossSign, SeamData.totalParity, pairExponent]
  show _ = (∏ i, koszulSign ℂ ((n + 1 + (q i : ℕ) : ℕ) : ℤ) (1 + (q i : ℕ))) * _ * _
  simp only [fun i : Fin k => (koszulSign_one_mul (R := ℂ) ((n + 1 + (q i : ℕ) : ℕ) : ℤ)
    (1 + ((q i : ℕ) : ℤ))).symm, ← koszulSign_sum, ← koszulSign_add_right]
  rw [← koszulSign_one_mul (R := ℂ) (∑ i, (G.seamData G₁ G₂ ħ hħ).parity (q i)) e,
    ← koszulSign_add_right]
  simp only [contractionSign, koszulSign, one_mul]
  rfl

/-- Seam fields of degrees above the dimension of the seam vanish. -/
theorem seamFields_eq_zero_of_lt {k : ℕ} (q : Fin k → ℕ)
    (β : ∀ i, formsOn P₁ (range G.seam₁) (q i)) (a : List (stateFields P₁).Point) (i : Fin k)
    (hi : n < q i) {f : List (stateFields P₁).Point → ℂ}
    (hf : f ∈ formalFunctionals (stateFields P₁) ℂ) :
    f (List.ofFn (fun j => seamFieldB G (β j)) ++ a) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := i.2; omega⟩
  rw [formalFunctionals_ofFn_cons hf _ i]
  refine mul_eq_zero_of_right _ ?_
  set l := List.ofFn (fun j => seamFieldB G (β (i.succAbove j))) ++ a
  have hz : (β i).1 = 0 := funext fun y => PolarisedManifold.alternating_eq_zero hi _
  have hp : seamFieldB G (β i) = ⟨Sum.inr (Sum.inr (q i)), (0 : ℝ) • (seamFieldB G (β i)).2⟩ := by
    refine congrArg (Sigma.mk _) (Subtype.ext ?_)
    show (β i).1 = (0 : ℝ) • (β i).1
    rw [hz, smul_zero]
  rw [hp]
  exact (hf.2.1 [] l _ 0 _).trans (zero_smul ℝ _)

/-- More seam fields than entries give zero. -/
theorem actionExponential_seamFields_eq_zero (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)
    {ħ : ℝ} (hħ : ħ ≠ 0) {k : ℕ} (q : Fin k → ℕ)
    (β : ∀ i, formsOn P₁ (range G.seam₁) (q i)) {a : List (stateFields P₁).Point}
    (h : a.length < k) :
    actionExponential G₁ ħ (List.ofFn (fun j => seamFieldB G (β j)) ++ a) = 0 := by
  rw [← G.exp_seamData_S₁ G₁ G₂ hħ]
  by_cases hq : ∀ i, q i ≤ n
  · obtain ⟨q', rfl⟩ : ∃ q' : Fin k → Fin (n + 1), (fun i => ((q' i : Fin (n + 1)) : ℕ)) = q :=
      ⟨fun i => ⟨q i, Nat.lt_succ_iff.2 (hq i)⟩, rfl⟩
    exact (G.seamData G₁ G₂ ħ hħ).dependence_eq_zero q' h β
  · push Not at hq
    obtain ⟨i, hi⟩ := hq
    exact G.seamFields_eq_zero_of_lt q β a i hi (exp_mem (G.seamData G₁ G₂ ħ hħ).quadratic₁.1)

/-- **The contraction along the seam of multiples of the two exponentials** is the multiple of
the sum over all contractions. -/
theorem isSeamContraction_iff (c₁ c₂ : ℂ) (a : List (stateFields P₁).Point)
    (c : List (stateFields P₂).Point) (z : ℂ) :
    IsSeamContraction G ħ (c₁ • actionExponential G₁ ħ) (c₂ • actionExponential G₂ ħ) a c z ↔
      z = c₁ * c₂ * (G.seamData G₁ G₂ ħ hħ).wick a c := by
  have h0 := fun {k} => G.actionExponential_seamFields_eq_zero (k := k) G₁ G₂ hħ
  rw [← G.exp_seamData_S₁ G₁ G₂ hħ] at h0 ⊢
  rw [← G.exp_seamData_S₂ G₁ G₂ hħ]
  set d := G.seamData G₁ G₂ ħ hħ with hd
  have key : ∀ {k : ℕ} (q : Fin k → Fin (n + 1)) {T : ℕ} (coeff : Fin T → ℂ)
      (J : Fin T → ∀ i, formsOn P₂ (range G.seam₂) (n - (q i : ℕ))),
      (∀ β : ∀ i, formsOn P₁ (range G.seam₁) (q i : ℕ),
        (c₁ • exp d.S₁) (List.ofFn (fun i => seamFieldB G (β i)) ++ a) =
          ∑ t, coeff t * ∏ i, (seamIntegral G (β i) (J t i) : ℂ)) →
      c₁ * c₂ * d.contracted q a c = ∑ t, coeff t *
        (c₂ • exp d.S₂) (List.ofFn (fun i => seamFieldA G (J t i)) ++ c) := by
    intro k q T coeff J h
    have hP := fun i => d.nondegenerate (q i)
    have hrep : IsProductRep (d.pairings q) (fun β => ∑ _ : Unit, c₁ * d.dependence q a β)
        coeff J := fun β =>
      (Fintype.sum_unique fun _ : Unit => c₁ * d.dependence q a β).trans (h β)
    obtain ⟨-, hs⟩ := pairedValue_sum hP (fun _ : Unit => c₁)
      fun _ => d.isRepresentable_dependence q a
    have h1 := (hs (d.secondMap q c)).symm.trans (pairedValue_eq hP hrep _)
    rw [Fintype.sum_unique (ι := Unit)] at h1
    rw [SeamData.contracted, mul_right_comm, h1, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [d.secondMap_apply q c (J t)]
    show _ = coeff t * (c₂ * _)
    rw [mul_assoc, mul_comm _ c₂]
    rfl
  constructor
  · rintro ⟨K, T, coeff, J, hK, hrep, rfl⟩
    rw [d.wick_eq_sum c (le_max_right K a.length), mul_sum]
    refine Eq.trans ?_ (sum_subset (range_mono (by omega : K + 1 ≤ max K a.length + 1)) ?_)
    · refine sum_congr rfl fun k hk => ?_
      rw [mul_left_comm, mul_sum (a := c₁ * c₂)]
      refine congrArg _ (sum_congr rfl fun q _ => ?_)
      rw [Finset.mem_range] at hk
      rw [G.contractionSign_eq_crossSign G₁ G₂ hħ, mul_left_comm, ← key q (coeff k q) (J k q)
        (hrep k (by omega) q)]
    · intro k _ hk
      rw [Finset.mem_range] at hk
      rw [mul_left_comm, mul_sum (a := c₁ * c₂)]
      refine mul_eq_zero_of_right _ (sum_eq_zero fun q _ => ?_)
      rw [mul_left_comm]
      refine mul_eq_zero_of_right _ ((key q (T := 0) Fin.elim0 (fun t => t.elim0) fun β => ?_).trans
        (by simp))
      rw [hK k (by omega) _ β]
      simp
  · rintro rfl
    have hrep : ∀ k (q : Fin k → Fin (n + 1)), IsRepresentable (d.pairings q) (d.dependence q a) :=
      fun k q => d.isRepresentable_dependence q a
    choose T coeff J hJ using hrep
    have hJ' : ∀ k q (β : ∀ i, formsOn P₁ (range G.seam₁) ((q : Fin k → Fin (n + 1)) i : ℕ)),
        (c₁ • exp d.S₁) (List.ofFn (fun i => seamFieldB G (β i)) ++ a) =
          ∑ t, (c₁ * coeff k q t) * ∏ i, (seamIntegral G (β i) (J k q t i) : ℂ) := fun k q β => by
      simp only [mul_assoc, ← mul_sum]
      exact congrArg (c₁ * ·) (hJ k q β)
    refine ⟨a.length, T, fun k q t => c₁ * coeff k q t, J, fun k hk q β => ?_,
      fun k _ q β => hJ' k q β, ?_⟩
    · exact mul_eq_zero_of_right _ (h0 q β hk)
    rw [SeamData.wick, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, mul_sum (a := c₁ * c₂)]
    refine congrArg _ (sum_congr rfl fun q _ => ?_)
    rw [G.contractionSign_eq_crossSign G₁ G₂ hħ, mul_left_comm,
      key q (fun t => c₁ * coeff k q t) (J k q) (hJ' k q)]

end BVBFV.BoundaryGluing
