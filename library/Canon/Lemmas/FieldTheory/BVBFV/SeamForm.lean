/-
The quadratic form of the seam is a graded symmetric bilinear form of degree zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Identification
import Canon.Lemmas.FieldTheory.BVBFV.GradedPairing
import Canon.Lemmas.FieldTheory.BVBFV.Product

/-!
# The quadratic form of the seam

`seamForm` depends on the representatives only through their classes: it is linear in each
residual field, symmetric with the Koszul sign, sees the components `a₁` and `b₂` alone and pairs
only opposite degrees.  So it is a quadratic form of degree zero, as the fibre integral over the
redundant residual fields needs.

## Main results

* `BVBFV.BoundaryGluing.classSeamPairing`: the pairing of classes on the seam.
* `BVBFV.BoundaryGluing.seamBilin`: the form as a bilinear map.
* `BVBFV.BoundaryGluing.seamForm_eq_seamBilin`
* `BVBFV.BoundaryGluing.add_eq_zero_of_seamBilin_ne_zero`, `seamBilin_symm`
-/

open scoped Manifold ContDiff
open Manifold Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n}

theorem compA_apply {P : PolarisedManifold n} {g : ℤ} {p : ℕ} (h : (p : ℤ) = 1 - g)
    (v : ResidualFields P g) :
    compA P g p v = v.1 ⟨p, h⟩ := by
  rw [compA, dif_pos h]
  rfl

theorem compB_apply {P : PolarisedManifold n} {g : ℤ} {q : ℕ} (h : (q : ℤ) = (n : ℤ) - 1 - g)
    (v : ResidualFields P g) :
    compB P g q v = v.2 ⟨q, h⟩ := by
  rw [compB, dif_pos h]
  rfl

/-- The components `a₁` and `b₂`, which the form of the seam sees. -/
def seamPart (P₁ P₂ : PolarisedManifold n) (g : ℤ) :
    PairResidual P₁ P₂ g →ₗ[ℝ] ShiftedPart P₁.cohomologyA P₂.cohomologyB ((n : ℤ) - 1) g where
  toFun v := (v.1.1, v.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace BoundaryGluing

variable (G : BoundaryGluing P₁ P₂ P)

/-- The pairing of classes on the seam. -/
def classSeamPairing (p q : ℕ) : P₂.cohomologyB q →ₗ[ℝ] P₁.cohomologyA p →ₗ[ℝ] ℝ :=
  (G.exists_seamPairing p q).choose

theorem classSeamPairing_apply {p q : ℕ} (β : P₂.closedB q) (α : P₁.closedA p) :
    G.classSeamPairing p q (P₂.classB q β) (P₁.classA p α) = integral (𝓡 n) G.seamOrientation
      (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β.1.1)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1)) :=
  (G.exists_seamPairing p q).choose_spec β α

theorem classSeamPairing_eq_zero {p q : ℕ} (h : q + p ≠ n) : G.classSeamPairing p q = 0 := by
  refine LinearMap.ext fun y => LinearMap.ext fun x => ?_
  obtain ⟨β, rfl⟩ := classB_surjective P₂ _ y
  obtain ⟨α, rfl⟩ := classA_surjective P₁ _ x
  rw [classSeamPairing_apply, integral, dif_neg (by rw [finrank_euclideanSpace_fin]; omega)]
  rfl

/-- One order of the form of the seam, as a bilinear form. -/
def seamLinear (g h : ℤ) : PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ h →ₗ[ℝ] ℝ :=
  (crossPairing ((n : ℤ) - 1) (fun p q => seamSign n q p • G.classSeamPairing p q) g h).compl₁₂
    (seamPart P₁ P₂ g) (seamPart P₁ P₂ h)

/-- The form of the seam, as a bilinear form. -/
def seamBilin (g h : ℤ) : PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ h →ₗ[ℝ] ℝ :=
  G.seamLinear g h + koszulSign ℝ g h • (G.seamLinear h g).flip

theorem seamLinear_apply {g h : ℤ} {p q : ℕ} (hq : (q : ℤ) = (n : ℤ) - 1 - g)
    (hp : (p : ℤ) = 1 - h) (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h) :
    G.seamLinear g h v w =
      seamSign n q p * G.classSeamPairing p q (v.2.2 ⟨q, hq⟩) (w.1.1 ⟨p, hp⟩) :=
  crossPairing_apply (A := P₁.cohomologyA) (B := P₂.cohomologyB) ((n : ℤ) - 1)
    (fun p q => seamSign n q p • G.classSeamPairing p q) hq hp _ _

/-- The form vanishes as soon as every term does. -/
theorem seamLinear_eq_zero {g h : ℤ} {v : PairResidual P₁ P₂ g} {w : PairResidual P₁ P₂ h}
    (H : ∀ p q : ℕ, (q : ℤ) = (n : ℤ) - 1 - g → (p : ℤ) = 1 - h → q + p = n →
      G.classSeamPairing p q (compB P₂ g q v.2) (compA P₁ h p w.1) = 0) :
    G.seamLinear g h v w = 0 := by
  by_cases hq : 0 ≤ (n : ℤ) - 1 - g
  · by_cases hp : 0 ≤ 1 - h
    · have hq' := Int.toNat_of_nonneg hq
      have hp' := Int.toNat_of_nonneg hp
      rw [G.seamLinear_apply hq' hp']
      by_cases hpq : ((n : ℤ) - 1 - g).toNat + (1 - h).toNat = n
      · have h' := H _ _ hq' hp' hpq
        rw [compB_apply hq', compA_apply hp'] at h'
        rw [h', mul_zero]
      · rw [G.classSeamPairing_eq_zero hpq, LinearMap.zero_apply, LinearMap.zero_apply, mul_zero]
    · rw [seamLinear, LinearMap.compl₁₂_apply, crossPairing, dif_pos hq, dif_neg hp]
      rfl
  · rw [seamLinear, LinearMap.compl₁₂_apply, crossPairing, dif_neg hq]
    rfl

theorem seamBilin_apply (g h : ℤ) (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h) :
    G.seamBilin g h v w =
      G.seamLinear g h v w + koszulSign ℝ g h * G.seamLinear h g w v :=
  rfl

theorem seamBilin_eq_zero_of_add_ne {g h : ℤ} (hgh : g + h ≠ 0) :
    G.seamBilin g h = 0 := by
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  rw [seamBilin_apply, G.seamLinear_eq_zero fun p q _ _ _ => absurd hgh (by omega),
    G.seamLinear_eq_zero fun p q _ _ _ => absurd hgh (by omega), mul_zero, add_zero]
  rfl

/-- **The quadratic form of the seam has degree zero.** -/
theorem add_eq_zero_of_seamBilin_ne_zero {g h : ℤ} {v : PairResidual P₁ P₂ g}
    {w : PairResidual P₁ P₂ h} (hne : G.seamBilin g h v w ≠ 0) : g + h = 0 :=
  by_contra fun hgh => hne (by rw [G.seamBilin_eq_zero_of_add_ne hgh]; rfl)

/-- **The quadratic form of the seam is graded symmetric.** -/
theorem seamBilin_symm (g h : ℤ) (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h) :
    G.seamBilin g h v w = koszulSign ℝ g h * G.seamBilin h g w v := by
  rw [seamBilin_apply, seamBilin_apply, mul_add, ← mul_assoc, koszulSign_comm h g,
    koszulSign_mul_self]
  ring

theorem seamBilin_eq_zero_of_seamPart {g h : ℤ} {v : PairResidual P₁ P₂ g}
    {w : PairResidual P₁ P₂ h} (h0 : seamPart P₁ P₂ g v = 0 ∨ seamPart P₁ P₂ h w = 0) :
    G.seamBilin g h v w = 0 := by
  simp only [seamBilin_apply, seamLinear, LinearMap.compl₁₂_apply]
  rcases h0 with h0 | h0 <;> simp [h0]

/-- The ordered form of the seam is bilinear. -/
theorem orderedSeamForm_eq (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {g h : ℤ}
    (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h) :
    orderedSeamForm G G₁ G₂ v w = G.seamLinear g h v w := by
  by_cases hq : 0 ≤ (n : ℤ) - 1 - g
  · by_cases hp : 0 ≤ 1 - h
    · have hq' := Int.toNat_of_nonneg hq
      have hp' := Int.toNat_of_nonneg hp
      rw [orderedSeamForm, finsum_eq_single _ ⟨_, hq'⟩ fun k hk =>
          absurd (Subsingleton.elim _ _) hk,
        finsum_eq_single _ ⟨_, hp'⟩ fun k hk => absurd (Subsingleton.elim _ _) hk,
        ← G.classSeamPairing_apply, G₂.classB_repB, G₁.classA_repA, G.seamLinear_apply hq' hp']
    · have : IsEmpty {k : ℕ // (k : ℤ) = 1 - h} := ⟨fun k => by have := k.2; omega⟩
      rw [orderedSeamForm, seamLinear, LinearMap.compl₁₂_apply, crossPairing, dif_pos hq,
        dif_neg hp]
      simp only [finsum_of_isEmpty, finsum_zero]
      rfl
  · have : IsEmpty {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g} := ⟨fun k => by have := k.2; omega⟩
    rw [orderedSeamForm, seamLinear, LinearMap.compl₁₂_apply, crossPairing, dif_neg hq,
      finsum_of_isEmpty]
    rfl

/-- The form of the seam is bilinear, and independent of the representatives. -/
theorem seamForm_eq (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) (g h : ℤ)
    (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h) :
    seamForm G G₁ G₂ g h v w = G.seamBilin g h v w := by
  rw [seamForm, seamBilin_apply, orderedSeamForm_eq, orderedSeamForm_eq]

/-- **The quadratic form of the seam is bilinear.** -/
theorem seamForm_eq_seamBilin (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) :
    seamForm G G₁ G₂ = fun g h v w => G.seamBilin g h v w :=
  funext fun g => funext fun h => funext fun v => funext fun w => G.seamForm_eq G₁ G₂ g h v w

end BoundaryGluing

end BVBFV
