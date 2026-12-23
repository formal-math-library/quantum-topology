/-
The symmetry of the residual fields which reverses the quadratic form of the seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.FieldTheory.BVBFV.SeamForm
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Bases

/-!
# The reversal of the quadratic form of the seam

The sign change of the classes in `H(M, ∂₂M)` reverses the BV pairing and the quadratic form
of the seam, commutes with compatible identifications and so keeps the orthogonal of their image.

## Main results

* `BVBFV.IsResidualPairing.pairing_classReversal`
* `BVBFV.BoundaryGluing.seamBilin_classReversal`
* `BVBFV.BoundaryGluing.classReversal_mem_orthogonal`
-/

open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- The sign change of the classes in `H(M, ∂₂M)`. -/
def classReversal (P : PolarisedManifold n) (g : ℤ) :
    ResidualFields P g →ₗ[ℝ] ResidualFields P g where
  toFun v := (v.1, -v.2)
  map_add' v w := Prod.ext rfl (neg_add v.2 w.2)
  map_smul' c v := Prod.ext rfl (smul_neg c v.2).symm

variable {P P₁ P₂ : PolarisedManifold n}

theorem classReversal_residualA (p : ℕ) (x : P.cohomologyA p) :
    classReversal P _ (residualA P p x) = residualA P p x :=
  Prod.ext rfl neg_zero

theorem classReversal_residualB (q : ℕ) (y : P.cohomologyB q) :
    classReversal P _ (residualB P q y) = -residualB P q y :=
  Prod.ext neg_zero.symm rfl

/-- **The BV pairing is reversed.** -/
theorem IsResidualPairing.pairing_classReversal
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ} (hb : IsResidualPairing P b)
    (g h : ℤ) (v : ResidualFields P g) (w : ResidualFields P h) :
    b g h (BVBFV.classReversal P g v) (BVBFV.classReversal P h w) = -b g h v w := by
  have hA : ∀ (p : ℕ) x h w, b (1 - p) h (residualA P p x) (BVBFV.classReversal P h w) =
      -b (1 - p) h (residualA P p x) w := fun p x h w =>
    LinearMap.congr_fun (congrFun (residual_ext P
      (f := fun h => b (1 - p) h (residualA P p x) ∘ₗ BVBFV.classReversal P h)
      (f' := fun h => -b (1 - p) h (residualA P p x))
      (fun p' x' => by simp [classReversal_residualA, hb.2.2.1])
      (fun q y => by simp [classReversal_residualB])) h) w
  have hB : ∀ (q : ℕ) y h w,
      b ((n : ℤ) - 1 - q) h (residualB P q y) (BVBFV.classReversal P h w) =
        b ((n : ℤ) - 1 - q) h (residualB P q y) w := fun q y h w =>
    LinearMap.congr_fun (congrFun (residual_ext P
      (f := fun h => b ((n : ℤ) - 1 - q) h (residualB P q y) ∘ₗ BVBFV.classReversal P h)
      (f' := fun h => b ((n : ℤ) - 1 - q) h (residualB P q y))
      (fun p x => by simp [classReversal_residualA])
      (fun q' y' => by simp [classReversal_residualB, hb.2.2.2.1])) h) w
  exact LinearMap.congr_fun (congrFun (residual_ext P
    (f := fun g => (b g h).flip (BVBFV.classReversal P h w) ∘ₗ BVBFV.classReversal P g)
    (f' := fun g => -(b g h).flip w)
    (fun p x => by simp [classReversal_residualA, hA])
    (fun q y => by simp [classReversal_residualB, hB])) g) v

namespace BoundaryGluing

/-- The sign change of the classes of the second kind of both pieces. -/
def pairReversal (P₁ P₂ : PolarisedManifold n) (g : ℤ) :
    PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ g :=
  (classReversal P₁ g).prodMap (classReversal P₂ g)

variable (G : BoundaryGluing P₁ P₂ P)

/-- **The quadratic form of the seam is reversed.** -/
theorem seamBilin_classReversal (g h : ℤ) (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h) :
    G.seamBilin g h (pairReversal P₁ P₂ g v) (pairReversal P₁ P₂ h w) =
      -G.seamBilin g h v w := by
  have h0 : ∀ {g h : ℤ} (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h),
      G.seamLinear g h (pairReversal P₁ P₂ g v) (pairReversal P₁ P₂ h w) =
        -G.seamLinear g h v w := fun {g h} v w => by
    simp only [seamLinear, LinearMap.compl₁₂_apply]
    have e₁ := crossPairing_eq_zero (A := P₁.cohomologyA) (B := P₂.cohomologyB) ((n : ℤ) - 1)
      (fun p q => seamSign n q p • G.classSeamPairing p q)
      (seamPart P₁ P₂ g (pairReversal P₁ P₂ g v) + seamPart P₁ P₂ g v)
      (seamPart P₁ P₂ h (pairReversal P₁ P₂ h w)) (Or.inl (neg_add_cancel v.2.2))
    have e₂ := crossPairing_eq_zero (A := P₁.cohomologyA) (B := P₂.cohomologyB) ((n : ℤ) - 1)
      (fun p q => seamSign n q p • G.classSeamPairing p q)
      (seamPart P₁ P₂ g v) (seamPart P₁ P₂ h (pairReversal P₁ P₂ h w) - seamPart P₁ P₂ h w)
      (Or.inr (sub_self w.1.1))
    rw [map_add, LinearMap.add_apply] at e₁
    rw [map_sub] at e₂
    linarith
  rw [seamBilin_apply, seamBilin_apply, h0, h0, mul_neg, neg_add]

/-- The pairing of the two pieces is reversed. -/
theorem pairForm_classReversal
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    (h₁ : IsResidualPairing P₁ b₁) (h₂ : IsResidualPairing P₂ b₂) (g h : ℤ)
    (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h) :
    pairForm b₁ b₂ g h (pairReversal P₁ P₂ g v) (pairReversal P₁ P₂ h w) =
      -pairForm b₁ b₂ g h v w := by
  simp [pairForm, pairReversal, h₁.pairing_classReversal, h₂.pairing_classReversal, add_comm]

variable {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}

/-- A compatible identification commutes with the reversals. -/
theorem pairReversal_identification (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) (g : ℤ)
    (y : ResidualFields P g) :
    pairReversal P₁ P₂ g (Φ g y) = Φ g (classReversal P g y) := by
  let yA : ResidualFields P g := (y.1, 0)
  let yB : ResidualFields P g := (0, y.2)
  have hy : y = yA + yB := Prod.ext (add_zero y.1).symm (zero_add y.2).symm
  have hy' : classReversal P g y = yA - yB := Prod.ext (sub_zero y.1).symm (zero_sub y.2).symm
  obtain ⟨hA₁, hA₂⟩ := hΦ.2.1 g yA rfl
  obtain ⟨hB₁, hB₂⟩ := hΦ.2.2.1 g yB rfl
  have eA : pairReversal P₁ P₂ g (Φ g yA) = Φ g yA :=
    Prod.ext (Prod.ext rfl ((congrArg Neg.neg hA₁).trans (neg_zero.trans hA₁.symm)))
      (Prod.ext rfl ((congrArg Neg.neg hA₂).trans (neg_zero.trans hA₂.symm)))
  have eB : pairReversal P₁ P₂ g (Φ g yB) = -Φ g yB :=
    Prod.ext (Prod.ext (hB₁.trans ((congrArg Neg.neg hB₁).trans neg_zero).symm) rfl)
      (Prod.ext (hB₂.trans ((congrArg Neg.neg hB₂).trans neg_zero).symm) rfl)
  rw [hy', hy, map_add, map_add, map_sub, eA, eB, sub_eq_add_neg]

/-- **The reversal keeps the orthogonal of the image** of a compatible identification. -/
theorem classReversal_mem_orthogonal (h₁ : IsResidualPairing P₁ b₁) (h₂ : IsResidualPairing P₂ b₂)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) {g : ℤ} {v : PairResidual P₁ P₂ g}
    (hv : v ∈ orthogonal (pairForm b₁ b₂) (fun g => LinearMap.range (Φ g)) g) :
    pairReversal P₁ P₂ g v ∈ orthogonal (pairForm b₁ b₂) (fun g => LinearMap.range (Φ g)) g := by
  rw [mem_orthogonal_iff] at hv ⊢
  rintro h _ ⟨y, rfl⟩
  have e : classReversal P h (classReversal P h y) = y := Prod.ext rfl (neg_neg y.2)
  rw [← e, ← G.pairReversal_identification hΦ, pairForm_classReversal h₁ h₂,
    hv h _ ⟨_, rfl⟩, neg_zero]

end BoundaryGluing

end BVBFV
