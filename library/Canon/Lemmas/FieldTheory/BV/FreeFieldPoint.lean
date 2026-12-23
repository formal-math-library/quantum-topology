/-
Free theories without differential on a point.
-/
import Canon.FieldTheory.BV.ClassicalTheory
import Canon.Lemmas.FieldTheory.BV.Point

/-!
# Free theories on a point

Graded vector spaces with a pairing of degree `-1`, as theories on the point `ℝ⁰` with zero
differential: a doublet in degrees `0`, `1`, two doublets, and a quartet in degrees `-1` to `2`;
two doublets of which the first has a mass.
-/

open scoped Manifold ContDiff Matrix
open MeasureTheory Finset

noncomputable section

namespace BVTheory.Models

open PointModel

variable {N : ℕ}

/-- The theory of a graded vector space with a pairing of degree `-1` and no differential. -/
abbrev pointTheory (deg : Fin N → ℤ) (w k : Matrix (Fin N) (Fin N) ℝ)
    (h0 : ∀ a b, deg a + deg b ≠ 1 → w a b = 0)
    (hs : ∀ a b, w b a = -((-1 : ℝ) ^ (deg a * deg b) * w a b))
    (hk : ∀ a c, ∑ b, (-1 : ℝ) ^ deg a * k a b * w b c = (1 : Matrix (Fin N) (Fin N) ℝ) a c) :
    ClassicalTheory 0 Pt where
  bundle := PointModel.bundle deg
  density := volume
  isSmoothPositiveDensity := isSmoothPositiveDensity_volume
  pairing _ := w
  coevaluation _ := k
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp
  coevaluation_eq _ := by simp
  pairing_eq_zero _ := h0
  pairing_swap _ := hs
  coevaluation_pairing _ := hk
  differential := matOp 0
  isEllipticComplex := isEllipticComplex_matOp _ (fun a c h => absurd rfl h) (by simp)
  pairing_differential p u v _ _ _ _ _ := by
    simp [pairingIntegral, integral_point, matOp]
  interaction := 0
  interaction_eq_zero _ _ := rfl
  isDistribution_interaction k := ⟨fun _ _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => contDiff_const⟩
  isSymmetric_interaction _ _ _ _ := rfl
  isOfDegree_interaction _ _ _ _ := rfl
  isLocalFunctional_interaction k := ⟨fun _ _ => 0, ⟨0,
    ⟨fun _ _ => contMDiff_const, fun _ _ _ _ => by funext; simp, fun _ _ _ => by funext; simp,
      fun fs hl _ u _ => by
        obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hl
        funext x
        simp [iteratedCommutator, commutator]⟩⟩, fun _ _ => by simp⟩
  master_equation m w _ := by
    simp [opDerivation, bracketId, crossId, castFunctional, matOp]

/-- A field and its antifield. -/
abbrev doublet : ClassicalTheory 0 Pt :=
  pointTheory ![0, 1] !![0, 1; -1, 0] !![0, -1; -1, 0]
    (fun a b h => by fin_cases a <;> fin_cases b <;> simp at h ⊢)
    (fun a b => by fin_cases a <;> fin_cases b <;> simp)
    (fun a c => by fin_cases a <;> fin_cases c <;> simp [Fin.sum_univ_two])

/-- Two fields and their antifields. -/
abbrev twoDoublets : ClassicalTheory 0 Pt :=
  pointTheory ![0, 0, 1, 1] !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]
    !![0, 0, -1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, -1, 0, 0]
    (fun a b h => by fin_cases a <;> fin_cases b <;> simp at h ⊢)
    (fun a b => by fin_cases a <;> fin_cases b <;> simp)
    (fun a c => by fin_cases a <;> fin_cases c <;> simp [Fin.sum_univ_four])

/-- A ghost, a field and their antifields. -/
abbrev quartet : ClassicalTheory 0 Pt :=
  pointTheory ![-1, 0, 1, 2] !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
    !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0]
    (fun a b h => by fin_cases a <;> fin_cases b <;> simp at h ⊢)
    (fun a b => by fin_cases a <;> fin_cases b <;> simp)
    (fun a c => by fin_cases a <;> fin_cases c <;> simp [Fin.sum_univ_four])

/-- The mass of the first of two fields. -/
def firstMass : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]

/-- Two doublets of which the first is massive. -/
abbrev massiveDoublets : ClassicalTheory 0 Pt where
  toPairedBundle := twoDoublets.toPairedBundle
  differential := matOp (deg := ![0, 0, 1, 1]) firstMass
  isEllipticComplex := isEllipticComplex_matOp _
    (fun a c h => by fin_cases a <;> fin_cases c <;> simp [firstMass] at h ⊢)
    (by ext a c; fin_cases a <;> fin_cases c <;>
      simp [firstMass, Matrix.mul_apply, Fin.sum_univ_four])
  pairing_differential p u v _ _ _ _ hu := by
    simp only [pairingIntegral, integral_point]
    by_cases hp : (0 : ℤ) = p
    · subst hp
      simp [matOp, firstMass, Fin.sum_univ_four, Matrix.mulVec, dotProduct]
    · have h0 : u 0 0 = 0 := hu 0 0 (by simpa using hp)
      simp [matOp, firstMass, Fin.sum_univ_four, Matrix.mulVec, dotProduct, h0]
  interaction := twoDoublets.interaction
  interaction_eq_zero := twoDoublets.interaction_eq_zero
  isDistribution_interaction := twoDoublets.isDistribution_interaction
  isSymmetric_interaction := twoDoublets.isSymmetric_interaction
  isOfDegree_interaction := twoDoublets.isOfDegree_interaction
  isLocalFunctional_interaction := twoDoublets.isLocalFunctional_interaction
  master_equation m w _ := by
    simp [opDerivation, bracketId, crossId, castFunctional]

/-- A map from the second antifield to the first field alone. -/
def crossGauge : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The matrix that moves the antifield of a doublet to degree `0`. -/
def doubletGauge : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- An antisymmetric map from the fields of two doublets to their antifields. -/
def raisingGauge : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0; -1, 0, 0, 0]

/-- A chain of maps down the quartet, whose square is not zero. -/
def chainGauge : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]

theorem pairing_doubletGauge (p : ℤ) (u v : Pt → Fin 2 → ℝ)
    (hu : ∀ x a, doublet.bundle.degree a ≠ p → u x a = 0) :
    pairingIntegral doublet.density doublet.pairing (matOp (deg := ![0, 1]) doubletGauge u) v =
      (-1 : ℝ) ^ p *
        pairingIntegral doublet.density doublet.pairing u (matOp (deg := ![0, 1]) doubletGauge v) := by
  simp only [pairingIntegral, integral_point]
  rcases eq_or_ne (u 0 1) 0 with h | h
  · simp [matOp, doubletGauge, Fin.sum_univ_two, Matrix.mulVec, dotProduct, h]
  · have hp : (1 : ℤ) = p := by
      by_contra hne
      exact h (hu 0 1 (by simpa using hne))
    subst hp
    simp [matOp, doubletGauge, Fin.sum_univ_two, Matrix.mulVec, dotProduct]

theorem pairing_raisingGauge (p : ℤ) (u v : Pt → Fin 4 → ℝ)
    (hu : ∀ x a, twoDoublets.bundle.degree a ≠ p → u x a = 0) :
    pairingIntegral twoDoublets.density twoDoublets.pairing
        (matOp (deg := ![0, 0, 1, 1]) raisingGauge u) v =
      (-1 : ℝ) ^ p * pairingIntegral twoDoublets.density twoDoublets.pairing u
        (matOp (deg := ![0, 0, 1, 1]) raisingGauge v) := by
  simp only [pairingIntegral, integral_point]
  by_cases hp : (0 : ℤ) = p
  · subst hp
    simp [matOp, raisingGauge, Fin.sum_univ_four, Matrix.mulVec, dotProduct]
    ring
  · have h0 : u 0 0 = 0 := hu 0 0 (by simpa using hp)
    have h1 : u 0 1 = 0 := hu 0 1 (by simpa using hp)
    simp [matOp, raisingGauge, Fin.sum_univ_four, Matrix.mulVec, dotProduct, h0, h1]

theorem pairing_chainGauge (p : ℤ) (u v : Pt → Fin 4 → ℝ)
    (hu : ∀ x a, quartet.bundle.degree a ≠ p → u x a = 0) :
    pairingIntegral quartet.density quartet.pairing
        (matOp (deg := ![-1, 0, 1, 2]) chainGauge u) v =
      (-1 : ℝ) ^ p * pairingIntegral quartet.density quartet.pairing u
        (matOp (deg := ![-1, 0, 1, 2]) chainGauge v) := by
  simp only [pairingIntegral, integral_point]
  have h : ∀ a : Fin 4, u 0 a ≠ 0 → (![-1, 0, 1, 2] : Fin 4 → ℤ) a = p := fun a ha => by
    by_contra hne
    exact ha (hu 0 a hne)
  rcases eq_or_ne p 0 with rfl | h0
  · have h2 : u 0 2 = 0 := hu 0 2 (by simp)
    have h3 : u 0 3 = 0 := hu 0 3 (by simp)
    simp [matOp, chainGauge, Fin.sum_univ_four, Matrix.mulVec, dotProduct, h2, h3]
  rcases eq_or_ne p 1 with rfl | h1
  · have h1' : u 0 1 = 0 := hu 0 1 (by simp)
    have h3 : u 0 3 = 0 := hu 0 3 (by simp)
    simp [matOp, chainGauge, Fin.sum_univ_four, Matrix.mulVec, dotProduct, h1', h3]
  rcases eq_or_ne p 2 with rfl | h2
  · have h1' : u 0 1 = 0 := hu 0 1 (by simp)
    have h2' : u 0 2 = 0 := hu 0 2 (by simp)
    simp [matOp, chainGauge, Fin.sum_univ_four, Matrix.mulVec, dotProduct, h1', h2']
  · have e1 : u 0 1 = 0 := hu 0 1 (by simpa using Ne.symm h0)
    have e2 : u 0 2 = 0 := hu 0 2 (by simpa using Ne.symm h1)
    have e3 : u 0 3 = 0 := hu 0 3 (by simpa using Ne.symm h2)
    simp [matOp, chainGauge, Fin.sum_univ_four, Matrix.mulVec, dotProduct, e1, e2, e3]

/-- On the point every operator of degree `0` that is linear in the fields is a generalised
Laplacian. -/
theorem isGeneralisedLaplacian_matOp {deg : Fin N → ℤ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : ∀ a c, A a c ≠ 0 → deg c = deg a) :
    IsGeneralisedLaplacian (matOp (deg := deg) A) where
  isFieldOperator := isFieldOperator_matOp A 0 fun a c h => by rw [add_zero, hA a c h]
  isDiffOp := isDiffOpOfOrder_matOp A 2
  exists_metric x := by
    refine ⟨0, fun φ hφ => absurd ?_ hφ, fun f _ v => ?_⟩
    · refine ContinuousLinearMap.ext fun (y : Pt) => ?_
      rw [Subsingleton.elim y 0]
      exact map_zero (φ : Pt →L[ℝ] ℝ)
    · rw [FieldOp.symbol]
      simp only [List.replicate_succ, List.replicate_zero]
      erw [iteratedCommutator_matOp A f [f] fun _ => v]
      refine Eq.symm ?_
      show (-2 * (0 : QuadraticForm ℝ (TangentSpace (𝓡 0) x →L[ℝ] ℝ)) _) • _ = 0
      exact (congrArg (fun z : ℝ => (-2 * z) • _) (rfl : _ = (0 : ℝ))).trans (by simp)

/-- The functional `(t₀₁ + t₁₀)²`, which is not linear. -/
def mixedSquare : Functional doublet.bundle 2 :=
  fun t => (t (origin 2) ![0, 1] + t (origin 2) ![1, 0]) * (t (origin 2) ![0, 1] + t (origin 2) ![1, 0])

end BVTheory.Models
