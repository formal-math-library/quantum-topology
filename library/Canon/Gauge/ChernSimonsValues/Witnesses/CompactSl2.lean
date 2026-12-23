/-
An `sl₂`-triple in the complexified Lie algebra of a compact group of matrices.
-/
import Canon.Gauge.ChernSimonsValues.Witnesses.Unitarian
import Canon.Lemmas.Gauge.Sl2Hermitian
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Gauge.Stabilizer
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Dynkin index of a compact group is positive

Let `G` be a compact group of complex matrices whose Lie algebra is not commutative.  Its
complexified Lie algebra contains an `sl₂`-triple, so that the Dynkin index of `G` is at least
`1`.

* The real span of the Lie algebra is closed under the commutator: it is stable under the
  conjugations by `exp (t Y)`, `Y` in the Lie algebra, and the derivative of
  `exp (t Y) X exp (-t Y)` at `t = 0` is `Y X - X Y`.
* By Weyl's unitarian trick a conjugate `S G S⁻¹` has a Lie algebra of skew-Hermitian matrices,
  so that the complex span of that Lie algebra is closed under the conjugate transpose; two
  elements `P`, `Q` of the Lie algebra that do not commute give the matrix `P + i Q`, which is
  not normal, and `Gauge.exists_isSl2Triple_of_conjTranspose_mem` applies.
-/

open scoped Matrix.Norms.L2Operator
open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Gauge

variable {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The real span of the Lie algebra of a group of matrices is closed under the commutator with
an element of the Lie algebra. -/
theorem mul_sub_mul_mem_span_lieAlgebra {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hY : Y ∈ lieAlgebra G) (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) :
    Y * X - X * Y ∈ Submodule.span ℝ (lieAlgebra G) := by
  have hmem : ∀ t : ℝ, NormedSpace.exp (t • Y) * X * NormedSpace.exp (t • (-Y)) ∈
      Submodule.span ℝ (lieAlgebra G) := by
    intro t
    have hcomm : Commute (t • Y) (t • (-Y)) :=
      ((Commute.refl Y).neg_right.smul_left t).smul_right t
    have e1 : NormedSpace.exp (t • Y) * NormedSpace.exp (t • (-Y)) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ hcomm, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
    have e2 : NormedSpace.exp (t • (-Y)) * NormedSpace.exp (t • Y) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ hcomm.symm, smul_neg, neg_add_cancel,
        NormedSpace.exp_zero]
    have hneg : NormedSpace.exp (t • (-Y)) ∈ G := by
      rw [smul_neg, ← neg_smul]
      exact hY (-t)
    exact units_conj_mem_span_lieAlgebra
      ⟨NormedSpace.exp (t • Y), NormedSpace.exp (t • (-Y)), e1, e2⟩ (hY t) hneg hX
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y)) Y 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-Y))) (-Y) 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Y) (0 : ℝ)
  have h3 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y) * X * NormedSpace.exp (t • (-Y)))
      (Y * X - X * Y) 0 := by
    have h := (h1.mul_const X).mul h2
    simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul, mul_neg] at h
    rw [sub_eq_add_neg]
    exact h
  have hcl : IsClosed (Submodule.span ℝ (lieAlgebra G) : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    Submodule.closed_of_finiteDimensional _
  refine hcl.mem_of_tendsto h3.tendsto_slope_zero (Filter.Eventually.of_forall fun t => ?_)
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem _) (hmem _))

/-- The complex span of the Lie algebra of a group of matrices is closed under the
commutator. -/
theorem mul_sub_mul_mem_span_complex_lieAlgebra {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ Submodule.span ℂ (lieAlgebra G)) (hY : Y ∈ Submodule.span ℂ (lieAlgebra G)) :
    X * Y - Y * X ∈ Submodule.span ℂ (lieAlgebra G) := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      exact Submodule.span_le_restrictScalars ℝ ℂ _
        (mul_sub_mul_mem_span_lieAlgebra hX (Submodule.subset_span hY))
    | zero => simp
    | add Y Z _ _ hY hZ =>
      rw [show X * (Y + Z) - (Y + Z) * X = (X * Y - Y * X) + (X * Z - Z * X) by
        rw [mul_add, add_mul]; abel]
      exact Submodule.add_mem _ hY hZ
    | smul c Y _ hY =>
      rw [show X * (c • Y) - (c • Y) * X = c • (X * Y - Y * X) by
        rw [mul_smul_comm, smul_mul_assoc, smul_sub]]
      exact Submodule.smul_mem _ c hY
  | zero => simp
  | add X Z _ _ hX hZ =>
    rw [show (X + Z) * Y - Y * (X + Z) = (X * Y - Y * X) + (Z * Y - Y * Z) by
      rw [mul_add, add_mul]; abel]
    exact Submodule.add_mem _ hX hZ
  | smul c X _ hX =>
    rw [show (c • X) * Y - Y * (c • X) = c • (X * Y - Y * X) by
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]]
    exact Submodule.smul_mem _ c hX

/-- **An `sl₂`-triple of a compact group.**  The complexified Lie algebra of a compact group of
matrices whose Lie algebra is not commutative contains an `sl₂`-triple. -/
theorem exists_isSl2Triple_span_lieAlgebra_of_isCompact
    (hG : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)))
    (hna : ∃ X ∈ lieAlgebra G, ∃ Y ∈ lieAlgebra G, X * Y ≠ Y * X) :
    ∃ h ∈ Submodule.span ℂ (lieAlgebra G), ∃ e ∈ Submodule.span ℂ (lieAlgebra G),
      ∃ f ∈ Submodule.span ℂ (lieAlgebra G), IsSl2Triple h e f := by
  obtain ⟨S, T, hST, hTS, hU⟩ := exists_conj_exp_mem_unitaryGroup G hG
  have hDinj := conjAlgHom_injective hST hTS
  set D := conjAlgHom hST hTS with hD
  let L : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    (Submodule.span ℂ (lieAlgebra G)).map D.toLinearMap
  have hskew : ∀ X ∈ lieAlgebra G, (D X)ᴴ = -D X := by
    intro X hX
    refine conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun t => ?_
    rw [exp_smul_algHom]
    exact hU X hX t
  have hbr : ∀ A ∈ L, ∀ B ∈ L, A * B - B * A ∈ L := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨A * B - B * A, mul_sub_mul_mem_span_complex_lieAlgebra hA hB, by simp⟩
  have hstar : ∀ A ∈ L, Aᴴ ∈ L := by
    rintro _ ⟨A, hA, rfl⟩
    induction hA using Submodule.span_induction with
    | mem X hX =>
      show (D X)ᴴ ∈ L
      rw [hskew X hX]
      exact L.neg_mem ⟨X, Submodule.subset_span hX, rfl⟩
    | zero => simp
    | add X Y _ _ hX hY =>
      simp only [map_add, conjTranspose_add]
      exact L.add_mem hX hY
    | smul c X _ hX =>
      simp only [map_smul, conjTranspose_smul]
      exact L.smul_mem _ hX
  obtain ⟨X, hX, Y, hY, hXY⟩ := hna
  have hna' : ∃ A ∈ L, A * Aᴴ ≠ Aᴴ * A := by
    refine ⟨D (X + Complex.I • Y), ⟨_, Submodule.add_mem _ (Submodule.subset_span hX)
      (Submodule.smul_mem _ _ (Submodule.subset_span hY)), rfl⟩, fun h => hXY (hDinj ?_)⟩
    have hP := hskew X hX
    have hQ := hskew Y hY
    simp only [map_add, map_smul, conjTranspose_add, conjTranspose_smul, hP, hQ,
      Complex.star_def, Complex.conj_I, neg_smul_neg] at h
    rw [map_mul, map_mul]
    have h2 : (2 * Complex.I) • (D X * D Y - D Y * D X) = 0 := by
      simp only [add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm] at h
      linear_combination (norm := module) h
    rcases smul_eq_zero.mp h2 with h3 | h3
    · simp at h3
    · exact sub_eq_zero.mp h3
  obtain ⟨h, hh, e, he, f, hf, t⟩ := exists_isSl2Triple_of_conjTranspose_mem L hbr hstar hna'
  obtain ⟨h', hh', rfl⟩ := hh
  obtain ⟨e', he', rfl⟩ := he
  obtain ⟨f', hf', rfl⟩ := hf
  exact ⟨h', hh', e', he', f', hf', (isSl2Triple_algHom_iff hDinj).mp t⟩

/-- **The Dynkin index of a compact group is positive.**  A compact group of matrices whose Lie
algebra is not commutative has Dynkin index at least `1`. -/
theorem one_le_dynkinIndex_of_isCompact
    (hG : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)))
    (hna : ∃ X ∈ lieAlgebra G, ∃ Y ∈ lieAlgebra G, X * Y ≠ Y * X) : 1 ≤ dynkinIndex G := by
  obtain ⟨h, hh, e, he, f, hf, t⟩ := exists_isSl2Triple_span_lieAlgebra_of_isCompact hG hna
  obtain ⟨j, -, -, h1⟩ := DynkinIndexSanity.exists_nat_trace_mul_self_of_isSl2Triple G hh he hf t
  exact h1

end Gauge
