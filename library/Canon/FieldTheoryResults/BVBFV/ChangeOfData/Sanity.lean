/-
Tests for changes of data.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.BFVOperator
import Canon.Lemmas.FieldTheoryResults.BVBFV.OperatorExamples
import Canon.FieldTheoryResults.BVBFV.ChangeOfData
import Canon.FieldTheoryResults.BVBFV.ChangeOfData.Witnesses.AnomalousTheory
import Canon.FieldTheoryResults.BVBFV.ChangeOfData.Witnesses.InfinitesimalRule
import Canon.Lemmas.Supplements.BVBFV.BFOperator
import Canon.Lemmas.Supplements.BVBFV.BoundaryFactor
import Canon.Lemmas.Supplements.BVBFV.BoundaryProduct
import Canon.Lemmas.Supplements.BVBFV.FreeOperator
import Canon.Lemmas.Supplements.BVBFV.StateFunctional
import Canon.Lemmas.Supplements.BVBFV.TopForms
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualTensor
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptySpace

/-!
# Tests for changes of data

The quantum BFV operator of a theory is unique, and with the BV Laplacian it gives an operator that
squares to zero.

* BF theory of a unimodular Lie algebra has one.  In abelian BF theory it is the quantised de Rham
  differential, `Ω φ(𝔸) = (-1) ^ (d - 1) i ħ φ(d𝔸)`, which is not zero on the disc.  On a closed
  manifold it is zero for every theory.
* There is a theory on the interval without a quantum BFV operator.

Changes of data compose and can be undone, and they take solutions of the master equation to
solutions.  They are the conjugations of the boundary operators together with an exact term.

* A solution of the infinitesimal rule gives a change of data.
* A state may change by an exact term, as by `ħ²` on a closed manifold with a residual coordinate
  and its conjugate.  In abelian BF theory it may also be multiplied by a series that starts with
  one.
* Without residual fields the constants one and two are not related.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.ChangeOfDataSanity

open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type}

/-! ### The quantum BFV operator -/

section Operator

variable {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W : ResidualSpace P}
  {Ω Ω' : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
    List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}

/-- **The quantum BFV operator is unique**: two of them agree on the functionals of boundary
fields. -/
theorem isBFVOperator_unique (h : W.IsBFVOperator V Ω) (h' : W.IsBFVOperator V Ω')
    {F : List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
    (hF : F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing) : Ω F = Ω' F :=
  (h.1 F hF).trans (h'.1 F hF).symm

variable (W)

/-- **With a quantum BFV operator `ħ² Δ + Ω` squares to zero.** -/
theorem master_eq_zero_of_eq_master [Fintype ι] (hn : n ≠ 0)
    (h : W.IsBFVOperator V Ω) {ρ : Type} [Fintype ρ] {deg : ρ → ℕ}
    {F G : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing)
    (hG : G = (fun l => hbarPower 1 2 * coordinateLaplacian F l) + W.boundaryOperator V F) :
    (fun l => hbarPower 1 2 * coordinateLaplacian G l) + W.boundaryOperator V G = 0 := by
  subst hG
  exact h.coordinateMaster_coordinateMaster W hn hF

/-- **BF theory of a unimodular Lie algebra has a quantum BFV operator**, for every gauge fixing. -/
theorem isBFVOperator_bf [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (b : Module.Basis ι ℝ 𝔤)
    (htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) (hn : n ≠ 0) :
    W.IsBFVOperator (BFLikeTheory.bf n P.M b) (W.boundaryOperator (BFLikeTheory.bf n P.M b)) :=
  W.isBFVOperator_bf b htr hn

/-- **There are theories without a quantum BFV operator**, on the interval. -/
theorem exists_forall_not_isBFVOperator : ∃ (P : PolarisedManifold 0)
    (V : BFLikeTheory 0 P.M (1 : Fin 3 → ℤ)) (W : ResidualSpace P), ∀ Ω, ¬ W.IsBFVOperator V Ω :=
  AnomalousTheory.exists_not_isBFVOperator

variable (V)

/-- **On a closed manifold zero is the quantum BFV operator**, for every interaction. -/
theorem isBFVOperator_zero_of_isEmpty [IsEmpty P.N] : W.IsBFVOperator V 0 :=
  ⟨fun _ hF => (W.boundaryOperator_of_isEmpty V hF.1).symm, fun _ _ _ _ _ => by simp,
    fun _ _ => ⟨zero_mem _, rfl⟩, fun _ _ _ _ _ _ => rfl⟩

/-- **Abelian BF theory has a quantum BFV operator.** -/
theorem isBFVOperator_free [Fintype ι] [IsEmpty V.Monomial] (hn : n ≠ 0) :
    W.IsBFVOperator V (W.boundaryOperator V) := by
  classical
  have h : IsEmpty V.toInteraction.Monomial := inferInstanceAs (IsEmpty V.Monomial)
  refine W.isBFVOperator_boundaryOperator hn (fun w x q v => ?_) fun j w x _ q v => ?_
  · exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => isEmptyElim t
  · exact Finset.sum_eq_zero fun t _ => isEmptyElim (t 0)

end Operator

section Value

variable {V : BFLikeTheory n P.M (1 : Unit → ℤ)} {W : ResidualSpace P}

/-- The functional `φ(𝔸)` is symmetric in the letters. -/
theorem fieldValue_mem_boundaryFunctionals {q : ℕ} (φ : sideForms n P.N P.aPart q →ₗ[ℝ] ℝ) :
    fieldValue q φ ∈ boundaryFunctionals n P.N Unit Empty P.aPart Empty.elim StateRing :=
  ⟨fieldValue_mem φ, fun pre post inA u v i j q' α =>
    (fieldValue_of_word φ pre post inA _ (by simp; omega) q' α).trans
      (mul_eq_zero_of_right _ (fieldValue_of_word φ pre post inA _ (by simp; omega) q' α)).symm⟩

/-- **In abelian BF theory `Ω φ(𝔸) = (-1) ^ (d - 1) i ħ φ(d𝔸)`.** -/
theorem isBFVOperator_fieldValue [IsEmpty V.Monomial] {Ω} (h : W.IsBFVOperator V Ω)
    (φ : sideForms n P.N P.aPart 1 →ₗ[ℝ] ℝ) (α : sideForms n P.N P.aPart 0) :
    Ω (fieldValue 1 φ) [fieldPoint α] = hbarPower ((-1) ^ n * Complex.I) 1 *
      algebraMap ℝ StateRing (φ (LinearFunctional.derivative α)) := by
  rw [h.1 _ (fieldValue_mem_boundaryFunctionals φ), W.boundaryOperator_fieldValue]

/-- **Zero is not the quantum BFV operator of abelian BF theory on the disc**, where functions on
the circle have differentials. -/
theorem not_isBFVOperator_zero (W : ResidualSpace DiscModel.disc) :
    ¬ W.IsBFVOperator (freeTheory DiscModel.disc Unit) 0 := fun h => by
  obtain ⟨φ, α, hφ⟩ := LinearFunctional.exists_derivative_ne_zero
  have h1 := isBFVOperator_fieldValue h φ α
  rw [Pi.zero_apply, Pi.zero_apply, eq_comm, mul_eq_zero] at h1
  exact h1.elim (hbarPower_ne_zero (by simp) 1)
    ((map_ne_zero_iff _ (algebraMap ℝ StateRing).injective).2 hφ)

end Value

/-! ### Changes of data -/

section Change

variable [Fintype ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W W' W'' : ResidualSpace P}
  {ρ : Type} [Fintype ρ] {deg : ρ → ℕ}
  {u u' : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
    List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing}
  {Ψ Ψ' Ψ'' ξ : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}

/-- **A state may change by an exact term.** -/
theorem isChangeOfData_exact (hΨ : Ψ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing)
    (hξ : ξ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing) (hm : HasDegree (-1) ξ) :
    W.IsChangeOfData V W id Ψ
      (Ψ + ((fun l => hbarPower 1 2 * coordinateLaplacian ξ l) + W.boundaryOperator V ξ)) :=
  ⟨Set.bijOn_id _, fun _ _ _ _ _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => rfl, fun _ _ => rfl, hΨ,
    ξ, hξ, hm, by rw [onBoundaryFields_id hΨ.1]⟩

/-- **Changes of data compose.** -/
theorem isChangeOfData_trans (hn : n ≠ 0) (h : W.IsChangeOfData V W' u Ψ Ψ')
    (h' : W'.IsChangeOfData V W'' u' Ψ' Ψ'') : W.IsChangeOfData V W'' (u' ∘ u) Ψ Ψ'' :=
  h.trans hn h'

/-- **Changes of data can be undone.** -/
theorem exists_isChangeOfData_symm (hn : n ≠ 0) {Ω} (hΩ : W.IsBFVOperator V Ω)
    (h : W.IsChangeOfData V W' u Ψ Ψ') : ∃ v, W'.IsChangeOfData V W v Ψ' Ψ := by
  obtain ⟨v, -, -, hv⟩ := h.exists_symm hn fun F hF => hΩ.1 F hF ▸ (hΩ.2.2.1 F hF).1
  exact ⟨v, hv⟩

/-- **A change of data is a conjugation of the boundary operators and an exact term.** -/
theorem isChangeOfData_iff : W.IsChangeOfData V W' u Ψ Ψ' ↔
    IsBoundaryConjugation W.gaugeData W'.propagator V.toInteraction P.boundaryOrientation u ∧
      Ψ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing ∧
      ∃ ξ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing, HasDegree (-1) ξ ∧
        Ψ' = onBoundaryFields u Ψ +
          ((fun l => hbarPower 1 2 * coordinateLaplacian ξ l) + W'.boundaryOperator V ξ) :=
  ⟨fun h => ⟨h.isBoundaryConjugation, h.2.2.2.2.2⟩, fun ⟨h, hΨ, _, hξ, hm, e⟩ =>
    ResidualSpace.isChangeOfData_of_isBoundaryConjugation h hΨ hξ hm e⟩

/-- **The infinitesimal rule gives changes of data**: if `dΩ/dt = Ω τ - τ Ω` joins the boundary
operators of `W` and `W'`, with `τ` of degree zero and of order one at least in the vertex variable,
and `dψ/dt = (ħ² Δ + Ω) χ - τ ψ`, then the states `ψ₀` and `ψ₁` are related. -/
theorem isChangeOfData_of_infinitesimal (hn : n ≠ 0)
    {Ω τ : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → TimeRing) →ₗ[TimeRing]
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → TimeRing}
    (hτ₀ : ∀ F l, (τ F l).constantCoeff = 0)
    (hτ : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing,
      τ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing ∧
        ∀ m, HasDegree m F → HasDegree m (τ F))
    (hΩ : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing,
      timeDeriv ∘ Ω F - Ω (timeDeriv ∘ F) = Ω (τ F) - τ (Ω F))
    (h₀ : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing,
      evalTime 0 ∘ Ω F = W.boundaryOperator V (evalTime 0 ∘ F))
    (h₁ : ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing,
      evalTime 1 ∘ Ω F = W'.boundaryOperator V (evalTime 1 ∘ F))
    {ψ χ : List (compositeSpace n P.N ι ρ P.aPart deg).Point → TimeRing}
    (hψ : ψ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg TimeRing)
    (hχ : χ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg TimeRing) (hdeg : HasDegree (-1) χ)
    (h : timeDeriv ∘ ψ = constTime (hbarPower 1 2) • timeLaplacian χ + onBoundaryFields Ω χ -
      onBoundaryFields τ ψ) :
    ∃ u, W.IsChangeOfData V W' u (evalTime 0 ∘ ψ) (evalTime 1 ∘ ψ) :=
  ⟨_, isChangeOfData_of_family hn hτ₀ hτ hΩ h₀ h₁ hψ hχ hdeg h⟩

/-- The operators `Ω` and `τ` on families of functionals satisfy `dΩ/dt = Ω τ - τ Ω`, and `Ω` joins
the boundary operators of `W` and `W'`; `τ` has degree zero and order one at least in the vertex
variable. -/
def JoinBoundaryOperators (V : BFLikeTheory n P.M (1 : ι → ℤ)) (W W' : ResidualSpace P)
    (Ω τ : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → TimeRing) →ₗ[TimeRing]
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → TimeRing) : Prop :=
  (∀ F l, (τ F l).constantCoeff = 0) ∧
    ∀ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing,
      (τ F ∈ boundaryFunctionals n P.N ι Empty P.aPart Empty.elim TimeRing ∧
        ∀ m, HasDegree m F → HasDegree m (τ F)) ∧
      timeDeriv ∘ Ω F - Ω (timeDeriv ∘ F) = Ω (τ F) - τ (Ω F) ∧
      evalTime 0 ∘ Ω F = W.boundaryOperator V (evalTime 0 ∘ F) ∧
      evalTime 1 ∘ Ω F = W'.boundaryOperator V (evalTime 1 ∘ F)

/-- The families of states `ψ` and `χ`, of which `χ` has degree minus one, satisfy
`dψ/dt = (ħ² Δ + Ω) χ - τ ψ`. -/
def IsMovedBy
    (Ω τ : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → TimeRing) →ₗ[TimeRing]
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → TimeRing)
    (ψ χ : List (compositeSpace n P.N ι ρ P.aPart deg).Point → TimeRing) : Prop :=
  ψ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg TimeRing ∧
    χ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg TimeRing ∧ HasDegree (-1) χ ∧
    timeDeriv ∘ ψ = constTime (hbarPower 1 2) • timeLaplacian χ + onBoundaryFields Ω χ -
      onBoundaryFields τ ψ

/-- The same in short. -/
theorem isChangeOfData_of_isMovedBy (hn : n ≠ 0) {Ω τ} (hΩ : JoinBoundaryOperators V W W' Ω τ)
    {ψ χ : List (compositeSpace n P.N ι ρ P.aPart deg).Point → TimeRing}
    (h : IsMovedBy Ω τ ψ χ) : ∃ u, W.IsChangeOfData V W' u (evalTime 0 ∘ ψ) (evalTime 1 ∘ ψ) :=
  isChangeOfData_of_infinitesimal hn hΩ.1 (fun F hF => (hΩ.2 F hF).1)
    (fun F hF => (hΩ.2 F hF).2.1) (fun F hF => (hΩ.2 F hF).2.2.1) (fun F hF => (hΩ.2 F hF).2.2.2)
    h.1 h.2.1 h.2.2.1 h.2.2.2

/-- **The operator of a change of data takes solutions of the master equation to solutions.** -/
theorem master_onBoundaryFields_eq_zero (hn : n ≠ 0) (h : W.IsChangeOfData V W' u Ψ Ψ')
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing) {m : ℤ} (hm : HasDegree m F)
    (h0 : (fun l => hbarPower 1 2 * coordinateLaplacian F l) + W.boundaryOperator V F = 0) :
    (fun l => hbarPower 1 2 * coordinateLaplacian (onBoundaryFields u F) l) +
      W'.boundaryOperator V (onBoundaryFields u F) = 0 := by
  change W.coordinateMaster V F = 0 at h0
  change W'.coordinateMaster V _ = 0
  rw [← h.onBoundaryFields_coordinateMaster hn hF hm (h0 ▸ zero_mem _), h0]
  simpa using h.onBoundaryFields_add
    (zero_mem (boundaryFunctionals n P.N ι ρ P.aPart deg StateRing)) (zero_mem _)

/-- **So do changes of data.** -/
theorem master_eq_zero_of_isChangeOfData (hn : n ≠ 0) {Ω} (hΩ : W'.IsBFVOperator V Ω)
    (h : W.IsChangeOfData V W' u Ψ Ψ') {m : ℤ} (hm : HasDegree m Ψ)
    (h0 : (fun l => hbarPower 1 2 * coordinateLaplacian Ψ l) + W.boundaryOperator V Ψ = 0) :
    (fun l => hbarPower 1 2 * coordinateLaplacian Ψ' l) + W'.boundaryOperator V Ψ' = 0 :=
  h.coordinateMaster_eq_zero hn hΩ hm h0

/-- **In abelian BF theory changes of data take solutions of the master equation to solutions.** -/
theorem master_eq_zero_of_isChangeOfData_free [IsEmpty V.Monomial] (hn : n ≠ 0)
    (h : W.IsChangeOfData V W' u Ψ Ψ') {m : ℤ} (hm : HasDegree m Ψ)
    (h0 : (fun l => hbarPower 1 2 * coordinateLaplacian Ψ l) + W.boundaryOperator V Ψ = 0) :
    (fun l => hbarPower 1 2 * coordinateLaplacian Ψ' l) + W'.boundaryOperator V Ψ' = 0 :=
  master_eq_zero_of_isChangeOfData hn (isBFVOperator_free V W' hn) h hm h0

/-- Without residual fields exact terms have no constant term in order zero of the vertex
variable. -/
theorem constantCoeff_master_nil [IsEmpty ρ] :
    (((fun l => hbarPower 1 2 * coordinateLaplacian ξ l) + W.boundaryOperator V ξ)
      []).constantCoeff = 0 := by
  have h : coordinateLaplacian ξ [] = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_of_isEmpty _
  rw [Pi.add_apply, h, mul_zero, zero_add,
    ResidualSpace.boundaryOperator, Pi.add_apply, GradedLinearMap.derivation, mul_zero, zero_add,
    ResidualSpace.perturbationOperator, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_mk, Finset.sum_range_zero]

/-- **Without residual fields the constant term of the state is unchanged** in order zero of the
vertex variable. -/
theorem constantCoeff_nil_of_isChangeOfData [IsEmpty ρ] (h : W.IsChangeOfData V W' u Ψ Ψ') :
    (Ψ' []).constantCoeff = (Ψ []).constantCoeff := by
  obtain ⟨hΨ, ξ, hξ, -, rfl⟩ := h.2.2.2.2.2
  rw [Pi.add_apply, map_add, constantCoeff_master_nil, add_zero]
  have h1 := h.2.2.2.1 _ (isSymmetricFunctional_comp_withResidualTail
    (G := coordinateData P deg 0) ⟨hΨ.1, hΨ.2⟩ []) []
  rw [onBoundaryFields_eq (P := P) 0 0]
  refine Eq.trans ?_ h1
  exact congrArg PowerSeries.constantCoeff ((congrArg (· * _)
    (by simp [sortingSign, sortingParity])).trans (one_mul _))

/-- **The constants one and two are not related** without residual fields. -/
theorem not_isChangeOfData_one_two [IsEmpty ρ] : ¬ W.IsChangeOfData V W' u
    (one : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) ((2 : StateRing) • one) :=
  fun h => by
    have h1 := constantCoeff_nil_of_isChangeOfData h
    have h2 : (2 : LaurentPolynomial ℂ) = 1 := by
      simpa [one, map_ofNat (PowerSeries.constantCoeff (R := LaurentPolynomial ℂ)) 2] using h1
    exact absurd (add_eq_left.1 (one_add_one_eq_two.trans h2)) one_ne_zero

/-- **In abelian BF theory a state may be multiplied by a series that starts with one**, whatever
the two gauge fixings are. -/
theorem isChangeOfData_smul [IsEmpty V.Monomial] {a : StateRing}
    (ha : a.constantCoeff = 1) (hΨ : Ψ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing) :
    W.IsChangeOfData V W' (a • ·) Ψ (a • Ψ) := by
  obtain ⟨a, rfl⟩ : IsUnit a := PowerSeries.isUnit_iff_constantCoeff.2 (ha ▸ isUnit_one)
  refine ⟨⟨fun F hF => Submodule.smul_mem _ _ hF, fun F _ F' _ h => smul_left_cancel a h,
    fun F hF => ⟨a⁻¹ • F, Submodule.smul_mem _ (a⁻¹ : StateRingˣ).1 hF, smul_inv_smul a F⟩⟩,
    fun F _ F' _ z => ?_, fun F _ m => ?_, fun F _ l => ?_, fun F hF => ?_, hΨ, 0, zero_mem _,
    fun _ _ => rfl, ?_⟩
  · exact (smul_add _ _ _).trans (congrArg (· + _) (smul_comm _ _ _))
  · exact forall₂_congr fun l _ => a.isUnit.mul_right_eq_zero
  · simp [ha]
  · have h : W.boundaryOperator V F = W'.boundaryOperator V F := funext fun l => by
      rw [ResidualSpace.boundaryOperator_free, ResidualSpace.boundaryOperator_free]
    rw [W'.boundaryOperator_eq_of_mem V (Submodule.smul_mem _ a.1 hF.1) (fun r => r.elim)
      (fun r => r.elim), StateScaling.boundaryOperator_smul,
      ← W'.boundaryOperator_eq_of_mem V hF.1, h]
  · refine Eq.trans ?_ ((congrArg (_ + ·) ResidualSpace.coordinateMaster_zero).trans
      (add_zero _)).symm
    exact funext fun l => ((mul_left_comm _ a.1 _).trans
      (congrArg (a.1 * ·) (congrFun (onBoundaryFields_id hΨ.1) l))).symm

end Change

section Closed

variable [IsEmpty P.N] (V : BFLikeTheory n P.M (1 : Unit → ℤ)) (W : ResidualSpace P)

/-- **On a closed manifold with a residual coordinate and its conjugate the constant `ħ²` is
exact**, up to a sign. -/
theorem isChangeOfData_hbar (deg : Unit → ℕ) : W.IsChangeOfData V W id 0
    ((hbarPower 1 2 * koszulSign StateRing 1 (1 + n * (1 - deg ()))) •
      (one : List (compositeSpace n P.N Unit Unit P.aPart deg).Point → StateRing)) := by
  have hξ : mul (coordinate (P := P) false deg) (coordinate true deg) ∈
      boundaryFunctionals n P.N Unit Unit P.aPart deg StateRing := by
    have h := mul_mem (coordinate_mem (P := P) false deg) (coordinate_mem true deg)
    exact ⟨h, fun pre post inA u v i j q α => (apply_field_of_isEmpty h _ _ _ _).trans
      (mul_eq_zero_of_right _ (apply_field_of_isEmpty h _ _ _ _)).symm⟩
  have hm : HasDegree (-1) (mul (coordinate (P := P) false deg) (coordinate true deg)) := by
    have h := (hasDegree_coordinate (P := P) false deg).mul (hasDegree_coordinate true deg)
    rwa [if_neg Bool.false_ne_true, if_pos rfl,
      show (deg () : ℤ) - 2 + (1 - deg ()) = -1 by ring] at h
  have h := isChangeOfData_exact (W := W) (V := V) (zero_mem _) hξ hm
  rw [W.boundaryOperator_of_isEmpty V hξ.1, add_zero, zero_add,
    coordinateLaplacian_pair] at h
  rw [mul_smul]
  exact h

end Closed

end FieldTheoryResults.BVBFV.ChangeOfDataSanity

end
