/-
The covariant derivative complex of a connection for the group of units of an algebra.
-/
import Canon.Gauge.TwistedCohomology
import Canon.Geometry.Manifold.FlatConnection.Torsion
import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Twisted cohomology for the group of units

Let `𝔸` be a finite-dimensional real algebra, for instance an algebra of matrices.  Its units form
a group of matrices in the sense of `Gauge.Connection`, and a Lie group in the sense of Mathlib.
A connection `A` on the trivial bundle therefore has two covariant exterior derivatives,
`Gauge.Connection.covariantExtDeriv` and `LieGroup.twistedDiff`, and two twisted cohomologies.
This file shows that the derivatives are equal and the cohomologies isomorphic.

## Main results

* `ComplementaryLemmas.TwistedUnits.twistedDiff_linearForm`: the two covariant exterior derivatives of a
  form agree.
* `ComplementaryLemmas.TwistedUnits.nonempty_linearEquiv`: the two cohomologies are isomorphic in every
  degree.
-/

open scoped Manifold ContDiff
open Gauge Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComplementaryLemmas.TwistedUnits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {k : ℕ}

/-- On the target of a chart the two expressions of a form in this chart agree. -/
theorem formInChartFin_eqOn (σ : M → E [⋀^Fin k]→L[ℝ] 𝔸) (x : M) :
    EqOn (LieGroup.formInChartFin I σ x) (Manifold.formInChartB I x σ)
      (extChartAt I x).target := fun y hy ↦ by
  have hs : (extChartAt I x).symm y ∈ (chartAt H x).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I x).map_target hy
  have h := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hs
  rw [(extChartAt I x).right_inv hy] at h
  exact congrArg (fun L : E →L[ℝ] E ↦ (σ ((extChartAt I x).symm y)).compContinuousLinearMap L) h

/-- The two exterior derivatives of a form agree. -/
theorem extDerivForm_eq (σ : M → E [⋀^Fin k]→L[ℝ] 𝔸) :
    LieGroup.extDerivForm I σ = Manifold.extDeriv I σ := by
  funext x
  have h : LieGroup.formInChartFin I σ x =ᶠ[nhdsWithin (extChartAt I x x) (range I)]
      Manifold.formInChartB I x σ :=
    (formInChartFin_eqOn σ x).eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin x)
  exact h.extDerivWithin_eq (formInChartFin_eqOn σ x (mem_extChartAt_target x))

/-- The two notions of a smooth form agree. -/
theorem isSmoothForm_iff (σ : M → E [⋀^Fin k]→L[ℝ] 𝔸) :
    LieGroup.IsSmoothForm I σ ↔ Manifold.IsSmoothForm I σ :=
  forall_congr' fun x ↦ contDiffOn_congr (formInChartFin_eqOn σ x)

/-- Every smooth form takes its values in the Lie algebra of the group of units, which is the whole
algebra. -/
theorem mem_lieAlgebraForms_iff [CompleteSpace 𝔸] (σ : M → E [⋀^Fin k]→L[ℝ] 𝔸) :
    σ ∈ lieAlgebraForms I M (IsUnit.submonoid 𝔸) k ↔ LieGroup.IsSmoothForm I σ :=
  let _ := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have h (X : 𝔸) : X ∈ lieAlgebra (IsUnit.submonoid 𝔸) := fun t ↦ NormedSpace.isUnit_exp (t • X)
  (and_iff_left fun x v ↦ Submodule.subset_span (h (σ x v))).trans (isSmoothForm_iff σ).symm

/-- Let `Z` be a submodule of a submodule `W` of `V`, and `B` a submodule of `V`.  The quotient of
`Z` by its elements in `B` does not change when `Z` is regarded as a submodule of `V`. -/
theorem nonempty_quotient_equiv {V : Type*} [AddCommGroup V] [Module ℝ V] {W : Submodule ℝ V}
    {Z : Submodule ℝ W} {Z' B B' : Submodule ℝ V} (hZ : Z.map W.subtype = Z') (hB : B = B') :
    Nonempty ((Z ⧸ B.comap (W.subtype ∘ₗ Z.subtype)) ≃ₗ[ℝ] (Z' ⧸ B'.comap Z'.subtype)) := by
  subst hZ hB
  let e := Submodule.equivMapOfInjective W.subtype W.subtype_injective Z
  refine ⟨Submodule.Quotient.equiv _ _ e ?_⟩
  rw [Submodule.map_equiv_eq_comap_symm]
  ext σ
  obtain ⟨η, rfl⟩ := e.surjective σ
  simp [e]

variable [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸]

/-- The Lie bracket of the group of units is the commutator. -/
theorem lieBracketL_eq : LieGroup.lieBracketL 𝓘(ℝ, 𝔸) 𝔸ˣ = commutator 𝔸 := by
  ext v w
  exact Units.lie_eq_mul_sub_mul v w

/-- A connection for the group of units, as a family of linear maps from the tangent spaces to the
Lie algebra of the Lie group of units. -/
def linearForm (A : Connection I M (IsUnit.submonoid 𝔸)) (x : M) :
    TangentSpace I x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, 𝔸) 𝔸ˣ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1)).symm (A x)

variable (A : Connection I M (IsUnit.submonoid 𝔸))

/-- The two covariant exterior derivatives of a form agree. -/
theorem twistedDiff_linearForm (σ : M → E [⋀^Fin k]→L[ℝ] 𝔸) :
    LieGroup.twistedDiff 𝓘(ℝ, 𝔸) I (linearForm A) σ = A.covariantExtDeriv σ := by
  funext x
  refine congrArg₂ (· + ·) (congrFun (extDerivForm_eq σ) x) ?_
  rw [LieGroup.lieWedge, lieBracketL_eq]
  rfl

/-- The two spaces of cocycles agree. -/
theorem map_ker_eq (k : ℕ) : (LinearMap.ker (A.covariantExtDerivLinear k)).map
    (lieAlgebraForms I M _ k).subtype = LieGroup.twistedCocycles 𝓘(ℝ, 𝔸) I (linearForm A) k := by
  rw [LieGroup.twistedCocycles, ← Submodule.span_eq (Submodule.map _ _)]
  congr 1
  ext σ
  simp only [SetLike.mem_coe, Submodule.mem_map, LinearMap.mem_ker, Subtype.exists,
    twistedDiff_linearForm]
  exact ⟨fun ⟨η, hη, h, e⟩ ↦ e ▸ ⟨(mem_lieAlgebraForms_iff η).1 hη, h⟩,
    fun ⟨hσ, h⟩ ↦ ⟨σ, (mem_lieAlgebraForms_iff σ).2 hσ, h, rfl⟩⟩

/-- The two spaces of coboundaries agree. -/
theorem coboundaries_eq (k : ℕ) :
    A.coboundaries k = LieGroup.twistedCoboundaries 𝓘(ℝ, 𝔸) I (linearForm A) k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [LieGroup.twistedCoboundaries, ← Submodule.span_eq (A.coboundaries (k + 1))]
    congr 1
    ext σ
    exact ⟨fun ⟨η, e⟩ ↦ ⟨η.1, (mem_lieAlgebraForms_iff _).1 η.2,
        (twistedDiff_linearForm A _).trans e⟩,
      fun ⟨η, hη, e⟩ ↦ ⟨⟨η, (mem_lieAlgebraForms_iff η).2 hη⟩,
        (twistedDiff_linearForm A η).symm.trans e⟩⟩

/-- The two twisted cohomologies are isomorphic in every degree. -/
theorem nonempty_linearEquiv [FiniteDimensional ℝ E] (k : ℕ) : Nonempty
    (A.twistedCohomology k ≃ₗ[ℝ] LieGroup.twistedCohomology 𝓘(ℝ, 𝔸) I (linearForm A) k) :=
  nonempty_quotient_equiv (map_ker_eq A k) (coboundaries_eq A k)

end ComplementaryLemmas.TwistedUnits
