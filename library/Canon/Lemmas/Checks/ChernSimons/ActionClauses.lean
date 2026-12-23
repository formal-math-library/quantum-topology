/-
The exponentiated action outside dimension three, and its cochain for a discrete group.
-/
import Canon.ChernSimons.Classical.Action
import Canon.Lemmas.FurtherTheory.ChernSimons.FiniteGaugeGroup

/-!
# Two remarks on the exponentiated action

The condition on the exponentiated action speaks of relative fundamental chains of degree three, so
it holds of every element of the boundary line when the manifold has another dimension.  For a
discrete group the Chern–Weil form is zero, and the universal cochain is a cocycle modulo the
integers, as in the theory with a finite gauge group.

## Main results

* `Checks.ActionClauses.isExponentiatedAction_of_finrank_ne`: the condition is empty outside
  dimension three.
* `Checks.ActionClauses.coe_cochain_chainBoundary_eq_zero`: for a discrete group the cochain is a
  cocycle with values in `ℝ/ℤ`.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ActionClauses

open ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- Over a manifold whose dimension is not three every element of the boundary line satisfies the
condition on the exponentiated action. -/
theorem isExponentiatedAction_of_finrank_ne
    {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
    [IsManifold IY ∞ Y] {oY : Manifold.Orientation IY Y}
    {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
    {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
    {A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
    {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
    [IsManifold IX ∞ X] [CompactSpace X]
    {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
    (hX : Module.finrank ℝ EX ≠ 3) (o : Manifold.Orientation IX X) {j : Y → X}
    (hj : ContMDiff IY IX ∞ j) (ψ : Q.E → P.E)
    (A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G) (hbd : oY.IsBoundary j o)
    (hψ : ψ ∈ PrincipalBundle.connectionMaps A A') (hψj : ∀ q, P.proj (ψ q) = j (Q.proj q))
    (s : D.line oY A') : D.IsExponentiatedAction o hj ψ A hbd hψ hψj s :=
  fun _ _ x _ _ _ _ _ _ => (hX x.isFundamentalCycle.1).elim

/-- For a discrete group the universal cochain is a cocycle modulo the integers: its coboundary is
the Chern–Weil form, which is zero, less an integral cocycle. -/
theorem coe_cochain_chainBoundary_eq_zero [DiscreteTopology G]
    (C : Manifold.SmoothSimplex D.IB D.B 4 →₀ ℤ) :
    (D.cochain (Manifold.chainBoundary 3 C) : AddCircle (1 : ℝ)) = 0 := by
  rw [D.cochain_boundary, FurtherTheory.ChernSimons.FiniteGaugeGroup.chernWeilForm_eq_zero,
    Manifold.chainIntegral_zero, zero_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨-D.cocycle.1 C, by simp⟩

end Checks.ActionClauses
