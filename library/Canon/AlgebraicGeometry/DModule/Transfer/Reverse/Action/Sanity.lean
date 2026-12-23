import Canon.AlgebraicGeometry.DModule.Transfer.Reverse.Action
import Canon.Lemmas.ComplementaryLemmas.DensityOperators.Delta

noncomputable section

namespace ComplementaryLemmas.TransferAction

universe u v

open scoped Manifold ContDiff
open TopologicalSpace Set MulOpposite DerivedGeometry DensityOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ω M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type v} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ω N]

section Functions

variable {f : M → N} (hf : ContMDiff I J ω f) {U : Opens M} {V : Opens N} (h : MapsTo f U V)
  (P : transferBimoduleRev hf U V h)

/-- A function on `N` acts on `𝒟_{N ← M}` through the multiplication of densities on `N`. -/
theorem functionOperator_smul [J.Boundaryless] [Fact (IsConnected (V : Set N))]
    (b : realAnalyticSubalgebra J N V) (s : densitySections J N V) :
    (functionOperator J V b • P).1 s = P.1 (b • s) :=
  congrArg P.1 (transpose_functionOperator J b s)

/-- A function on `M` acts on `𝒟_{N ← M}` through the multiplication of densities on `M`. -/
theorem op_functionOperator_smul [I.Boundaryless] [Fact (IsConnected (U : Set M))]
    (a : realAnalyticSubalgebra I M U) (s : densitySections J N V) :
    (op (functionOperator I U a) • P).1 s = a • P.1 s :=
  transpose_functionOperator I a (P.1 s)

end Functions

section Point

variable {U : Opens M} {V : Opens ℝ} [Fact (IsConnected (V : Set ℝ))] (h0 : (0 : ℝ) ∈ V)
  {h : MapsTo (fun _ : M => (0 : ℝ)) U V} {x : densitySections I M U}
  {P : transferBimoduleRev (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ω fun _ : M => (0 : ℝ)) U V h}

/-- The coordinate of the line kills the delta function. -/
theorem lineCoord_smul_delta (hP : ∀ s, P.1 s = delta h0 s • x) :
    functionOperator 𝓘(ℝ, ℝ) V (lineCoord V) • P = 0 :=
  Subtype.ext (LinearMap.ext fun s => by
    change (functionOperator 𝓘(ℝ, ℝ) V (lineCoord V) • P).1 s = 0
    rw [functionOperator_smul, hP, delta_lineCoord_smul, zero_smul])

/-- The derivatives of the delta function are different from zero. -/
theorem lineDerivOperator_smul_delta_ne_zero (hP : ∀ s, P.1 s = delta h0 s • x) (hx : x ≠ 0) :
    lineDerivOperator V • P ≠ 0 := by
  intro h
  have h1 (s : densitySections 𝓘(ℝ, ℝ) ℝ V) :
      ∑ j ∈ {1}, delta h0 ((lineTranspose V)^[j] s) • (fun _ : ℕ => x) j = 0 := by
    rw [Finset.sum_singleton]
    exact (hP _).symm.trans (LinearMap.congr_fun (congrArg Subtype.val h) s)
  exact hx (eq_zero_of_sum_delta_eq_zero h0 h1 (Finset.mem_singleton_self 1))

end Point

end ComplementaryLemmas.TransferAction

end
