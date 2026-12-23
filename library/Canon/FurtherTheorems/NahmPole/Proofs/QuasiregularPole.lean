/-
Elliptic weights at a quasiregular Nahm pole: proof.
-/
import Canon.Lemmas.FurtherTheorems.NahmPole.Commutant
import Canon.Lemmas.FurtherTheorems.NahmPole.Elliptic
import Canon.Lemmas.FurtherTheorems.NahmPole.Fredholm
import Canon.Lemmas.FurtherTheorems.NahmPole.QuasiregularModel
import Canon.FurtherTheorems.NahmPole.Statements

/-!
# The Nahm pole boundary condition of a quasiregular homomorphism: proof

## Main result

* `FurtherTheorems.NahmPole.isEllipticWeight_and_isFredholm_of_isQuasiregularTriple_proved`
-/

open KapustinWitten
open scoped Manifold ContDiff Bundle Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

namespace FurtherTheorems.NahmPole

universe u v w

-- the instances that the statement uses
attribute [local instance 2000] Module.Free.of_divisionRing FiniteDimensional.rclike_to_real in
/-- **Mazzeo–Witten, for quasiregular poles.**

Route: The finite commutant is `isQuasiregularTriple_iff_finite_commutant`.  The indicial roots, in
the source read off from the decomposition of the Lie algebra, are minus the eigenvalues of the pole
(`isIndicialRoot_iff_of_isPoleChart`), and a bound for the Casimir keeps these away from zero
(`isGreatest_and_isLeast_isIndicialRoot`).  The normal operator is inverted without the Fourier
transform along the boundary: `exists_normalFrame` brings it to a system with constant coefficients
and a simple pole, `exists_model_estimate` integrates by parts, `inner_modelMap_testJet` is the
pseudo-skew-adjointness, and `exists_model_solution` and `eq_zero_of_model` follow.  For the
Fredholm property `isFredholm_of_model` replaces the parametrix by inequalities at the boundary and
in the interior for the operator and its adjoint.  They need a weight in `(-1, 1)`, and
`abs_lt_of_isEllipticWeight` refutes the others with plane waves that are cut off; if the triple is
zero, so is the Lie algebra (`isFredholm_of_span_eq_bot`). -/
theorem isEllipticWeight_and_isFredholm_of_isQuasiregularTriple_proved {n : Type u} [Fintype n]
    [DecidableEq n] (G : Submonoid (Matrix n n ℂ)) (hG : IsCompactUnitaryGroup G)
    (t : Fin 3 → Matrix n n ℂ)
    {W : Type v} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G) (F : Fields P)
    (_hF : IsSolution g o F) (hpole : IsNahmPole g o t F) :
    (IsQuasiregularTriple G t ↔ (commutant G t : Set (Matrix n n ℂ)).Finite) ∧
    (IsQuasiregularTriple G t →
      (t ≠ 0 → ∀ x ∈ (𝓡∂ 4).boundary W,
        IsGreatest {lam | lam < 0 ∧ IsIndicialRoot P o (scaledLinearization g F) x lam} (-1) ∧
          IsLeast {lam | 0 < lam ∧ IsIndicialRoot P o (scaledLinearization g F) x lam} 1) ∧
      (∀ lam ∈ Set.Ioo (-1 : ℝ) 1, IsEllipticWeight P o (scaledLinearization g F) lam) ∧
      ∀ lam, IsEllipticWeight P o (scaledLinearization g F) lam → ∀ 𝒰 : Atlas P o,
        ∃ T : EdgeSobolev 𝒰 (lam + 1 / 2) →L[ℝ] EdgeLebesgue 𝒰 (lam + 1 / 2 - 1),
          IsLinearisationOn g F T ∧ T.IsFredholm) := by
  refine ⟨isQuasiregularTriple_iff_finite_commutant hG
    (fun a => (Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 (hpole.1.1 a)) hpole.1.2, fun h => ?_⟩
  let _ := Gauge.frobeniusInner n
  obtain ⟨hlie, proj, cl, hproj, hcl, hskew, htr, hC⟩ :=
    exists_poleModel hG.isClosed hG.mem_unitaryGroup h.1 h.2.1 h.2.2
  have hinc := Submodule.range_subtype (Submodule.span ℝ (Gauge.lieAlgebra G))
  obtain ⟨ε, hε, hchart⟩ := hpole.exists_isPoleChart
  refine ⟨fun ht x hx => isGreatest_and_isLeast_isIndicialRoot ⟨ε, hε, hchart x hx⟩ ht hpole.1 hinc
    hproj hlie hcl hskew htr hC hx, fun lam hlam => isEllipticWeight_of_model hpole hinc hproj hlie
      hcl hskew htr hC (abs_lt.2 hlam), fun lam hlam 𝒰 => ?_⟩
  obtain ⟨T, hT⟩ := exists_isLinearisationOn hpole hlie 𝒰 (lam + 1 / 2)
  refine ⟨T, hT, ?_⟩
  by_cases ht : t = 0
  · refine isFredholm_of_span_eq_bot (Submodule.span_eq_bot.2 fun X hX => h.2.2 X hX fun a => ?_) T
    simp [ht]
  · refine isFredholm_of_model hinc hproj hlie hcl hskew htr hC hpole (fun ⟨x, hx⟩ => ?_) hT
    have := abs_lt.1 (abs_lt_of_isEllipticWeight hpole ht hinc hproj hlie hcl hskew htr hC hx hlam)
    exact ⟨by linarith, by linarith⟩

end FurtherTheorems.NahmPole
