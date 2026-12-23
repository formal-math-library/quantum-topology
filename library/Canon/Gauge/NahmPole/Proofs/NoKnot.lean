/-
The Nahm pole boundary problem without knots: ellipticity and the Fredholm property.
-/
import Canon.Lemmas.FurtherTheory.NahmPole.ScaledLinearization
import Canon.Lemmas.FurtherTheorems.NahmPole.Elliptic
import Canon.Lemmas.FurtherTheorems.NahmPole.Fredholm

/-!
# Ellipticity of the Nahm pole boundary condition

The symbol is bijective up to the boundary, the indicial roots next to zero are `-1` and `1`, and
the elliptic weights are those between them.  For these the linearisation is Fredholm.
-/

open FurtherTheorems.NahmPole
open scoped Manifold ContDiff Bundle Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten

-- so that the instances in the type are found as in the statement
attribute [local instance 1100] Module.Free.of_divisionRing FiniteDimensional.rclike_to_real

universe u v w

/-- **Without knots: ellipticity, indicial roots, elliptic weights and the Fredholm property.**  The
equations are not needed.

The ellipticity of `y L` is `isEdgeElliptic_of_isNahmPole`.  The rest is read from the pole of the
model, bounded below by one by the Casimir of a principal triple.  An elliptic weight lies in
`(-1, 1)` where there is a boundary, so an interval around it without indicial roots does. -/
theorem isElliptic_and_isFredholm_of_isNahmPole {n : Type u} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {t : Fin 3 → Matrix n n ℂ} (ht : Gauge.IsPrincipalTriple G t)
    {W : Type v} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {o : Manifold.Orientation (𝓡∂ 4) W}
    {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
    {F : Fields P} (hpole : IsNahmPole g o t F) :
    IsEllipticUniformlyDegenerate P o (scaledLinearization g F) ∧
      (∀ x ∈ (𝓡∂ 4).boundary W,
        IsGreatest {r | r < 0 ∧ IsIndicialRoot P o (scaledLinearization g F) x r} (-1) ∧
          IsLeast {r | 0 < r ∧ IsIndicialRoot P o (scaledLinearization g F) x r} 1) ∧
      (∀ lam ∈ Set.Ioo (-1 : ℝ) 1, IsEllipticWeight P o (scaledLinearization g F) lam) ∧
      ∀ lam, IsEllipticWeight P o (scaledLinearization g F) lam →
        (∀ lam', (∀ x ∈ (𝓡∂ 4).boundary W, ∀ r ∈ Set.uIcc lam lam',
            ¬IsIndicialRoot P o (scaledLinearization g F) x r) →
          IsEllipticWeight P o (scaledLinearization g F) lam') ∧
        ∀ 𝒰 : Atlas P o, ∃ T : EdgeSobolev 𝒰 (lam + 1 / 2) →L[ℝ] EdgeLebesgue 𝒰 (lam + 1 / 2 - 1),
          IsLinearisationOn g F T ∧ T.IsFredholm := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨hlie, proj, cl, hproj, hcl, hskew, htr, hC⟩ := exists_poleModel hG ht
  have hinc := Submodule.range_subtype (Submodule.span ℝ (Gauge.lieAlgebra G))
  have ht0 := ne_zero_of_isPrincipalTriple hG ht
  obtain ⟨ε, hε, hchart⟩ := hpole.exists_isPoleChart
  have hroot := fun x hx => isGreatest_and_isLeast_isIndicialRoot ⟨ε, hε, hchart x hx⟩ ht0 hpole.1
    hinc hproj hlie hcl hskew htr hC hx
  have hell := fun lam hlam => isEllipticWeight_of_model hpole hinc hproj hlie hcl hskew htr hC
    (lam := lam) hlam
  have habs := fun x hx lam hlam => abs_lt_of_isEllipticWeight hpole ht0 hinc hproj hlie hcl hskew
    htr hC (x := x) hx (lam := lam) hlam
  refine ⟨FurtherTheory.isEllipticUniformlyDegenerate_scaledLinearization_iff.2
    (isEdgeElliptic_of_isNahmPole hlie hpole), hroot, fun lam hlam => hell lam (abs_lt.2 hlam),
    fun lam hlam => ⟨fun lam' h => ?_, fun 𝒰 => ?_⟩⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := abs_lt.1 (habs x hx lam hlam)
    refine hell lam' (abs_lt.2 ⟨?_, ?_⟩) x hx <;> by_contra! h'
    · exact h x hx (-1) (Set.mem_uIcc.2 (.inr ⟨h', h1.le⟩)) (hroot x hx).1.1.2
    · exact h x hx 1 (Set.mem_uIcc.2 (.inl ⟨h2.le, h'⟩)) (hroot x hx).2.1.2
  · obtain ⟨T, hT⟩ := exists_isLinearisationOn hpole hlie 𝒰 (lam + 1 / 2)
    refine ⟨T, hT, isFredholm_of_model hinc hproj hlie hcl hskew htr hC hpole
      (fun ⟨x, hx⟩ => ?_) hT⟩
    have := abs_lt.1 (habs x hx lam hlam)
    exact ⟨by linarith, by linarith⟩

end KapustinWitten
