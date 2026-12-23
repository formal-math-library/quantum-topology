/-
The class of the flattenings does not depend on the degree-one triangulation.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.GeometricCycle
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.Existence
import Canon.Lemmas.FurtherNotions.FilledCusps.FlatteningValue
import Canon.Lemmas.FurtherNotions.IdealDegree.DegreeOneOfCount

/-!
# Independence of the degree-one triangulation

The class of an admissible choice of flattenings of a degree-one ideal triangulation is the value of
one linear map at a relative cycle of the manifold, and the Bloch–Wigner function of it is the
volume. So all these classes are equal, and they lie in the extended Bloch group. If the choice is a
strong flattening, there is even a continuous map of degree one with the same points at infinity.

## Main results

* `Hyperbolic.DegreeOneTriangulation.exists_hasDegreeOne`
* `Hyperbolic.DegreeOneTriangulation.exists_refined_value`
* `Hyperbolic.DegreeOneTriangulation.flatteningClass_mem_blochGroup`
* `Hyperbolic.DegreeOneTriangulation.flatteningClass_eq`
-/

noncomputable section

open Set CuspChains SingularSubdivision
open scoped MatrixGroups

namespace Hyperbolic.DegreeOneTriangulation

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} {R R' : DegreeOneTriangulation S.Γ}

/-- **A continuous map of degree one** with the shapes of a degree-one ideal triangulation that has
a strong flattening. -/
theorem exists_hasDegreeOne (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hvol : S.volume < ⊤) {F : Fin R.gluing.numTet → FlattenedBloch.Flattening}
    (hz : ∀ t, (F t).z = R.idealization.shape t)
    (hF : FlattenedBloch.IsStrongFlattening R.gluing R.sign F) :
    ∃ (φ : C(R.gluing.Space, CuspCompactification S.Γ)) (I : IdealizationData S.Γ R.gluing φ),
      HasDegreeOne R.gluing R.sign φ ∧ ∀ t, (F t).z = I.shape t := by
  obtain ⟨φ, I, hI⟩ :=
    FurtherNotions.IdealDegree.exists_continuous_idealizationData_of_isStrongFlattening hΓ
      R.idealization hz hF
  refine ⟨φ, I, FurtherNotions.IdealDegree.hasDegreeOne_of_ae_coveringDegree_eq_one hΓ h hvol
    R.isOrientation I ?_, fun t => (hz t).trans ?_⟩
  · rw [IdealizationData.coveringDegree_eq_of_point_eq hI]
    exact R.degree_one
  · unfold IdealizationData.shape
    congr 1
    exact (congrFun hI t).symm

/-- **The class of an admissible choice is a value on a relative cycle**, and it lies in the
extended Bloch group. -/
theorem exists_refined_value (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := CompleteStructure.cuspAction hΓ
    ∃ W : SChain X 3 →ₗ[ℤ] FlattenedBloch.PreBlochGroup,
      (∀ e : SChain X 3, (∀ τ ∈ e.support, range τ ⊆
        (h.ballSystem hΓ).ends (CompleteStructure.IsCuspCoordinates.projMap S)) → W e = 0) ∧
      (∀ c : SChain X 4, W (sbdry X 3 c) = 0) ∧
      ∀ (R : DegreeOneTriangulation S.Γ) (F : Fin R.gluing.numTet → FlattenedBloch.Flattening),
        R.IsAdmissible F → FlattenedBloch.flatteningClass R.sign F ∈ FlattenedBloch.blochGroup ∧
          ∃ z : SChain X 3, (∀ τ ∈ (sbdry X 2 z).support, range τ ⊆
            (h.ballSystem hΓ).ends (CompleteStructure.IsCuspCoordinates.projMap S)) ∧
            W z = FlattenedBloch.flatteningClass R.sign F := by
  obtain ⟨W, hWe, hWb, hW⟩ := FurtherNotions.FilledCusps.exists_framed_value hΓ h
  refine ⟨W, hWe, hWb, fun R F hF => ?_⟩
  obtain ⟨c, hc, e⟩ := FurtherNotions.FilledCusps.exists_framed_cycle hΓ R.isOrientation hF.1.2.1
    (fun n => hF.1.2.2.2 (n + 1)) hF.2
  have h := hW c hc
  rw [e] at h
  simp only [FlattenedBloch.symbolOrZero_flattening] at h
  exact h

/-- **The class of an admissible choice lies in the extended Bloch group.** -/
theorem flatteningClass_mem_blochGroup (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {F : Fin R.gluing.numTet → FlattenedBloch.Flattening} (hF : R.IsAdmissible F) :
    FlattenedBloch.flatteningClass R.sign F ∈ FlattenedBloch.blochGroup := by
  obtain ⟨W, -, -, hW⟩ := exists_refined_value hΓ h
  exact (hW R F hF).1

/-- Forgetting the integers gives the class of the shapes. -/
theorem toPreBloch_flatteningClass {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {R : DegreeOneTriangulation Γ} {F : Fin R.gluing.numTet → FlattenedBloch.Flattening}
    (hF : R.IsAdmissible F) :
    FlattenedBloch.toPreBloch (FlattenedBloch.flatteningClass R.sign F) = R.blochClass :=
  (FlattenedBloch.toPreBloch_flatteningClass _ F).trans
    (Finset.sum_congr rfl fun t _ => by rw [hF.1.2.1 t])

/-- **The class does not depend on the triangulation or on the admissible choice.** -/
theorem flatteningClass_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hvol : S.volume < ⊤) {F : Fin R.gluing.numTet → FlattenedBloch.Flattening}
    {F' : Fin R'.gluing.numTet → FlattenedBloch.Flattening} (hF : R.IsAdmissible F)
    (hF' : R'.IsAdmissible F') :
    FlattenedBloch.flatteningClass R.sign F = FlattenedBloch.flatteningClass R'.sign F' := by
  obtain ⟨W, hWe, hWb, hW⟩ := exists_refined_value hΓ h
  obtain ⟨-, z, hz, e⟩ := hW R F hF
  obtain ⟨-, z', hz', e'⟩ := hW R' F' hF'
  rw [← e, ← e']
  refine h.value_eq_of_apply_eq hΓ W
    (FiniteTypeFoundations.blochWignerHom.comp FlattenedBloch.toPreBloch) hWe hWb z z' hz hz' ?_ ?_
  · simp only [AddMonoidHom.comp_apply, e, e', toPreBloch_flatteningClass hF,
      toPreBloch_flatteningClass hF', blochWignerHom_blochClass]
  · simp only [AddMonoidHom.comp_apply, e, toPreBloch_flatteningClass hF, blochWignerHom_blochClass]
    exact (ENNReal.toReal_pos S.volume_ne_zero hvol.ne).ne'

end Hyperbolic.DegreeOneTriangulation

end
