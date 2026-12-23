/-
Orientation-preserving embeddings of the model space of the star charts into an oriented
3-manifold.
-/
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Embeddings of the model space `ℝ × ℂ` into an oriented 3-manifold

The star charts of a graph clasper are defined on the model space `ℝ × ℂ`, and a graph clasper
of `ℝ × ℂ` is carried into an oriented 3-manifold by a smooth injective map which preserves
orientation (`Clasper.GraphClasper.map`).  Such maps exist around every point.

## Main results

* `Clasper.modelReflection`: the reflection `(h, ζ) ↦ (-h, ζ)`, which reverses the standard
  orientation of `ℝ × ℂ` (`Clasper.preserves_neg_modelReflection`).
* `Clasper.exists_modelEmbedding`: every point of an oriented 3-manifold without boundary is the
  image of the origin under a smooth injective orientation-preserving map of `ℝ × ℂ`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The reflection `(h, ζ) ↦ (-h, ζ)` of the model space `ℝ × ℂ`. -/
def modelReflection : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)

/-- The reflection of the model space changes the sign of the height. -/
theorem modelReflection_apply (p : ℝ × ℂ) : modelReflection p = (-p.1, p.2) := rfl

/-- The reflection of the model space reverses its standard orientation. -/
theorem preserves_neg_modelReflection :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (-(Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex))
      modelReflection := by
  intro x
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 3)
    Manifold3.finrank_real_prod_complex Manifold3.finrank_real_prod_complex
    Manifold3.realComplexBasis Manifold3.realComplexBasis Manifold3.stdOrientationRealComplex_eq
    Manifold3.stdOrientationRealComplex_eq ?_
  have h : (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) modelReflection x
      (Manifold3.realComplexBasis i)) =
      fun i => modelReflection (Manifold3.realComplexBasis i) := by
    funext i
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  have h0 : (Manifold3.realComplexBasis.det fun i =>
      modelReflection (Manifold3.realComplexBasis i)) < 0 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two,
      Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two, modelReflection_apply]
  exact h ▸ h0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Every point of an oriented 3-manifold without boundary is the image of the origin under a
smooth injective map of the model space `ℝ × ℂ` of the star charts which preserves
orientation. -/
theorem exists_modelEmbedding (oM : Manifold.Orientation (𝓡 3) M) (x₀ : M) :
    ∃ j : ℝ × ℂ → M, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ j ∧ Function.Injective j ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
        oM j ∧ j 0 = x₀ := by
  obtain ⟨i, hi, hiinj, hi0⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 3)) x₀
  have hism : ContMDiff (𝓡 3) (𝓡 3) ∞ i := hi.contMDiff
  have hbij : ∀ y, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) i y) := fun y =>
    (hi y).bijective_mfderiv (by simp)
  have hid : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) i y := fun y =>
    hism.mdifferentiableAt (by simp)
  have hLsm : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ modelToEuclidean :=
    modelToEuclidean.contDiff.contMDiff
  have hLd : ∀ x, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) modelToEuclidean x := fun x =>
    hLsm.mdifferentiableAt (by simp)
  have hglob : ∀ o' : Manifold.Orientation (𝓡 3) M,
      (Manifold.Orientation.euclidean 3).PreservesAt o' i 0 →
        (Manifold.Orientation.euclidean 3).Preserves o' i := fun o' h y =>
    Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
      isPreconnected_univ (hism.of_le (by simp)).contMDiffOn (fun z _ => hbij z) (mem_univ 0) h
      (mem_univ y)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) oM
    (hbij 0) with h | h
  · refine ⟨i ∘ modelToEuclidean, hism.comp hLsm, hiinj.comp modelToEuclidean.injective,
      fun x => ?_, ?_⟩
    · exact Manifold.Orientation.PreservesAt.comp (hglob oM h _) (preserves_modelToEuclidean x)
        (hid _) (hLd x)
    · simp [hi0]
  · have hcsm : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ modelReflection :=
      modelReflection.contDiff.contMDiff
    refine ⟨i ∘ modelToEuclidean ∘ modelReflection, hism.comp (hLsm.comp hcsm),
      hiinj.comp (modelToEuclidean.injective.comp modelReflection.injective), fun x => ?_, ?_⟩
    · have h1 : (-(Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex)).PreservesAt
          (-(Manifold.Orientation.euclidean 3)) modelToEuclidean (modelReflection x) :=
        Manifold.Orientation.preservesAt_neg_neg_iff.2 (preserves_modelToEuclidean _)
      have h2 : (-(Manifold.Orientation.euclidean 3)).PreservesAt oM i
          (modelToEuclidean (modelReflection x)) := by
        have := Manifold.Orientation.preservesAt_neg_neg_iff.2 (hglob (-oM) h
          (modelToEuclidean (modelReflection x)))
        rwa [Manifold.Orientation.neg_neg] at this
      have h3 := Manifold.Orientation.PreservesAt.comp h1 (preserves_neg_modelReflection x)
        (hLd _) (hcsm.mdifferentiableAt (by simp))
      exact Manifold.Orientation.PreservesAt.comp h2 h3 (hid _)
        ((hLsm.comp hcsm).mdifferentiableAt (by simp))
    · have h0 : modelReflection (0 : ℝ × ℂ) = 0 := map_zero _
      simp [h0, hi0]

end Clasper
