/-
First lemmas: a surface cut along a system of circles as a punctured plane.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainDisc
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Manifold.Orientation.ModelChange

/-!
# A surface cut along a system of circles as a punctured plane: first lemmas
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.MOV

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {n : ℕ}

variable (X) in
/-- A compact Riemann surface of genus `n` is a closed oriented surface of that genus. -/
theorem exists_closedSurface_diffeomorph (hX : Surface.IsOfType X n 0 0) :
    ∃ T : Canon.ClosedOrientedManifold 2, ∃ _ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T.carrier,
      ConnectedSpace T.carrier ∧ Canon.homTwoCard T.carrier = 2 ^ (2 * n) := by
  let c : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set ψ := c.toHomeomorph.toOpenPartialHomeomorph with hψd
  have hψ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ ψ.source := c.contDiff.contMDiff.contMDiffOn
  have hψ' : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target := c.symm.contDiff.contMDiff.contMDiffOn
  have h : ∀ x : X, chartAt ℂ x x ∈ ψ.source := fun _ => mem_univ _
  have : IsManifold (𝓡 2) ∞ (Manifold.ModelChange ψ X h) :=
    Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' X h
  have : IsManifold (𝓡 2) 1 (Manifold.ModelChange ψ X h) := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, ℂ) 1 X := .of_le (n := ∞) (by simp)
  obtain ⟨o, -⟩ := Diag.exists_complexPositive_orientation X
  let T : Canon.ClosedOrientedManifold 2 :=
    { carrier := Manifold.ModelChange ψ X h
      orientation := (Manifold.ModelChange.orientation (hψ.of_le (by simp))
        (hψ'.of_le (by simp)) o).toOther }
  let d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T.carrier :=
    Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' X h
  have hT : Surface.IsOfType T.carrier n 0 0 := hX.of_homeomorph d.toHomeomorph
  have := hT.connectedSpace
  refine ⟨T, d, inferInstance, ?_⟩
  obtain ⟨m, e, -⟩ := Canon.StandardSurface.exists_diffeomorph_standardSurface T
  rw [Canon.homTwoCard_congr e.toHomeomorph]
  refine (Canon.StandardSurface.homTwoCard_surface m).trans ?_
  have hm : Canon.IsSurfaceOfType m 0 T.carrier :=
    (Canon.StandardSurface.isSurfaceOfType m).of_homeomorph e.toHomeomorph.symm
  obtain ⟨x⟩ : Nonempty T.carrier := ConnectedSpace.toNonempty
  obtain ⟨a⟩ := hT.isSurfaceOfType_other.firstHomology x
  obtain ⟨b⟩ := hm.firstHomology x
  have := (a.symm.trans b).toIntLinearEquiv.finrank_eq
  simp only [Module.finrank_fin_fun] at this
  congr 1
  omega

end FloerAnalysis.MOV
