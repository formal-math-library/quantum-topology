/-
Every balanced sutured manifold has an admissible balanced diagram.
-/
import Canon.Bridge.Proofs.Sutured.GradientLikeExistence
import Canon.Bridge.Proofs.Sutured.NonemptySurface
import Canon.Lemmas.Sutured.DiagramOfField.Admissible
import Canon.Lemmas.Sutured.FloerDataExists

/-!
# Balanced sutured manifolds have admissible diagrams

A balanced sutured manifold has a gradient-like field with one height of the saddles on each
side, whose diagram becomes admissible after an isotopy; its surface is not empty when the
manifold is not, so it carries data for nearly symmetric almost complex structures.

## Main results

* `Sutured.SuturedManifold.IsBalanced.exists_admissibleDiagram`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Sutured.SuturedManifold

/-- A balanced sutured manifold has an admissible balanced diagram, with non-empty surface if
the manifold is not empty. -/
theorem IsBalanced.exists_admissibleDiagram {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} (hγ : γ.IsBalanced) :
    ∃ D : BalancedDiagram γ, D.IsAdmissible ∧ (Nonempty M → Nonempty D.Surface) := by
  obtain ⟨d, w, f, a, b, α, β, hgl, hα, hβ, hlow, hup⟩ := hγ.exists_isGradientLike
  obtain ⟨D, -, hD⟩ :=
    hgl.exists_admissibleDiagram hγ.tori_eq_empty hγ.2.2 hα hβ hlow hup
  exact ⟨D, hD, fun _ => D.nonempty_surface hγ⟩

/-- A balanced sutured manifold that is not empty has an admissible balanced diagram with data
for nearly symmetric almost complex structures. -/
theorem IsBalanced.exists_admissibleDiagram_surfaceFloerData {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    [Nonempty M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
    (hγ : γ.IsBalanced) :
    ∃ (D : BalancedDiagram γ) (_ : Nonempty D.Surface), D.IsAdmissible ∧
      Nonempty (SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) := by
  obtain ⟨D, hD, hS⟩ := hγ.exists_admissibleDiagram
  have := hS inferInstance
  exact ⟨D, this, hD, D.nonempty_surfaceFloerData⟩

end Sutured.SuturedManifold
