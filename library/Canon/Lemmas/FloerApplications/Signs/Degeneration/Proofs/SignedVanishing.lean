/-
Lemmas only: the signed degeneration count vanishes once it cancels along small triangles.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedGraphPair
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedOrientations
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedWellDefined
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedZero

/-!
# The signed degeneration count from the triangle law

The signed count is the same at all realisations of two cut systems and is zero on graphs, so it
vanishes as soon as it cancels along small product triangles.  As it does not depend on the
orientations, it then vanishes for the systems of any set of paths with those of the data.

## Main results

* `FarFloer.Signs.Degeneration.signedFull_eq_zero_of_triangleLaw`
-/

open Set Function Canon HeegaardFloer
open FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.MinusParity
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs.Degeneration

/-- **The signed count of a diagram with one basepoint vanishes**, for every system of
orientations, from its cancellation along small product triangles. -/
theorem signedFull_eq_zero_of_triangleLaw [Fact (1 ≤ (3 : ℝ≥0∞))]
    (htri : ∀ {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
      [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] [ConnectedSpace F] {n : ℕ}, 0 < n →
      ∀ (o : Canon.ManifoldOrientation (𝓡 2) F) (C : Target)
        (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface), IsPositive o e →
        _root_.Surface.IsOfType C.Surface n 0 0 →
      ∀ (α β γ : Fin n → SimpleClosedCurve (𝓡 2) F) (Z : Fin n → F),
        IsTransversePair α β Z → IsTransversePair β γ Z → IsTransversePair α γ Z →
        (∀ i j k, (α i).range ∩ (β j).range ∩ (γ k).range ⊆ range Z) → HasOneTurn o α β γ Z →
        ∃ (R : Realisation (fun C a b J => IsDiagramPath C a b J) o α β Z)
          (R₁ : Realisation (fun C a b J => IsDiagramPath C a b J) o β γ Z)
          (R₂ : Realisation (fun C a b J => IsDiagramPath C a b J) o α γ Z)
          (s : TamedSystem R.a R.b) (s₁ : TamedSystem R₁.a R₁.b) (s₂ : TamedSystem R₂.a R₂.b)
          (u v : ℤ), IsUnit u ∧ IsUnit v ∧
          signedFull R₂.a R₂.b s₂ R₂.J R₂.x =
            u * signedFull R.a R.b s R.J R.x + v * signedFull R₁.a R₁.b s₁ R₁.J R₁.x)
    {D : PointedDiagram} (hk : D.k = 1) (A : AnalyticData D) {J : D.target.Path D.d}
    (hJ : A.IsPath J) (hreg : D.IsMinusRegular 3 J)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (x : D.Generator) : signedFull D.lower D.upper o J x = 0 := by
  obtain ⟨s⟩ := nonempty_tamedSystem (D := D)
  rw [signedFull_eq_of_orientations A hJ (fun _ h => isTamedPath_of_isPath h) h𝒥 s o x]
  exact signedFull_eq_zero_of_laws
    (fun o α β Z R R' s s' =>
      congrArg Int.natAbs (signedFull_eq_of_realisations o α β Z R R' s s'))
    htri (fun o β γ Z hg R s => signedFull_eq_zero_of_realisation o β γ Z hg R s)
    D hk A hJ hreg s x

end FarFloer.Signs.Degeneration

end
