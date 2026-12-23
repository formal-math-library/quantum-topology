/-
The surgery exact triangle from isotopies, handleslides, triangles and the models.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HS.SlideQuadruples
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.Invariance
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.HatTriangleOfInputs
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.FromHandleslide

/-!
# The inputs of the surgery exact triangle

Stabilisation invariance follows from handleslide invariance and levels exist, so the surgery
exact triangle needs only the invariance under isotopies and handleslides, the theorem on triangles
and the models of the surgery triangle.  The two invariances follow in turn from the theorem on
triangles and the models of short steps and of slides.

## Main results

* `FloerAnalysis.Surgery.exists_hat_triangle_of_steps`: the triangle from the steps.
* `FloerAnalysis.Surgery.exists_hat_triangle_of_models`: the triangle from triangles and models.
-/

open Set Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Surgery

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
  {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  {o₀ : Manifold.Orientation (𝓡 3) M₀}
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  {o₁ : Manifold.Orientation (𝓡 3) M₁}
  (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
    M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
    (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun L _ => HS.TriangleFacts M z J L)
  (hmodels : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {t : ℕ} (F : TriangleFrame S t), HasTriangleModels F)

include htri hmodels

/-- **The surgery triangle from the steps**: the invariances under isotopies and handleslides,
the facts of the theorem on triangles and the models give the whole statement. -/
theorem exists_hat_triangle_of_steps
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) → D.IsAdmissible →
      D'.IsAdmissible → D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hslide : Stab.HasHandleslideInvariance)
    (h₀ : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) o₀)
    (h₁ : IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 1) o₁) :
    ((∃ D : PointedDiagram,
        D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf oY ∧ Nonempty (AnalyticData D)) ∧
      (∃ D : PointedDiagram,
        D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf o₀ ∧ Nonempty (AnalyticData D)) ∧
      ∃ D : PointedDiagram,
        D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf o₁ ∧ Nonempty (AnalyticData D)) ∧
    HasHatTriangle oY o₀ o₁ :=
  exists_hat_triangle_of_inputs hiso hslide
    (Stab.stabilisation_invariance_of_handleslide hslide)
    (fun M _ _ _ hz hv => M.exists_isLevelSystem hz hv) htri hmodels h₀ h₁

/-- **The surgery triangle from triangles and models**: short steps give the invariance under
isotopies and quadruples of slides the invariance under handleslides. -/
theorem exists_hat_triangle_of_models (hband : Isotopy.HasBandModels)
    (hquad : HS.HasQuadrupleModels)
    (h₀ : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) o₀)
    (h₁ : IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 1) o₁) :
    ((∃ D : PointedDiagram,
        D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf oY ∧ Nonempty (AnalyticData D)) ∧
      (∃ D : PointedDiagram,
        D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf o₀ ∧ Nonempty (AnalyticData D)) ∧
      ∃ D : PointedDiagram,
        D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf o₁ ∧ Nonempty (AnalyticData D)) ∧
    HasHatTriangle oY o₀ o₁ := by
  have hiso := Isotopy.areEquivalent_of_triangles_and_models htri hband
  have hsq : ∀ D : PointedDiagram, D.IsAdmissible → ∀ A : AnalyticData D,
      A.HoldsForGenericPath fun J => D.hatDifferential J ∘ₗ D.hatDifferential J = 0 :=
    fun D hD A => by
      obtain ⟨G, hGδ, hG, hP⟩ :=
        hatDifferential_finite_comp_self_eq_zero_and_filtered_proved D hD A
      exact ⟨G, hGδ, hG, fun J hJ => (hP J hJ).2.2.1⟩
  exact exists_hat_triangle_of_steps htri hmodels hiso
    (fun D D' z z' hz hD hD' h => HS.areEquivalentForGenericPaths_of_isHandleslide hiso
      (HS.hasQuadruples_of_models hsq htri hquad) hz hD hD' h)
    h₀ h₁

end FloerAnalysis.Surgery

end
