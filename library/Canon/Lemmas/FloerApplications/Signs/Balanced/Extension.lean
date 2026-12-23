/-
One system of orientations for all data of a balanced diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.SphereRatio.OneOfConst
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension
import Canon.Lemmas.Sutured.Orientations.Equivalent

/-!
# Systems on all tamed paths of a balanced diagram

A coherent system of orientations for the paths of some data of a balanced diagram is the
restriction of one for all paths tamed for its two tori, as spheres do not tell two systems apart
on the symmetric product of its open surface.  So systems pass between any two data of the diagram
with the signs of the discs of every path that belongs to both, and a system for all tamed paths
is a common partner of its restrictions.

## Main results

* `FarFloer.Signs.exists_tamed_extension`: the system for all tamed paths.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Sutured

noncomputable section

namespace FarFloer.Signs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- The paths of data are tamed. -/
theorem paths_subset_tamed (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) :
    T.paths ⊆ {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} :=
  fun _ hJ => SurfaceFloerData.isTamedPath hJ

/-- **Extension.**  A system for the paths of data of a balanced diagram with circles comes from
one for all tamed paths. -/
theorem exists_tamed_extension (hs : 0 < D.size) (or : T.Orientations) :
    ∃ õ : CoherentOrientation
        {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
      (∀ ⦃x y : D.Generator⦄
          (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (x : D.SymProduct) y)
          (J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct)
          (r : StripRep D.size D.SymProduct) (b : StripBorder D.size), J ∈ T.paths → r.IsOver φ →
          b.IsFraming (r.operator J) (stripSections D.size) (stripTargets D.size)
            (stripForms D.size) → õ.sign φ J r b = or.sign φ J r b) ∧
      ∀ J ∈ T.paths, ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : D.SymProduct) y) (O : Set C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)),
        õ.diskSign J φ O = or.diskSign J φ O := by
  have : NeZero D.size := ⟨hs.ne'⟩
  obtain ⟨F, hF⟩ := D.exists_framedTori
  obtain ⟨Ji, hJi, hi⟩ := T.exists_path_eq_I
  obtain ⟨õ, hõ⟩ := exists_extension (SurfaceFloerData.hasFlatCharts D) hF (paths_subset_tamed T)
    (fun _ h₀ _ h₁ => SurfaceFloerData.exists_joiningPath h₀ h₁) hJi hi
    (fun p q x w hw hwx hε =>
      hasSignRatio_one_of_boundary_const F hJi hi ⟨w, hw, rfl, hwx⟩ hε) or
  exact ⟨õ, hõ, fun J hJ x y φ O =>
    diskSign_eq_of_sign_eq hJ (paths_subset_tamed T hJ) (fun r b hr hb => hõ φ J r b hJ hr hb) O⟩

end FarFloer.Signs

end
