/-
Invariance of the skein-valued count when the pair of a symplectic manifold and a brane is deformed:
the proof.
-/
import Canon.Geometry.SkeinCount.Scheme.Proofs.Degree
import Canon.Geometry.SkeinCount.Scheme.Proofs.KnotCount
import Canon.FurtherTheorems.BraneDeformation.Statements

/-!
# Deformations of the pair and the skein-valued count: proof
-/

open SkeinsOnBranes
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.BraneDeformation

attribute [local instance 50] CommCStarAlgebra.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf

/-- **The skein-valued count is invariant under deformations of the pair** `(X, L_K)`.

Route: as for one symplectic form, by `PerturbationScheme.IsAdequate.mk_eq_mk`; the area of the zero
section depends continuously on the time (`SkeinsOnBranes.NodalMap.exists_area_le`). -/
theorem isSkeinCount_iff_of_deformation_proved
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) X]
    [IsManifold (𝓡 6) ∞ X] (e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (σ : ℝ → SymplecticForm (𝓡 6) X) (he : SkeinCount.IsResolvedConifold η e (σ 0))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) (κ : B.LinkingForm)
    (hB : ∃ w i, SkeinCount.IsKnotLagrangian η (fun θ => K 0 θ) w i ∧
      Set.range i = Set.range fun x => e (B.map 0 x))
    (T : Set B.RelativeClass)
    (hT : ∀ s, T = {A : B.RelativeClass | ∃ u : Curve (σ s) (Set.range (B.map s)),
      u.HasClass B s A ∧ 0 < u.area (σ s)})
    (A : B.RelativeClass) (S : PerturbationScheme B A) (P : Set S.Param)
    (w : S.Param → S.Point → ℤ) (hS : S.IsAdequate P w)
    (J : S.Param → ∀ x : X, TangentSpace (𝓡 6) x →L[ℝ] TangentSpace (𝓡 6) x)
    (hJ : ∀ l₀, SkeinCount.IsConifoldStructure e (σ (S.time l₀)) (J l₀) ∧
      B.IsCompatible (S.time l₀) (J l₀) ∧
      (∃ ħ > 0, ∀ᶠ l in nhds l₀, ∀ u ∈ S.moduli l, ∀ p,
        ħ ≤ (S.curve u).componentArea (σ (S.time l)) p) ∧
      ∀ u ∈ S.moduli l₀, (S.curve u).IsHolomorphicOn (J l₀) ((𝓡∂ 2).boundary _)) :
    ∃ x : CompletedSkein B.orientation, ∀ l ∈ P, ∀ y, S.IsLinkedCount κ P w l y ↔ y = x := by
  have he₀ := he.isSmoothEmbedding
  have : T2Space X := he₀.isEmbedding.t2Space
  -- the zero section
  have hz (z : OnePoint ℂ) : (SkeinCount.sphereVector z, 0) ∈ Set.range e :=
    he.range_eq ▸ (SkeinCount.sphereVector_mem z).1
  choose Z hZ using hz
  have hZc : Continuous Z := he₀.isEmbedding.isInducing.continuous_iff.2
    ((SkeinCount.continuous_sphereVector.prodMk continuous_const).congr fun z => (hZ z).symm)
  have hZ' (z : ℂ) : e (Z z) = ((1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1], 0) := by
    refine (hZ z).trans (Prod.ext (funext fun i => ?_) rfl)
    fin_cases i <;> simp [SkeinCount.sphereVector, SkeinCount.lineVector] <;> ring
  obtain ⟨g, -, -, hg⟩ := StatementNotions.exists_isLinkedCount_iff finrank_euclideanSpace_fin κ hS
    (J := J) ⟨fun l => (hJ l).1.toIsAlmostComplexStructure, fun l => (hJ l).1.isTamed,
      fun l => (hJ l).2.1, fun l => (hJ l).2.2.2⟩
    (StatementNotions.CurveArea.exists_card_le he hZc hZ' hT fun l => (hJ l).2.2.1)
  exact ⟨_, hg⟩

end FurtherTheorems.BraneDeformation
