/-
The oriented pointed surfaces with one boundary circle.
-/
import Canon.Lemmas.HomologyCylinder.SurfaceTop
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.StableMappingClass.Closing.Proofs.Model
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Lemmas.TopManifold.RelativeFundamentalClassInterval
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Orientation

/-!
# The surface `Σ_{g,1}`, its two orientations and its base points

The source speaks of the compact oriented surface of genus `g` with one boundary component.  The
structure `Surface.OneBoundary g` records such a surface by a space, a class in
`H₂(Σ, ∂Σ; ℤ)` and a point of `∂Σ`.  This file shows that nothing else is recorded: the spaces
which occur are those of type `(g, 1, 0)`, any two of them are homeomorphic, and on each of them
the admitted classes are exactly two, opposite to one another, the two orientations.

## Main statements

* `Checks.OneBoundarySurface.exists_two_classes`: the two orientations.
* `Checks.OneBoundarySurface.exists_carrier_iff`: the spaces which occur.
-/

open AlgebraicTopology Set Topology TopologicalSpace TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace Checks.OneBoundarySurface

variable {g : ℕ}

/-- The interior of a surface with one boundary circle has an orientation. -/
theorem nonempty_rOrientation {X : Type*} [TopologicalSpace X] (hX : Surface.IsOfType X g 1 0) :
    Nonempty (ROrientation ℤ 2 ↥(manifoldBoundary 2 X)ᶜ) := by
  obtain ⟨S, _, _, hS, o, -, -, hg⟩ := StableMappingClass.Closing.exists_oneBoundarySurface g
  have := hg.t2Space
  have : IsManifold (𝓡∂ 2) 1 S := hS.of_le (by simp)
  let U : Opens S := ⟨(TopManifold.boundary 2 S)ᶜ, by
    rw [TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary]
    exact ModelWithCorners.isOpen_interior one_ne_zero⟩
  have : BoundarylessManifold (𝓡∂ 2) U := ⟨fun z => by
    have hz : (z : S) ∈ (𝓡∂ 2).interior S := by
      rw [← ModelWithCorners.compl_boundary, ← TopManifold.boundary_eq_modelBoundary]
      exact z.2
    exact (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph _ z).2 (by
      obtain ⟨e, he⟩ :=
        (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 2) (z : S)).1 hz
      exact ⟨e.subtypeRestr ⟨z⟩, by simpa using he⟩)⟩
  obtain ⟨μ⟩ := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡∂ 2) (M := U)).1
    ⟨o.restrictOpens U⟩
  rw [finrank_euclideanSpace_fin] at μ
  obtain ⟨e⟩ := Surface.nonempty_homeomorph_of_isOfType hg hX
  refine ROrientation.nonempty_of_homeomorph (e.subtype fun x => not_congr ?_) μ
  exact (mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding x).symm

/-- **The two orientations.**  On a surface with one boundary circle there are exactly two classes
that may serve as the fundamental class, and they are opposite to one another. -/
theorem exists_two_classes {X : Type} [TopologicalSpace X] (hX : Surface.IsOfType X g 1 0) :
    ∃ z : relativeHomology ℤ (univ : Set X) (manifoldBoundary 2 X) (subset_univ _) 2,
      z ≠ -z ∧ ∀ w, (∃ μ, IsRelativeFundamentalClass μ w) ↔ w = z ∨ w = -z := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.t2Space
  have hM : IsTopologicalManifold 2 X := hX.isTopologicalManifold
  have hc : IsClosed (manifoldBoundary 2 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hM.exists_halfSpace_chart x
  obtain ⟨μ⟩ := nonempty_rOrientation hX
  obtain ⟨ν, hν⟩ := μ.exists_neg
  obtain ⟨z, hz⟩ := exists_isRelativeFundamentalClass hM μ
  refine ⟨z, fun h => ?_, fun w => ⟨fun ⟨κ, hκ⟩ =>
    Manifold3.Additivity.eq_or_eq_neg_of_isRelativeFundamentalClass hM hz hκ, ?_⟩⟩
  · obtain ⟨G, -, hG, -⟩ := exists_push_off_boundary hM
    obtain ⟨y⟩ := (inferInstance : Nonempty X)
    let x : ↥(manifoldBoundary 2 X)ᶜ := ⟨G (y, 1), hG y⟩
    obtain ⟨e, he⟩ := Manifold3.Additivity.exists_chart_interior hM x
    refine LocalOrientation.neg_val_ne e he (μ.toFun x)
      ((relativeHomology.bijective_map_val_compl_singleton ℤ hc x isClosed_singleton 2).1 ?_)
    refine (map_neg _ _).trans ((congrArg Neg.neg (hz x).symm).trans ?_)
    exact (map_neg _ _).symm.trans ((congrArg _ h.symm).trans (hz x))
  · rintro (rfl | rfl)
    · exact ⟨μ, hz⟩
    · refine ⟨ν, fun x => (map_neg _ _).trans ((congrArg Neg.neg (hz x)).trans ?_)⟩
      exact (map_neg _ _).symm.trans (congrArg _ (hν x).symm)

/-- **The spaces which occur.**  The spaces of the surfaces `Σ_{g,1}` are the compact connected
orientable surfaces of genus `g` with one boundary circle. -/
theorem exists_carrier_iff {X : Type*} [TopologicalSpace X] :
    (∃ S : Surface.OneBoundary g, Nonempty (S.carrier ≃ₜ X)) ↔ Surface.IsOfType X g 1 0 := by
  refine ⟨fun ⟨S, ⟨e⟩⟩ => S.isOfType.of_homeomorph e, fun hX => ?_⟩
  obtain ⟨S, _, _, -, -, x, hx, hg⟩ := StableMappingClass.Closing.exists_oneBoundarySurface g
  obtain ⟨z, -, hz⟩ := exists_two_classes hg
  refine ⟨⟨S, hg, z, (hz z).2 (.inl rfl), x, ?_⟩, Surface.nonempty_homeomorph_of_isOfType hg hX⟩
  exact (boundary_eq_modelBoundary (n := 2) (X := S)).superset hx

end Checks.OneBoundarySurface
