/-
Operators of diffeomorphisms as maps of composites of two cylinders.
-/
import Canon.CGP.MappingClassAction
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.CGP.CylinderComposition
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.CGP.StateMapExists
import Canon.Lemmas.CGP.Union.Exists
import Canon.Lemmas.CGP.UnionCongr
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.SumParts

/-!
# Operators of diffeomorphisms and Lagrangian subspaces

Let `f` be a diffeomorphism of a decorated surface `S` with Lagrangian subspace `L` which keeps
the rest of the decoration.  Its mapping cylinder ends at the surface `S` with the Lagrangian
subspace `f_*(L)`, and the cylinder between `f_*(L)` and `L` leads back to `S`.  The operator of
`f` is the map of the composite of these two cylinders.

## Main results

* `CGP.IsGradedStateMap.congr_cobordism`: diffeomorphic decorated cobordisms have the same map
  of graded vector spaces.
* `CGP.isDiffeomorphismOperator_iff_exists_isGluing`: the operator of `f` is `𝕍` of the composite
  of the two cylinders.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

/-- Diffeomorphic decorated cobordisms have the same maps of graded vector spaces. -/
theorem IsGradedStateMap.congr_cobordism {M M' : DecoratedCobordism S S'}
    {L : GradedStateSpace S ⟶ GradedStateSpace S'} (hL : IsGradedStateMap M L)
    (h : M.IsDiffeomorphic M') : IsGradedStateMap M' L := fun m => by
  obtain ⟨⟨I, X, hI, hX⟩, hall⟩ := hL m
  obtain ⟨g, hg, hgL⟩ := hall I X hI hX
  obtain ⟨Y, hY⟩ := M'.exists_isDisjointUnion I
  exact ⟨⟨I, Y, hI, hY⟩, fun I' X' hI' hX' => ⟨g, hg.of_isDiffeomorphic
    (hX.isDiffeomorphic_of_isDiffeomorphic hX' h (hI.isDiffeomorphic hI')), hgL⟩⟩

/-- The decorated surface `S` with the Lagrangian subspace `f_*(L)` in place of `L`: the classes
whose pull-back along the diffeomorphism `f` lies in `L`. -/
abbrev DecoratedSurface.mapLagrangian (S : DecoratedSurface r)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f) : DecoratedSurface r :=
  { S with
    lagrangian := S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)
    isLagrangian := FieldTheoryResults.RTDefect.isLagrangianB_comap f hf S.isLagrangian }

/-- **The operator of a diffeomorphism.**  Let the diffeomorphism `f` of the decorated surface `S`
keep the orientation, the base points, the marked points and the class.  Its operator is the map
`𝕍(X)` of the composite `X` of the mapping cylinder of `f` from `S` to the surface with the
Lagrangian subspace `f_*(L)` and the cylinder from this surface back to `S`. -/
theorem isDiffeomorphismOperator_iff_exists_isGluing
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (hbase : ∀ i, f (S.base i) ∈ range S.base)
    (hmarks : MarkedPoint.map f '' S.marks = S.marks)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S.cohomologyClass)
    (N : GradedStateSpace S ⟶ GradedStateSpace S) :
    IsDiffeomorphismOperator S f N ↔
      ∃ (M : DecoratedCobordism S (S.mapLagrangian f hf))
        (C : DecoratedCobordism (S.mapLagrangian f hf) S) (X : DecoratedCobordism S S),
        M.IsMappingCylinder (S' := S.mapLagrangian f hf) f ∧
          C.IsMappingCylinder (S := S.mapLagrangian f hf)
            (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧
          M.IsGluing C X ∧ IsGradedStateMap X N := by
  obtain ⟨M₁, C₁, X₁, hM₁, hC₁, hX₁, ⟨ψ, h1, h2, h3, -⟩, β, hβ, hw⟩ :=
    DecoratedCobordism.exists_isGluing_mappingCylinders (S' := S.mapLagrangian f hf) (S'' := S)
      f hf hbase hmarks hclass (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (MarkDiscs.preserves_refl S) (fun i => ⟨i, rfl⟩) (MarkDiscs.map_refl_image_marks S)
      S.isPullbackOn_refl
  rw [β.maslovIndex_eq_zero_of_isotropic ((S.mapLagrangian f hf).isLagrangian.of_isCupPairing hβ).1,
    neg_zero] at hw
  have hX : X₁.IsMappingCylinder f := ⟨ψ, h1, h2, h3, hw⟩
  constructor
  · rintro ⟨Y, hY, hN⟩
    exact ⟨M₁, C₁, X₁, hM₁, hC₁, hX₁, hN.congr_cobordism (hY.isDiffeomorphic hX)⟩
  · rintro ⟨M, C, X, hM, hC, hXg, hN⟩
    exact ⟨X₁, hX, hN.congr_cobordism (hXg.isDiffeomorphic_congr (hM.isDiffeomorphic hM₁)
      (hC.isDiffeomorphic hC₁) hX₁)⟩

end CGP
