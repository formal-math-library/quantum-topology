/-
The composition of extended morphisms in the first homology.
-/
import Canon.Bordism.ExtendedMorphism
import Canon.Lemmas.Bordism.ExtendedMorphismLaws
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian

/-!
# Extended morphisms in the first homology

An extended surface carries a Lagrangian subspace of the first real cohomology, and an isotopy class
of orientation-preserving diffeomorphisms carries it over by pull-back.  Poincaré duality turns this
into the image of a Lagrangian subspace of the first homology under the induced map, and Wall's
triple index for the cup product into that for the intersection form.

## Main results

* `Checks.map_isotopyClass_push`: the subspace carried over.
* `Checks.extendedMorphism_comp_eq`: the composite of two extended morphisms.
-/

open AlgebraicTopology BordismB BordismB.ClosedOrientedManifold LinearMap.BilinForm

noncomputable section

namespace Checks

section Push

variable {M N : ClosedOrientedManifold 2}
  {DM : singularCohomologyB ℝ M.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne M.carrier}
  {DN : singularCohomologyB ℝ N.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne N.carrier}

/-- An orientation-preserving diffeomorphism carries the dual of the pull-back of a class to the
dual of the class. -/
theorem map_dual_map (hM : IsDuality M DM) (hN : IsDuality N DN) (f : OrientedDiffeo M N)
    (b : singularCohomologyB ℝ N.carrier ℝ 1) :
    HomologyOne.map ⟨f.toFun, f.1.continuous⟩
      (DM (singularCohomologyB.map ℝ ℝ 1 ⟨f.toFun, f.1.continuous⟩ b)) = DN b := by
  obtain ⟨βM, hβM, hDM⟩ := hM
  obtain ⟨βN, hβN, hDN⟩ := hN
  refine HomologyOne.ext fun a => ?_
  rw [hDN, ← hβM.apply_map_map hβN f.1 f.2 a b]
  exact (singularCohomologyB.kronecker_map ℝ _ a _).symm.trans (hDM _ _)

/-- **The subspace carried over by a diffeomorphism, in homology**: under Poincaré duality it is
the image under the map on the first homology. -/
theorem map_isotopyClass_push (hM : IsDuality M DM) (hN : IsDuality N DN) (f : OrientedDiffeo M N)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    ((IsotopyClass.mk f).push L).map DN.toLinearMap =
      (L.map DM.toLinearMap).map (HomologyOne.map ⟨f.toFun, f.1.continuous⟩) := by
  ext y
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, ⟨_, hb, rfl⟩, map_dual_map hM hN f b⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨b, rfl⟩ := f.map_bijective.2 a
    exact ⟨b, ha, (map_dual_map hM hN f b).symm⟩

end Push

/-- **The composite of two extended morphisms, in homology**: it is `(f₂ f₁, n₂ + n₁ + σ)` with
Wall's triple index `σ` of the subspaces `A = (f₂ f₁)_* L₁`, `B = (f₂)_* L₂` and `C = L₃` of the
first homology of the last surface, for its intersection form. -/
theorem extendedMorphism_comp_eq {Y₁ Y₂ Y₃ : ExtendedSurface}
    {D₁ : singularCohomologyB ℝ Y₁.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne Y₁.surface.carrier}
    {D₂ : singularCohomologyB ℝ Y₂.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne Y₂.surface.carrier}
    {D₃ : singularCohomologyB ℝ Y₃.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne Y₃.surface.carrier}
    (h₁ : IsDuality Y₁.surface D₁) (h₂ : IsDuality Y₂.surface D₂) (h₃ : IsDuality Y₃.surface D₃)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ Y₃.surface.carrier ℝ 1)}
    (hβ : @IsCupPairing 1 1 Y₃.surface ℝ _ β)
    (f₁ : OrientedDiffeo Y₁.surface Y₂.surface) (f₂ : OrientedDiffeo Y₂.surface Y₃.surface)
    (n₁ n₂ : ℤ) {A B C : Submodule ℝ (HomologyOne Y₃.surface.carrier)}
    (eA : (Y₁.lagrangian.map D₁.toLinearMap).map
      (HomologyOne.map ⟨(f₁.trans f₂).toFun, (f₁.trans f₂).1.continuous⟩) = A)
    (eB : (Y₂.lagrangian.map D₂.toLinearMap).map
      (HomologyOne.map ⟨f₂.toFun, f₂.1.continuous⟩) = B)
    (eC : Y₃.lagrangian.map D₃.toLinearMap = C) :
    ∃ (hA : ∀ x ∈ A, ∀ y ∈ A, homologyForm D₃ β x y = 0)
      (hB : ∀ x ∈ B, ∀ y ∈ B, homologyForm D₃ β x y = 0)
      (hC : ∀ x ∈ C, ∀ y ∈ C, homologyForm D₃ β x y = 0),
      ExtendedMorphism.comp ((IsotopyClass.mk f₂, n₂) : ExtendedMorphism Y₂ Y₃)
          ((IsotopyClass.mk f₁, n₁) : ExtendedMorphism Y₁ Y₂) =
        (IsotopyClass.mk (f₁.trans f₂), n₂ + n₁ + wallTripleIndex _ hA hB hC) := by
  obtain rfl := Y₃.isIntersectionForm_intersectionForm.eq hβ
  have hD (a b) : homologyForm D₃ Y₃.intersectionForm (D₃ a) (D₃ b) = Y₃.intersectionForm a b :=
    homologyForm_apply a b
  rw [← map_isotopyClass_push h₁ h₃] at eA
  rw [← map_isotopyClass_push h₂ h₃] at eB
  have h {L : Submodule ℝ (singularCohomologyB ℝ Y₃.surface.carrier ℝ 1)} {V}
      (hL : ∀ x ∈ L, ∀ y ∈ L, Y₃.intersectionForm x y = 0) (e : L.map D₃.toLinearMap = V) :
      ∀ x ∈ V, ∀ y ∈ V, homologyForm D₃ Y₃.intersectionForm x y = 0 := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := e.ge hx
    obtain ⟨b, hb, rfl⟩ := e.ge hy
    exact (hD a b).trans (hL a ha b hb)
  exact ⟨h (Y₃.intersectionForm_push_apply_eq_zero _) eA,
    h (Y₃.intersectionForm_push_apply_eq_zero _) eB, h Y₃.intersectionForm_apply_eq_zero eC,
    congrArg (fun k : ℤ => (IsotopyClass.mk (f₁.trans f₂), n₂ + n₁ + k))
      (wallTripleIndex_eq_of_map_eq D₃ hD eA eB eC _ _ _ _ _ _)⟩

end Checks
