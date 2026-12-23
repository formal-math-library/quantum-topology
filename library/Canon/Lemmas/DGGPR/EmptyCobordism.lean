/-
The decorated cobordisms without points, coloured by a category.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.DGGPR.EmptyUnique
import Canon.Lemmas.DGGPR.TorusCylinder
import Canon.Lemmas.RibbonGraph.Diagrams

/-!
# Decorated cobordisms without points

Between two decorated surfaces without points there is one decorated cobordism without points of
each weight.  Gluings and disjoint unions of such add the weights, and the one of weight `0` is
the mapping cylinder of every diffeomorphism.

## Main definitions

* `DGGPR.DecoratedCobordism.ofIsEmpty E E' n`: the cobordism without points of weight `n`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C}

/-- The disjoint union of surfaces without points has none. -/
instance DecoratedSurface.isEmpty_surface_sum (E E' : DecoratedSurface C)
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] :
    IsEmpty (E.sum E').surface.carrier :=
  inferInstanceAs (IsEmpty (E.surface.carrier ⊕ E'.surface.carrier))

namespace DecoratedCobordism

/-- The decorated cobordism without points of weight `n` between surfaces without points. -/
def ofIsEmpty (E E' : DecoratedSurface C) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    (n : ℤ) : DecoratedCobordism E E' where
  toBordismB := emptyBordism _ _
  graph := CobordismGraph.void E.marks_eq_empty_of_isEmpty E'.marks_eq_empty_of_isEmpty _
  weight := n

instance isEmpty_carrier_ofIsEmpty (E E' : DecoratedSurface C) [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] (n : ℤ) : IsEmpty (ofIsEmpty E E' n).toBordismB.carrier :=
  inferInstanceAs (IsEmpty (emptyBordism _ _).carrier)

/-- The cobordism without points of weight `n + n'` is a gluing of those of weights `n`, `n'`. -/
theorem isGluing_ofIsEmpty (E E' E'' : DecoratedSurface C) [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] [IsEmpty E''.surface.carrier] (n n' : ℤ) :
    (ofIsEmpty E E' n).IsGluing (ofIsEmpty E' E'' n') (ofIsEmpty E E'' (n + n')) := by
  have h0 : IsEmpty (ofIsEmpty E E'' (n + n')).toBordismB.carrier := inferInstance
  refine ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, ?_, ?_, ?_, ?_, ?_⟩
  · exact BordismB.IsGluing.mk continuous_of_discreteTopology continuous_of_discreteTopology
      (fun x => isEmptyElim x) (fun x => isEmptyElim x) (Subsingleton.elim _ _)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun w => isEmptyElim w)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun y => isEmptyElim y)
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩ ⟨1, one_pos, fun p => isEmptyElim p.2⟩
  · exact Subsingleton.elim _ _
  · ext z
    exact isEmptyElim z.1
  · ext w
    exact isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
  · obtain ⟨β, hβ, -⟩ := E'.surface.exists_isIntersectionForm_isLagrangian_of_isEmpty ⊥
    have hsub : Subsingleton (singularCohomologyB ℝ E'.surface.carrier ℝ 1) := by
      have := isEmpty_singularSimplex (X := E'.surface.carrier) 1
      unfold singularCohomologyB
      infer_instance
    refine ⟨β, hβ, ?_⟩
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]
    rfl

/-- The cobordism without points of weight `n + n'` is a disjoint union of those of weights `n`
and `n'`. -/
theorem isDisjointUnion_ofIsEmpty (E₁ E₁' E₂ E₂' : DecoratedSurface C)
    [IsEmpty E₁.surface.carrier] [IsEmpty E₁'.surface.carrier] [IsEmpty E₂.surface.carrier]
    [IsEmpty E₂'.surface.carrier] (n n' : ℤ) :
    (ofIsEmpty E₁ E₁' n).IsDisjointUnion (ofIsEmpty E₂ E₂' n')
      (ofIsEmpty (E₁.sum E₂) (E₁'.sum E₂') (n + n')) := by
  have h0 : IsEmpty (ofIsEmpty (E₁.sum E₂) (E₁'.sum E₂') (n + n')).toBordismB.carrier :=
    inferInstance
  have h1 : IsEmpty ((ofIsEmpty E₁ E₁' n).toBordismB.sum
      (ofIsEmpty E₂ E₂' n').toBordismB).carrier :=
    inferInstanceAs (IsEmpty ((ofIsEmpty E₁ E₁' n).toBordismB.carrier ⊕
      (ofIsEmpty E₂ E₂' n').toBordismB.carrier))
  refine ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
            contMDiff_toFun := fun x => isEmptyElim x
            contMDiff_invFun := fun x => isEmptyElim x }, ?_, ?_, ?_, rfl⟩
  · exact ⟨Manifold.Orientation.preserves_of_isEmpty _ _ _,
      ⟨1, one_pos, fun p => isEmptyElim (α := (E₁.sum E₂).surface.carrier) p.2⟩,
      ⟨1, one_pos, fun p => isEmptyElim (α := (E₁'.sum E₂').surface.carrier) p.2⟩⟩
  · ext z
    exact isEmptyElim z.1
  · ext w
    exact isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)

/-- The cobordism without points of weight `0` is the mapping cylinder of every diffeomorphism. -/
theorem isMappingCylinder_ofIsEmpty (E E' : DecoratedSurface C) [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] (f : E.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.surface.carrier) :
    (ofIsEmpty E E' 0).IsMappingCylinder f := by
  have h1 : IsEmpty (Icc (0 : ℝ) 1 × E'.surface.carrier) := inferInstance
  refine ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
            contMDiff_toFun := fun x => isEmptyElim x
            contMDiff_invFun := fun x => isEmptyElim x }, ?_, ?_, rfl⟩
  · exact ⟨Manifold.Orientation.preserves_of_isEmpty _ _ _, 1, one_pos,
      fun p => isEmptyElim p.2, fun p => isEmptyElim p.2⟩
  · refine Prod.ext ?_ ?_
    · ext z
      exact isEmptyElim z.1
    · ext w
      exact isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)

end DecoratedCobordism

end DGGPR

end
