/-
Cylinders over the torus as decorated cobordisms coloured by a category.
-/
import Canon.Bordism.Relabel
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.TorusIntersectionForm

/-!
# Cylinders over the torus as decorated cobordisms coloured by a category

The graph without ribbons and the cylinders over the torus between two Lagrangian lines.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C}

namespace CobordismGraph

/-- The graph without ribbons. -/
def void (hS : S.marks = ∅) (hS' : S'.marks = ∅) (W : BordismB S.surface S'.surface) :
    CobordismGraph (S := S) (S' := S') W where
  bottom := Boundary.empty
  top := Boundary.empty
  diagram := Diagram.void rfl rfl
  nhd := ∅
  chart h := (Set.not_nonempty_empty h).elim
  isOpen_nhd := isOpen_empty
  support_subset_nhd := by
    rintro p ⟨hp, -⟩
    rcases hp with hp | hp
    · obtain ⟨_, ⟨ρ, rfl⟩, -⟩ := hp
      exact ρ.elim0
    · obtain ⟨_, ⟨c, rfl⟩, -⟩ := hp
      exact c.elim0
  contMDiffOn_chart h := (Set.not_nonempty_empty h).elim
  injOn_chart h := (Set.not_nonempty_empty h).elim
  preservesAt_chart h := (Set.not_nonempty_empty h).elim
  bottom_end a ha := (Set.notMem_empty a ha).elim
  marks_bottom p hp := by rw [hS] at hp; exact (Set.notMem_empty p hp).elim
  top_end a ha := (Set.notMem_empty a ha).elim
  marks_top p hp := by rw [hS'] at hp; exact (Set.notMem_empty p hp).elim

/-- The graph without ribbons has the empty figure. -/
theorem figure_void (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (W : BordismB S.surface S'.surface) : (void (C := C) hS hS' W).figure = (∅, ∅) := by
  rw [CobordismGraph.figure]
  have : IsEmpty (void (C := C) hS hS' W).nhd.Nonempty := ⟨Set.not_nonempty_empty⟩
  rw [iSup_of_empty]
  rfl


/-- A graph without ribbons has no point. -/
theorem support_void (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (W : BordismB S.surface S'.surface) : (void (C := C) hS hS' W).support = ∅ := by
  rw [CobordismGraph.support, hS, hS']
  simp only [Set.image_empty, Set.union_empty]
  rw [Set.iUnion_eq_empty]
  intro h
  exact (Set.not_nonempty_empty h).elim

end CobordismGraph

section Torus

open CobordismGraph Manifold Manifold.FlatTorus LinearMap.BilinForm QuadraticMap

variable {u₁ u₂ u₃ u₄ : singularCohomologyB ℝ (FlatTorus 2) ℝ 1}

/-- The torus without marks, with the Lagrangian line of `u`. -/
def lineTorus (u : singularCohomologyB ℝ (FlatTorus 2) ℝ 1) (hu : u ≠ 0) : DecoratedSurface C where
  toExtendedSurface := ⟨flatTorus, Submodule.span ℝ {u},
    ⟨_, isIntersectionForm_flatTorus_periodForm ℝ,
      FlatTorus.isLagrangian_periodForm_span_singleton hu⟩⟩
  marks := ∅
  finite_marks := Set.finite_empty
  injOn_pt := Set.injOn_empty _

/-- The cylinder over the torus between two lines, without graph. -/
def lineCylinder (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) (n : ℤ) :
    DecoratedCobordism (lineTorus (C := C) u₁ h₁) (lineTorus u₂ h₂) :=
  ⟨BordismB.cylinder flatTorus, void rfl rfl _, n⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Two tori without marks have no mark together. -/
theorem marks_lineTorus_sum (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) :
    ((lineTorus (C := C) u₁ h₁).sum (lineTorus u₂ h₂)).marks = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro p (⟨q, h, -⟩ | ⟨q, h, -⟩) <;> exact h

/-- Two cylinders over the torus, side by side. -/
def lineCylinderSum (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) (h₃ : u₃ ≠ 0) (h₄ : u₄ ≠ 0) (n : ℤ) :
    DecoratedCobordism ((lineTorus (C := C) u₁ h₁).sum (lineTorus u₃ h₃))
      ((lineTorus u₂ h₂).sum (lineTorus u₄ h₄)) :=
  ⟨(BordismB.cylinder flatTorus).sum (BordismB.cylinder flatTorus),
    void (marks_lineTorus_sum h₁ h₃) (marks_lineTorus_sum h₂ h₄) _,
    n⟩

end Torus

end DGGPR

end
