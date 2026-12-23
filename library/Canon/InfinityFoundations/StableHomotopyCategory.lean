import Canon.AlgebraicTopology.Quasicategory.Stable.SuspensionSquare
import Canon.Lemmas.SSet.FunctorComplexVertex
import Mathlib.CategoryTheory.Triangulated.Basic

/-!
# Suspension and cofibre sequences in the homotopy category

The homotopy category of a simplicial set `C` is `SSet.hoFunctor.obj C`.  When every morphism of
a pointed ∞-category `C` has a cofibre, taking the upper left corner of a suspension square is a
trivial fibration `M_Σ ⟶ C`.  A section `s` of it, followed by the lower right corner `e`, is the
suspension functor `Σ = e ∘ s`, and every suspension square from `X` to `Y` has a canonical
isomorphism `Σ X ≅ Y` in the homotopy category.

A cofibre diagram is a map `Δ[2] × Δ[1] ⟶ C`, the first coordinate read from left to right and
the second downwards: two pushout squares with zero objects at `(0, 1)` and `(2, 0)`.  When the
shift is suspension, it gives a triangle in the homotopy category.

## Main definitions

* `InfinityFoundations.SuspensionIso C S`: the endofunctor `S` of the homotopy category is
  suspension, with its canonical isomorphisms.
* `InfinityFoundations.IsCofiberTriangle φ T`: the triangle `T` comes from a cofibre diagram.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open CategoryTheory.Pretriangulated SSet

noncomputable section

namespace InfinityFoundations

variable (C : SSet.{u})

/-- The upper left corner of a suspension square. -/
def suspensionSource : (suspensionDiagrams C : SSet.{u}) ⟶ C :=
  (suspensionDiagrams C).ι ≫
    CartesianMonoidalCategory.lift (SSet.const (unitSquareVertex 0 0)) (𝟙 _) ≫ (ihom.ev _).app C

/-- The lower right corner of a suspension square. -/
def suspensionTarget : (suspensionDiagrams C : SSet.{u}) ⟶ C :=
  (suspensionDiagrams C).ι ≫
    CartesianMonoidalCategory.lift (SSet.const (unitSquareVertex 1 1)) (𝟙 _) ≫ (ihom.ev _).app C

/-- The endofunctor `S` of the homotopy category of `C` is suspension: it is induced by
`Σ = e ∘ s`, for a section `s` of the upper left corner of suspension squares and their lower right
corner `e`.  The datum is the canonical isomorphism `S X ≅ Y` of every suspension square from `X`
to `Y` (page 25): it is natural in the square and the identity at the squares of `s`.

See more: lurie-ha p.23 ; lurie-ha p.24
Convention: no section s is chosen, one is asked to exist: the source's Σ = e ∘ s is fixed up to canonical equivalence. Defined for every simplicial set C; in the source it is a pointed ∞-category with cofibres, where sections exist and each determines the isomorphisms. -/
structure SuspensionIso (S : hoFunctor.obj C ⥤ hoFunctor.obj C) extends
    (hoFunctor.map (suspensionSource C)).toFunctor ⋙ S ≅
      (hoFunctor.map (suspensionTarget C)).toFunctor where
  exists_section : ∃ s : C ⟶ (suspensionDiagrams C : SSet.{u}), s ≫ suspensionSource C = 𝟙 C ∧
    (hoFunctor.map (s ≫ suspensionTarget C)).toFunctor = S ∧
      ∀ x, ∃ h, hom.app ((hoFunctor.map s).toFunctor.obj x) = eqToHom h

variable {C}

/-- The point `(i, j)` of `Δ[2] × Δ[1]`. -/
def cofiberShapeVertex (i : Fin 3) (j : Fin 2) : ((Δ[2] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
  (SSet.stdSimplex.obj₀Equiv.symm i, SSet.stdSimplex.obj₀Equiv.symm j)

/-- The edge of `Δ[2] × Δ[1]` between two comparable points. -/
def cofiberShapeEdge (i : Fin 3) (j : Fin 2) (k : Fin 3) (l : Fin 2)
    (h₁ : i ≤ k := by decide) (h₂ : j ≤ l := by decide) :
    Edge (cofiberShapeVertex.{u} i j) (cofiberShapeVertex k l) :=
  Edge.mk (SSet.stdSimplex.edge 2 i k h₁, SSet.stdSimplex.edge 1 j l h₂)
    (Prod.ext (SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a; rfl)
      (SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a; rfl))
    (Prod.ext (SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a; rfl)
      (SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a; rfl))

/-- The rectangle of `Δ[2] × Δ[1]` that leaves out the column `i`, as a square of `C`. -/
def cofiberShapeSquare (D : Δ[2] ⊗ Δ[1] ⟶ C) (i : Fin 3) : Δ[1] ⊗ Δ[1] ⟶ C :=
  SSet.stdSimplex.δ i ▷ Δ[1] ≫ D

/-- The square `s` of `C` is a pushout. -/
def IsPushoutDiagram (s : Δ[1] ⊗ Δ[1] ⟶ C) : Prop :=
  IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s)

/-- A map `D : Δ[2] × Δ[1] ⟶ C` is a cofibre diagram: zero objects at `(2, 0)` and `(0, 1)`, both
small squares pushouts, and the outer rectangle a suspension square.  Here `C` may be any simplicial
set; in the source it is a pointed ∞-category with cofibres.

See more: lurie-ha p.26
Convention: the first coordinate is read from left to right; that the outer rectangle is a suspension square, which the pasting law gives in an ∞-category, is part of the definition. -/
structure IsCofiberDiagram (D : Δ[2] ⊗ Δ[1] ⟶ C) : Prop where
  isZero_upper : IsZeroVertex C (D.app _ (cofiberShapeVertex 2 0))
  isZero_lower : IsZeroVertex C (D.app _ (cofiberShapeVertex 0 1))
  isPushout_left : IsPushoutDiagram (cofiberShapeSquare D 2)
  isPushout_right : IsPushoutDiagram (cofiberShapeSquare D 0)
  outer_mem : diagramVertex (cofiberShapeSquare D 1) ∈ (suspensionDiagrams C).obj (op ⦋0⦌)

/-- The outer rectangle of a cofibre diagram, an object of the suspension squares. -/
def IsCofiberDiagram.outer {D : Δ[2] ⊗ Δ[1] ⟶ C} (hD : IsCofiberDiagram D) :
    hoFunctor.obj (suspensionDiagrams C : SSet.{u}) :=
  hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, hD.outer_mem⟩

/-- The class in the homotopy category of the image of an edge of `Δ[2] × Δ[1]`. -/
def cofiberShapeHom (D : Δ[2] ⊗ Δ[1] ⟶ C) (i : Fin 3) (j : Fin 2) (k : Fin 3) (l : Fin 2)
    (h₁ : i ≤ k := by decide) (h₂ : j ≤ l := by decide) :
    hoObj (D.app _ (cofiberShapeVertex i j)) ⟶ hoObj (D.app _ (cofiberShapeVertex k l)) :=
  Truncated.HomotopyCategory.homMk ((cofiberShapeEdge i j k l h₁ h₂).map D).toTruncated

/-- The value at a vertex `k` of the object of `Fun(K, C)` named by a map `p : K ⟶ C`. -/
theorem value_app_diagramVertex {K : SSet.{u}} (p : K ⟶ C) (k : K _⦋0⦌) :
    (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 _) ≫ (ihom.ev K).app C).app _
      (diagramVertex p) = p.app _ k :=
  evalAt_app_diagramVertex p k

variable [HasShift (hoFunctor.obj C) ℤ]

/-- The triangle of a cofibre diagram: the classes of its upper left edge and of the middle
vertical edge, and that of the lower right edge followed by the inverse of the canonical isomorphism
`X⟦1⟧ ≅ W` of the outer rectangle. -/
def IsCofiberDiagram.triangle (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    {D : Δ[2] ⊗ Δ[1] ⟶ C} (hD : IsCofiberDiagram D) : Triangle (hoFunctor.obj C) :=
  Triangle.mk (cofiberShapeHom D 0 0 1 0) (cofiberShapeHom D 1 0 1 1)
    (cofiberShapeHom D 1 1 2 1 ≫
      eqToHom (congrArg hoObj (value_app_diagramVertex (cofiberShapeSquare D 1)
        (unitSquareVertex 1 1)).symm) ≫
      φ.inv.app hD.outer ≫
      (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (eqToHom (congrArg hoObj
        (value_app_diagramVertex (cofiberShapeSquare D 1) (unitSquareVertex 0 0)))))

/-- The triangle `T` of the homotopy category of `C`, whose shift is suspension, is distinguished:
it is isomorphic to the triangle of a cofibre diagram `X ⟶ Y ⟶ 0`, `0' ⟶ Z ⟶ W`.  The connecting map
is the class of `Z ⟶ W` followed by the canonical isomorphism of `W` with `X⟦1⟧` that the outer
rectangle determines.

See more: lurie-ha p.26
Convention: φ says that the shift by 1 is suspension and holds the canonical isomorphisms; the class is closed under isomorphisms of triangles; C is any simplicial set, so the outer rectangle is asked to be a suspension square, which follows by pasting in an ∞-category. -/
def IsCofiberTriangle (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (T : Triangle (hoFunctor.obj C)) : Prop :=
  ∃ (D : Δ[2] ⊗ Δ[1] ⟶ C) (hD : IsCofiberDiagram D), Nonempty (T ≅ hD.triangle φ)

end InfinityFoundations
