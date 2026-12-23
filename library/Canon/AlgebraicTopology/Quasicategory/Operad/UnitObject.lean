import Canon.AlgebraicTopology.Quasicategory.Operad.OperadicColimit

/-!
# Unit objects of a fibration of ∞-operads

Let `p : C^⊗ ⟶ O^⊗` be a fibration of ∞-operads. An edge of `C^⊗` out of an object over `⟨0⟩`
exhibits its target as a unit object if it is an operadic colimit diagram: a map out of the target,
together with any further arguments, is the same as a map out of these arguments alone.

## Main definitions

* `SSet.IsUnitEdge pO p f`: `f : C₀ ⟶ 1_X` exhibits its target as an `X`-unit object.
* `SSet.ExhibitsUnitObject pO p f`: `f : C₀ ⟶ C` exhibits its target as a unit object, component by
  component.
* `SSet.HasUnitObjects pO p`: there is an `X`-unit object for every object `X` of `O^⊗`.
-/

universe u

open CategoryTheory Simplicial

noncomputable section

namespace SSet

variable {C O : SSet.{u}}

/-- The edge `f : C₀ ⟶ U` of `C^⊗` exhibits `U` as a `p(U)`-unit object: `C₀` lies over `⟨0⟩`, and `f`
is an operadic `p`-colimit diagram. Here an edge is read as a diagram `k : (Δ⁰)^▷ ⟶ C^⊗` whose value
at the edge from the point to the cone point is `f`.

See more: standard; lurie-ha p.354
Convention: the notion is meant for fibrations p of ∞-operads, which is not asked here. -/
def IsUnitEdge (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) (f : C _⦋1⦌) : Prop :=
  pO.app _ (p.app _ (C.δ 1 f)) = finStarVertex 0 ∧
    ∃ (k : rightCone Δ[0] ⟶ (activeSubcategory (p ≫ pO) : SSet.{u}))
      (e : Edge (yonedaEquiv (coneIncl Δ[0])) (yonedaEquiv (conePt Δ[0]))),
      (k.app _ e.edge).1 = f ∧ IsOperadicColimitDiagram pO p k

/-- The edge `f : C₀ ⟶ D` of `C^⊗` exhibits `D` as a unit object: for every inert `D ⟶ D'` with `D'`
over `⟨1⟩` the composites `C₀ ⟶ D'` exhibit `D'` as a `p(D')`-unit object.

See more: standard; lurie-ha p.354
Convention: if D lies over ⟨0⟩ there is no such D', and nothing is asked. -/
def ExhibitsUnitObject (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) (f : C _⦋1⦌) : Prop :=
  ∀ s : C _⦋2⦌, C.δ 2 s = f → IsInertOver (p ≫ pO) (C.δ 0 s) →
    pO.app _ (p.app _ (C.δ 0 (C.δ 0 s))) = finStarVertex 1 → IsUnitEdge pO p (C.δ 1 s)

/-- The fibration `p : C^⊗ ⟶ O^⊗` *has unit objects*: for every object `X` of `O^⊗` some edge
`C₀ ⟶ 1_X` with `1_X` over `X` exhibits `1_X` as an `X`-unit object.

See more: standard; lurie-ha p.354
Convention: the notion is meant for fibrations p of ∞-operads over a unital ∞-operad O^⊗, which is not asked here. -/
def HasUnitObjects (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) : Prop :=
  ∀ X : O _⦋0⦌, ∃ f : C _⦋1⦌, p.app _ (C.δ 0 f) = X ∧ IsUnitEdge pO p f

end SSet
