import Canon.AlgebraicTopology.Quasicategory.Operad.OperadicColimit

/-!
# Unit objects of a fibration of ∞-operads

An edge from the empty object of `C^⊗` to an object `1_X` of `C` exhibits `1_X` as a unit object
if it is an operadic colimit diagram: not only is `1_X` the universal target of an operation with
no inputs, it stays so when other inputs are put beside it.

* `SSet.IsUnitEdge`: an edge that exhibits an object of `C` as a unit object.
* `SSet.ExhibitsUnitObject`: the same for an object of `C^⊗`.
* `SSet.HasUnitObjects`: every object of `O^⊗` carries a unit object.
-/

universe u

open CategoryTheory Simplicial

noncomputable section

namespace SSet

variable {C O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O)

/-- Let `p : C^⊗ → O^⊗` be a fibration of ∞-operads, `pO : O^⊗ → N(Fin∗)`. An edge `f : C₀ → 1_X` of
`C^⊗` whose target lies over `⟨1⟩` *exhibits `1_X` as an `X`-unit object*, `X = p(1_X)`, if `C₀` lies
over `⟨0⟩` and `f`, read as a diagram `(Δ⁰)▷ ≅ Δ¹ → C^⊗`, is an operadic `p`-colimit diagram. There is
only one isomorphism `φ : (Δ⁰)▷ ≅ Δ¹`, and `f` is active since it starts over `⟨0⟩`; so `d` below is
`f` itself. That `p` is a fibration of ∞-operads is not asked here.

See more: lurie-ha p.354 -/
def IsUnitEdge (f : C _⦋1⦌) : Prop :=
  pO.app _ (p.app _ (C.δ 1 f)) = finStarVertex 0 ∧
    pO.app _ (p.app _ (C.δ 0 f)) = finStarVertex 1 ∧
    ∃ (φ : rightCone (Δ[0] : SSet.{u}) ≅ Δ[1])
      (d : rightCone Δ[0] ⟶ (activeSubcategory (p ≫ pO) : SSet.{u})),
      d ≫ (activeSubcategory (p ≫ pO)).ι = φ.hom ≫ yonedaEquiv.symm f ∧
        IsOperadicColimitDiagram pO p d

/-- An edge `f : C₀ → C` of `C^⊗`, whose target may lie over any `⟨n⟩`, *exhibits `C` as a unit
object* if for every inert edge `C → C'` with `C'` over `⟨1⟩` every composite `C₀ → C'` exhibits `C'`
as a unit object. It is asked besides that `C₀` lies over `⟨0⟩`. For `n > 0` this follows, as there
is an inert edge from `C` to an object over `⟨1⟩`; for `n = 0` the source's condition is empty, and
its Remark 3.2.1.4 takes `C₀` over `⟨0⟩` there too.

See more: lurie-ha p.354 -/
def ExhibitsUnitObject (f : C _⦋1⦌) : Prop :=
  pO.app _ (p.app _ (C.δ 1 f)) = finStarVertex 0 ∧ ∀ s : C _⦋2⦌, C.δ 2 s = f →
    IsInertOver (p ≫ pO) (C.δ 0 s) → pO.app _ (p.app _ (C.δ 0 (C.δ 0 s))) = finStarVertex 1 →
      IsUnitEdge pO p (C.δ 1 s)

/-- The fibration `p : C^⊗ → O^⊗` *has unit objects* if for every object `X` of `O^⊗` some edge of
`C^⊗` with target over `X` exhibits its target as a unit object. That `O^⊗` is unital is not asked
here.

See more: lurie-ha p.354 -/
def HasUnitObjects : Prop :=
  ∀ X : O _⦋0⦌, ∃ f : C _⦋1⦌, p.app _ (C.δ 0 f) = X ∧ ExhibitsUnitObject pO p f

end SSet
