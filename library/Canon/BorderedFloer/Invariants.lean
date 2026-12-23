/-
The type A module and the type D structure of a bordered Heegaard diagram.
-/
import Canon.BorderedFloer.BorderedAlgebra
import Canon.BorderedFloer.BoxTensor
import Canon.BorderedFloer.HolomorphicCurves
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram

/-!
# The bordered invariants

The type A module of a diagram with boundary `Z` is over `A(Z)` and counts curves with sets of
chords at increasing heights; the type D structure is over `A(-Z)` and counts curves with single
chords, reversed.

## Main definitions

* `BorderedFloer.AnalyticBorderedDiagram.IsTypeAModule`: the module is `CFA(H, J)`.
* `BorderedFloer.AnalyticBorderedDiagram.IsTypeDStructure`: the structure is `CFD(H, J)`.
* `BorderedFloer.IsTypeARepresentative`, `BorderedFloer.IsTypeDRepresentative`: representatives
  of the invariants of a bordered manifold.
-/

open scoped Manifold ContDiff

namespace BorderedFloer

namespace AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

open Classical in
/-- The coefficient of the sets of chords `ρ` in the inputs `as`, read at the idempotents met from
`o` on the way. -/
noncomputable def inputCoefficient (o : Finset (Fin (2 * k))) (as : List (MatchedAlgebra Z))
    (ρ : Fin as.length → Finset (Fin (4 * k) × Fin (4 * k))) : ZMod 2 :=
  ∏ i : Fin as.length,
    (as[(i : ℕ)]).coeffAt (occupiedAfter Z o ((List.ofFn ρ).take i)) (ρ i)

open Classical in
/-- The coefficient of `y` in `m_{n+1}(x, a₁, …, aₙ)` for `CFA(H, J)`: the sum over the sequences
of non-empty sets of chords of the count of curves times the coefficients of the inputs at the
idempotents met on the way, and for one input also the coefficient of the idempotent of `x`.

See more: lot-bordered-heegaard-floer p.99
Convention: the multilinear extension over the idempotents of the source's values on the `a(ρ)` and on one, for every family `J`; it is the source's operation for a generic admissible almost complex structure on a provincially admissible diagram, otherwise it has the defaults of `curveCount`. -/
noncomputable def typeAOperation (J : H.StructureFamily) (x : H.Generator)
    (as : List (MatchedAlgebra Z)) (y : H.Generator) : ZMod 2 :=
  (if h : as.length = 1 ∧ x = y then (as[0]'(by omega)).coeffAt (H.occupied x) ∅ else 0) +
    ∑ ρ ∈ (Finset.univ : Finset (Fin as.length → Finset (Fin (4 * k) × Fin (4 * k)))).filter
        (fun ρ => ∀ i, (ρ i).Nonempty),
      H.curveCount J x y (List.ofFn ρ) * inputCoefficient (H.occupied x) as ρ

/-- The A∞ module is `CFA(H, J)` for the admissible almost complex structure `J`: its generators
are those of the diagram, each in the idempotent of its occupied arcs, and its operations count
the curves.

See more: lot-bordered-heegaard-floer p.98 ; lot-bordered-heegaard-floer p.99
Convention: asked only for admissible `J`; the source's genericity and provincial admissibility are asked where the predicate is used, by `HoldsForGenericStructure` and `IsProvinciallyAdmissible`. -/
def IsTypeAModule (J : H.StructureFamily) (M : AInfinityModule (borderedDGA Z)) : Prop :=
  J ∈ H.admissibleStructures ∧ ∃ e : M.Gen ≃ H.Generator, (∀ a, M.idem a = H.occupied (e a)) ∧
    ∀ as a b, M.op as a b = H.typeAOperation J (e a) as (e b)

/-- The product, in order, of the elements of the chords reversed in `-Z`. -/
noncomputable def reversedChordProduct (Z : PointedMatchedCircle k)
    (ρ : List (Fin (4 * k) × Fin (4 * k))) : MatchedAlgebra Z.reverse :=
  (ρ.map fun c => MatchedAlgebra.chordElement Z.reverse {(c.2.rev, c.1.rev)}).prod

/-- The coefficient of `y` in `δ¹ x` for `CFD(H, J)`: the sum over the sequences of chords of the
count of curves times the product of the elements of the reversed chords, between the idempotents
of the complements of the occupied arcs.

See more: lot-bordered-heegaard-floer p.78 ; lot-bordered-heegaard-floer p.79
Convention: an infinite sum is read as zero, which does not occur for provincially admissible diagrams; the formula is read for every family `J`, and is the source's coefficient for a generic admissible almost complex structure on such a diagram, otherwise it has the defaults of `curveCount`. -/
noncomputable def typeDCoefficient (J : H.StructureFamily) (x y : H.Generator) :
    MatchedAlgebra Z.reverse :=
  MatchedAlgebra.idempotent Z.reverse (H.occupied x)ᶜ *
    (∑ᶠ ρ : List (Fin (4 * k) × Fin (4 * k)),
      H.curveCount J x y (ρ.map fun c => {c}) • reversedChordProduct Z ρ) *
    MatchedAlgebra.idempotent Z.reverse (H.occupied y)ᶜ

/-- The type D structure is `CFD(H, J)` for the admissible almost complex structure `J`: its
generators are those of the diagram, each in the idempotent of the arcs that it does not occupy,
and `δ¹` counts the curves.

See more: lot-bordered-heegaard-floer p.78 ; lot-bordered-heegaard-floer p.79
Convention: asked only for admissible `J`; the source's genericity and provincial admissibility are asked where the predicate is used, by `HoldsForGenericStructure` and `IsProvinciallyAdmissible`. -/
def IsTypeDStructure (J : H.StructureFamily) (N : TypeDStructure (borderedDGA Z.reverse)) :
    Prop :=
  J ∈ H.admissibleStructures ∧ ∃ e : N.Gen ≃ H.Generator, (∀ a, N.idem a = (H.occupied (e a))ᶜ) ∧
    ∀ a b, N.δ a b = H.typeDCoefficient J (e a) (e b)

end AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]

/-- The module represents `CFA(Y)`: it is homotopy equivalent to the module of a provincially
admissible diagram of the bordered manifold for a generic almost complex structure.

See more: lot-bordered-heegaard-floer p.103
Convention: a relation; that it does not depend on the diagram is the invariance theorem, which the definition does not use. -/
def IsTypeARepresentative [T2Space Y] (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y)
    (M : AInfinityModule (borderedDGA Z)) : Prop :=
  ∃ H : AnalyticBorderedDiagram Z, H.Represents o φ ∧ H.IsProvinciallyAdmissible ∧
    H.HoldsForGenericStructure fun J =>
      ∃ M', H.IsTypeAModule J M' ∧ M.IsHomotopyEquivalent M'

/-- The type D structure represents `CFD(Y)`: it is homotopy equivalent to the structure of a
provincially admissible diagram of the bordered manifold for a generic almost complex structure.

See more: lot-bordered-heegaard-floer p.7 ; lot-bordered-heegaard-floer p.79
Convention: a relation; that it does not depend on the diagram is the invariance theorem, which the definition does not use. -/
def IsTypeDRepresentative [T2Space Y] (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y)
    (N : TypeDStructure (borderedDGA Z.reverse)) : Prop :=
  ∃ H : AnalyticBorderedDiagram Z, H.Represents o φ ∧ H.IsProvinciallyAdmissible ∧
    H.HoldsForGenericStructure fun J =>
      ∃ N', H.IsTypeDStructure J N' ∧ N.IsHomotopyEquivalent N'

end BorderedFloer
