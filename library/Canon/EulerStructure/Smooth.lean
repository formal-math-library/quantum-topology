/-
Smooth Euler structures on manifolds: classes of nowhere vanishing vector fields (Turaev).
-/
import Canon.EulerStructure.RelativeVectorField
import Canon.Lemmas.EulerStructure.Homologous

/-!
# Smooth Euler structures

Let `M` be a `C¹` manifold modelled on `I : ModelWithCorners ℝ E H`; boundary and corners are
allowed.

## Main definitions

* `SmoothEulerStructure I M`: the set `vect(M)` of classes of relative vector fields on `M`
  (`SmoothEulerStructure.IsRelativeVectorField`) for the relation of being homologous
  (`SmoothEulerStructure.Homologous`).
* `SmoothEulerStructure.mk u hu`: the class of the relative vector field `u`.

The opposite of a smooth Euler structure is `SmoothEulerStructure.conj` of
`Canon/EulerStructure/Opposite.lean`.
-/

open scoped Manifold Topology
open Set

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (I M) in
/-- The relation of being homologous, on the relative vector fields of `M`; it is an equivalence
relation. -/
def relativeVectorFieldSetoid :
    Setoid {u : ∀ x : M, TangentSpace I x // IsRelativeVectorField I u} where
  r u v := Homologous I u.1 v.1
  iseqv := ⟨fun u => .of_isRelativeVectorField u.2, fun h => h.symm, fun h h' => h.trans h'⟩

end SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The set `vect(M)` of smooth Euler structures on the manifold `M`: the classes of relative
vector fields on `M` (`SmoothEulerStructure.IsRelativeVectorField`) for the relation of being
homologous (`SmoothEulerStructure.Homologous`).

See more: turaev-surgery-formula-torsions-sw p.3 -/
def SmoothEulerStructure : Type _ :=
  Quotient (SmoothEulerStructure.relativeVectorFieldSetoid I M)

namespace SmoothEulerStructure

variable {I M}

/-- The smooth Euler structure `[u]` represented by the relative vector field `u`: its class for
the relation of being homologous.

See more: turaev-surgery-formula-torsions-sw p.3 -/
def mk (u : ∀ x : M, TangentSpace I x) (hu : IsRelativeVectorField I u) :
    SmoothEulerStructure I M :=
  Quotient.mk _ ⟨u, hu⟩

end SmoothEulerStructure
