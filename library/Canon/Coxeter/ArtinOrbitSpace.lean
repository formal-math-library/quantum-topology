import Canon.Coxeter.TitsCone
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Constructions

/-!
# Complements of complexified reflection arrangements and their orbit spaces

The Coxeter group `W` of a Coxeter matrix acts on `V` by its canonical representation and on the
dual space `V*` by the contragredient one. A complexified vector `x + iy` is written as the pair
`(x, y)`, on which `W` acts diagonally; it lies on the complexified hyperplane of a reflection `r`
exactly when `r` fixes both parts. Removing these hyperplanes from `V_ℂ`, from the tube over the
interior of the Tits cone or from the square of that interior, and dividing by `W`, gives the
spaces of the `K(π, 1)` problem for Artin groups.

## Main definitions

* `CoxeterMatrix.complexArrangementComplement`: the complement in `V_ℂ`.
* `CoxeterMatrix.tubeArrangementComplement`: the complement in the tube `I + iV*`.
* `CoxeterMatrix.squareArrangementComplement`: the complement in the square `I × I`.
* `Representation.DiagonalOrbitSpace`: the orbit space of a set of pairs under a diagonal action.
* `Representation.ActsFreelyProperlyDiscontinuouslyOn`: free and properly discontinuous diagonal
  action on a set of pairs.
-/

/-- The representation `ρ`, acting diagonally on pairs `(x, y)`, maps `Y` to itself, and there
freely and properly discontinuously: no element other than `1` fixes a point of `Y`, and for
every compact subset `K` of `Y` only finitely many elements move a point of `K` into `K`.

See more: standard textbooks -/
def Representation.ActsFreelyProperlyDiscontinuouslyOn {k W E : Type*} [CommSemiring k] [Group W]
    [AddCommMonoid E] [Module k E] [TopologicalSpace E] (ρ : Representation k W E)
    (Y : Set (E × E)) : Prop :=
  (∀ (w : W), ∀ p ∈ Y, (ρ w p.1, ρ w p.2) ∈ Y) ∧
    (∀ p ∈ Y, ∀ w : W, (ρ w p.1, ρ w p.2) = p → w = 1) ∧
      ∀ K ⊆ Y, IsCompact K → {w : W | ∃ p ∈ K, (ρ w p.1, ρ w p.2) ∈ K}.Finite

namespace Representation

variable {k W E : Type*} [CommSemiring k] [Group W] [AddCommMonoid E] [Module k E]

/-- The equivalence relation on a set of pairs of lying in one orbit of the diagonal action. -/
def diagonalOrbitSetoid (ρ : Representation k W E) (Y : Set (E × E)) : Setoid Y where
  r p q := ∃ w : W, (ρ w p.1.1, ρ w p.1.2) = q.1
  iseqv :=
    { refl := fun p => ⟨1, by simp⟩
      symm := fun {p q} ⟨w, hw⟩ => ⟨w⁻¹, by rw [← hw]; simp⟩
      trans := fun {p q r} ⟨w, hw⟩ ⟨w', hw'⟩ => ⟨w' * w, by rw [← hw', ← hw]; simp⟩ }

/-- The **orbit space** `Y / W` of a set `Y` of pairs for the diagonal action of a representation:
the points of `Y`, two being identified when some element of the group carries both parts of one
to those of the other, with the quotient of the topology induced from `E × E`.

See more: standard textbooks
Convention: `Y` is meant to be invariant, when this is Mathlib's orbit quotient of `Y`; for a set that is not invariant, points of `Y` in one orbit are still identified. -/
def DiagonalOrbitSpace [TopologicalSpace E] (ρ : Representation k W E) (Y : Set (E × E)) :
    TopCat :=
  TopCat.of (Quotient (ρ.diagonalOrbitSetoid Y))

end Representation

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- The **complement of the complexified reflection arrangement** `M_W` in `V_ℂ = V + iV`: with
`W` acting on `V` by its canonical representation, the vectors `x + iy` lying on none of the
complexified hyperplanes `ℂ ⊗ H_r`, `r` a reflection, that is, such that no reflection fixes both
`x` and `y`.

See more: paris-braid-groups-artin p.20
Convention: `x + iy` is written `(x, y)`; the set is defined for every Coxeter matrix on a finite index set, the source's `M_Γ` being the case of spherical type, where `W` is finite. -/
def complexArrangementComplement [Finite B] : Set ((B → ℝ) × (B → ℝ)) :=
  {p | ∀ r, M.toCoxeterSystem.IsReflection r →
    ¬(M.titsRepresentation r p.1 = p.1 ∧ M.titsRepresentation r p.2 = p.2)}

/-- The **complement of the complexified reflection arrangement in the tube** `I + iV*` over the
interior `I` of the Tits cone, for the action of `W` on `V*`: the vectors `x + iy` with `x` in
`I` and `y` arbitrary that lie on none of the complexified hyperplanes, that is, such that no
reflection fixes both `x` and `y`.

See more: standard textbooks
See more: paris-braid-groups-artin p.20
Convention: as usual the Tits cone lies in the dual space `V*` and its interior is taken, where the action is properly discontinuous (the source writes `U + iV` for the cone `U`); `x + iy` is written `(x, y)`. -/
def tubeArrangementComplement : Set ((B → ℝ) × (B → ℝ)) :=
  {p | p.1 ∈ interior M.titsCone ∧ ∀ r, M.toCoxeterSystem.IsReflection r →
    ¬(M.dualTitsRepresentation r p.1 = p.1 ∧ M.dualTitsRepresentation r p.2 = p.2)}

/-- The **complement of the arrangement in the square** `I × I` of the interior `I` of the Tits
cone: the pairs of points of `I` lying in none of the sets `H_r × H_r`, `H_r` being the points of
`I` that the reflection `r` fixes for the action of `W` on `V*`.

See more: standard textbooks
See more: Paris, K(π,1) conjecture for Artin groups, arXiv:1211.7339, §1 (definition of M(A), M(W,S))
and Introduction (after Charney–Davis, 1995)
Convention: sources differ on the domain; here both parts lie in the interior of the Tits cone in `V*`, as in the square form of the conjecture, the tube `I + iV*` being the other form. -/
def squareArrangementComplement : Set ((B → ℝ) × (B → ℝ)) :=
  {p | p.1 ∈ interior M.titsCone ∧ p.2 ∈ interior M.titsCone ∧
    ∀ r, M.toCoxeterSystem.IsReflection r →
      ¬(M.dualTitsRepresentation r p.1 = p.1 ∧ M.dualTitsRepresentation r p.2 = p.2)}

end CoxeterMatrix
