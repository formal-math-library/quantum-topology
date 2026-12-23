/-
The Milnor torsion of a finite CW complex as a class modulo signs and group elements.
-/
import Canon.AlgebraicTopology.MilnorTorsion
import Canon.Lemmas.CWComplex.MilnorTorsionUnique

/-!
# The Milnor torsion as a class

Let `X` be a finite CW complex and `H = H₁(X) / Tors H₁(X)`, written multiplicatively, with group
ring `ℤ[H]` and field of fractions `Q(ℤ[H])`.  The torsion of the complex of `Q(ℤ[H])`-vector
spaces given by the cellular chains of the covering of `X` with group `H`, based by lifts of the
cells of `X`, depends on the lifts, on their orientations and on their order, but only up to a
sign and a factor in `H`.  The Milnor torsion `MT(X)` is the resulting element of `Q(ℤ[H])`
modulo the signs and the elements of `H`; it is the class of `0` when the complex is not acyclic.

The torsions for the various choices are the elements `τ` of `Q(ℤ[H])` with
`Topology.CWComplex.IsMilnorTorsion τ`, and `MT(X)` is their common class.

## Main definitions

* `Topology.CWComplex.milnorTorsionSetoid X`: the relation on `Q(ℤ[H])` of differing by a sign
  and an element of `H`.
* `Topology.CWComplex.milnorTorsion X`: the Milnor torsion `MT(X)`, a class of this relation.
-/

universe u

open CategoryTheory AlgebraicTopology

namespace Topology.CWComplex

/-- The relation on the field of fractions `Q(ℤ[H])`, for `H = H₁(X) / Tors H₁(X)` written
multiplicatively, in which `a` and `b` are related when `b = ± h a` for a sign and an element `h`
of `H`.  Its classes are the elements of `Q(ℤ[H])` modulo multiplication by the elements of `H`,
up to sign; the class of `0` consists of `0` alone. -/
def milnorTorsionSetoid (X : Type u) [TopologicalSpace X] :
    Setoid (FractionRing (MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))))) where
  r a b := ∃ (ε : ℤˣ) (h : Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))),
    b = ((ε : ℤ) : FractionRing (MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))))) *
      algebraMap (MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))) _ (MonoidAlgebra.of ℤ _ h) * a
  iseqv := by
    refine ⟨fun a => ⟨1, 1, by
      rw [Units.val_one, Int.cast_one, map_one, map_one, one_mul, one_mul]⟩, ?_, ?_⟩
    · rintro a b ⟨ε, h, rfl⟩
      refine ⟨ε, h⁻¹, ?_⟩
      rw [← mul_assoc, mul_mul_mul_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, Int.cast_one, one_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one,
        map_one, one_mul]
    · rintro a b c ⟨ε, h, rfl⟩ ⟨ε', h', rfl⟩
      refine ⟨ε' * ε, h' * h, ?_⟩
      rw [Units.val_mul, Int.cast_mul, map_mul, map_mul, ← mul_assoc, mul_mul_mul_comm]

variable (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [Finite (Set.univ : Set X)]

/-- All Milnor torsions of a connected finite CW complex lie in one class modulo `± H`, and there
is at least one, so the class is unique. -/
theorem existsUnique_milnorTorsionClass [ConnectedSpace X] :
    ∃! q : Quotient (milnorTorsionSetoid X),
      ∀ τ, IsMilnorTorsion (X := X) τ → Quotient.mk (milnorTorsionSetoid X) τ = q := by
  obtain ⟨τ₀, h₀⟩ := IsMilnorTorsion.exists_of_connectedSpace (X := X)
  refine ⟨Quotient.mk _ τ₀, fun τ h => (Quotient.sound (h₀.exists_eq_mul h)).symm, ?_⟩
  exact fun q hq => (hq τ₀ h₀).symm

open Classical in
/-- The **Milnor torsion** `MT(X)` of the finite CW complex `X`: an element of the field of
fractions `Q(ℤ[H])` of the group ring of `H = H₁(X) / Tors H₁(X)` modulo multiplication by the
elements of `H`, up to sign.  It is the class of the torsion of the complex of
`Q(ℤ[H])`-vector spaces given by the cellular chains of the covering of `X` with group `H`,
based by lifts of the cells of `X`, and the class of `0` when this complex is not acyclic.  The
torsions of this complex for all choices of the lifts, of their orientations and of their order
are the elements `τ` with `Topology.CWComplex.IsMilnorTorsion τ`; they differ from one another
by factors `± h` with `h` in `H`, and `MT(X)` is their one class
(`Topology.CWComplex.existsUnique_milnorTorsionClass`).

See more: hutchings-lee-circle-valued-morse-sw p.32
See more: hutchings-lee-circle-valued-morse-sw p.32
Convention: stated for every finite CW complex, with `0` a class of its own; a complex that is not connected, for which the source's covering is not defined, gets the class of `0`. -/
noncomputable def milnorTorsion : Quotient (milnorTorsionSetoid X) :=
  if h : ConnectedSpace X then (existsUnique_milnorTorsionClass X).choose
  else Quotient.mk (milnorTorsionSetoid X) 0

end Topology.CWComplex
