/-
The two dualities between weight systems of order `n` and spaces of chord diagrams of order `n`,
the framed one and the unframed one.
-/
import Canon.ChordDiagram.WeightSystem
import Canon.ChordDiagram.FramedSpace
import Canon.Lemmas.ChordDiagram.CrossWeight
import Canon.Lemmas.ChordDiagram.FramedSpace
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Weight systems as linear functionals

A weight system of order `n` is a function on the chord diagrams with `n` chords that satisfies
the four-term relations. Extended linearly, it is a linear functional on the space `A_n^fr` of
chord diagrams of order `n`, and every linear functional on `A_n^fr` comes from exactly one weight
system: the space `W_n^fr` of weight systems of order `n` is the dual of `A_n^fr`. In the same
way the space `W_n` of unframed weight systems, those that satisfy the one-term relations as
well, is the dual of the space `A_n` of unframed chord diagrams of order `n`.

## Main definitions

* `ChordDiagram.framedWeightFunctional R n`: the linear equivalence
  `W_n^fr = Hom(A_n^fr, R)`.
* `ChordDiagram.weightFunctional R n`: the linear equivalence `W_n = Hom(A_n, R)`;
  `weightFunctional R n w` is the linear functional of the unframed weight system `w`.
-/

noncomputable section

namespace ChordDiagram

/-- The space `W_n^fr` of weight systems of order `n` is the dual of the space `A_n^fr` of chord
diagrams of order `n`, the free module on the diagrams with `n` chords modulo the four-term
combinations: the linear equivalence `W_n^fr = Hom(A_n^fr, R)` that sends a weight system `w` to
the linear functional taking the class of a diagram `D` to `w D`. Its inverse sends a linear
functional to its values at the classes of the diagrams (`ChordDiagram.FramedSpace.dualEquiv`).
The duality between the unframed spaces is `ChordDiagram.weightFunctional`.

See more: cdm-vassiliev-book p.105
Convention: this is the framed one of the two dualities displayed by the source, the unframed one being ChordDiagram.weightFunctional; coefficients in any commutative ring, the real numbers of the source being a case. -/
def framedWeightFunctional (R : Type*) [CommRing R] (n : ℕ) :
    weightSystem R n ≃ₗ[R] Module.Dual R (FramedSpace R n) :=
  (FramedSpace.dualEquiv R n).symm

/-- The space `W_n` of unframed weight systems of order `n` is the dual of the space `A_n` of
unframed chord diagrams of order `n`: the linear equivalence `W_n = Hom(A_n, R)`. It sends a
weight system `w` to its linear functional, which is `w` extended linearly, so that the class of
a chord diagram `D` with `n` chords goes to `w D`; this is how a weight system is applied to the
term of degree `n` of a series of chord diagrams. Its inverse sends a linear functional to its
values at the classes of the chord diagrams with `n` chords. In the construction, the linear
extension of `w` to the free module on all chord diagrams, with the value zero on the diagrams
of other orders, vanishes on the four-term and the one-term relations, so it passes to the space
of unframed chord diagrams, and there it is restricted to the part of degree `n`.

The source displays this duality together with the one between all weight systems and the
four-term quotient alone; that one is `ChordDiagram.framedWeightFunctional`.

See more: cdm-vassiliev-book p.105
Convention: of the two dualities of the source this is the unframed one, W_n = Hom(A_n, R), the framed one W_n^fr = Hom(A_n^fr, R) being the companion notion ChordDiagram.framedWeightFunctional; coefficients in any commutative ring; the space of unframed chord diagrams of order n is the part of degree n of the space of unframed chord diagrams of all orders on a circle. -/
def weightFunctional (R : Type*) [CommRing R] (n : ℕ) :
    unframedWeightSystem R n ≃ₗ[R] Module.Dual R (ReducedSpace.degree R 1 n) where
  toFun w := (Submodule.liftQ (fourTerm R 1 ⊔ oneTerm R 1)
    (Finsupp.linearCombination R (extendByZero R n w.1))
    (fourTerm_sup_oneTerm_le_ker R n w)).domRestrict (ReducedSpace.degree R 1 n)
  map_add' w w' := by
    refine DFunLike.ext _ _ ?_
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact linearCombination_extendByZero_add R n w.1 w'.1 y
  map_smul' c w := by
    refine DFunLike.ext _ _ ?_
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact linearCombination_extendByZero_smul R n c w.1 y
  invFun φ := ⟨fun D => φ ⟨Submodule.Quotient.mk (Finsupp.single D.1 1),
    Submodule.subset_span ⟨D.1, D.2, rfl⟩⟩, apply_class_mem_unframedWeightSystem R n φ⟩
  left_inv w := by
    refine Subtype.ext (funext fun D => ?_)
    change Finsupp.linearCombination R (extendByZero R n w.1) (Finsupp.single D.1 1) = w.1 D
    rw [Finsupp.linearCombination_single, one_smul, extendByZero, dif_pos D.2]
  right_inv φ := by
    refine ReducedSpace.degree_hom_ext R n fun D => ?_
    change Finsupp.linearCombination R (extendByZero R n _) (Finsupp.single D.1 1) = _
    rw [Finsupp.linearCombination_single, one_smul, extendByZero, dif_pos D.2]

end ChordDiagram

end
