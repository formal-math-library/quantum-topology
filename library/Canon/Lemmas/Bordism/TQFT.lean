/-
First properties of topological quantum field theories: duals, finiteness, dimensions, and the
groupoid of theories.
-/
import Canon.Bordism.TQFT
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.CategoryTheory.ModuleCatDual

/-!
# Duals and the values of a topological quantum field theory

In the bordism category every manifold `M` has a dual, the manifold `M.reverse` with the opposite
orientation, the two bent cylinders being the coevaluation and the evaluation.  A theory is a
symmetric monoidal functor, so it carries this exact pairing to an exact pairing of its values.

## Main results

* `BordismB.TQFT.isIso_hom`, `BordismB.TQFT.isGroupoid`: every morphism of theories is an
  isomorphism (Carqueville–Runkel, Lemma 2.13).
* `BordismB.TQFT.exactPairingObj`: the values on `M` and on `M.reverse` form an exact pairing.
* `BordismB.TQFT.finite_obj`: a theory with values in modules takes finitely generated values
  (Carqueville–Runkel, Proposition 2.6).
* `BordismB.TQFT.finrank_obj_reverse`: over a field the two values have the same dimension.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TensorProduct

universe v u

noncomputable section

namespace BordismB.TQFT

variable {m : ℕ}

section General

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- Every morphism of topological quantum field theories is an isomorphism: the bordism category
is rigid, and a monoidal natural transformation between monoidal functors on a rigid category is
invertible. -/
theorem isIso_hom {Z Z' : TQFT m D} (f : Z ⟶ Z') : IsIso f := by
  have := LaxMonoidalFunctor.isIso_of_rightRigid f.hom
  exact ⟨⟨InducedCategory.homMk (inv f.hom), InducedCategory.hom_ext (IsIso.hom_inv_id f.hom),
    InducedCategory.hom_ext (IsIso.inv_hom_id f.hom)⟩⟩

/-- Topological quantum field theories with values in a fixed symmetric monoidal category form a
groupoid. -/
instance isGroupoid : IsGroupoid (TQFT m D) :=
  ⟨fun f => isIso_hom f⟩

/-- The image under a theory of the exact pairing of a manifold with its reverse: the values of
the theory on `M` and on `M.reverse` are dual to each other, the coevaluation and the evaluation
being the values on the two bent cylinders. -/
abbrev exactPairingObj (Z : TQFT m D) (M : ClosedOrientedManifold m) :
    ExactPairing (Z.obj M) (Z.obj M.reverse) :=
  Functor.Monoidal.mapExactPairing Z.toFunctor M M.reverse

end General

section Module

variable {k : Type u} [CommRing k] (Z : TQFT m (ModuleCat.{u} k)) (M : ClosedOrientedManifold m)

/-- The values of a theory with values in modules are finitely generated modules. -/
theorem finite_obj : Module.Finite k (Z.obj M) :=
  letI := exactPairingObj Z M
  ModuleCat.finite_of_exactPairing (Z.obj M) (Z.obj M.reverse)

end Module

section Field

variable {k : Type u} [Field k] (Z : TQFT m (ModuleCat.{u} k)) (M : ClosedOrientedManifold m)

/-- The values of a theory with values in vector spaces on a manifold and on the manifold with
the opposite orientation have the same dimension. -/
theorem finrank_obj_reverse :
    Module.finrank k (Z.obj M.reverse) = Module.finrank k (Z.obj M) :=
  letI := exactPairingObj Z M
  ModuleCat.finrank_eq_of_exactPairing (Z.obj M) (Z.obj M.reverse)

end Field

end BordismB.TQFT
