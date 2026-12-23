/-
The F-symbols of an anyon model without fusion multiplicities.
-/
import Canon.Anyon.MeasurementOnly.Charge

/-!
# F-symbols of an anyon model

Three anyons `a`, `b`, `c` of total charge `d` have two fusion bases: in the one the first two
anyons have a definite charge `e`, in the other the last two have a definite charge `f`. The
F-symbols are the entries of the unitary matrix between these bases.

## Main definitions

* `FurtherTheorems.ForcedMeasurement.PairBasis C`: basis vectors `|a, b; c⟩` of the states of two
  anyons.
* `FurtherTheorems.ForcedMeasurement.PairBasis.fSymbol`: the F-symbol `[F^{abc}_d]_{ef}` in these
  vectors.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat Anyon

namespace FurtherTheorems.ForcedMeasurement

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- Basis vectors for the states of two anyons in a model without fusion multiplicities. For any
charges `a`, `b`, `c` the states of the anyons `a` and `b` with total charge `c` are the multiples
of one vector `|a, b; c⟩`, a unit vector if `c` occurs in `a ⊗ b` and zero if not.

Convention: charges are simple objects of the C*-fusion category `C`; vectors for other objects are not restricted. The phases are free, as in the source. A model with a multiplicity above `1` has no such vectors.

See more: bfn-measurement-only-topological p.2 -/
structure PairBasis [IsFusion ℂ C] [IsCStarFusion C] where
  /-- The vector `|a, b; c⟩`. -/
  ket (a b c : C) : c ⟶ a ⊗ b
  /-- The vector is a unit vector if `c` occurs in `a ⊗ b`. -/
  isUnitState_ket (a b c : C) [Simple a] [Simple b] [Simple c] (h : fusionCoeff ℂ a b c ≠ 0) :
    IsUnitState (ket a b c)
  /-- Every state of total charge `c` is a multiple of the vector. -/
  exists_eq_smul_ket (a b c : C) [Simple a] [Simple b] [Simple c] (u : c ⟶ a ⊗ b) :
    ∃ z : ℂ, u = z • ket a b c

variable {C}

/-- The **F-symbol** `[F^{abc}_d]_{ef}`, an entry of the F-move between the two fusion bases of the
anyons `a`, `b`, `c` with total charge `d`. It is the coefficient of the basis vector in which `b`
and `c` have the charge `f`, made of `|a, f; d⟩` and `|b, c; f⟩`, in the one in which `a` and `b`
have the charge `e`, made of `|e, c; d⟩` and `|a, b; e⟩`. Both bases are orthonormal, so the
coefficient is the inner product of these two vectors.

See more: bfn-measurement-only-topological p.4 -/
noncomputable def PairBasis.fSymbol [IsFusion ℂ C] [IsCStarFusion C] (B : PairBasis C)
    (a b c d e f : C) : ℂ :=
  stateInner (B.ket a f d ≫ a ◁ B.ket b c f) (B.ket e c d ≫ B.ket a b e ▷ c ≫ (α_ a b c).hom)

end FurtherTheorems.ForcedMeasurement
