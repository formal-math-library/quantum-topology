import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

universe u v

open CategoryTheory

noncomputable section

namespace FundamentalGroup

variable (X : Type u) [TopologicalSpace X]

abbrev Concat (x : X) : Type u :=
  (FundamentalGroup X x)ᵐᵒᵖ

namespace Concat

variable {X} {x : X}

def mk (f : Path x x) : Concat X x :=
  MulOpposite.op (fromPath (Path.Homotopic.Quotient.mk f))

@[simp]
lemma mk_mul_mk (f g : Path x x) : mk f * mk g = mk (f.trans g) := rfl

@[simp]
lemma one_eq_mk_refl : (1 : Concat X x) = mk (Path.refl x) := rfl

@[simp]
lemma inv_mk (f : Path x x) : (mk f)⁻¹ = mk f.symm := rfl

def basepointChange {y : X} (a : Path x y) : Concat X x ≃* Concat X y :=
  MulEquiv.op (fundamentalGroupMulEquivOfPath a)

variable {Y : Type v} [TopologicalSpace Y]

def map (φ : C(X, Y)) {y : Y} (h : φ x = y) : Concat X x →* Concat Y y :=
  MonoidHom.op (mapOfEq φ h)

end Concat

end FundamentalGroup

end
