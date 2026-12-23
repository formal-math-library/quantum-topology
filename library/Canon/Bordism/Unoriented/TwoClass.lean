/-
Classes of collared bordisms between bordisms, without orientations.
-/
import Canon.Bordism.Unoriented.TwoBordism
import Canon.Bordism.Unoriented.TwoCylinder
import Canon.Lemmas.Bordism.Unoriented.TwoEquiv

/-!
# Classes of bordisms between unoriented bordisms

The 2-morphisms of the unoriented bordism bicategory: for two bordisms `S` and `T` from `M` to
`N`, the classes of the bordisms from `S` to `T` under `Unoriented.BordismB.TwoBordism.Equiv`.

## Main definitions

* `Unoriented.BordismB.TwoBordism.setoid S T`: the equivalence, as a setoid.
* `Unoriented.BordismB.TwoBordism.Class S T`: the type of classes.
* `Unoriented.BordismB.TwoBordism.Class.mk W`: the class of a bordism `W` from `S` to `T`.
* `Unoriented.BordismB.TwoBordism.Class.id S`: the class of the cylinder `[0, 1] × S`.
-/

namespace Unoriented

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedManifold m}

/-- The equivalence of bordisms from `S` to `T`, as a setoid. -/
def setoid (S T : BordismB M N) : Setoid (TwoBordism S T) :=
  ⟨TwoBordism.Equiv, equiv_equivalence S T⟩

/-- The classes of bordisms from `S` to `T` under `Unoriented.BordismB.TwoBordism.Equiv`: the
bordisms from `S` to `T` up to the diffeomorphisms which respect the four collars near the
boundary.  These are the 2-morphisms from `S` to `T` of the unoriented bordism bicategory.

See more: schommer-pries-thesis-2d-extended-tqft p.207 -/
def Class (S T : BordismB M N) : Type 1 :=
  Quotient (setoid S T)

namespace Class

variable {S T : BordismB M N}

/-- The class of a bordism `W` from `S` to `T` under `Unoriented.BordismB.TwoBordism.Equiv`: the
2-morphism from `S` to `T` which `W` represents. -/
def mk (W : TwoBordism S T) : Class S T :=
  Quotient.mk (setoid S T) W

/-- Every class of bordisms from `S` to `T` is the class of a bordism. -/
theorem exists_rep (a : Class S T) : ∃ W : TwoBordism S T, mk W = a :=
  Quotient.exists_rep a

/-- Two bordisms from `S` to `T` have the same class exactly when they are equivalent. -/
theorem mk_eq_mk_iff {W W' : TwoBordism S T} : mk W = mk W' ↔ W.Equiv W' :=
  Quotient.eq (r := setoid S T)

/-- The class of the cylinder `[0, 1] × S`: the identity 2-morphism of the bordism `S`. -/
def id (S : BordismB M N) : Class S S :=
  mk (cylinder S)

end Class

end TwoBordism

end BordismB

end

end Unoriented
