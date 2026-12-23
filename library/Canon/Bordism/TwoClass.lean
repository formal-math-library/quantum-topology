/-
Classes of collared bordisms between bordisms.
-/
import Canon.Bordism.TwoBordism
import Canon.Bordism.TwoCylinder
import Canon.Lemmas.Bordism.TwoEquiv

/-!
# Classes of bordisms between bordisms

The 2-morphisms of the oriented bordism bicategory: for two bordisms `S` and `T` from `M` to
`N`, the classes of the bordisms from `S` to `T` under `BordismB.TwoBordism.Equiv`.

## Main definitions

* `BordismB.TwoBordism.setoid S T`: the equivalence, as a setoid.
* `BordismB.TwoBordism.Class S T`: the type of classes.
* `BordismB.TwoBordism.Class.mk W`: the class of a bordism `W` from `S` to `T`.
* `BordismB.TwoBordism.Class.id S`: the class of the cylinder `[0, 1] × S`.
-/

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The equivalence of bordisms from `S` to `T`, as a setoid. -/
def setoid (S T : BordismB M N) : Setoid (TwoBordism S T) :=
  ⟨TwoBordism.Equiv, equiv_equivalence S T⟩

/-- The classes of the bordisms from `S` to `T` under `BordismB.TwoBordism.Equiv`: the
2-morphisms from `S` to `T` of the oriented bordism bicategory.

See more: carqueville-runkel-introductory-lectures-tqft p.33 -/
def Class (S T : BordismB M N) : Type 1 :=
  Quotient (setoid S T)

namespace Class

variable {S T : BordismB M N}

/-- The class of a bordism `W` from `S` to `T` under `BordismB.TwoBordism.Equiv`: the
2-morphism from `S` to `T` which `W` represents.

See more: carqueville-runkel-introductory-lectures-tqft p.33 -/
def mk (W : TwoBordism S T) : Class S T :=
  Quotient.mk (setoid S T) W

/-- Every class of bordisms from `S` to `T` is the class of a bordism. -/
theorem exists_rep (a : Class S T) : ∃ W : TwoBordism S T, mk W = a :=
  Quotient.exists_rep a

/-- Two bordisms from `S` to `T` have the same class exactly when they are equivalent. -/
theorem mk_eq_mk_iff {W W' : TwoBordism S T} : mk W = mk W' ↔ W.Equiv W' :=
  Quotient.eq (r := setoid S T)

/-- The class of the cylinder `[0, 1] × S`. -/
def id (S : BordismB M N) : Class S S :=
  mk (cylinder S)

end Class

end TwoBordism

end BordismB
