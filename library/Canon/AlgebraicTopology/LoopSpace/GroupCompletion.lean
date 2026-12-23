/-
Free monoids and free groups on a pointed set, with the basepoint made neutral.
-/
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.PresentedMonoid.Basic
import Mathlib.Data.Finsupp.Ext
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Free objects on a pointed set

Let `X` be a type with a distinguished point `pt`.  We take four kinds of free object on `X` and
divide each by the single relation saying that `pt` is neutral:

* abelian groups give `ReducedFreeAbelianGroup`;
* additive commutative monoids give `ReducedFreeAddCommMonoid`;
* groups give `PointedFreeGroup`;
* monoids give `ReducedFreeMonoid`.

The homomorphisms `ReducedFreeAddCommMonoid.toAbelianGroup` and `ReducedFreeMonoid.toGroup` go from
the monoids to the corresponding groups and preserve the generators.
-/

universe u

variable {X : Type u}

/-! ### The abelian case -/

/-- Finitely supported integer combinations of points of `X`, where multiples of `pt` are
identified with zero. -/
abbrev ReducedFreeAbelianGroup (pt : X) : Type u :=
  (X →₀ ℤ) ⧸
    AddSubgroup.zmultiples (Finsupp.single pt (1 : ℤ))

/-- Finitely supported natural number combinations of points of `X`, divided by the smallest
additive congruence relating `pt` to zero. -/
abbrev ReducedFreeAddCommMonoid (pt : X) : Type u :=
  (addConGen fun v w : X →₀ ℕ =>
    v = Finsupp.single pt 1 ∧ w = 0).Quotient

namespace ReducedFreeAbelianGroup

/-- The class of a single point, taken with coefficient one. -/
noncomputable def of (pt x : X) : ReducedFreeAbelianGroup pt :=
  QuotientAddGroup.mk' _ <| Finsupp.single x 1

/-- The class of the distinguished point is zero. -/
theorem of_basepoint (pt : X) : of pt pt = 0 := by
  refine (QuotientAddGroup.eq_zero_iff _).mpr ?_
  exact AddSubgroup.mem_zmultiples _

end ReducedFreeAbelianGroup

namespace ReducedFreeAddCommMonoid

/-- The class of a single point, taken with multiplicity one. -/
noncomputable def of (pt x : X) : ReducedFreeAddCommMonoid pt :=
  AddCon.mk' _ <| Finsupp.single x 1

/-- The homomorphism to the reduced free abelian group that casts every coefficient from `ℕ`
to `ℤ`. -/
noncomputable def toAbelianGroup (pt : X) :
    ReducedFreeAddCommMonoid pt →+
      ReducedFreeAbelianGroup pt :=
  AddCon.lift _
    ((QuotientAddGroup.mk' _).comp <|
      Finsupp.mapRange.addMonoidHom <| Nat.castAddMonoidHom ℤ)
    (AddCon.addConGen_le.mpr fun v w h => by
      obtain ⟨rfl, rfl⟩ := h
      simp [AddCon.ker_rel])

/-- Casting coefficients preserves the class of each point. -/
theorem toAbelianGroup_of (pt x : X) :
    toAbelianGroup pt (of pt x) =
      ReducedFreeAbelianGroup.of pt x := by
  simp [toAbelianGroup, of, ReducedFreeAbelianGroup.of]

end ReducedFreeAddCommMonoid

/-! ### The general case -/

/-- The free group on `X`, subject to the one relator `pt`. -/
abbrev PointedFreeGroup (pt : X) : Type u :=
  PresentedGroup
    ({FreeGroup.of pt} : Set (FreeGroup X))

/-- The free monoid on `X`, subject to the one relation `pt = 1`. -/
abbrev ReducedFreeMonoid (pt : X) : Type u :=
  PresentedMonoid fun v w : FreeMonoid X =>
    v = FreeMonoid.of pt ∧ w = 1

namespace PointedFreeGroup

/-- The generators of the pointed free group, indexed by the points of `X`. -/
def of (pt : X) : X → PointedFreeGroup pt := PresentedGroup.of

/-- The generator indexed by the distinguished point is the identity. -/
theorem of_basepoint (pt : X) : of pt pt = 1 := by
  have hmem : FreeGroup.of pt ∈ ({FreeGroup.of pt} : Set (FreeGroup X)) :=
    Set.mem_singleton _
  exact PresentedGroup.one_of_mem hmem

end PointedFreeGroup

namespace ReducedFreeMonoid

/-- The generators of the reduced free monoid, indexed by the points of `X`. -/
def of (pt : X) : X → ReducedFreeMonoid pt := PresentedMonoid.of _

/-- The homomorphism to the pointed free group that sends each generator to the one with the
same index. -/
def toGroup (pt : X) :
    ReducedFreeMonoid pt →* PointedFreeGroup pt :=
  PresentedMonoid.lift (PointedFreeGroup.of pt) fun v w h => by
    obtain ⟨rfl, rfl⟩ := h
    simp [PointedFreeGroup.of_basepoint pt]

/-- The value of `toGroup` on a generator. -/
theorem toGroup_of (pt x : X) :
    toGroup pt (of pt x) =
      PointedFreeGroup.of pt x := by
  simp [toGroup, of]

end ReducedFreeMonoid
