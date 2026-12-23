/-
3-cocycles of a group as maps on the triples of its elements.
-/
import Canon.GroupCohomology.Cocycle3

/-!
# 3-cocycles as maps on triples

`groupCohomology.IsMulCocycle₃OnProd ω` says that a map `ω : G × G × G → A`, from the triples
of elements of a group `G` to a commutative group `A` written multiplicatively, is a 3-cocycle
of `G` with values in `A`.  It is `groupCohomology.IsMulCocycle₃B` for maps on triples, the shape
in which Mathlib states the cocycle conditions of degrees one and two
(`groupCohomology.IsMulCocycle₂` is about maps on `G × G`).
-/

namespace groupCohomology

variable {G A : Type*} [Group G] [CommGroup A]

/-- A 3-cocycle of a group `G` with values in a commutative group `A`, written multiplicatively:
a map `ω : G × G × G → A` with
`ω (g₁ * g₂, g₃, g₄) * ω (g₁, g₂, g₃ * g₄) = ω (g₁, g₂, g₃) * ω (g₁, g₂ * g₃, g₄) * ω (g₂, g₃, g₄)`
for all `g₁ g₂ g₃ g₄ : G`.  In other words the function `fun g₁ g₂ g₃ => ω (g₁, g₂, g₃)` of three
arguments satisfies `IsMulCocycle₃B`.

See more: egno-tensor-categories p.45
See more: egno-tensor-categories p.45 -/
def IsMulCocycle₃OnProd (ω : G × G × G → A) : Prop :=
  IsMulCocycle₃B fun g₁ g₂ g₃ => ω (g₁, g₂, g₃)

theorem isMulCocycle₃OnProd_iff {ω : G × G × G → A} :
    IsMulCocycle₃OnProd ω ↔ ∀ g₁ g₂ g₃ g₄ : G,
      ω (g₁ * g₂, g₃, g₄) * ω (g₁, g₂, g₃ * g₄) =
        ω (g₁, g₂, g₃) * ω (g₁, g₂ * g₃, g₄) * ω (g₂, g₃, g₄) :=
  Iff.rfl

end groupCohomology
