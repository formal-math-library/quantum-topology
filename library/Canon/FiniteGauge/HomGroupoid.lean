/-
The action groupoid of a group acting by conjugation on the homomorphisms into it.
-/
import Mathlib.Algebra.Group.End
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic

/-!
# The groupoid of homomorphisms into a group up to conjugation

For a monoid `H` and a group `G`, the group `G` acts on the set `Hom(H, G)` of the
homomorphisms from `H` to `G` by conjugation.  `FiniteGauge.HomGroupoid H G` is the action
groupoid `Hom(H, G) // G` of this action, also called its transformation groupoid: its objects
are the homomorphisms `ρ`, and its arrows from `ρ` to `ρ'` are the elements `g` of `G` with
`g ρ g⁻¹ = ρ'`.  For the fundamental group of a connected space it is equivalent to the groupoid
of principal `G`-bundles over the space.
-/

universe u v

namespace FiniteGauge

/-- The homomorphisms from a monoid `H` to a group `G`, as a type of their own on which `G`
acts by conjugation. -/
def ConjHom (H G : Type*) [Monoid H] [Group G] : Type _ :=
  H →* G

/-- The conjugation action of `G` on the homomorphisms into `G`: `g • ρ` is the homomorphism
`γ ↦ g * ρ γ * g⁻¹`. -/
instance ConjHom.instMulAction (H G : Type*) [Monoid H] [Group G] :
    MulAction G (ConjHom H G) where
  smul := fun g (ρ : H →* G) => (MulAut.conj g).toMonoidHom.comp ρ
  one_smul := fun (ρ : H →* G) => MonoidHom.ext fun γ => by
    change (MulAut.conj (1 : G)) (ρ γ) = ρ γ
    rw [map_one, MulAut.one_apply]
  mul_smul := fun g h (ρ : H →* G) => MonoidHom.ext fun γ => by
    change (MulAut.conj (g * h)) (ρ γ) = (MulAut.conj g) ((MulAut.conj h) (ρ γ))
    rw [map_mul, MulAut.mul_apply]

/-- The **action groupoid** `Hom(H, G) // G` of a group `G` acting by conjugation on the
homomorphisms from a monoid `H` to `G`: the transformation groupoid of this action, Mathlib's
action category as a groupoid.  Its objects are the homomorphisms `ρ : H →* G`; an arrow from
`ρ` to `ρ'` is an element `g` of `G` with `g ρ g⁻¹ = ρ'`, that is, `g * ρ γ * g⁻¹ = ρ' γ` for
all `γ`, so every `g` is an arrow from `ρ` to `g ρ g⁻¹`; the arrow `g : ρ ⟶ ρ'` followed by
`h : ρ' ⟶ ρ''` is `h * g`.

See more: egno-tensor-categories p.99
Convention: the transformation groupoid of the source for the set of the homomorphisms from `H` to `G`, on which `G` acts by conjugation from the left, `g` sending `ρ` to `g ρ g⁻¹`; an arrow labelled `g` goes from `ρ` to `g ρ g⁻¹`. -/
def HomGroupoid (H : Type u) (G : Type v) [Monoid H] [Group G] :
    CategoryTheory.Grpd.{v, max u v} :=
  CategoryTheory.Grpd.of (CategoryTheory.ActionCategory G (ConjHom H G))

/-- The object of the action groupoid that a homomorphism is. -/
def HomGroupoid.of {H G : Type*} [Monoid H] [Group G] (r : H →* G) : HomGroupoid H G :=
  ⟨(), r⟩

/-- The homomorphism that an object of the action groupoid is. -/
def HomGroupoid.toMonoidHom {H G : Type*} [Monoid H] [Group G] (ρ : HomGroupoid H G) : H →* G :=
  ρ.2

/-- The label of an arrow of the action groupoid: the element `g` of the group that the arrow
is, with `g ρ g⁻¹ = ρ'` for an arrow from `ρ` to `ρ'`. -/
def HomGroupoid.label {H G : Type*} [Monoid H] [Group G] {ρ ρ' : HomGroupoid H G}
    (φ : ρ ⟶ ρ') : G :=
  φ.val

end FiniteGauge
