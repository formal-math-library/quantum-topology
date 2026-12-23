import Canon.Geometry.Manifold.GeometricStructure.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Opposite
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The action of outer automorphisms on conjugacy classes of homomorphisms

For groups `π` and `G`, the group `G` acts on the set `Hom(π, G)` of homomorphisms by conjugation
and the automorphisms of `π` act on it by composition. Inner automorphisms of `π` move a
homomorphism inside its conjugacy class, so the group `Out(π)` of outer automorphisms acts on the
set `Hom(π, G)/G` of conjugacy classes. For the fundamental group `π` of a closed oriented surface
and a Lie group `G` this is the action studied by Goldman.

## Main definitions

* `CharacterVariety.HomConj π G`: the set `Hom(π, G)/G` of conjugacy classes of homomorphisms.
* `CharacterVariety.outAction`: the action of `Out(π)` on `Hom(π, G)/G`, the class of `σ` sending
  the class of `φ` to the class of `φ ∘ σ⁻¹`.
-/

namespace CharacterVariety

variable (π G : Type*) [Group π] [Group G]

/-- Conjugacy of homomorphisms `π →* G`: `φ` and `ψ` are conjugate when `ψ` is `φ` followed by
conjugation with an element `γ` of `G`, that is, `ψ x = γ * φ x * γ⁻¹` for all `x`. -/
def IsHomConj (φ ψ : π →* G) : Prop :=
  ∃ γ : G, ψ = (MulAut.conj γ).toMonoidHom.comp φ

variable {π G} in
theorem IsHomConj.refl (φ : π →* G) : IsHomConj π G φ φ :=
  ⟨1, by rw [map_one]; rfl⟩

variable {π G} in
theorem IsHomConj.symm {φ ψ : π →* G} (h : IsHomConj π G φ ψ) : IsHomConj π G ψ φ := by
  obtain ⟨γ, rfl⟩ := h
  refine ⟨γ⁻¹, MonoidHom.ext fun x => ?_⟩
  show φ x = γ⁻¹ * (γ * φ x * γ⁻¹) * γ⁻¹⁻¹
  rw [inv_inv, mul_assoc γ, inv_mul_cancel_left, inv_mul_cancel_right]

variable {π G} in
theorem IsHomConj.trans {φ ψ χ : π →* G} (h : IsHomConj π G φ ψ) (h' : IsHomConj π G ψ χ) :
    IsHomConj π G φ χ := by
  obtain ⟨γ, rfl⟩ := h
  obtain ⟨δ, rfl⟩ := h'
  exact ⟨δ * γ, by rw [map_mul]; rfl⟩

/-- Conjugacy of homomorphisms `π →* G` as an equivalence relation. -/
def homConjSetoid : Setoid (π →* G) where
  r := IsHomConj π G
  iseqv := ⟨IsHomConj.refl, IsHomConj.symm, IsHomConj.trans⟩

/-- The set `Hom(π, G)/G` of conjugacy classes of homomorphisms from `π` to `G`: two
homomorphisms are in one class exactly when one is the other followed by conjugation with an
element of `G`.

See more: goldman-symplectic-nature p.2
See more: charles-marche-multicurves p.3
Convention: the set of orbits, for any groups; it is the point set of the space of classes, whose quotient topology is `Goldman.homConjTopology`, named wherever that space is meant. -/
def HomConj : Type _ :=
  Quotient (homConjSetoid π G)

variable {π G}

namespace HomConj

/-- The conjugacy class of a homomorphism, as a point of `Hom(π, G)/G`.

See more: goldman-symplectic-nature p.2 -/
def mk (φ : π →* G) : HomConj π G :=
  Quotient.mk (homConjSetoid π G) φ

/-- Composition with an automorphism `α` of `π`, on conjugacy classes: the class of `φ` goes to
the class of `φ ∘ α`. -/
def comap (α : MulAut π) : HomConj π G → HomConj π G :=
  Quotient.map (fun φ => φ.comp α.toMonoidHom) fun _ _ ⟨γ, h⟩ => ⟨γ, by rw [h]; rfl⟩

theorem comap_mk (α : MulAut π) (φ : π →* G) : comap α (mk φ) = mk (φ.comp α.toMonoidHom) :=
  rfl

theorem comap_one (x : HomConj π G) : comap 1 x = x :=
  Quotient.inductionOn x fun _ => rfl

theorem comap_mul (α β : MulAut π) (x : HomConj π G) : comap (α * β) x = comap β (comap α x) :=
  Quotient.inductionOn x fun _ => rfl

/-- Composition with an inner automorphism of `π` fixes every conjugacy class: `φ ∘ (y · y⁻¹)` is
the conjugate of `φ` by `φ y`. -/
theorem comap_conj (y : π) (x : HomConj π G) : comap (MulAut.conj y) x = x :=
  Quotient.inductionOn x fun φ => Quotient.sound ⟨(φ y)⁻¹, MonoidHom.ext fun z => by
    show φ z = (φ y)⁻¹ * φ (y * z * y⁻¹) * (φ y)⁻¹⁻¹
    rw [map_mul, map_mul, map_inv, inv_inv, mul_assoc (φ y), inv_mul_cancel_left,
      inv_mul_cancel_right]⟩

variable (π G) in
/-- Composition with automorphisms of `π`, as a homomorphism from `Aut(π)` to the opposite of the
monoid of self-maps of `Hom(π, G)/G`: composition reverses products. -/
def comapHom : MulAut π →* (Function.End (HomConj π G))ᵐᵒᵖ where
  toFun α := MulOpposite.op (comap α)
  map_one' := congrArg MulOpposite.op (funext comap_one)
  map_mul' α β := congrArg MulOpposite.op (funext (comap_mul α β))

variable (π G) in
/-- Composition with automorphisms of `π` on `Hom(π, G)/G` depends only on the outer class: the
homomorphism `comapHom` is trivial on inner automorphisms, and this is the induced homomorphism
from `Out(π)`, the quotient of `Aut(π)` by the subgroup of the conjugations `x ↦ y x y⁻¹`. -/
def outComapHom :
    MulAut π ⧸ (MulAut.conj : π →* MulAut π).range →* (Function.End (HomConj π G))ᵐᵒᵖ :=
  QuotientGroup.lift _ (comapHom π G) fun _ ⟨y, hy⟩ =>
    MonoidHom.mem_ker.2 (hy ▸ congrArg MulOpposite.op (funext (comap_conj y)))

end HomConj

/-- The **action of `Out(π)` on `Hom(π, G)/G`**, for groups `π` and `G`, where `Out(π)` is the
quotient of the group `Aut(π)` by its normal subgroup `Inn(π)` of the conjugations `x ↦ y x y⁻¹`:
the class of an automorphism `σ` of `π` sends the conjugacy class of a homomorphism `φ : π →* G`
to the conjugacy class of `φ ∘ σ⁻¹`. Composition with an inner automorphism of `π` fixes every
conjugacy class, so the result depends only on the class of `σ` in `Out(π)`; the inverse makes
this a left action.

See more: goldman-symplectic-nature p.2
See more: goldman-symplectic-nature p.3
Convention: `π` and `G` are any groups (the source: the fundamental group of a closed oriented surface and a Lie group), and `Hom(π, G)/G` is the set of conjugacy classes: its structure of a variety plays no part in the action. -/
def outAction (σ : MulAut π ⧸ (MulAut.conj : π →* MulAut π).range) (x : HomConj π G) :
    HomConj π G :=
  (HomConj.outComapHom π G σ⁻¹).unop x

end CharacterVariety
