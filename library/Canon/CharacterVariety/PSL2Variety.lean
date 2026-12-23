import Canon.CharacterVariety.InvariantRing
import Canon.CharacterVariety.SignTwist
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# The `PSL₂(ℂ)`-character variety of a free group

For a free group `π`, for instance the fundamental group of a non-compact surface, every
homomorphism from `π` to `PSL₂(ℂ)` lifts to `SL₂(ℂ)`, and two lifts differ by a sign twist, the
multiplication by a homomorphism from `π` to `{1, -1}`.  The quotient, in the sense of invariant
theory, of the set of the homomorphisms from `π` to `PSL₂(ℂ)` by conjugation is therefore the
quotient of the `SL₂(ℂ)`-character variety of `π` by the sign twists: the affine variety whose
regular functions are the conjugation-invariant regular functions on the homomorphisms to
`SL₂(ℂ)` that no sign twist changes.

## Main definition

* `CharacterVariety.psl2CharacterVariety π`: the `PSL₂(ℂ)`-character variety of the free group
  `π`, a scheme over `Spec ℂ`.
* `CharacterVariety.psl2CharacterVariety.eval s ρ`: the value of a function `s` on the variety at
  a representation `ρ` in `SL₂(ℂ)`.
-/

namespace CharacterVariety

open AlgebraicGeometry CategoryTheory

/-- The ring of the regular functions on the set of the homomorphisms from `π` to `SL₂(ℂ)` that
are unchanged by conjugation and by every sign twist `ρ ↦ u ∗ ρ`, for `u` a homomorphism from
`π` to `{1, -1}`. -/
def psl2InvariantRing (π : Type*) [Group π] :
    Subalgebra ℂ ((π →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) where
  carrier := {f | f ∈ invariantRing π ∧ ∀ (u : π →* ℤˣ) ρ, f (signTwistAction.twist u ρ) = f ρ}
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, fun u ρ => by simp [ha.2 u ρ, hb.2 u ρ]⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun u ρ => by simp [ha.2 u ρ, hb.2 u ρ]⟩
  algebraMap_mem' r := ⟨Subalgebra.algebraMap_mem _ r, fun _ _ => rfl⟩

/-- The `PSL₂(ℂ)`-character variety of a free group `π`, for instance the fundamental group of a
non-compact surface `S`: the quotient, in the sense of invariant theory, of the set of the
homomorphisms from `π` to `PSL₂(ℂ)` by the conjugation action of `PSL₂(ℂ)`.  As `π` is free,
every such homomorphism lifts to `SL₂(ℂ)`, and the variety is the quotient of the
`SL₂(ℂ)`-character variety of `π` by the sign twists, in which a homomorphism `u` from `π` to
`{1, -1}`, a class in `H¹(S; ℤ/2)`, sends a representation `ρ` to `γ ↦ u γ • ρ γ`.  It is given
as an affine variety over `ℂ`: the spectrum of the ring of the conjugation-invariant regular
functions on the homomorphisms from `π` to `SL₂(ℂ)` that no sign twist changes, with the
structure morphism to `Spec ℂ` that the algebra structure of this ring gives.

See more: bonahon-wong-quantum-traces p.11
See more: bonahon-wong-representations-I p.12
Convention: `π` is any free group in the universe of `ℂ`, and `H¹(S; ℤ/2)` is the group of the homomorphisms from `π` to the units of `ℤ`; the quotient by the sign twists is the spectrum of the ring of invariants, a reduced ring of complex functions. -/
noncomputable def psl2CharacterVariety (π : Type) [Group π] [IsFreeGroup π] :
    Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (psl2InvariantRing π))))

/-- The value at a representation `ρ` in `SL₂(ℂ)` of a function on the `PSL₂(ℂ)`-character
variety of `π`: the ring of the functions on the whole variety is the coordinate ring, a ring of
complex functions on the representations, and the function is evaluated at `ρ`. -/
noncomputable def psl2CharacterVariety.eval {π : Type} [Group π] [IsFreeGroup π]
    (s : Γ((psl2CharacterVariety π).left, ⊤))
    (ρ : π →* Matrix.SpecialLinearGroup (Fin 2) ℂ) : ℂ :=
  ((Scheme.ΓSpecIso (CommRingCat.of (psl2InvariantRing π))).hom s).1 ρ

end CharacterVariety
