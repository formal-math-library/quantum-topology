import Canon.CharacterVariety.InvariantRing
import Canon.CharacterVariety.SignTwist
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The quotient variety `X₀(F)` of a punctured surface

Let `F` be the complement of a set `V` of punctures in a surface `F̄`.  A class in `H¹(F̄; ℤ/2)`, a
homomorphism from the fundamental group of `F̄` to `{1, -1}`, restricts along the inclusion of `F`
to a class of `F`, and the classes of `F` act on the `SL₂(ℂ)`-character variety `X(F)` by the sign
twists.  The quotient variety `X₀(F)` is the quotient of `X(F)` by the resulting action of
`H¹(F̄; ℤ/2)`: the affine variety whose regular functions are the conjugation-invariant regular
functions on the homomorphisms from the fundamental group of `F` to `SL₂(ℂ)` that no sign twist
by a class restricted from `F̄` changes.

## Main definitions

* `CharacterVariety.quotientVariety F̄ V x`: the quotient variety of `F = F̄ \ V`, a scheme over
  `Spec ℂ`; the fundamental groups are taken at the point `x` of `F`.
* `CharacterVariety.quotientVariety.eval s ρ`: the value of a function `s` on the variety at a
  representation `ρ` of the fundamental group of `F` in `SL₂(ℂ)`.
-/

namespace CharacterVariety

open AlgebraicGeometry CategoryTheory

/-- The ring of the regular functions on the set of the homomorphisms from `π` to `SL₂(ℂ)` that
are unchanged by conjugation and by the sign twists `ρ ↦ (u ∘ φ) ∗ ρ` along a homomorphism `φ`
from `π` to `π'`, for `u` a homomorphism from `π'` to `{1, -1}`. -/
def pullbackTwistInvariantRing {π π' : Type*} [Group π] [Group π'] (φ : π →* π') :
    Subalgebra ℂ ((π →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) where
  carrier := {f | f ∈ invariantRing π ∧
    ∀ (u : π' →* ℤˣ) ρ, f (signTwistAction.twist (u.comp φ) ρ) = f ρ}
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, fun u ρ => by simp [ha.2 u ρ, hb.2 u ρ]⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun u ρ => by simp [ha.2 u ρ, hb.2 u ρ]⟩
  algebraMap_mem' r := ⟨Subalgebra.algebraMap_mem _ r, fun _ _ => rfl⟩

/-- The quotient variety `X₀(F)` of the surface `F = F̄ \ V`, the complement of the set `V` of
punctures in the surface `F̄`: the quotient of the `SL₂(ℂ)`-character variety `X(F)` by the
action of `H¹(F̄; ℤ/2)` in which a class of `F̄`, a homomorphism `u` from the fundamental group of
`F̄` to `{1, -1}`, is restricted to `F` along the inclusion and then twists the representations
of the fundamental group of `F`, sending `ρ` to `γ ↦ u γ • ρ γ`.  It is given as an affine
variety over `ℂ`: the spectrum of the ring of the conjugation-invariant regular functions on the
homomorphisms from the fundamental group of `F` to `SL₂(ℂ)` that these twists do not change,
with the structure morphism to `Spec ℂ` that the algebra structure of this ring gives.

See more: fkl-unicity p.32
Convention: the source takes a closed surface `F̄` and a finite set `V`; here `F̄` is any topological space in the universe of `ℂ` and `V` any subset, the fundamental groups are taken at a point `x` of `F` given as a parameter, two points joined by a path in `F` giving isomorphic varieties, and `H¹(F̄; ℤ/2)` is the group of the homomorphisms from the fundamental group of `F̄` to the units of `ℤ`. -/
noncomputable def quotientVariety (Fbar : Type) [TopologicalSpace Fbar] (V : Set Fbar)
    (x : (Vᶜ : Set Fbar)) : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ
    (pullbackTwistInvariantRing (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))))

/-- The value at a representation `ρ` of the fundamental group of `F = F̄ \ V` in `SL₂(ℂ)` of a
function on the quotient variety of `F`: the ring of the functions on the whole variety is the
coordinate ring, a ring of complex functions on the representations, and the function is
evaluated at `ρ`. -/
noncomputable def quotientVariety.eval {Fbar : Type} [TopologicalSpace Fbar] {V : Set Fbar}
    {x : (Vᶜ : Set Fbar)} (s : Γ((quotientVariety Fbar V x).left, ⊤))
    (ρ : FundamentalGroup (Vᶜ : Set Fbar) x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) : ℂ :=
  ((Scheme.ΓSpecIso (CommRingCat.of (pullbackTwistInvariantRing
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x)))).hom s).1 ρ

end CharacterVariety
