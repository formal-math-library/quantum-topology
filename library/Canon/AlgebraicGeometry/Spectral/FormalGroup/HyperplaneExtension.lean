import Canon.AlgebraicGeometry.Spectral.FormalGroup
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic

universe u

open CategoryTheory

namespace Ideal

variable {k : Type u} [CommRing k]

/-- The discrete part of the subcategory `E_R` of truncated `I`-nilpotent algebras: the commutative
`k`-algebras `S` (`k = π₀R`) in which every element of the ideal `J` maps to a nilpotent element.
For `J` finitely generated this says that the ideal `J·S` is nilpotent.
See more: Lurie, Elliptic Cohomology II: Orientations, p. 78, prose (§2.1.3).
Catalogue: ht-def-good-i-complete-e-algebra-ad-hoc-terminology-for-the-proof-o. -/
def nilpotentAlgebras (J : Ideal k) : ObjectProperty (CommAlgCat.{u} k) :=
  fun S => ∀ x ∈ J, IsNilpotent (algebraMap k S x)

/-- The functor `E_A → E_R` on discrete algebras: a `k'`-algebra `S` in which `J·k'` is nilpotent
is regarded, by restriction of scalars along `f : k → k'`, as a `k`-algebra. It is `J`-nilpotent
because `x ∈ J` acts on `S` as `f x ∈ J·k'`. Built from Mathlib's `Under.map f`.
See more: Lurie, Elliptic Cohomology II: Orientations, p. 78, prose (§2.1.3).
Catalogue: ht-def-good-i-complete-e-algebra-ad-hoc-terminology-for-the-proof-o. -/
def nilpotentAlgebrasComap {k k' : CommRingCat.{u}} (f : k ⟶ k') (J : Ideal k) :
    (J.map f.hom).nilpotentAlgebras.FullSubcategory ⥤ J.nilpotentAlgebras.FullSubcategory :=
  J.nilpotentAlgebras.lift ((J.map f.hom).nilpotentAlgebras.ι ⋙
      (commAlgCatEquivUnder k').functor ⋙ Under.map f ⋙ (commAlgCatEquivUnder k).inverse)
    fun S x hx => S.property (f.hom x) (Ideal.mem_map_of_mem _ hx)

end Ideal

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring}

/-- An *extension of `X₀` to a pointed formal hyperplane over `A`*, Lurie's `X_A` in the proof of
Proposition 2.1.4. Here `I ⊆ π₀R`, `X₀ : E_R → S_*`, and `φ : π₀R → π₀A` is `π₀` of the
structure map `R → A`. The extension is a pointed formal hyperplane `X_A ∈ Hyp_*(A)` together
with an isomorphism, on `E_A`, between `X_A` and the composite `E_A → E_R → S_*`. By
Proposition 2.1.10 it is unique up to unique isomorphism when `A` is `I`-complete.
See more: Lurie, Elliptic Cohomology II: Orientations, p. 78, prose (§2.1.3).
Catalogue: ht-def-good-i-complete-e-algebra-ad-hoc-terminology-for-the-proof-o. -/
structure HyperplaneExtension (I : Ideal R₀.ring)
    (X₀ : I.nilpotentAlgebras.FullSubcategory ⥤ Pointed.{u}) {A : EInfinityRingSpace P}
    (A₀ : A.Pi0Ring) (φ : R₀.ring ⟶ A₀.ring) where
  /-- The pointed formal hyperplane `X_A` over `A`, on discrete `π₀A`-algebras. -/
  obj : CommAlgCat.{u} A₀.ring ⥤ Pointed.{u}
  /-- `X_A` is a pointed formal hyperplane over `A`. -/
  isPointedFormalHyperplane : IsPointedFormalHyperplane A₀ obj
  /-- The identification of `X_A|E_A` with `X₀ ∘ (E_A → E_R)`. -/
  iso : (I.map φ.hom).nilpotentAlgebras.ι ⋙ obj ≅ Ideal.nilpotentAlgebrasComap φ I ⋙ X₀

/-- *Goodness* (ad hoc, proof of Proposition 2.1.4). Fix a connective `E∞`-ring `R` (with `π₀R`
carried by `R₀`), an ideal `I ⊆ π₀R` and a functor `X₀ : E_R → S_*` on `I`-nilpotent algebras.
A connective `E∞`-algebra `η : R → A` (with `π₀A` carried by `A₀` and `π₀η` by the ring map `φ`)
is *good* when all of the following hold:
* `φ` is `π₀η`;
* `A` is `I`-complete, i.e. `A` as an `A`-module is `I·π₀A`-complete;
* the composite `E_A → E_R → S_*` extends to a pointed formal hyperplane `X_A ∈ Hyp_*(A)`
  (a `HyperplaneExtension` exists).

Lurie's standing hypotheses (`R` is `I`-complete, `I` is finitely generated, `X₀` satisfies (1)
and (2) of Proposition 2.1.4) are not imposed.
See more: Lurie, Elliptic Cohomology II: Orientations, p. 78, prose (§2.1.3).
Catalogue: ht-def-good-i-complete-e-algebra-ad-hoc-terminology-for-the-proof-o. -/
def IsGoodForHyperplaneExtension (I : Ideal R₀.ring)
    (X₀ : I.nilpotentAlgebras.FullSubcategory ⥤ Pointed.{u}) {A : EInfinityRingSpace P}
    (η : Hom R A) (A₀ : A.Pi0Ring) (φ : R₀.ring ⟶ A₀.ring) : Prop :=
  ⇑φ.hom = η.pi0Map R₀ A₀ ∧
    (∃ M : A.RingSpaceHomotopyModule, M.IsSelf ∧ M.IsComplete A₀ (I.map φ.hom)) ∧
    Nonempty (HyperplaneExtension I X₀ A₀ φ)

end EInfinityRingSpace
