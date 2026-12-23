/-
The Grothendieck ring of category O of a Borel algebra.
-/
import Canon.GarsideBaxter.CategoryO

/-!
# The Grothendieck ring of category `O`

Objects of category `O` can have infinite length, but each `L(Ψ)` has a finite multiplicity in
each. The class of an object is the family of these multiplicities, a formal sum
`∑ [V : L(Ψ)] [L(Ψ)]`.

## Main definitions

* `GarsideBaxter.Borel.grothendieckClass`: the class of a module.
* `GarsideBaxter.Borel.grothendieckGroup`: the group spanned by the classes of the objects of `O`.
* `GarsideBaxter.Borel.grothendieckMul`: its product, given by the tensor product.
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

namespace Borel

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The class `[V]` of an object in the Grothendieck ring of category `O`: the formal sum of its
simple factors with multiplicity, as the function sending `Ψ` to the multiplicity of `L(Ψ)`
in `V`.

See more: frenkel-hernandez-baxter-s-relations p.17 ; frenkel-hernandez-baxter-s-relations p.11
See more: standard textbooks
Convention: as lengths are infinite, classes are compared by the multiplicities of the simple modules, as Hernandez–Jimbo do; these are finite in `O`, and an infinite one counts as `0`; the q-character is a different map, `qCharacter`. -/
noncomputable def grothendieckClass (V : ModuleCat.{0} (borel C q)) (Ψ : I → PowerSeries ℂ) : ℤ :=
  ((compositionMultiplicity C q V Ψ).toNat : ℤ)

/-- The Grothendieck group of category `O`, the underlying group of its Grothendieck ring: it is
spanned by the classes of the objects, two being equal when every multiplicity agrees.

See more: frenkel-hernandez-baxter-s-relations p.11 ; frenkel-hernandez-baxter-s-relations p.17
See more: standard textbooks
Convention: the ring `Rep(U_q(b))` is given by this group and `grothendieckMul`, with unit the trivial class; it is Hernandez–Jimbo's completed group: a class is the formal sum of the simple factors, so a formal sum such as an infinite direct sum lying in `O` is a class. -/
noncomputable def grothendieckGroup : AddSubgroup ((I → PowerSeries ℂ) → ℤ) :=
  AddSubgroup.closure {c | ∃ V : ModuleCat.{0} (borel C q), IsCategoryO C q V ∧ c =
      grothendieckClass C q V}

/-- The multiplicity of `L(Φ)` in `L(Ψ) ⊗ L(Ψ')`, read on any modules of these highest
ℓ-weights. -/
noncomputable def tensorMultiplicity (Ψ Ψ' Φ : I → PowerSeries ℂ) : ℤ :=
  ((⨆ (M : ModuleCat.{0} (borel C q)) (N : ModuleCat.{0} (borel C q))
      (T : ModuleCat.{0} (borel C q))
      (_ : IsSimpleOfLWeight C q M Ψ ∧ IsSimpleOfLWeight C q N Ψ' ∧
        QuantumAffine.Borel.IsTensorProduct C q ![M, N] T),
      compositionMultiplicity C q T Φ).toNat : ℤ)

/-- The product of the Grothendieck ring of the monoidal category `O`: the class of a tensor
product of simple objects decomposed into classes of simple objects, extended bilinearly.

See more: frenkel-hernandez-baxter-s-relations p.17 ; frenkel-hernandez-baxter-s-relations p.11
See more: standard textbooks
Convention: for elements of `grothendieckGroup`, where sums and multiplicities are finite; the supremum over the isomorphic choices has one value; an infinite sum, an infinite multiplicity or an absent simple module gives `0`. -/
noncomputable def grothendieckMul (c d : (I → PowerSeries ℂ) → ℤ) :
    (I → PowerSeries ℂ) → ℤ :=
  fun Φ => ∑ᶠ p : (I → PowerSeries ℂ) × (I → PowerSeries ℂ),
    c p.1 * d p.2 * tensorMultiplicity C q p.1 p.2 Φ

end Borel

end GarsideBaxter
