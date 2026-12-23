/-
The Alexander module of a class in the first cohomology, through its infinite cyclic covering.
-/
import Canon.Lemmas.Covering.CircleFibreProduct
import Canon.Lemmas.Knot.Blanchfield.Presentation
import Canon.Topology.Covering.DeckHomology

/-!
# The Alexander module of a class in `H¹(X; ℤ)`

Friedl and Powell start from a primitive class `φ`, a homomorphism of `π₁(X)` onto `ℤ`, take the
infinite cyclic cover of `X` that corresponds to it and call its first homology the Alexander module
of `φ`.  `Homeomorph.DeckHomology` starts from the cover.  Here every `φ` has such a cover, and the
module is the same for all of them: the abelianised kernel of `φ`, on which `T` acts by conjugation.

## Main statements

* `Checks.CyclicCoverModule.exists_isInfiniteCyclicCovering`
* `Checks.CyclicCoverModule.nonempty_deckHomology_equiv`
-/

open scoped LaurentPolynomial

namespace Checks.CyclicCoverModule

/-- The infinite cyclic covering `p : E → X` **belongs to** `φ : π₁(X) → ℤ`: the lift from `e` of a
loop of class `γ` ends at `t ^ (-φ γ) e`. -/
def BelongsTo {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {t : E ≃ₜ E}
    (h : IsInfiniteCyclicCovering p t) {x : X} (φ : FundamentalGroup X x →* Multiplicative ℤ) :
    Prop :=
  ∃ e : p ⁻¹' {x}, ∀ γ, (h.1.monodromy γ e : E) = (t ^ (-Multiplicative.toAdd (φ γ))) e

variable {X : Type} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup X x →* Multiplicative ℤ) (hφ : Function.Surjective φ)

include hφ

/-- **Every surjection of the fundamental group onto `ℤ` has an infinite cyclic covering**, for
instance when `X` is a connected manifold. -/
theorem exists_isInfiniteCyclicCovering [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → X) (t : E ≃ₜ E)
      (h : IsInfiniteCyclicCovering p t), BelongsTo h φ := by
  obtain ⟨E, _, p, t, hp, e, hs, hE, hfib, hinf, hmon⟩ :=
    exists_isCoveringMap_zpow_monodromy_of_surjective hX φ⁻¹ (Alexander.surjective_inv hφ)
  let _ := t.zpowAddAction
  have hq := hp.isAddQuotientCoveringMap_zpow hs hfib hinf
  exact ⟨E, inferInstance, p, t, ⟨hp, hs, hE, hfib, fun n a ha => Multiplicative.ofAdd.injective
    (hq.toMultiplicative.eq_one_of_smul_eq (g := Multiplicative.ofAdd n) ha)⟩, e, hmon⟩

/-- **The Alexander module depends on the class alone**: for an infinite cyclic covering that
belongs to `φ` it is the abelianised kernel of `φ`, with `T` acting by the conjugation with an
element of value `1`. -/
theorem nonempty_deckHomology_equiv {E : Type} [TopologicalSpace E] {p : E → X} {t : E ≃ₜ E}
    (h : IsInfiniteCyclicCovering p t) (hb : BelongsTo h φ) :
    Nonempty (t.DeckHomology h ≃ₗ[ℤ[T;T⁻¹]] Alexander.Module φ hφ) := by
  obtain ⟨e, he⟩ := hb
  obtain ⟨Φ⟩ := h.nonempty_linearEquiv_deckHomology_of_mulEquiv e (MulEquiv.refl _) φ hφ he
  exact ⟨Φ.symm⟩

end Checks.CyclicCoverModule
