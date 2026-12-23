import Canon.Lemmas.GeometricCanonicalBasis.ImageMapSmooth
import Canon.Lemmas.GeometricCanonicalBasis.SequenceCount
import Canon.Lemmas.GeometricCanonicalBasis.SequenceFibres
import Canon.FurtherNotions.GeometricCanonicalBasis.ExactSequence.Sanity
import Canon.FurtherNotions.GeometricCanonicalBasis.SequenceScheme

/-!
# The variety of exact sequences of representations of a graph: tests

* `existsUnique_hom`: a family of exact sequences over `S` is the same as a morphism from `S` to the
  variety.
* `exists_hom`: the three maps send a family of exact sequences to the representations on `W` and on
  `T` and to the representation on `V` with the image of `W`.
* `smoothOfRelativeDimension_maps`: the map to the representations on `T` and `W` is smooth with
  irreducible fibres, and the map to the representations on `V` with a stable subspace is smooth and
  surjective. The difference of their relative dimensions is `inductionShift`.
* `existsUnique_units`: two exact sequences with the same image under the second map differ by
  automorphisms of `W` and `T`.
* `natCard_hom`: the number of points over the field with two elements if `V` has dimension one at
  every vertex.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis.SequenceSchemeSanity

universe u

open CategoryTheory Opposite AlgebraicGeometry

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {t w : I → ℕ} {S : Scheme.{u}}
  [Finite I]

/-- Every family of exact sequences over `S` is the inverse image of the universal one along exactly
one morphism from `S` to the variety. -/
theorem existsUnique_hom (q : RepSequence out inn k t w S) :
    ∃! f : S ⟶ sequenceScheme out inn k t w, (universalSequence out inn k t w).pullback f = q := by
  let E := (repSequenceFunctor out inn k t w).representableBy
  have h (f : S ⟶ sequenceScheme out inn k t w) :
      (universalSequence out inn k t w).pullback f = E.homEquiv f := (E.homEquiv_eq f).symm
  exact ⟨E.homEquiv.symm q, (h _).trans (E.homEquiv.apply_symm_apply q), fun f hf =>
    E.homEquiv.injective ((h f).symm.trans (hf.trans (E.homEquiv.apply_symm_apply q).symm))⟩

/-- For every family of exact sequences there is a morphism to the variety that the three maps send
to the representations on `W` and on `T` and to the representation on `V` with the flag of the
sequence. -/
theorem exists_hom (q : RepSequence out inn k t w S) :
    ∃ f : S ⟶ sequenceScheme out inn k t w, f ≫ subMap out inn k t w = q.sub ∧
      f ≫ quotMap out inn k t w = q.quot ∧
      (flagSchemeRepresentableBy out inn k (t + w) ![t, w]).homEquiv
        (f ≫ imageMap out inn k t w) = q.stableFlag := by
  obtain ⟨f, rfl, -⟩ := existsUnique_hom q
  refine ⟨f, rfl, rfl, ?_⟩
  rw [(flagSchemeRepresentableBy out inn k (t + w) ![t, w]).homEquiv_comp, imageMap]
  exact (congrArg (StableFlag.pullback f) (Equiv.apply_symm_apply _ _)).trans
    (RepSequence.stableFlag_pullback f _).symm

/-- The map to the representations on `T` and `W` is smooth with geometrically irreducible fibres,
the map to the representations on `V` with a stable subspace is smooth and surjective, and their
relative dimensions differ by `inductionShift`. -/
theorem smoothOfRelativeDimension_maps [Finite Ω] : ∃ d₁ d₂ : ℕ,
    (∃ p : sequenceScheme out inn k t w ⟶ Limits.pullback (repSpace out inn k t ↘ Spec (.of k))
      (repSpace out inn k w ↘ Spec (.of k)), SmoothOfRelativeDimension d₁ p ∧
        GeometricallyIrreducible p ∧ p ≫ Limits.pullback.fst _ _ = quotMap out inn k t w ∧
        p ≫ Limits.pullback.snd _ _ = subMap out inn k t w) ∧
    SmoothOfRelativeDimension d₂ (imageMap out inn k t w) ∧
    Surjective (imageMap out inn k t w) ∧ d₁ = inductionShift out inn t w + d₂ := by
  have h := (universalSequence out inn k t w).quot_over.trans
    (universalSequence out inn k t w).sub_over.symm
  have h₁ := Limits.pullback.lift_fst (quotMap out inn k t w) (subMap out inn k t w) h
  have h₂ := Limits.pullback.lift_snd (quotMap out inn k t w) (subMap out inn k t w) h
  exact ⟨_, _, ⟨_, smoothOfRelativeDimension_ends (.of_hasPullback _ _) h₁ h₂,
    geometricallyIrreducible_ends (.of_hasPullback _ _) h₁ h₂, h₁, h₂⟩,
    smoothOfRelativeDimension_imageMap out inn k t w, inferInstance, rfl⟩

/-- Two families of exact sequences with the same image under `imageMap` differ at every vertex by
exactly one pair of invertible matrices of functions, on `W` and on `T`. -/
theorem existsUnique_units {f g : S ⟶ sequenceScheme out inn k t w}
    (h : f ≫ imageMap out inn k t w = g ≫ imageMap out inn k t w) (i : I) :
    ∃! a : (Matrix (Fin (w i)) (Fin (w i)) Γ(S, ⊤))ˣ × (Matrix (Fin (t i)) (Fin (t i)) Γ(S, ⊤))ˣ,
      ((universalSequence out inn k t w).pullback f).inc i * a.1.val =
        ((universalSequence out inn k t w).pullback g).inc i ∧
      a.2.val * ((universalSequence out inn k t w).pullback f).proj i =
        ((universalSequence out inn k t w).pullback g).proj i :=
  RepSequence.existsUnique_units _ _ i ((comp_imageMap_eq_iff.1 h).2 i)

/-- If `V` has dimension one at every vertex, the variety has `2 ^ n` points over the field with two
elements, where `n` is the number of arrows that do not lead from `W` to `T`. -/
theorem natCard_hom {I Ω : Type} [Finite I] [Finite Ω] {out inn : Ω → I} {t w : I → ℕ}
    (h : ∀ i, t i + w i = 1) :
    Nat.card (Spec (.of (ZMod 2)) ⟶ sequenceScheme out inn (ZMod 2) t w) =
      2 ^ Nat.card {h // t (out h) ≠ 0 ∨ w (inn h) ≠ 0} :=
  (Nat.card_congr (repSequenceFunctor out inn (ZMod 2) t w).representableBy.homEquiv).trans
    (RepSequence.natCard_eq h)

end ComparisonTheorems.GeometricCanonicalBasis.SequenceSchemeSanity
