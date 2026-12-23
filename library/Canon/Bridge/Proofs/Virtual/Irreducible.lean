import Canon.Bridge.Proofs.Virtual.StableClasses
import Canon.Lemmas.Virtual.FlipPairs
import Canon.Lemmas.Virtual.UnorientedMoves
import Canon.Other.Proofs.Knot.Virtual.StableEquivalence.Proofs

/-!
# Irreducible pairs and their uniqueness

A link in a thickened surface is irreducible exactly when, up to isotopy, it has no vertical
destabilisation, so exactly when its model in the other part of the library is irreducible there.  Every link
comes down to an irreducible one by destabilisations and isomorphisms alone, and this descent can
be turned upside down on any clopen part of the surface.  Uniqueness for the isomorphisms which
keep the lower boundary surface below thus gives uniqueness for all orientation-preserving
diffeomorphisms of pairs.

## Main results

* `Virtual.SurfaceLink.isIsomorphic_of_stablyEquivalent`: uniqueness, lower surface kept below.
* `Virtual.SurfaceLink.exists_descent`: descent to an irreducible pair.
* `Virtual.SurfaceLink.exists_diffeomorph_of_eqvGen`: uniqueness up to all orientation-preserving
  diffeomorphisms of pairs.
-/

open scoped Manifold ContDiff

namespace Virtual.SurfaceLink

variable {P Q R : SurfaceLink} {L M : Canon.LinkInThickenedSurface}

/-- Links with isomorphic models differ by an isotopy and a diffeomorphism of product form. -/
theorem IsModelledBy.exists_isIsotopic_isProductIsomorphic (hP : P.IsModelledBy L)
    (hQ : Q.IsModelledBy M) (h : L.IsIsomorphic M) :
    ∃ P', P.IsIsotopic P' ∧ P'.IsProductIsomorphic Q := by
  obtain ⟨M₀, hM₀, hP₀⟩ := hP.exists_of_isIsomorphic h
  obtain ⟨P', hPP', hP'⟩ := hP₀.exists_isIsotopic_models (M := M.link) hM₀.symm
  exact ⟨P', hPP', IsModelledBy.isProductIsomorphic (show P'.IsModelledBy M from hP') hQ⟩

/-- The model of an irreducible link is irreducible. -/
theorem IsIrreducible.isIrreducible_model (h : P.IsIrreducible) (hP : P.IsModelledBy L) :
    L.IsIrreducible := by
  intro L₁ L₂ h₁ h₂
  obtain ⟨Q, hQ⟩ := exists_models L₁
  obtain ⟨P', hPP', hP'⟩ := hP.exists_isIsotopic_isProductIsomorphic hQ h₁
  obtain ⟨R, -, hR, -⟩ := exists_isVerticalDestabilisation_of_models (hP'.isModelledBy hQ) h₂
  exact h ⟨R, hPP'.isDestabilisation hR.isDestabilisation⟩

/-- A link with an irreducible model is irreducible. -/
theorem IsModelledBy.isIrreducible (hP : P.IsModelledBy L) (h : L.IsIrreducible) :
    P.IsIrreducible := by
  rintro ⟨R, hR⟩
  obtain ⟨P', R', hPP', hR', -⟩ := hR.exists_isVerticalDestabilisation_reorient
  obtain ⟨L₁, hL₁⟩ := P'.exists_isModelledBy
  obtain ⟨L₂, hL₂⟩ := R'.exists_isModelledBy
  exact h L₁ L₂ (hPP'.isIsomorphic_models hP hL₁) (hR'.isDestabilisation_models hL₁ hL₂)

/-- Stably equivalent irreducible links are isomorphic, the lower boundary surface kept below. -/
theorem isIsomorphic_of_stablyEquivalent (hP : P.IsIrreducible) (hQ : Q.IsIrreducible)
    (h : P.StablyEquivalent Q) : P.IsIsomorphic Q := by
  obtain ⟨ε, hε⟩ := h.exists_orientedStablyEquivalent
  obtain ⟨L, hL⟩ := (P.reorient ε).exists_isModelledBy
  obtain ⟨L', hL'⟩ := Q.exists_isModelledBy
  obtain ⟨P', hPP', hP'⟩ := hL.exists_isIsotopic_isProductIsomorphic hL'
    (Canon.kuperberg_irreducible_representative_proved.2.2 L L'
      ((hP.reorient ε).isIrreducible_model hL) (hQ.isIrreducible_model hL')
      ((orientedStablyEquivalent_iff_isStablyEquivalent hL hL').1 hε))
  exact hP'.isIsomorphic.comp (hPP'.isIsomorphic.comp (isIsomorphic_reorient P ε))

/-- Every link comes down to an irreducible one by isomorphisms and destabilisations. -/
theorem exists_descent (P : SurfaceLink) : ∃ Q, Q.IsIrreducible ∧
    Relation.ReflTransGen (fun A B => IsIsomorphic A B ∨ IsDestabilisation A B) P Q := by
  obtain ⟨L, hL⟩ := P.exists_isModelledBy
  induction hn : L.descent using Nat.strong_induction_on generalizing P L with
  | _ n ih =>
  by_cases hirr : P.IsIrreducible
  · exact ⟨P, hirr, .refl⟩
  · obtain ⟨R, hR⟩ := not_not.1 hirr
    obtain ⟨P', R', hPP', hR', -⟩ := hR.exists_isVerticalDestabilisation_reorient
    obtain ⟨L₁, hL₁⟩ := P'.exists_isModelledBy
    obtain ⟨L₂, hL₂⟩ := R'.exists_isModelledBy
    obtain ⟨Q, hQ, hQs⟩ := ih _
      (hn ▸ (hPP'.isIsomorphic_models hL hL₁).descent_eq ▸
        (hR'.isDestabilisation_models hL₁ hL₂).descent_lt) R' L₂ hL₂ rfl
    exact ⟨Q, hQ, .head (.inl hPP'.isIsomorphic) (.head (.inr hR'.isDestabilisation) hQs)⟩

/-- A descent is a stable equivalence. -/
theorem stablyEquivalent_of_descent
    (h : Relation.ReflTransGen (fun A B => IsIsomorphic A B ∨ IsDestabilisation A B) P Q) :
    P.StablyEquivalent Q := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .trans _ _ _ ih (.rel _ _ hs)

/-- A descent can be turned upside down on a clopen part of the surface. -/
theorem exists_flipOn_descent
    (h : Relation.ReflTransGen (fun A B => IsIsomorphic A B ∨ IsDestabilisation A B) P Q)
    {U : Set P.S} (hU : IsClopen U) :
    ∃ (U' : Set Q.S) (hU' : IsClopen U'),
      Relation.ReflTransGen (fun A B => IsIsomorphic A B ∨ IsDestabilisation A B)
        (P.flipOn hU) (Q.flipOn hU') := by
  induction h with
  | refl => exact ⟨U, hU, .refl⟩
  | tail _ hs ih =>
    obtain ⟨V, hV, hPV⟩ := ih
    rcases hs with hs | hs
    · obtain ⟨V', hV', h'⟩ := hs.exists_flipOn hV
      exact ⟨V', hV', hPV.tail (.inl h')⟩
    · obtain ⟨V', hV', h'⟩ := hs.exists_flipOn hV
      exact ⟨V', hV', hPV.tail (.inr h')⟩

/-- Stably equivalent irreducible pairs, with all orientation-preserving diffeomorphisms of pairs
allowed among the moves, differ by one such diffeomorphism. -/
theorem exists_diffeomorph_of_eqvGen (hP : P.IsIrreducible) (hQ : Q.IsIrreducible)
    (h : Relation.EqvGen (fun A B : SurfaceLink =>
      (∃ Φ : (A.S × unitInterval) ≃ₘ⟮A.model.prod (𝓡∂ 1), B.model.prod (𝓡∂ 1)⟯
          (B.S × unitInterval),
        A.thickenedOrientation.Preserves B.thickenedOrientation Φ ∧
          Φ '' A.link.carrier = B.link.carrier) ∨ IsDestabilisation A B) P Q) :
    ∃ Φ : (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), Q.model.prod (𝓡∂ 1)⟯ (Q.S × unitInterval),
      P.thickenedOrientation.Preserves Q.thickenedOrientation Φ ∧
        Φ '' P.link.carrier = Q.link.carrier := by
  -- the irreducible pairs below two related pairs are related by a diffeomorphism
  suffices key : ∀ A₀ B₀, A₀.IsIrreducible → B₀.IsIrreducible →
      Relation.ReflTransGen (fun A B => IsIsomorphic A B ∨ IsDestabilisation A B) P A₀ →
      Relation.ReflTransGen (fun A B => IsIsomorphic A B ∨ IsDestabilisation A B) Q B₀ →
      ∃ Φ : (A₀.S × unitInterval) ≃ₘ⟮A₀.model.prod (𝓡∂ 1), B₀.model.prod (𝓡∂ 1)⟯
          (B₀.S × unitInterval),
        A₀.thickenedOrientation.Preserves B₀.thickenedOrientation Φ ∧
          Φ '' A₀.link.carrier = B₀.link.carrier from key P Q hP hQ .refl .refl
  clear hP hQ
  induction h with
  | rel A B hs =>
    intro A₀ B₀ hA hB hA₀ hB₀
    rcases hs with ⟨Φ, hΦ, hlink⟩ | hs
    · obtain ⟨U, hU, hi⟩ := exists_flipOn_isIsomorphic Φ hΦ hlink
      obtain ⟨U', hU', hd⟩ := exists_flipOn_descent hA₀ hU
      obtain ⟨Ψ, hΨ, -, hΨl⟩ := isIsomorphic_of_stablyEquivalent (hA.flipOn hU') hB
        (.trans _ _ _ (.symm _ _ (stablyEquivalent_of_descent hd))
          (.trans _ _ _ (.rel _ _ (.inl hi)) (stablyEquivalent_of_descent hB₀)))
      refine ⟨(A₀.flipDiffeo hU').trans Ψ,
        (A₀.preserves_flipDiffeo hU').diffeomorph_trans hΨ, ?_⟩
      rw [← hΨl, carrier_flipOn]
      exact (Set.image_image Ψ (A₀.flipMap U') A₀.link.carrier).symm
    · obtain ⟨Ψ, hΨ, -, hΨl⟩ := isIsomorphic_of_stablyEquivalent hA hB
        (.trans _ _ _ (.symm _ _ (stablyEquivalent_of_descent hA₀))
          (.trans _ _ _ (.rel _ _ (.inr hs)) (stablyEquivalent_of_descent hB₀)))
      exact ⟨Ψ, hΨ, hΨl⟩
  | refl A =>
    intro A₀ B₀ hA hB hA₀ hB₀
    obtain ⟨Ψ, hΨ, -, hΨl⟩ := isIsomorphic_of_stablyEquivalent hA hB
      (.trans _ _ _ (.symm _ _ (stablyEquivalent_of_descent hA₀))
        (stablyEquivalent_of_descent hB₀))
    exact ⟨Ψ, hΨ, hΨl⟩
  | symm A B _ ih =>
    intro A₀ B₀ hA hB hA₀ hB₀
    obtain ⟨Φ, hΦ, hl⟩ := ih B₀ A₀ hB hA hB₀ hA₀
    refine ⟨Φ.symm, hΦ.diffeomorph_symm, ?_⟩
    rw [← hl, Set.image_image]
    simp
  | trans A B C _ _ ih ih' =>
    intro A₀ C₀ hA hC hA₀ hC₀
    obtain ⟨B₀, hB, hB₀⟩ := exists_descent B
    obtain ⟨Φ, hΦ, hl⟩ := ih A₀ B₀ hA hB hA₀ hB₀
    obtain ⟨Φ', hΦ', hl'⟩ := ih' B₀ C₀ hB hC hB₀ hC₀
    refine ⟨Φ.trans Φ', hΦ.diffeomorph_trans hΦ', ?_⟩
    rw [Diffeomorph.coe_trans, Set.image_comp, hl, hl']

end Virtual.SurfaceLink
