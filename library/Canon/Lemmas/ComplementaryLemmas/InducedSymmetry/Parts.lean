/-
A sylleptic structure on a monoidal bicategory is determined by its cells.
-/
import Canon.Lemmas.ComplementaryLemmas.InducedSymmetry.Equivalences

/-!
# The cells that determine a sylleptic structure

The braiding of a sylleptic monoidal bicategory is an adjoint equivalence of pseudofunctors, and its
syllepsis is an isomorphism into the inverse braiding. Of the former only the counit has to be
known, not the unit, and of the latter only the full twist.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.InducedSymmetry

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

/-- Braidings with the same components, naturality cells, inverses and counits are equal. -/
theorem braiding_ext {β β' : Braiding S} (hb : ∀ A B, β.bApp A B = β'.bApp A B)
    (hn : ∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'), (β.bNat f g).hom ≍ (β'.bNat f g).hom)
    (hi : ∀ A B, β.bInvApp A B = β'.bInvApp A B)
    (hc : ∀ A B, (β.bCounitIso A B).hom ≍ (β'.bCounitIso A B).hom) : β = β' := by
  exact equivalence_ext_app (strongTrans_ext (fun x => hb x.1 x.2) fun k => hn k.1 k.2)
    (fun x => hi x.1 x.2) fun x => hc x.1 x.2

/-- Hexagonators with the same components are equal. -/
theorem hexagonators_ext {β : Braiding S} {H H' : Hexagonators β}
    (hR : ∀ A B C, (H.hexR A B C).hom = (H'.hexR A B C).hom)
    (hS : ∀ A B C, (H.hexS A B C).hom = (H'.hexS A B C).hom) : H = H' := by
  obtain ⟨R, _, S, _⟩ := H
  obtain ⟨R', _, S', _⟩ := H'
  obtain rfl : R = R' := by
    funext A B C
    exact Iso.ext (hR A B C)
  obtain rfl : S = S' := by
    funext A B C
    exact Iso.ext (hS A B C)
  rfl

/-- Syllepses with the same full twists are equal. -/
theorem syllepsis_ext {β : Braiding S} {σ σ' : Syllepsis β}
    (h : ∀ A B, (σ.fullTwistIso A B).hom = (σ'.fullTwistIso A B).hom) : σ = σ' := by
  have key (A B : M) : σ.app A B = σ'.app A B :=
    Iso.ext (whiskerRight_injective (isEquivalence_app β (B, A))
      ((Iso.cancel_iso_hom_right _ _ (β.bCounitIso B A)).1 (h A B)))
  obtain ⟨app, _⟩ := σ
  obtain ⟨app', _⟩ := σ'
  obtain rfl : app = app' := funext fun A => funext fun B => key A B
  rfl

/-- Sylleptic structures with the same 2-unitors and the same cells are equal. -/
theorem sylleptic_ext {π : Pentagonator S} {hπ : π.Associahedron} {U : TensorUnit S}
    {ν : TwoUnitors U} {s s' : SyllepticMonoidalBicategory S π hπ U ν}
    (hν : s.twoUnitors = s'.twoUnitors)
    (hb : ∀ A B, s.braiding.bApp A B = s'.braiding.bApp A B)
    (hn : ∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
      (s.braiding.bNat f g).hom ≍ (s'.braiding.bNat f g).hom)
    (hi : ∀ A B, s.braiding.bInvApp A B = s'.braiding.bInvApp A B)
    (hc : ∀ A B, (s.braiding.bCounitIso A B).hom ≍ (s'.braiding.bCounitIso A B).hom)
    (hR : ∀ A B C, (s.hexagonators.hexR A B C).hom ≍ (s'.hexagonators.hexR A B C).hom)
    (hS : ∀ A B C, (s.hexagonators.hexS A B C).hom ≍ (s'.hexagonators.hexS A B C).hom)
    (ht : ∀ A B, (s.syllepsis.fullTwistIso A B).hom ≍ (s'.syllepsis.fullTwistIso A B).hom) :
    s = s' := by
  have hβ := braiding_ext hb hn hi hc
  obtain @⟨@⟨ω, _, β, H, _, _, _, _⟩, σ, _, _⟩ := s
  obtain @⟨@⟨ω', _, β', H', _, _, _, _⟩, σ', _, _⟩ := s'
  obtain rfl : ω = ω' := hν
  obtain rfl : β = β' := hβ
  obtain rfl : H = H' := hexagonators_ext (fun A B C => eq_of_heq (hR A B C))
    fun A B C => eq_of_heq (hS A B C)
  obtain rfl : σ = σ' := syllepsis_ext fun A B => eq_of_heq (ht A B)
  rfl

end ComplementaryLemmas.InducedSymmetry
