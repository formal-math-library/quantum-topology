/-
Adjunctions of paired 1-morphisms along a base pair.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Fixes
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PointAdjunctions

/-!
# Adjunctions along a base pair

Free units and counits of `f` and `g`, free cells to and from a base pair with invertible zigzags,
uniqueness of cells free along a factor and correctors make `f` left adjoint to `g`; where classes
with a right generator out of the identity of the source are unique, two of the four uniqueness
conditions follow.

* `BraidedDualizability.LevelOne.nonempty_adjunction_of_free_data`: the adjunction along a base.
* `BraidedDualizability.LevelOne.nonempty_adjunction_of_source`: unique classes at the source.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

namespace BraidedDualizability.LevelOne

open Reading ThreeCells

section

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}

section Adjunction

variable {i j : (oneLabels P).Bicat C₀} {f p : i ⟶ j} {g q : j ⟶ i}

/-- **Adjunction along a base.** Free units and counits of `f` and `g`, free cells to and from a
base pair with invertible zigzags, uniqueness of cells free along a factor and correctors make
`f` left adjoint to `g`. -/
theorem nonempty_adjunction_of_free_data [CharZero k] (hS : S.IsBrFus)
    {η : 𝟙 i ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 j} {ηp : 𝟙 i ⟶ p ≫ q} {εp : q ≫ p ⟶ 𝟙 j}
    [IsIso (zigzag ηp εp)] [IsIso (cozigzag ηp εp)]
    (hη₁ : FreeIntoFst η) (hη₂ : FreeIntoSnd η) (hε₁ : FreeOutOfFst ε) (hε₂ : FreeOutOfSnd ε)
    {u : p ⟶ f} {v : f ⟶ p} {d : g ⟶ q} {d' : q ⟶ g}
    (hu : HasRightGenerator P u) (hv : HasLeftGenerator P v) (hd : HasLeftGenerator P d)
    (hd' : HasRightGenerator P d')
    (h₁ : FreeIntoFst (ηp ≫ u ▷ q)) (h₂ : FreeOutOfFst (d ▷ p ≫ εp))
    (h₃ : FreeIntoSnd (ηp ≫ p ◁ d')) (h₄ : FreeOutOfSnd (q ◁ v ≫ εp))
    (uniq₁ : ∀ {φ ψ : 𝟙 i ⟶ f ≫ q}, FreeIntoFst φ → FreeIntoFst ψ → φ = ψ)
    (uniq₂ : ∀ {φ ψ : g ≫ p ⟶ 𝟙 j}, FreeOutOfFst φ → FreeOutOfFst ψ → φ = ψ)
    (uniq₃ : ∀ {φ ψ : 𝟙 i ⟶ p ≫ g}, FreeIntoSnd φ → FreeIntoSnd ψ → φ = ψ)
    (uniq₄ : ∀ {φ ψ : q ≫ f ⟶ 𝟙 j}, FreeOutOfSnd φ → FreeOutOfSnd ψ → φ = ψ)
    (hWf : ∀ (φ : f ⟶ f) (t : p ⟶ p) [IsIso t], u ≫ φ = t ≫ u → φ ≫ v = v ≫ t →
      ∃ W : f ⟶ f, u ≫ W = inv t ≫ u ∧ W ≫ v = v ≫ inv t)
    (hWg : ∀ (φ : g ⟶ g) (t : q ⟶ q) [IsIso t], d' ≫ φ = t ≫ d' → φ ≫ d = d ≫ t →
      ∃ W : g ⟶ g, d' ≫ W = inv t ≫ d' ∧ W ≫ d = d ≫ inv t) :
    Nonempty (f ⊣ g) := by
  obtain ⟨Mu, rfl, mu, hmu⟩ := hu
  obtain ⟨Mv, rfl, mv, hmv⟩ := hv
  obtain ⟨Md, rfl, md, hmd⟩ := hd
  obtain ⟨Md', rfl, md', hmd'⟩ := hd'
  have one : ∀ {a b : (oneLabels P).Bicat C₀} (x : a ⟶ b),
      ((MonoidalRightAction.curriedAction ((oneLabels P).label C₀ x).1.carrier
          (regularTwo P C₀ x).1.carrier).flip.obj
            (𝟙_ ((oneLabels P).label C₀ x).1.carrier)).IsEquivalence ∧
        ((MonoidalLeftAction.curriedAction ((oneLabels P).label C₀ x).1.carrier
          (regularTwo P C₀ x).1.carrier).flip.obj
            (𝟙_ ((oneLabels P).label C₀ x).1.carrier)).IsEquivalence := fun x =>
    ⟨(isFreeOfType_regular ((oneLabels P).label C₀ x).1.toTensCat).generator,
      @Functor.isEquivalence_of_iso _ _ _ _ _ _
        (rightUnitorNatIso ((oneLabels P).label C₀ x).1.carrier).symm
        CategoryTheory.Equivalence.refl.isEquivalence_functor⟩
  have e₁ : η ≫ f ◁ twoMor P C₀ Md = ηp ≫ twoMor P C₀ Mu ▷ q := by
    obtain ⟨M, m, rfl, hm⟩ := hη₁
    obtain ⟨Z, z, e, hz⟩ := exists_generator_comp_whiskerLeft M m hm Md md
      fun _ c => hcomposite_left_generator_of_generators c _ _ (one f).2 hmd
    exact uniq₁ ⟨Z, z, e.symm, hz⟩ h₁
  have e₂ : g ◁ twoMor P C₀ Mu ≫ ε = twoMor P C₀ Md ▷ p ≫ εp := by
    obtain ⟨M, m, rfl, hm⟩ := hε₁
    obtain ⟨Z, z, e, hz⟩ := exists_generator_whiskerLeft_comp M m hm Mu mu
      fun _ c => hcomposite_right_generator_of_generators c _ _ (one g).1 hmu
    exact uniq₂ ⟨Z, z, e.symm, hz⟩ h₂
  have e₃ : η ≫ twoMor P C₀ Mv ▷ g = ηp ≫ p ◁ twoMor P C₀ Md' := by
    obtain ⟨M, m, rfl, hm⟩ := hη₂
    obtain ⟨Z, z, e, hz⟩ := exists_generator_comp_whiskerRight M m hm Mv mv
      fun _ c => hcomposite_left_generator_of_generators c _ _ hmv (one g).2
    exact uniq₃ ⟨Z, z, e.symm, hz⟩ h₃
  have e₄ : q ◁ twoMor P C₀ Mv ≫ εp = twoMor P C₀ Md' ▷ f ≫ ε := by
    obtain ⟨M, m, rfl, hm⟩ := hε₂
    obtain ⟨Z, z, e, hz⟩ := exists_generator_whiskerRight_comp M m hm Md' md'
      fun _ c => hcomposite_right_generator_of_generators c _ _ hmd' (one f).1
    exact uniq₄ h₄ ⟨Z, z, e.symm, hz⟩
  exact nonempty_adjunction_of_base e₁ e₂ e₃ e₄
    (fun φ a b => isIso_of_fixes P C₀ hS Mu Mv ⟨mu, hmu⟩ ⟨mv, hmv⟩ a b)
    (fun φ a b => isIso_of_fixes P C₀ hS Md' Md ⟨md', hmd'⟩ ⟨md, hmd⟩ a b)
    (hWf _ _ (comp_zigzag_eq_of_base e₁ e₂) (zigzag_comp_eq_of_base e₃ e₄))
    (hWg _ _ (comp_cozigzag_eq_of_base e₃ e₄) (cozigzag_comp_eq_of_base e₁ e₂))

end Adjunction

end

section

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}
  {i j : (oneLabels P).Bicat C₀} {f p : i ⟶ j} {g q : j ⟶ i}

variable {η : 𝟙 i ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 j} {ηp : 𝟙 i ⟶ p ≫ q} {εp : q ≫ p ⟶ 𝟙 j}
  {u : p ⟶ f} {v : f ⟶ p} {d : g ⟶ q} {d' : q ⟶ g}

variable [CharZero k] (hS : S.IsBrFus) [IsIso (zigzag ηp εp)] [IsIso (cozigzag ηp εp)]
  (hη₁ : FreeIntoFst η) (hη₂ : FreeIntoSnd η) (hε₁ : FreeOutOfFst ε) (hε₂ : FreeOutOfSnd ε)
  (hu : HasRightGenerator P u) (hv : HasLeftGenerator P v) (hd : HasLeftGenerator P d)
  (hd' : HasRightGenerator P d')
  (hWf : ∀ (φ : f ⟶ f) (t : p ⟶ p) [IsIso t], u ≫ φ = t ≫ u → φ ≫ v = v ≫ t →
    ∃ W : f ⟶ f, u ≫ W = inv t ≫ u ∧ W ≫ v = v ≫ inv t)
  (hWg : ∀ (φ : g ⟶ g) (t : q ⟶ q) [IsIso t], d' ≫ φ = t ≫ d' → φ ≫ d = d ≫ t →
    ∃ W : g ⟶ g, d' ≫ W = inv t ≫ d' ∧ W ≫ d = d ≫ inv t)

include hS hη₁ hη₂ hε₁ hε₂ hu hv hd hd' hWf hWg

/-- The adjunction along a base when classes with a right generator out of the identity of the
source are unique and the unit of the base has one. -/
theorem nonempty_adjunction_of_source
    [((labelComposite f q).balanced.functor.flip.obj (𝟙_ _)).IsEquivalence]
    [((labelComposite p g).balanced.functor.obj (𝟙_ _)).IsEquivalence]
    (huniq : ∀ {x : i ⟶ i} {φ ψ : 𝟙 i ⟶ x},
      HasRightGenerator P φ → HasRightGenerator P ψ → φ = ψ)
    (hηp : HasRightGenerator P ηp) (h₂ : FreeOutOfFst (d ▷ p ≫ εp))
    (h₄ : FreeOutOfSnd (q ◁ v ≫ εp))
    (uniq₂ : ∀ {φ ψ : g ≫ p ⟶ 𝟙 j}, FreeOutOfFst φ → FreeOutOfFst ψ → φ = ψ)
    (uniq₄ : ∀ {φ ψ : q ≫ f ⟶ 𝟙 j}, FreeOutOfSnd φ → FreeOutOfSnd ψ → φ = ψ) :
    Nonempty (f ⊣ g) :=
  nonempty_adjunction_of_free_data hS hη₁ hη₂ hε₁ hε₂ hu hv hd hd'
    (freeIntoFst_iff.2 (hηp.comp (hasRightGenerator_whiskerRight hu q))) h₂
    (freeIntoSnd_iff.2 (hηp.comp (hasRightGenerator_whiskerLeft p hd'))) h₄
    (fun a b => huniq (freeIntoFst_iff.1 a) (freeIntoFst_iff.1 b)) uniq₂
    (fun a b => huniq (freeIntoSnd_iff.1 a) (freeIntoSnd_iff.1 b)) uniq₄ hWf hWg

end

end BraidedDualizability.LevelOne

end
