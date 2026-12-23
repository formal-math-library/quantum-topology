import Canon.AlgebraicTopology.StableHomotopy.BrownComenetzDual
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive

/-!
# Natural isomorphisms onto the characters of `π_0`

For a spectrum `I`, families of group isomorphisms `[B, I] ≃ Hom (π_0 B, ℂˣ)` that are natural in
the spectrum `B` are the same as characters of `π_0 I` that make `I` a spectrum `I_{ℂˣ}`: by the
Yoneda lemma every such family is composition with the image of the identity of `I`.
-/

universe u

open CategoryTheory SequentialSpectrum

namespace Checks.BrownComenetz

variable {I : SequentialSpectrum.{u}}

/-- Maps `[B, I] → Hom (π_0 B, ℂˣ)` that are natural in `B` send a morphism `f` to `ε ∘ π_0 f`,
where `ε` is the character of `π_0 I` that belongs to the identity of `I`. -/
theorem natural_eq_pullbackCharacter
    (e : ∀ B : SequentialSpectrum.{u}, HomotopyClasses B I → (B.homotopyGroup 0 →* ℂˣ))
    (he : ∀ (B B' : SequentialSpectrum.{u}) (g : HomotopyClasses B B') (f : HomotopyClasses B' I),
      e B (g ≫ f) = (e B' f).comp ((hoHomotopyGroupCommGrp 0).map g).hom)
    (B : SequentialSpectrum.{u}) (f : HomotopyClasses B I) :
    e B f = pullbackCharacter (e I (𝟙 (toHomotopyCategory.obj I))) f :=
  (congrArg (e B) (Category.comp_id f).symm).trans (he B I f _)

/-- A spectrum `I` has the universal property of `I_{ℂˣ}` for a character `ε` exactly when there
are isomorphisms of groups `[B, I] ≃ Hom (π_0 B, ℂˣ)`, natural in the spectrum `B`, of which the
one for `B = I` sends the identity to `ε`. -/
theorem isBrownComenetzDual_iff_exists_natural (ε : I.homotopyGroup 0 →* ℂˣ) :
    IsBrownComenetzDual I ε ↔
      ∃ e : ∀ B : SequentialSpectrum.{u},
        HomotopyClasses B I ≃+ Additive (B.homotopyGroup 0 →* ℂˣ),
        (∀ (B B' : SequentialSpectrum.{u}) (g : HomotopyClasses B B') (f : HomotopyClasses B' I),
          (e B (g ≫ f)).toMul =
            (e B' f).toMul.comp ((hoHomotopyGroupCommGrp 0).map g).hom) ∧
        (e I (𝟙 (toHomotopyCategory.obj I))).toMul = ε := by
  constructor
  · refine fun h => ⟨fun B => { Equiv.ofBijective (pullbackCharacter (B := B) ε) (h B).1 with
      map_add' := (h B).2 }, fun B B' g f => ?_, ?_⟩
    · change ε.comp ((hoHomotopyGroupCommGrp 0).map (g ≫ f)).hom = _
      rw [CategoryTheory.Functor.map_comp]
      rfl
    · change ε.comp ((hoHomotopyGroupCommGrp 0).map (𝟙 (toHomotopyCategory.obj I))).hom = ε
      rw [CategoryTheory.Functor.map_id]
      rfl
  · rintro ⟨e, he, rfl⟩ B
    have key : ∀ f : HomotopyClasses B I,
        pullbackCharacter (e I (𝟙 (toHomotopyCategory.obj I))).toMul f = (e B f).toMul :=
      fun f => (natural_eq_pullbackCharacter (fun B f => (e B f).toMul) he B f).symm
    refine ⟨?_, fun f g => ?_⟩
    · rw [show pullbackCharacter (B := B) (e I (𝟙 (toHomotopyCategory.obj I))).toMul =
        fun f => (e B f).toMul from funext key]
      exact Additive.toMul.bijective.comp (e B).bijective
    · rw [key, key, key, map_add]
      rfl

/-- There is a character that makes `I` a spectrum `I_{ℂˣ}` exactly when the groups `[B, I]` are
isomorphic to the groups `Hom (π_0 B, ℂˣ)`, naturally in the spectrum `B`. -/
theorem exists_isBrownComenetzDual_iff :
    (∃ ε : I.homotopyGroup 0 →* ℂˣ, IsBrownComenetzDual I ε) ↔
      ∃ e : ∀ B : SequentialSpectrum.{u},
        HomotopyClasses B I ≃+ Additive (B.homotopyGroup 0 →* ℂˣ),
        ∀ (B B' : SequentialSpectrum.{u}) (g : HomotopyClasses B B') (f : HomotopyClasses B' I),
          (e B (g ≫ f)).toMul = (e B' f).toMul.comp ((hoHomotopyGroupCommGrp 0).map g).hom :=
  ⟨fun ⟨ε, h⟩ => ((isBrownComenetzDual_iff_exists_natural ε).1 h).imp fun _ h => h.1,
    fun ⟨e, he⟩ => ⟨_, (isBrownComenetzDual_iff_exists_natural _).2 ⟨e, he, rfl⟩⟩⟩

end Checks.BrownComenetz
