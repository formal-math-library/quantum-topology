import Canon.Lemmas.CobordismProgram.InfiniteLoop.Stages

/-!
# The Γ-space of an infinite loop space is natural in the spectrum

A map of spectra gives a map of their smash products with the finite pointed sets, natural in
these, and so a map of Γ-spaces; a levelwise injective map gives an injective one.

## Main definitions

* `CobordismProgram.infiniteLoopGammaMap f`: the map of Γ-spaces of a map of spectra.

## Main results

* `CobordismProgram.infiniteLoop_map_injective`, `infiniteLoopGammaMap_injective`.
-/

open CategoryTheory Limits HigherCat Simplicial Opposite

noncomputable section

namespace CobordismProgram

variable {E E' E'' : SequentialSpectrum.{0}}

/-- The maps of smash products with finite pointed sets of a map of spectra. -/
def smashFiniteSetMap (f : E ⟶ E') : smashFiniteSet E ⟶ smashFiniteSet E' where
  app m := SequentialSpectrum.smashPairMap (Fin ((show ℕ from m) + 1)) {0} f 0
  naturality _ _ _ := SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl

/-- The map of Γ-spaces of infinite loop spaces of a map of spectra. -/
def infiniteLoopGammaMap (f : E ⟶ E') : infiniteLoopGamma E ⟶ infiniteLoopGamma E' :=
  Functor.whiskerRight (smashFiniteSetMap f) infiniteLoop

/-- The identity gives the identity. -/
theorem infiniteLoopGammaMap_id (E : SequentialSpectrum.{0}) :
    infiniteLoopGammaMap (𝟙 E) = 𝟙 _ := by
  have h : smashFiniteSetMap (𝟙 E) = 𝟙 _ :=
    NatTrans.ext (funext fun _ => SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl)
  rw [infiniteLoopGammaMap, h, Functor.whiskerRight_id']
  rfl

/-- Composites go to composites. -/
theorem infiniteLoopGammaMap_comp (f : E ⟶ E') (g : E' ⟶ E'') :
    infiniteLoopGammaMap (f ≫ g) = infiniteLoopGammaMap f ≫ infiniteLoopGammaMap g := by
  have h : smashFiniteSetMap (f ≫ g) = smashFiniteSetMap f ≫ smashFiniteSetMap g :=
    NatTrans.ext (funext fun _ => SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl)
  rw [infiniteLoopGammaMap, h, Functor.whiskerRight_comp]
  rfl

/-- A map of spectra which is injective on every space is injective on infinite loop spaces. -/
theorem infiniteLoop_map_injective (f : E ⟶ E')
    (hf : ∀ q, Function.Injective (SequentialSpectrum.Hom.app f q)) (l : SimplexCategoryᵒᵖ) :
    Function.Injective ((infiniteLoop.map f).app l) := fun z z' h => by
  obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop z
  obtain ⟨q', y, rfl⟩ := exists_eq_ι_infiniteLoop z'
  rw [infiniteLoop_map_ι, infiniteLoop_map_ι] at h
  obtain ⟨r, hr, hr', e⟩ := ι_infiniteLoop_eq_iff.1 h
  refine ι_infiniteLoop_eq_iff.2 ⟨r, hr, hr', ?_⟩
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← (loopSystemMap f).naturality,
    ← (loopSystemMap f).naturality, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at e
  refine ((loopStage E r).toSSetObjEquiv l).injective (ContinuousMap.ext fun t =>
    GenLoop.ext _ _ fun v => hf r ?_)
  exact congrArg (fun w => ((loopStage E' r).toSSetObjEquiv l w t : GenLoop _ _ _) v) e

/-- Equal classes in a smash product have equal or both collapsed representatives. -/
theorem smashMk_eq_or_collapsed (E : SequentialSpectrum.{0}) {Z : Type} [TopologicalSpace Z]
    {A : Set Z} {n : ℕ}
    {p q : E.space n × Z} (h : (Quot.mk _ p : E.SmashSpace Z A n) = Quot.mk _ q) :
    p = q ∨ E.IsCollapsed Z A n p ∧ E.IsCollapsed Z A n q := by
  have key : ∀ {a b : E.space n × Z},
      Relation.EqvGen (fun a b => E.IsCollapsed Z A n a ∧ E.IsCollapsed Z A n b) a b →
        a = b ∨ E.IsCollapsed Z A n a ∧ E.IsCollapsed Z A n b := by
    intro a b hab
    induction hab with
    | rel _ _ h => exact Or.inr h
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | h₁
      · exact ih₂
      rcases ih₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr ⟨h₁.1, h₂.2⟩
  exact key (Quot.eqvGen_exact h)

/-- The smash product with a finite pointed set keeps levelwise injectivity. -/
theorem smashFiniteSetMap_injective (f : E ⟶ E')
    (hf : ∀ q, Function.Injective (SequentialSpectrum.Hom.app f q)) (m : SegalGamma) (q : ℕ) :
    Function.Injective (SequentialSpectrum.Hom.app ((smashFiniteSetMap f).app m) q) := by
  refine Quot.ind fun x => Quot.ind fun y => fun e => ?_
  by_cases h : x = y
  · exact h ▸ rfl
  by_contra hne
  -- two classes with one image are both collapsed, as equivalence classes have one element else
  rcases smashMk_eq_or_collapsed E' e with h' | ⟨hx, hy⟩
  · exact h (Prod.ext (hf q (congrArg Prod.fst h')) (congrArg (fun p => p.2) h'))
  · exact hne (Quot.sound ⟨hx.imp (fun h => hf q (h.trans (f.app_base q).symm)) id,
      hy.imp (fun h => hf q (h.trans (f.app_base q).symm)) id⟩)

/-- A map of spectra which is injective on every space is injective on Γ-spaces. -/
theorem infiniteLoopGammaMap_injective (f : E ⟶ E')
    (hf : ∀ q, Function.Injective (SequentialSpectrum.Hom.app f q)) (m : SegalGamma)
    (l : SimplexCategoryᵒᵖ) :
    Function.Injective (((infiniteLoopGammaMap f).app m).app l) :=
  infiniteLoop_map_injective _ (smashFiniteSetMap_injective f hf m) l

end CobordismProgram
