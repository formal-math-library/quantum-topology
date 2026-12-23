import Canon.CobordismProgram.DeloopingSpectrum
import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.Sum
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.Strictification
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product

/-!
# The reduced Γ-space of a special Γ-space

The reduced Γ-space collapses the image of the contractible value at `⟨0⟩`, so a special Γ-space
maps to it by a levelwise weak equivalence. Being grouplike special passes along levelwise weak
equivalences.

## Main definitions

* `CobordismProgram.Segal.toReduced`: the map to the reduced Γ-space.
* `CobordismProgram.Segal.toKanModel`: the map to the levelwise Kan replacement.

## Main results

* `CobordismProgram.Segal.isWeakEquivalence_toReduced_app`
* `CobordismProgram.Segal.IsGrouplikeSpecial.of_natTrans`
* `CobordismProgram.Segal.IsGrouplikeSpecial.reduced`
* `CobordismProgram.Segal.IsGrouplikeSpecial.kanModel`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory HigherCat HigherCat.SegalGamma

namespace CobordismProgram.Segal

variable {A B : SegalGamma ⥤ SSet.{0}}

/-- The map of a Γ-space to its reduced Γ-space. -/
noncomputable def toReduced (A : SegalGamma ⥤ SSet.{0}) : A ⟶ reducedGamma A where
  app m := reducedGamma.quotientMap A m
  naturality m m' f := by
    ext k x
    exact congrArg (fun y => Quot.mk (CollapseRel A (m', k)) (some y))
      (show (A.map f).app k x = (Functor.uncurry.obj A).map ((f, 𝟙 k) : (m, k) ⟶ (m', k)) x from by
        simp)

/-- The value at `⟨0⟩` of a special Γ-space is weakly contractible. -/
theorem isWeakEquivalence_toUnit_zero
    (h : IsWeakEquivalence (Pi.lift fun β : Fin 0 => A.map (segalMorphism 0 β))) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit (A.obj (0 : ℕ))) := by
  let t : 𝟙_ SSet.{0} ⟶ ∏ᶜ fun _ : Fin 0 => A.obj (1 : ℕ) := Pi.lift fun i => i.elim0
  have : IsIso (CartesianMonoidalCategory.toUnit (∏ᶜ fun _ : Fin 0 => A.obj (1 : ℕ))) :=
    ⟨t, Limits.Pi.hom_ext _ _ fun i => i.elim0, CartesianMonoidalCategory.toUnit_unique _ _⟩
  rw [← CartesianMonoidalCategory.comp_toUnit
    (Pi.lift fun β : Fin 0 => A.map (segalMorphism 0 β))]
  exact h.comp (isWeakEquivalence_of_isIso _)

/-- A special Γ-space maps to its reduced Γ-space by weak equivalences: it is the pushout of the
collapse of the value at `⟨0⟩` along a monomorphism. -/
theorem isWeakEquivalence_toReduced_app
    (h : IsWeakEquivalence (Pi.lift fun β : Fin 0 => A.map (segalMorphism 0 β))) (m : SegalGamma) :
    IsWeakEquivalence ((toReduced A).app m) := by
  have := reducedGamma.mono_map_fromZero A m
  have sq : IsPushout (A.map (fromZero m)) (𝟙 _) (𝟙 _) (A.map (fromZero m)) :=
    IsPushout.of_id_snd
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.IsWeakEquivalence.of_isPushout_map sq (reducedGamma.isPushout A m) (a := 𝟙 _)
      (b := 𝟙 _) (c := CartesianMonoidalCategory.toUnit _) (p := (toReduced A).app m)
      (by simp) (by simp) ((Category.id_comp _).trans (Category.id_comp _).symm)
      (reducedGamma.isPushout A m).w (.id _) (.id _)
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toUnit_zero h)))

/-- The Segal maps stay weak equivalences along a levelwise weak equivalence. -/
theorem isWeakEquivalence_segal_of_natTrans (g : A ⟶ B) (hg : ∀ m, IsWeakEquivalence (g.app m))
    (m : ℕ) (h : IsWeakEquivalence (Pi.lift fun β : Fin m => A.map (segalMorphism m β))) :
    IsWeakEquivalence (Pi.lift fun β : Fin m => B.map (segalMorphism m β)) := by
  refine (hg (m : ℕ)).of_comp_left ?_
  have e : g.app (m : ℕ) ≫ (Pi.lift fun β : Fin m => B.map (segalMorphism m β)) =
      (Pi.lift fun β : Fin m => A.map (segalMorphism m β)) ≫
        Limits.Pi.map fun _ : Fin m => g.app (1 : ℕ) :=
    Limits.Pi.hom_ext _ _ fun β => by simp
  rw [e]
  exact h.comp ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.isWeakEquivalence_piMap _ fun _ => (HigherCat.Bridge.isWeakEquivalence_iff _).2 (hg _)))

/-- Being grouplike special passes along a levelwise weak equivalence. -/
theorem IsGrouplikeSpecial.of_natTrans (hA : IsGrouplikeSpecial A) (g : A ⟶ B)
    (hg : ∀ m, IsWeakEquivalence (g.app m)) : IsGrouplikeSpecial B where
  segal m := isWeakEquivalence_segal_of_natTrans g hg m (hA.segal m)
  inverse x := by
    obtain ⟨y, hy⟩ := (hg (1 : ℕ)).bijective_mapπ₀.2 (SSet.π₀.mk x)
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    obtain ⟨q, e, h₁, h₂⟩ := hA.inverse y
    refine ⟨(g.app (2 : ℕ)).app _ q, (g.app (0 : ℕ)).app _ e, ?_, ?_⟩
    · rw [← hy, SSet.mapπ₀_mk]
      have := congrArg (SSet.mapπ₀ (g.app (1 : ℕ))) h₁
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
      exact Eq.trans (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (congrArg (fun f =>
        NatTrans.app f (op ⦋0⦌)) (g.naturality (segalMorphism 2 0))) q).symm) this
    · have := congrArg (SSet.mapπ₀ (g.app (1 : ℕ))) h₂
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
      exact ((congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (congrArg (fun f =>
        NatTrans.app f (op ⦋0⦌)) (g.naturality TensorCat.foldMorphism)) q).symm).trans this).trans
          (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (congrArg (fun f =>
            NatTrans.app f (op ⦋0⦌)) (g.naturality TensorCat.unitMorphism)) e))

/-- The reduced Γ-space of a grouplike special Γ-space is grouplike special. -/
theorem IsGrouplikeSpecial.reduced (hA : IsGrouplikeSpecial A) :
    IsGrouplikeSpecial (reducedGamma A) :=
  hA.of_natTrans _ (isWeakEquivalence_toReduced_app (hA.segal 0))

/-- The map of a Γ-space to its levelwise Kan replacement. -/
noncomputable def toKanModel (A : SegalGamma ⥤ SSet.{0}) : A ⟶ A ⋙ kanReplacement where
  app m := kanReplacementUnit.app (A.obj m)
  naturality _ _ f := kanReplacementUnit.naturality (A.map f)

/-- The levelwise Kan replacement of a grouplike special Γ-space is grouplike special. -/
theorem IsGrouplikeSpecial.kanModel (hA : IsGrouplikeSpecial A) :
    IsGrouplikeSpecial (A ⋙ kanReplacement) :=
  hA.of_natTrans (toKanModel A)
    fun _ => isWeakEquivalence_kanReplacementUnit_app _

end CobordismProgram.Segal
