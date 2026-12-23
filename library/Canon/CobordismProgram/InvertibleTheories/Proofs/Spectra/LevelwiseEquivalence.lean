import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismProgram.DeloopingSpectrum
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Gluing

/-!
# The spectrum of a Γ-space and levelwise weak equivalences

The reduced Γ-space is at every finite set the pushout of a point along a split monomorphism, so
it keeps levelwise weak equivalences; so does the diagonal, hence every level of the spectrum of a
Γ-space.

## Main statements

* `CobordismProgram.reducedGamma.isPushout`: the reduced Γ-space is a pushout.
* `CobordismProgram.deloopingSpectrumSSet.isWeakEquivalence_map`: levelwise weak equivalences of
  Γ-spaces go to level equivalences of spectra.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HigherCat Limits

namespace CobordismProgram

variable {A B : SegalGamma ⥤ SSet.{0}}

namespace reducedGamma

/-- The base points, as a map. -/
noncomputable def baseMap (A : SegalGamma ⥤ SSet.{0}) (r : SegalGamma) :
    𝟙_ SSet.{0} ⟶ (reducedGamma A).obj r where
  app k := ↾fun _ => reducedGamma.base A r k
  naturality _ _ _ := rfl

/-- The quotient map. -/
noncomputable def quotientMap (A : SegalGamma ⥤ SSet.{0}) (r : SegalGamma) :
    A.obj r ⟶ (reducedGamma A).obj r where
  app k := ↾fun x => (Quot.mk _ (some x) : (reducedSimplices A).obj (r, k))
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => congrArg (fun y => Quot.mk _ (some y)) ?_
    change (A.obj r).map θ x = (A.obj r).map θ ((A.map (𝟙 r)).app k x)
    rw [A.map_id]
    rfl

/-- The reduced Γ-space is the pushout of the point along the map from the value at `⟨0⟩`. -/
theorem isPushout (A : SegalGamma ⥤ SSet.{0}) (r : SegalGamma) :
    IsPushout (A.map (fromZero r)) (toUnit _) (quotientMap A r) (baseMap A r) := by
  refine IsPushout.of_isColimit' ⟨?_⟩ ?_
  · refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Quot.sound ⟨rfl, x, rfl⟩
  · refine PushoutCocone.IsColimit.mk _
      (fun s =>
        { app := fun k => ↾Quot.lift (fun a : Option ((A.obj r).obj k) =>
              a.elim (s.inr.app k PUnit.unit) (fun x => s.inl.app k x)) (by
            rintro _ _ ⟨rfl, x, rfl⟩
            exact congrArg (fun φ => φ.app k x) s.condition)
          naturality := fun k l θ => by
            refine ConcreteCategory.hom_ext _ _ fun y => ?_
            obtain ⟨_ | x⟩ := y
            · exact NatTrans.naturality_apply s.inr θ PUnit.unit
            · change s.inl.app l ((A.obj r).map θ ((A.map (𝟙 r)).app k x)) = _
              rw [A.map_id]
              exact NatTrans.naturality_apply s.inl θ x })
      (fun s => rfl) (fun s => rfl) fun s m h₁ h₂ => ?_
    refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun y => ?_
    obtain ⟨_ | x⟩ := y
    · exact congrArg (fun φ => φ.app k PUnit.unit) h₂
    · exact congrArg (fun φ => φ.app k x) h₁

/-- The map from the value at `⟨0⟩` is a monomorphism. -/
theorem mono_map_fromZero (A : SegalGamma ⥤ SSet.{0}) (r : SegalGamma) :
    Mono (A.map (fromZero r)) := by
  let p : r ⟶ ((0 : ℕ) : SegalGamma) :=
    InducedCategory.homMk { toFun := fun _ => 0, map_point := rfl }
  exact SplitMono.mono ⟨A.map p, by
    rw [← A.map_comp, eq_fromZero (fromZero r ≫ p),
      ← eq_fromZero (CategoryStruct.id (obj := SegalGamma) (0 : ℕ)), A.map_id]⟩

/-- The map of reduced Γ-spaces of a natural transformation, at a finite set. -/
noncomputable abbrev mapAt (g : A ⟶ B) (r : SegalGamma) :
    (reducedGamma A).obj r ⟶ (reducedGamma B).obj r :=
  (Functor.curry.map (reducedSimplices.map' g)).app r

/-- Reduction keeps levelwise weak equivalences. -/
theorem isWeakEquivalence_mapAt (g : A ⟶ B) (hg : ∀ r, IsWeakEquivalence (g.app r))
    (r : SegalGamma) : IsWeakEquivalence (mapAt g r) := by
  have := mono_map_fromZero A r
  have := mono_map_fromZero B r
  have h : Canon.IsWeakEquivalence (mapAt g r) :=
    Canon.IsWeakEquivalence.of_isPushout_map (isPushout A r) (isPushout B r)
      (a := g.app (0 : ℕ)) (b := g.app r) (c := 𝟙 _)
      (g.naturality (fromZero r)) (toUnit_unique _ _) rfl rfl
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (hg _))
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (hg _)) (.id _)
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).1 h

end reducedGamma

/-- A level of the spectrum of a Γ-space is the diagonal of the reduced Γ-space along the
simplicial finite set. -/
noncomputable def deloopingLevelIso (A : SegalGamma ⥤ SSet.{0}) (n : ℕ) :
    deloopingLevel A n ≅ Bisimplicial.diag.obj (sphereIndex n ⋙ reducedGamma A) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {k l} θ => by
    simp only [Iso.refl_hom]
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Eq.trans ?_ ((reducedSimplices A).map_comp
      (show ((sphereIndex n).obj k, k) ⟶ ((sphereIndex n).obj l, k) from
        ((sphereIndex n).map θ, 𝟙 k))
      (show ((sphereIndex n).obj l, k) ⟶ ((sphereIndex n).obj l, l) from (𝟙 _, θ)))
    exact congrArg (reducedSimplices A).map
      (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)

/-- **Levelwise weak equivalences of Γ-spaces go to level equivalences of spectra.** -/
theorem deloopingSpectrumSSet.isWeakEquivalence_map (g : A ⟶ B)
    (hg : ∀ r, IsWeakEquivalence (g.app r)) (n : ℕ) :
    IsWeakEquivalence ((deloopingSpectrumSSet.map g).app n) := by
  have h := Bisimplicial.isWeakEquivalence_diag_map
    (Functor.whiskerLeft (sphereIndex n) (Functor.curry.map (reducedSimplices.map' g)))
    fun a => reducedGamma.isWeakEquivalence_mapAt g hg _
  have e : (deloopingSpectrumSSet.map g).app n = (deloopingLevelIso A n).hom ≫
      Bisimplicial.diag.map
        (Functor.whiskerLeft (sphereIndex n) (Functor.curry.map (reducedSimplices.map' g))) ≫
      (deloopingLevelIso B n).inv := by
    refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl
  rw [e]
  have h₁ : IsWeakEquivalence (deloopingLevelIso A n).hom :=
    @isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom _)
  have h₂ : IsWeakEquivalence (deloopingLevelIso B n).inv :=
    @isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_inv _)
  exact h₁.comp (h.comp h₂)

end CobordismProgram
