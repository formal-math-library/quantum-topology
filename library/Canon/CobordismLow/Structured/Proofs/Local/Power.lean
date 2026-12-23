import Canon.CobordismLow.Powers.Proofs.Cotensor
import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.CobordismLow.Structured.Proofs.Local.Setting

/-!
# Local maps and powers of the targets

The power of an injectively fibrant model of a symmetric monoidal complete `n`-fold Segal space
by a multi-simplicial space is a target of locality: it need not be globular, but it satisfies the
Segal conditions.  Maps into it are maps out of products, so local maps stay weak equivalences of
coherent transformations after multiplying by a multi-simplicial space.

## Main results

* `CobordismLow.Local.isTarget_ofGammaSpace_cotensor`: powers are targets.
* `CobordismLow.Local.IsLocal.isWeakEquivalence_precomp_whiskerRight`: local maps times a
  multi-simplicial space.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace CobordismLow.Local

open HigherCat HigherCat.Bridge

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {N : ℕ}

/-- The powers of an injectively fibrant symmetric monoidal complete `n`-fold Segal space are
targets of locality. -/
theorem isTarget_ofGammaSpace_cotensor {Z : Canon.GammaSpace.{0} N}
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant Z)
    (W : Canon.MultiSimplicialSpace.{0} N) :
    IsTarget (ofGammaSpace (Powers.cotensor Z W)) where
  kan d := by
    have e := (Powers.uncurryOfGammaSpaceIso (Powers.cotensor Z W)).app d
    exact (show (Functor.uncurry.obj (ofGammaSpace (Powers.cotensor Z W))).obj d =
      (Powers.cotensor Z W).obj _ from rfl) ▸
        (Powers.isInjectivelyFibrant_cotensor Z hZ' W).kanComplex_obj _
  special m k := by
    have hs := (isWeakEquivalence_iff _).1
      (Powers.isWeakEquivalence_segalMap_cotensor hZ hZ' W m k)
    have e : (fun β : Fin m =>
        ((ofGammaSpace (Powers.cotensor Z W)).map (SegalGamma.segalMorphism m β)).app k) =
        fun β : Fin m =>
          ((Powers.cotensor Z W).levelMap (Canon.SegalGamma.proj m β)).app k :=
      funext fun β => congrArg (fun t => ((Powers.cotensor Z W).levels.map t).app k)
        (toCanonGamma_map_segalMorphism m β)
    rw [e]
    exact hs
  segal m := isNUpleSegal_of_canon
    ⟨fun k => (Powers.isInjectivelyFibrant_cotensor Z hZ' W).kanComplex_obj _,
      fun i k => (Powers.isCompleteSegalSpace_direction_cotensor hZ hZ' W m i k).toIsSegalSpace⟩

/-- **Local maps times a multi-simplicial space.**  Precomposition with a local map multiplied
by a diagram which is constant in the labels is a weak equivalence into every symmetric monoidal
complete `n`-fold Segal space. -/
theorem IsLocal.isWeakEquivalence_precomp_whiskerRight {X Y : Diagram N} {α : X ⟶ Y}
    (h : IsLocal α) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
    (hC : IsSymmetricMonoidalComplete C) (W : NUpleSimplicialSpace.{0} N) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp
      (α ▷ (CategoryTheory.Prod.snd SegalGamma (Fin N → SimplexCategory)ᵒᵖ ⋙ W))
      (Functor.uncurry.obj C)) := by
  obtain ⟨Z, β, hZ, hZ', hβ⟩ := Powers.exists_fibrant_model hC
  let Ψ := (Powers.indexEquivalence N).functor
  let Φ := (Powers.indexEquivalence N).inverse
  let E := Powers.cotensor Z W
  let G := Powers.ofIndex Z
  let V := CategoryTheory.Prod.snd SegalGamma (Fin N → SimplexCategory)ᵒᵖ ⋙ W
  have hE : Canon.IsInjectivelyFibrant (Powers.ofIndex E) :=
    (Powers.isInjectivelyFibrant_cotensor Z hZ' W).comp_equivalence (Powers.indexEquivalence N)
  -- maps into the power
  have h₁ : Canon.IsWeakEquivalence (Canon.mapSpace.precomp α (Powers.ofIndex E)) := by
    let u := Powers.uncurryOfGammaSpaceIso E
    have hpost : ∀ F : Diagram N, Canon.IsWeakEquivalence (coherentNat.postcomp F u.hom) :=
      fun F =>
        have := Powers.isIso_coherentNat_postcomp F u
        Canon.IsWeakEquivalence.of_isIso _
    refine (Canon.IsWeakEquivalence.comp_iff_left
      (Powers.isWeakEquivalence_toCoherentNat _ hE)).1 ?_
    rw [← Powers.toCoherentNat_comp_precomp, Canon.IsWeakEquivalence.comp_iff_right
      (Powers.isWeakEquivalence_toCoherentNat _ hE)]
    refine (Canon.IsWeakEquivalence.comp_iff_right (hpost _)).1 ?_
    rw [coherentNat.precomp_postcomp]
    exact ((isWeakEquivalence_iff _).2
      (h _ (isTarget_ofGammaSpace_cotensor hZ hZ' W))).comp (hpost _)
  -- the same maps on the pointed form of the indices
  let c : ∀ F : Diagram N, Ψ ⋙ Φ ⋙ F ≅ F := fun F =>
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Powers.indexEquivalence N).unitIso.symm F ≪≫ F.leftUnitor
  let α₀ : Φ ⋙ X ⟶ Φ ⋙ Y := Functor.whiskerLeft Φ α
  have hc : Functor.whiskerLeft Ψ α₀ ≫ (c Y).hom = (c X).hom ≫ α := by
    refine NatTrans.ext (funext fun d => ?_)
    simp only [c, α₀, NatTrans.comp_app, Functor.whiskerLeft_app, Iso.trans_hom, Iso.symm_hom,
      Functor.isoWhiskerRight_hom, Functor.associator_inv_app, Functor.whiskerRight_app,
      Functor.leftUnitor_hom_app, Functor.id_obj, Category.id_comp]
    exact (α.naturality _).symm
  have h₂ : Canon.IsWeakEquivalence (Canon.mapSpace.precomp α₀ E) := by
    refine (Canon.IsWeakEquivalence.comp_iff_left
      (Canon.IsWeakEquivalence.of_isIso (Powers.reindexMap Ψ (Φ ⋙ X) E))).1 ?_
    rw [Powers.precomp_comp_reindexMap, Canon.IsWeakEquivalence.comp_iff_right
      (Canon.IsWeakEquivalence.of_isIso _)]
    refine (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso
      (Canon.mapSpace.isoOfIso (c Y) (Powers.ofIndex E)).inv)).1 ?_
    change Canon.IsWeakEquivalence (Canon.mapSpace.precomp (c Y).hom (Powers.ofIndex E) ≫
      Canon.mapSpace.precomp (Functor.whiskerLeft Ψ α₀) (Powers.ofIndex E))
    rw [← Canon.mapSpace.precomp_comp, hc, Canon.mapSpace.precomp_comp]
    exact h₁.comp (Canon.IsWeakEquivalence.of_isIso
      (Canon.mapSpace.isoOfIso (c X) (Powers.ofIndex E)).inv)
  -- out of the product
  let V₀ := Canon.GammaSpace.constantLevels W
  have h₃ : Canon.IsWeakEquivalence (Canon.mapSpace.precomp (V₀ ◁ α₀) Z) := by
    refine (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso
      (Canon.mapSpace.diagramExpIso V₀ (Φ ⋙ Y) Z).hom)).1 ?_
    rw [← Canon.mapSpace.diagramExpIso_precomp]
    exact h₂.comp (Canon.IsWeakEquivalence.of_isIso _)
  let e : ∀ F : Diagram N, Ψ ⋙ (V₀ ⊗ Φ ⋙ F) ≅ F ⊗ V := fun F =>
    Powers.restrictTensorIso (c F) (Iso.refl V : Ψ ⋙ V₀ ≅ V)
  have he : Functor.whiskerLeft Ψ (V₀ ◁ α₀) ≫ (e Y).hom = (e X).hom ≫ α ▷ V := by
    refine NatTrans.ext (funext fun d => ?_)
    change (𝟙 (V.obj d) ⊗ₘ α₀.app (Ψ.obj d)) ≫ (β_ _ _).hom ≫ ((c Y).hom.app d ⊗ₘ 𝟙 _) =
      ((β_ _ _).hom ≫ ((c X).hom.app d ⊗ₘ 𝟙 _)) ≫ (α.app d ⊗ₘ 𝟙 _)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simpa using congrArg (snd _ _ ≫ ·) (NatTrans.congr_app hc d)
    · simp
  have h₄ : Canon.IsWeakEquivalence (Canon.mapSpace.precomp (α ▷ V) G) := by
    refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso
      (Canon.mapSpace.isoOfIso (e X) G).inv)).1 ?_
    change Canon.IsWeakEquivalence (Canon.mapSpace.precomp (α ▷ V) G ≫
      Canon.mapSpace.precomp (e X).hom G)
    rw [← Canon.mapSpace.precomp_comp, ← he, Canon.mapSpace.precomp_comp]
    refine (Canon.IsWeakEquivalence.of_isIso (Canon.mapSpace.isoOfIso (e Y) G).inv).comp ?_
    refine (Canon.IsWeakEquivalence.comp_iff_right
      (Canon.IsWeakEquivalence.of_isIso (Powers.reindexMap Ψ (V₀ ⊗ Φ ⋙ Y) Z))).1 ?_
    rw [← Powers.precomp_comp_reindexMap]
    exact h₃.comp (Canon.IsWeakEquivalence.of_isIso _)
  exact Powers.isWeakEquivalence_coherentNat_precomp_of_model hC hZ' hβ h₄

end CobordismLow.Local
