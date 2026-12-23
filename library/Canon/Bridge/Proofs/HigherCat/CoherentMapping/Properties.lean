import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Iso
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.GammaTower.CoherentPrism
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda

/-!
# Homotopy invariance of coherent transformations

The cobar construction of a diagram of Kan complexes is injectively fibrant, so the identification
of coherent transformations with maps into it transports the properties of derived mapping spaces:
the simplicial set of coherent transformations is a Kan complex, is invariant under levelwise weak
equivalences on both sides, and turns monomorphisms of sources into Kan fibrations. Without any
hypothesis it turns colimits of sources into limits.

## Main results

* `HigherCat.Bridge.kanComplex_coherentNat`
* `HigherCat.Bridge.isWeakEquivalence_precomp`, `isWeakEquivalence_postcomp`
* `HigherCat.Bridge.fibration_precomp`, `isLimitMapConeCoherentNat`
* `HigherCat.Bridge.homotopyClass_reindex`: restrictions along two functors of indices are
  homotopic along a natural transformation between them.
-/

universe u w

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace Canon

variable {J : Type} [SmallCategory J]

/-- The mapping space into a fixed diagram, as a functor of the source. -/
def mapSpace.functor (Z : J ⥤ SSet.{u}) : (J ⥤ SSet.{u})ᵒᵖ ⥤ SSet.{u} where
  obj X := mapSpace X.unop Z
  map f := mapSpace.precomp f.unop Z
  map_id X := mapSpace.precomp_id X.unop Z
  map_comp f g := mapSpace.precomp_comp g.unop f.unop Z

/-- Mapping spaces turn colimits of sources into limits. -/
noncomputable def mapSpace.isLimitMapCone {I : Type w} [Category I] {E : I ⥤ J ⥤ SSet.{u}}
    {c : Cocone E} (hc : IsColimit c) (Z : J ⥤ SSet.{u}) :
    IsLimit ((mapSpace.functor Z).mapCone c.op) where
  lift s := (cotensorEquiv s.pt).symm (hc.desc
    { pt := _
      ι :=
        { app := fun i ↦ cotensorEquiv s.pt (s.π.app (op i))
          naturality := fun i i' f ↦ by
            refine (cotensorEquiv_precomp _ _).symm.trans ?_
            refine Eq.trans ?_ (Category.comp_id _).symm
            exact congrArg _ (s.w f.op) } })
  fac s i := (cotensorEquiv s.pt).injective (by
    refine (cotensorEquiv_precomp _ _).trans ?_
    rw [Equiv.apply_symm_apply]
    exact hc.fac _ i.unop)
  uniq s m hm := (cotensorEquiv s.pt).injective (by
    rw [Equiv.apply_symm_apply]
    refine hc.hom_ext fun i ↦ ?_
    rw [hc.fac]
    exact (cotensorEquiv_precomp _ _).symm.trans (congrArg _ (hm (op i))))

end Canon

namespace HigherCat.Bridge

variable {D : Type} [SmallCategory D] {F F' G G' : D ⥤ SSet.{u}}

/-- Coherent transformations into a diagram of Kan complexes form a Kan complex. -/
theorem kanComplex_coherentNat (F : D ⥤ SSet.{u}) (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    SSet.KanComplex (coherentNat F G) :=
  have := Canon.mapSpace.kanComplex (X := F)
    (Canon.InjectiveReplacement.isInjectivelyFibrant hG)
  kanComplex_of_isIso (coherentNatIso F G).hom

/-- The cobar construction of a map of diagrams that is a levelwise weak equivalence is one. -/
theorem isWeakEquivalence_obj_map {β : G ⟶ G'} (hβ : ∀ d, IsWeakEquivalence (β.app d)) (d : D) :
    IsWeakEquivalence ((Canon.InjectiveReplacement.map β).app d) :=
  (isWeakEquivalence_iff _).1 (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_map
    (fun d' ↦ (isWeakEquivalence_iff _).2 (hβ d')) d)

/-- Precomposition is conjugate to precomposition of maps into the cobar construction. -/
theorem precomp_eq (α : F' ⟶ F) (G : D ⥤ SSet.{u}) :
    coherentNat.precomp α G = (coherentNatIso F G).hom ≫
      Canon.mapSpace.precomp α (Canon.InjectiveReplacement.obj G) ≫
        (coherentNatIso F' G).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact precomp_coherentNatIso α G

/-- Postcomposition is conjugate to postcomposition of maps into the cobar constructions. -/
theorem postcomp_eq (F : D ⥤ SSet.{u}) (β : G ⟶ G') :
    coherentNat.postcomp F β = (coherentNatIso F G).hom ≫
      Canon.mapSpace.postcomp F (Canon.InjectiveReplacement.map β) ≫
        (coherentNatIso F G').inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact postcomp_coherentNatIso F β

/-- Precomposition with a levelwise weak equivalence is a weak equivalence of coherent
transformations into a diagram of Kan complexes. -/
theorem isWeakEquivalence_precomp {α : F' ⟶ F} (hα : ∀ d, IsWeakEquivalence (α.app d))
    (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    IsWeakEquivalence (coherentNat.precomp α G) := by
  rw [precomp_eq]
  exact (isWeakEquivalence_of_isIso _).comp (((isWeakEquivalence_iff _).1
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun d ↦ (isWeakEquivalence_iff _).2 (hα d))
      (Canon.InjectiveReplacement.isInjectivelyFibrant hG))).comp (isWeakEquivalence_of_isIso _))

/-- Postcomposition with a levelwise weak equivalence of diagrams of Kan complexes is a weak
equivalence of coherent transformations. -/
theorem isWeakEquivalence_postcomp (F : D ⥤ SSet.{u}) {β : G ⟶ G'}
    (hβ : ∀ d, IsWeakEquivalence (β.app d)) (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hG' : ∀ d, SSet.KanComplex (G'.obj d)) :
    IsWeakEquivalence (coherentNat.postcomp F β) := by
  rw [postcomp_eq]
  exact (isWeakEquivalence_of_isIso _).comp (((isWeakEquivalence_iff _).1
    (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (fun d ↦ (isWeakEquivalence_iff _).2 (isWeakEquivalence_obj_map hβ d))
      (Canon.InjectiveReplacement.isInjectivelyFibrant hG)
      (Canon.InjectiveReplacement.isInjectivelyFibrant hG') F)).comp
    (isWeakEquivalence_of_isIso _))

/-- Restriction along a monomorphism of sources is a Kan fibration of coherent transformations
into a diagram of Kan complexes. -/
theorem fibration_precomp (α : F' ⟶ F) [Mono α] (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    Fibration (coherentNat.precomp α G) := by
  have := Canon.mapSpace.fibration_precomp α
    (Canon.InjectiveReplacement.isInjectivelyFibrant hG)
  rw [precomp_eq]
  infer_instance

/-- Coherent transformations into a fixed diagram, as a functor of the source. -/
def coherentNatFunctor (G : D ⥤ SSet.{u}) : (D ⥤ SSet.{u})ᵒᵖ ⥤ SSet.{u} where
  obj F := coherentNat F.unop G
  map α := coherentNat.precomp α.unop G
  map_id F := coherentNat.precomp_id F.unop G
  map_comp α β := coherentNat.precomp_comp β.unop α.unop G

/-- The identification with maps into the cobar construction, natural in the source. -/
def coherentNatFunctorIso (G : D ⥤ SSet.{u}) :
    coherentNatFunctor G ≅ Canon.mapSpace.functor (Canon.InjectiveReplacement.obj G) :=
  NatIso.ofComponents (fun F ↦ coherentNatIso F.unop G)
    fun α ↦ precomp_coherentNatIso α.unop G

/-- Coherent transformations turn colimits of sources into limits. -/
noncomputable def isLimitMapConeCoherentNat {I : Type w} [Category I] {E : I ⥤ D ⥤ SSet.{u}}
    {c : Cocone E} (hc : IsColimit c) (G : D ⥤ SSet.{u}) :
    IsLimit ((coherentNatFunctor G).mapCone c.op) :=
  IsLimit.mapConeEquiv (coherentNatFunctorIso G).symm (Canon.mapSpace.isLimitMapCone hc _)

/-- Along a natural transformation of functors of indices, restriction along the first functor
followed by the transformation in the target is homotopic to restriction along the second
preceded by it in the source. -/
theorem homotopyClass_reindex {D' : Type} [SmallCategory D'] {Φ₀ Φ₁ : D' ⥤ D} (θ : Φ₀ ⟶ Φ₁)
    (F G : D ⥤ SSet.{u}) :
    HomotopyClass.mk (coherentNat.reindex Φ₀ F G ≫
        coherentNat.postcomp _ (Functor.whiskerRight θ G)) =
      HomotopyClass.mk (coherentNat.reindex Φ₁ F G ≫
        coherentNat.precomp (Functor.whiskerRight θ F) _) := by
  have h₀ : prismEnd (arrowFunctor θ) 0 = Φ₀ :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq (Category.id_comp (Φ₀.map f))
  have h₁ : prismEnd (arrowFunctor θ) 1 = Φ₁ :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq (Category.id_comp (Φ₁.map f))
  have hθ : prismArrow (arrowFunctor θ) = eqToHom h₀ ≫ θ ≫ eqToHom h₁.symm := by
    ext d
    rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
    change θ.app d ≫ Φ₁.map (𝟙 d) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have transfer : ∀ {A B : D' ⥤ D} (θ' : A ⟶ B) (eA : A = Φ₀) (eB : B = Φ₁),
      θ' = eqToHom eA ≫ θ ≫ eqToHom eB.symm →
      HomotopyClass.mk (coherentNat.reindex A F G ≫
          coherentNat.postcomp _ (Functor.whiskerRight θ' G)) =
        HomotopyClass.mk (coherentNat.reindex B F G ≫
          coherentNat.precomp (Functor.whiskerRight θ' F) _) →
      HomotopyClass.mk (coherentNat.reindex Φ₀ F G ≫
          coherentNat.postcomp _ (Functor.whiskerRight θ G)) =
        HomotopyClass.mk (coherentNat.reindex Φ₁ F G ≫
          coherentNat.precomp (Functor.whiskerRight θ F) _) := by
    intro A B θ' eA eB e h
    subst eA eB
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
    rwa [e] at h
  exact transfer _ h₀ h₁ hθ (coherentNat.homotopyClass_prism (arrowFunctor θ) F G)

end HigherCat.Bridge
