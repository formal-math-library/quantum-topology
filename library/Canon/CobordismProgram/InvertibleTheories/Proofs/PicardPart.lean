import Canon.CobordismProgram.InvertibleTheories
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.CobordismProgram.Realisation.Proofs.Gamma
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismProgram.InvertibleTheories.Proofs.Picard.Groupoid

/-!
# Invertible theories as maps out of a realisation, naturally in the target

A map of symmetric monoidal `(∞, n)`-categories restricts to their maximal Picard subgroupoids,
and these are weakly equivalent to the constant diagrams on their spaces of objects, naturally.
So the space of invertible theories on `A` with values in `C` is weakly equivalent, naturally in
`C`, to the space of coherent maps of `Γ`-spaces from the realisation of `A` to the space of
objects of the maximal Picard subgroupoid of `C`.

## Main definitions

* `CobordismProgram.picardFunctor`: the maximal Picard subgroupoid as a functor of `C`.

## Main statements

* `CobordismProgram.areWeaklyEquivalent_invertibleTheoriesFunctor`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace

universe u

namespace CobordismProgram

variable {n : ℕ}

/-- The maximal Picard subgroupoid as a functor of the symmetric monoidal `(∞, n)`-category: a
symmetric monoidal functor restricts to the cells it keeps. -/
def picardFunctor (n : ℕ) : Target.{u} n ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{u} n where
  obj C := picardSubgroupoid (Target.toGamma C)
  map G :=
    { app := fun k =>
        { app := fun m => SSet.Subcomplex.lift _ (range_picardLevel_le G.hom k m)
          naturality := fun m m' h => by
            ext q s
            apply Subtype.ext
            exact congrArg (fun α => α.app q s.1) ((G.hom.app k).naturality h) }
      naturality := fun k l ψ => by
        ext m q s
        apply Subtype.ext
        exact congrArg (fun α => (α.app m).app q s.1) (G.hom.naturality ψ) }
  map_id C := by
    ext k m q s
    rfl
  map_comp G G' := by
    ext k m q s
    rfl

/-- It commutes with the inclusions. -/
theorem picardFunctor_map_inclusion {C C' : Target.{u} n} (G : C ⟶ C') :
    (picardFunctor n).map G ≫ picardSubgroupoid.inclusion (Target.toGamma C') =
      picardSubgroupoid.inclusion (Target.toGamma C) ≫ G.hom := by
  ext k m q s
  rfl

/-- The constant diagrams on the spaces of objects map to the maximal Picard subgroupoids. -/
noncomputable def picardConstMap (n : ℕ) :
    picardGammaSpace.{u} n ⋙ (Functor.whiskeringRight _ _ _).obj
        (Functor.const (Fin n → SimplexCategory)ᵒᵖ) ⟶ picardFunctor n where
  app C :=
    { app := fun k => ((picardSubgroupoid (Target.toGamma C)).obj k).constCoreMap
      naturality := fun _ _ φ => NatTrans.ext (funext fun m =>
        (((picardSubgroupoid (Target.toGamma C)).map φ).naturality (toZero m.unop).op).symm) }
  naturality _ _ F := NatTrans.ext (funext fun k => NatTrans.ext (funext fun m =>
    ((((picardFunctor _).map F).app k).naturality (toZero m.unop).op).symm))

/-- These maps are weak equivalences at every level. -/
theorem isWeakEquivalence_picardConstMap (C : Target.{u} n)
    (k : SegalGamma) (m : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((((picardConstMap n).app C).app k).app m) :=
  isEssentiallyConstantDiagram_picardSubgroupoid C.property k m

/-- The spaces of objects are Kan complexes. -/
theorem kanComplex_picardGammaSpace (C : Target.{u} n)
    (k : SegalGamma) : SSet.KanComplex (((picardGammaSpace n).obj C).obj k) :=
  kanComplex_picardSubgroupoid C.property k _

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- Composition with a map, on the spaces of symmetric monoidal functors. -/
def symmMonoidalPostcomp {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : C ⟶ C') :
    (symmMonoidalFun A C).core ⟶ (symmMonoidalFun A C').core :=
  coherentNat.postcomp _ (Functor.uncurry.map F)

/-- The forgetting of the walking cell on one object. -/
def forgetPointCell :
    Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)) ⟶ Functor.uncurry.obj A :=
  fst _ _

/-- It is invertible: that walking cell is a point. -/
theorem isIso_forgetPointCell : IsIso (forgetPointCell A) := by
  have : ∀ x, IsIso ((forgetPointCell A).app x) := fun x => by
    have : ∀ q, IsIso (((forgetPointCell A).app x).app q) := fun q => by
      rw [isIso_iff_bijective]
      exact ⟨fun a b h => Prod.ext h (ULift.ext _ _
          ((subsingleton_cellSet_zeroIndex n x.2).elim _ _)),
        fun a => ⟨(a, ULift.up (Quot.mk _ (toZero x.2.unop))), rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- Coherent maps out of a diagram, as a functor of the target. -/
def coherentFunctor {J : Type} [SmallCategory J] (F : J ⥤ SSet.{u}) :
    (J ⥤ SSet.{u}) ⥤ SSet.{u} where
  obj G := coherentNat F G
  map β := coherentNat.postcomp F β
  map_id G := coherentNat.postcomp_id F G
  map_comp β γ := coherentNat.postcomp_comp F β γ

/-- Precomposition, natural in the target. -/
def coherentFunctorPrecomp {J : Type} [SmallCategory J] {F F' : J ⥤ SSet.{u}} (α : F' ⟶ F) :
    coherentFunctor F ⟶ coherentFunctor F' where
  app G := coherentNat.precomp α G
  naturality G G' β := by
    ext l φ
    exact Subtype.ext (HigherCat.CoherentFamily.precomp_postcomp _ _ φ.1)

/-- Composing a family with two maps on either side of a precomposition. -/
theorem postcomp_precomp_postcomp {J : Type} [SmallCategory J] {F F' G G₁ G₂ G' : J ⥤ SSet.{u}}
    {K : SSet.{u}} (α : F' ⟶ F) (a : G ⟶ G₁) (a' : G₁ ⟶ G') (b : G ⟶ G₂) (b' : G₂ ⟶ G')
    (h : a ≫ a' = b ≫ b') (φ : CoherentFamily F G K) :
    ((φ.postcomp a).precomp α).postcomp a' = ((φ.precomp α).postcomp b).postcomp b' := by
  rw [HigherCat.CoherentFamily.precomp_postcomp, ← HigherCat.CoherentFamily.postcomp_comp,
    ← HigherCat.CoherentFamily.postcomp_comp, h]

/-- The identification of invertible theories, naturally in the target: composition with the
inclusion, after adjoining the walking cell. -/
noncomputable def toInvertibleFunctor :
    picardFunctor n ⋙ Functor.uncurry ⋙ coherentFunctor (Functor.uncurry.obj A) ⟶
      invertibleTheoriesFunctor A where
  app C := SSet.Subcomplex.lift
    (coherentNat.precomp (forgetPointCell A) _ ≫
      symmMonoidalPostcomp A (picardSubgroupoid.inclusion (Target.toGamma C))) (by
      rintro ⟨q⟩ _ ⟨W, rfl⟩
      exact (mem_range_postcomp_inclusion_iff C.property _).1 ⟨_, rfl⟩)
  naturality {C C'} F := by
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun W =>
      Subtype.ext (Subtype.ext ?_)
    exact postcomp_precomp_postcomp (forgetPointCell A) _ _ _ _
      ((Functor.uncurry.map_comp _ _).symm.trans
      ((congrArg Functor.uncurry.map (picardFunctor_map_inclusion F)).trans
        (Functor.uncurry.map_comp _ _))) W.1

/-- It is an isomorphism at every target. -/
theorem isIso_toInvertibleFunctor_app
    (C : Target.{u} n) :
    IsIso ((toInvertibleFunctor A).app C) := by
  obtain ⟨e, he⟩ := exists_iso_invertibleTheories C.property
    (invertibleTheories A (Target.toGamma C))
    fun _ _ => Iff.rfl
  have := isIso_forgetPointCell A
  have h₁ : IsIso (coherentNat.precomp (forgetPointCell A)
      (Functor.uncurry.obj (picardSubgroupoid (Target.toGamma C)))) :=
    ⟨coherentNat.precomp (inv (forgetPointCell A)) _,
      by rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id],
      by rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩
  have h : (toInvertibleFunctor A).app C =
      coherentNat.precomp (forgetPointCell A) _ ≫ e.hom := by
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun W => Subtype.ext ?_
    exact (congrArg (fun t => t.app q
      ((coherentNat.precomp (forgetPointCell A) _).app q W)) he).symm
  rw [h]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ (Iso.isIso_hom e)

/-- **Invertible theories are coherent maps out of the realisation, naturally in the target.** -/
theorem areWeaklyEquivalent_invertibleTheoriesFunctor {n : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    AreWeaklyEquivalent (invertibleTheoriesFunctor A)
      (picardGammaSpace n ⋙ coherentFunctor (A ⋙ realisation n)) := by
  have step₁ : AreWeaklyEquivalent (invertibleTheoriesFunctor A)
      (picardFunctor n ⋙ Functor.uncurry ⋙ coherentFunctor (Functor.uncurry.obj A)) :=
    .symm _ _ (.rel _ _ ⟨toInvertibleFunctor A, fun C =>
      haveI := isIso_toInvertibleFunctor_app A C
      isWeakEquivalence_of_isIso _⟩)
  let G : Target.{0} n ⥤ SSet.{0} :=
    picardGammaSpace n ⋙ (Functor.whiskeringRight _ _ _).obj
      (Functor.const (Fin n → SimplexCategory)ᵒᵖ) ⋙ Functor.uncurry ⋙
        coherentFunctor (Functor.uncurry.obj A)
  have step₂ : AreWeaklyEquivalent G
      (picardFunctor n ⋙ Functor.uncurry ⋙ coherentFunctor (Functor.uncurry.obj A)) :=
    .rel _ _ ⟨Functor.whiskerRight (picardConstMap n)
      (Functor.uncurry ⋙ coherentFunctor (Functor.uncurry.obj A)), fun C =>
        Bridge.isWeakEquivalence_postcomp _
          (fun x => isWeakEquivalence_picardConstMap C x.1 x.2)
          (fun x => kanComplex_picardGammaSpace C x.1)
          fun x => kanComplex_picardSubgroupoid C.property x.1 x.2⟩
  have step₃ : AreWeaklyEquivalent (picardGammaSpace n ⋙ coherentFunctor (A ⋙ realisation n)) G :=
    .rel _ _ ⟨{ app := fun C => constantComparison A ((picardGammaSpace n).obj C)
                naturality := fun C C' F =>
                  constantComparison_postcomp A _ ((picardGammaSpace n).map F) },
      fun C => isWeakEquivalence_constantComparison A _ (kanComplex_picardGammaSpace C)⟩
  exact (step₁.trans _ _ _ (step₂.symm _ _)).trans _ _ _ (step₃.symm _ _)

end CobordismProgram
