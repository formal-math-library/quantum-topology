import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal
import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant

/-!
# Coherent transformations as spaces of maps, in every dimension

The two forms of Segal's category are equivalent, restriction along an equivalence preserves
spaces of maps, and coherent transformations into an injectively fibrant diagram are its space
of maps.  A symmetric monoidal complete `n`-fold Segal space has an injectively fibrant model.

## Main definitions and results

* `CobordismLow.Powers.indexEquivalence`: the equivalence of the index categories.
* `CobordismLow.Powers.reindexMap`: restriction of maps of diagrams along a functor.
* `CobordismLow.Powers.toCoherentNat`: maps as coherent transformations.
* `CobordismLow.Powers.restrictTensorIso`: restriction of a product, factors exchanged.
* `CobordismLow.Powers.isWeakEquivalence_coherentNat_precomp_of_model`: maps into a model.
* `CobordismLow.Powers.isSymmetricMonoidalCompleteNFoldSegalSpace_toGammaSpace`,
  `exists_fibrant_model`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace CobordismLow.Powers

open HigherCat.Bridge

variable {n : ℕ}

/-- The two forms of Segal's category are equivalent. -/
def gammaEquivalence : HigherCat.SegalGamma ≌ Canon.SegalGamma where
  functor := toCanonGamma
  inverse := fromCanonGamma
  unitIso := NatIso.ofComponents (fun m => Iso.refl m) fun f =>
    (Category.comp_id _).trans
      ((fromCanonGamma_map_toCanonGamma f).symm.trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun m => Iso.refl m) fun f =>
    (Category.comp_id _).trans
      ((toCanonGamma_map_fromCanonGamma f).trans (Category.id_comp _).symm)
  functor_unitIso_comp _ := (Category.comp_id _).trans (toCanonGamma.map_id _)

/-- The index category of diagrams of symmetric monoidal `n`-fold Segal spaces. -/
abbrev Index (n : ℕ) : Type := HigherCat.SegalGamma × (Fin n → SimplexCategory)ᵒᵖ

/-- The diagrams of spaces on the index category. -/
abbrev Diagram (n : ℕ) : Type 1 := Index n ⥤ SSet.{0}

/-- The two forms of the index category are equivalent. -/
def indexEquivalence (n : ℕ) : Index n ≌ Canon.SegalGamma × (Canon.MultiSimplex n)ᵒᵖ :=
  CategoryTheory.Equivalence.prod gammaEquivalence CategoryTheory.Equivalence.refl

/-- A diagram on the pointed form of the index category, read on the other form. -/
abbrev ofIndex (Z : Canon.GammaSpace.{0} n) : Diagram n :=
  (indexEquivalence n).functor ⋙ Z

/-- The diagram of the functor of a diagram on the pointed form is its restriction. -/
noncomputable def uncurryOfGammaSpaceIso (Z : Canon.GammaSpace.{0} n) :
    Functor.uncurry.obj (ofGammaSpace Z) ≅ ofIndex Z :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change Z.map (X := (toCanonGamma.obj p.1, p.2)) (Y := (toCanonGamma.obj q.1, p.2))
        (toCanonGamma.map f.1, 𝟙 p.2) ≫
      Z.map (X := (toCanonGamma.obj q.1, p.2)) (Y := (toCanonGamma.obj q.1, q.2))
        (𝟙 _, f.2) = _
    rw [← Z.map_comp]
    exact congrArg Z.map (Prod.ext (Category.comp_id _) (Category.id_comp _))

/-- The identification with the restriction is natural. -/
theorem uncurryOfGammaSpaceIso_naturality {Z Z' : Canon.GammaSpace.{0} n} (F : Z ⟶ Z') :
    Functor.uncurry.map (Functor.whiskerLeft toCanonGamma (Functor.curry.map F)) ≫
        (uncurryOfGammaSpaceIso Z').hom =
      (uncurryOfGammaSpaceIso Z).hom ≫ Functor.whiskerLeft (indexEquivalence n).functor F :=
  NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- A functor on Segal's category is the restriction of its diagram on the pointed form. -/
noncomputable def uncurryToGammaSpaceIso
    (C : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} n) :
    Functor.uncurry.obj C ≅ ofIndex (toGammaSpace C) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (C.map f.1).app p.2 ≫ (C.obj q.1).map f.2 =
      (C.map (fromCanonGamma.map (toCanonGamma.map f.1))).app p.2 ≫ (C.obj q.1).map f.2
    rw [fromCanonGamma_map_toCanonGamma]
    rfl

section Reindex

variable {I J : Type} [SmallCategory I] [SmallCategory J] (Ψ : I ⥤ J) (X Y : J ⥤ SSet.{0})

/-- Restriction of maps of diagrams along a functor of indices. -/
def reindexMap : Canon.mapSpace X Y ⟶ Canon.mapSpace (Ψ ⋙ X) (Ψ ⋙ Y) where
  app l := ↾fun φ =>
    ({ app := fun i => φ.app (Ψ.obj i)
       naturality := fun _ _ a => φ.naturality (Ψ.map a) } :
      (Ψ ⋙ X) ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ Ψ ⋙ Y)
  naturality _ _ _ := rfl

variable {X Y}

/-- Restriction commutes with composition in the source. -/
theorem precomp_comp_reindexMap {X' : J ⥤ SSet.{0}} (f : X' ⟶ X) :
    Canon.mapSpace.precomp f Y ≫ reindexMap Ψ X' Y =
      reindexMap Ψ X Y ≫ Canon.mapSpace.precomp (Functor.whiskerLeft Ψ f) (Ψ ⋙ Y) :=
  rfl

/-- Restriction commutes with composition in the target. -/
theorem postcomp_comp_reindexMap {Y' : J ⥤ SSet.{0}} (g : Y ⟶ Y') :
    Canon.mapSpace.postcomp X g ≫ reindexMap Ψ X Y' =
      reindexMap Ψ X Y ≫ Canon.mapSpace.postcomp (Ψ ⋙ X) (Functor.whiskerLeft Ψ g) :=
  rfl

variable (X Y)

/-- Restriction along an equivalence of indices preserves spaces of maps. -/
instance isIso_reindexMap [Ψ.IsEquivalence] : IsIso (reindexMap Ψ X Y) := by
  have : ∀ l, IsIso ((reindexMap Ψ X Y).app l) := fun l => by
    rw [isIso_iff_bijective]
    exact ((Functor.FullyFaithful.ofFullyFaithful
        ((Functor.whiskeringLeft I J SSet.{0}).obj Ψ)).map_bijective _ _ :
      Function.Bijective fun φ : X ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ Y =>
        ((Functor.whiskeringLeft I J SSet.{0}).obj Ψ).map φ)
  exact NatIso.isIso_of_isIso_app _

end Reindex

/-- Maps of diagrams as coherent transformations. -/
noncomputable def toCoherentNat (F G : Diagram n) :
    Canon.mapSpace F G ⟶ HigherCat.coherentNat F G :=
  Canon.mapSpace.postcomp F (Canon.InjectiveReplacement.unit G) ≫ (coherentNatIso F G).inv

/-- The comparison is natural in the source. -/
theorem toCoherentNat_comp_precomp {F F' : Diagram n} (α : F' ⟶ F) (G : Diagram n) :
    toCoherentNat F G ≫ HigherCat.coherentNat.precomp α G =
      Canon.mapSpace.precomp α G ≫ toCoherentNat F' G := by
  rw [toCoherentNat, toCoherentNat, precomp_eq, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, ← Category.assoc]
  rfl

/-- The comparison is natural in the target. -/
theorem toCoherentNat_comp_postcomp (F : Diagram n) {G G' : Diagram n} (β : G ⟶ G') :
    toCoherentNat F G ≫ HigherCat.coherentNat.postcomp F β =
      Canon.mapSpace.postcomp F β ≫ toCoherentNat F G' := by
  rw [toCoherentNat, toCoherentNat, postcomp_eq, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, ← Category.assoc, ← Canon.mapSpace.postcomp_comp,
    ← Canon.mapSpace.postcomp_comp, Canon.InjectiveReplacement.unit_map]

/-- Into an injectively fibrant diagram the coherent transformations are the maps. -/
theorem isWeakEquivalence_toCoherentNat (F : Diagram n) {G : Diagram n}
    (hG : Canon.IsInjectivelyFibrant G) : Canon.IsWeakEquivalence (toCoherentNat F G) :=
  (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G) hG
    (Canon.InjectiveReplacement.isInjectivelyFibrant hG.kanComplex_obj) F).comp
      (Canon.IsWeakEquivalence.of_isIso _)

/-- A symmetric monoidal complete `n`-fold Segal space, read on the pointed form of the index
category, is one in the pointed form. -/
theorem isSymmetricMonoidalCompleteNFoldSegalSpace_toGammaSpace
    {C : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} n}
    (hC : HigherCat.IsSymmetricMonoidalComplete C) :
    (toGammaSpace C).IsSymmetricMonoidalCompleteNFoldSegalSpace := by
  let B := toGammaSpace C
  have kB : ∀ p, SSet.KanComplex (B.obj p) := fun p => (hC.2 _).2.1 p.2.unop
  refine ⟨⟨fun m => (canon_isNFoldSegalSpace (hC.1.1 m) fun K => (hC.2 m).2.1 K.unop).of_levelwise
      (F := (toGammaSpaceLevel C m).inv) (fun K => Canon.IsWeakEquivalence.of_isIso _)
      fun K => kB (Canon.SegalGamma.mk m, K), fun m K => ?_⟩,
    fun m => (canon_isCompleteNFoldSegalSpace (hC.2 m)).of_levelwise
      (F := (toGammaSpaceLevel C m).inv) (fun K => Canon.IsWeakEquivalence.of_isIso _)
      fun K => kB (Canon.SegalGamma.mk m, K)⟩
  have e : ∀ β : Fin m, (B.levelMap (Canon.SegalGamma.proj m β)).app K =
      (C.map (HigherCat.SegalGamma.segalMorphism m β)).app K := fun β => by
    rw [← toCanonGamma_map_segalMorphism]
    change (C.map (fromCanonGamma.map (toCanonGamma.map _))).app K ≫ (C.obj _).map (𝟙 K) = _
    rw [fromCanonGamma_map_toCanonGamma, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  refine (isWeakEquivalence_iff _).2 ?_
  rw [Canon.GammaSpace.segalMap, funext e]
  exact hC.1.2 m K

/-- A symmetric monoidal complete `n`-fold Segal space has an injectively fibrant model. -/
theorem exists_fibrant_model {C : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} n}
    (hC : HigherCat.IsSymmetricMonoidalComplete C) :
    ∃ (Z : Canon.GammaSpace.{0} n) (β : Functor.uncurry.obj C ⟶ ofIndex Z),
      Z.IsSymmetricMonoidalCompleteNFoldSegalSpace ∧ Canon.IsInjectivelyFibrant Z ∧
        ∀ d, HigherCat.IsWeakEquivalence (β.app d) := by
  let B := toGammaSpace C
  let η : B ⟶ Canon.InjectiveReplacement.obj B := Canon.InjectiveReplacement.unit B
  have hη : Canon.IsLevelwiseWeakEquivalence η :=
    Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit B
  have hZ : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj B) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun p => (hC.2 _).2.1 p.2.unop
  have hB := isSymmetricMonoidalCompleteNFoldSegalSpace_toGammaSpace hC
  exact ⟨_, (uncurryToGammaSpaceIso C).hom ≫ Functor.whiskerLeft _ η,
    ⟨hB.toIsSymmetricMonoidalNFoldSegalSpace.of_levelwise hη hZ.kanComplex_obj,
      fun m => (hB.isComplete m).of_levelwise
        (F := (Functor.curry.map η).app (Canon.SegalGamma.mk m))
        (fun K => hη (Canon.SegalGamma.mk m, K)) fun _ => hZ.kanComplex_obj _⟩, hZ,
    fun d => (isWeakEquivalence_iff _).1 ((Canon.IsWeakEquivalence.of_isIso _).comp (hη _))⟩

/-- Composition with an isomorphism of targets is an isomorphism of coherent transformations. -/
theorem isIso_coherentNat_postcomp (F : Diagram n) {G G' : Diagram n} (u : G ≅ G') :
    IsIso (HigherCat.coherentNat.postcomp F u.hom) :=
  ⟨HigherCat.coherentNat.postcomp F u.inv, by
    rw [← HigherCat.coherentNat.postcomp_comp, u.hom_inv_id, HigherCat.coherentNat.postcomp_id],
    by rw [← HigherCat.coherentNat.postcomp_comp, u.inv_hom_id,
      HigherCat.coherentNat.postcomp_id]⟩

/-- A map of diagrams which induces a weak equivalence of spaces of maps into an injectively
fibrant model of a target induces one of coherent transformations into the target. -/
theorem isWeakEquivalence_coherentNat_precomp_of_model
    {C : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} n}
    (hC : HigherCat.IsSymmetricMonoidalComplete C) {Z : Canon.GammaSpace.{0} n}
    (hZ : Canon.IsInjectivelyFibrant Z) {β : Functor.uncurry.obj C ⟶ ofIndex Z}
    (hβ : ∀ d, HigherCat.IsWeakEquivalence (β.app d)) {F F' : Diagram n} {f : F' ⟶ F}
    (h : Canon.IsWeakEquivalence (Canon.mapSpace.precomp f (ofIndex Z))) :
    HigherCat.IsWeakEquivalence (HigherCat.coherentNat.precomp f (Functor.uncurry.obj C)) := by
  have hG : Canon.IsInjectivelyFibrant (ofIndex Z) := hZ.comp_equivalence (indexEquivalence n)
  have hb : ∀ F₁ : Diagram n,
      Canon.IsWeakEquivalence (HigherCat.coherentNat.postcomp F₁ β) := fun F₁ =>
    (isWeakEquivalence_iff _).2
      (isWeakEquivalence_postcomp F₁ hβ (fun d => (hC.2 _).2.1 d.2.unop)
        hG.kanComplex_obj)
  rw [← isWeakEquivalence_iff]
  refine (Canon.IsWeakEquivalence.comp_iff_left (hb _)).1 ?_
  rw [← HigherCat.coherentNat.precomp_postcomp, Canon.IsWeakEquivalence.comp_iff_right (hb _)]
  refine (Canon.IsWeakEquivalence.comp_iff_right (isWeakEquivalence_toCoherentNat _ hG)).1 ?_
  rw [toCoherentNat_comp_precomp]
  exact h.comp (isWeakEquivalence_toCoherentNat _ hG)

/-- Identifications of the restrictions of two factors identify the restriction of their product
with the product in the other order. -/
noncomputable def restrictTensorIso {V Y : Canon.GammaSpace.{0} n} {F W : Diagram n}
    (cY : ofIndex Y ≅ F) (cV : ofIndex V ≅ W) : ofIndex (V ⊗ Y) ≅ F ⊗ W :=
  NatIso.ofComponents (fun d => (β_ _ _) ≪≫ (cY.app d ⊗ᵢ cV.app d)) fun {d d'} u => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · change ((V.map ((indexEquivalence n).functor.map u) ⊗ₘ
            Y.map ((indexEquivalence n).functor.map u)) ≫ (β_ _ _).hom ≫
          (cY.hom.app d' ⊗ₘ cV.hom.app d')) ≫ fst _ _ =
        (((β_ _ _).hom ≫ (cY.hom.app d ⊗ₘ cV.hom.app d)) ≫ (F.map u ⊗ₘ W.map u)) ≫ fst _ _
      simpa using congrArg (snd _ _ ≫ ·) (cY.hom.naturality u)
    · change ((V.map ((indexEquivalence n).functor.map u) ⊗ₘ
            Y.map ((indexEquivalence n).functor.map u)) ≫ (β_ _ _).hom ≫
          (cY.hom.app d' ⊗ₘ cV.hom.app d')) ≫ snd _ _ =
        (((β_ _ _).hom ≫ (cY.hom.app d ⊗ₘ cV.hom.app d)) ≫ (F.map u ⊗ₘ W.map u)) ≫ snd _ _
      simpa using congrArg (fst _ _ ≫ ·) (cV.hom.naturality u)

end CobordismLow.Powers
