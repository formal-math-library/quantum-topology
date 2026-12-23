/-
Bifunctors on cochain complexes: composition, flip and associativity.
-/
import Canon.Lemmas.Algebra.Homology.BifunctorAssociatorNatural
import Canon.Lemmas.Algebra.Homology.MapTotal
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.TotalComplexShift
import Mathlib.CategoryTheory.Localization.Trifunctor

/-!
# Bifunctors on cochain complexes: composition, flip and associativity

The bifunctor on unbounded cochain complexes induced by a bifunctor commutes with additive
functors preserving direct sums, with flips, and carries associators to associators, naturally.

## Main definitions

* `CategoryTheory.Functor.map₂CochainComplexMapIso`, `map₂CochainComplexCompIso`
* `CategoryTheory.Functor.map₂CochainComplexFlipIso`, `map₂CochainComplexAssociator`
* `CategoryTheory.Localization.Lifting₂.compSquare`
-/

open CategoryTheory Limits HomologicalComplex ComplexShape

noncomputable section

namespace CategoryTheory.Localization

/-- A lifted bifunctor followed by a lifted functor is a lifted bifunctor. -/
@[instance_reducible]
def Lifting₂.compSquare {C₁ C₂ D₁ D₂ C D C' D' : Type*} [Category* C₁] [Category* C₂]
    [Category* D₁] [Category* D₂] [Category* C] [Category* D] [Category* C'] [Category* D']
    {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
    {L : C ⥤ D} {L' : C' ⥤ D'} {G : C ⥤ C'} {G' : D ⥤ D'} (e : L ⋙ G' ≅ G ⋙ L')
    (F : C₁ ⥤ C₂ ⥤ C) (F' : D₁ ⥤ D₂ ⥤ D)
    [Lifting₂ L₁ L₂ W₁ W₂ (F ⋙ (Functor.whiskeringRight _ _ _).obj L) F'] :
    Lifting₂ L₁ L₂ W₁ W₂
      ((F ⋙ (Functor.whiskeringRight _ _ _).obj G) ⋙ (Functor.whiskeringRight _ _ _).obj L')
      (F' ⋙ (Functor.whiskeringRight _ _ _).obj G') where
  iso := ((Functor.whiskeringRight C₁ _ _).obj
      ((Functor.whiskeringRight C₂ _ _).obj G')).mapIso
        (Lifting₂.iso L₁ L₂ W₁ W₂ (F ⋙ (Functor.whiskeringRight _ _ _).obj L) F') ≪≫
    Functor.isoWhiskerLeft F ((Functor.whiskeringRight _ _ _).mapIso e)

end CategoryTheory.Localization

namespace CategoryTheory.Functor

section

variable {C₁ C₂ D D' : Type*} [Category* C₁] [Category* C₂] [Category* D] [Category* D']
  [Preadditive C₁] [Preadditive C₂] [Preadditive D] [Preadditive D']
  [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ D' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

set_option backward.isDefEq.respectTransparency false in
/-- The total complexes of the bicomplexes of a bifunctor, functorially. -/
def map₂CochainComplexIsoTotal (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive] :
    F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
        (whiskeringRight _ _ _).obj (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ)) ≅
      F.map₂CochainComplex :=
  NatIso.ofComponents (fun K => NatIso.ofComponents (fun L => Iso.refl _)
    (fun g => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine HomologicalComplex.hom_ext _ _ fun n => mapBifunctor.hom_ext fun p q h => ?_
      simp [ιMapBifunctor]))
    (fun f => NatTrans.ext <| funext fun L => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine HomologicalComplex.hom_ext _ _ fun n => mapBifunctor.hom_ext fun p q h => ?_
      simp [ιMapBifunctor])

instance (F : C₁ ⥤ C₂ ⥤ D) [∀ X, (F.obj X).Additive] : F.flip.Additive where
  map_add {Y Y' g g'} := NatTrans.ext <| funext fun X => (F.obj X).map_add

instance (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] (Y : C₂) : (F.flip.obj Y).Additive where
  map_add {X X' f f'} :=
    congrArg (fun t : F.obj X ⟶ F.obj X' => t.app Y) (F.map_add (f := f) (g := f'))

instance (F : C₁ ⥤ C₂ ⥤ D) [∀ X, (F.obj X).Additive] (G : D ⥤ D') [G.Additive] (X : C₁) :
    ((F ⋙ (whiskeringRight _ _ _).obj G).obj X).Additive :=
  inferInstanceAs (F.obj X ⋙ G).Additive

variable {F F' : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]
  [F'.Additive] [∀ X, (F'.obj X).Additive]

/-- The map of bicomplexes of a natural transformation of bifunctors. -/
def mapBifunctorBicomplexMap (τ : F ⟶ F') (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ) :
    ((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L ⟶
      ((F'.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L :=
  HomologicalComplex₂.homMk (fun pq : ℤ × ℤ => (τ.app (K.X pq.1)).app (L.X pq.2))
    (fun _ _ _ _ => (NatTrans.naturality_app τ _ _).symm)
    (fun _ _ _ _ => ((τ.app _).naturality _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The map of total complexes of a natural transformation of bifunctors. -/
def map₂CochainComplexMap (τ : F ⟶ F') : F.map₂CochainComplex ⟶ F'.map₂CochainComplex where
  app K :=
    { app := fun L => HomologicalComplex₂.total.map (mapBifunctorBicomplexMap τ K L) (up ℤ)
      naturality := fun L L' g => HomologicalComplex.hom_ext _ _ fun n =>
        mapBifunctor.hom_ext fun p q h => by
          simp [mapBifunctorBicomplexMap, ιMapBifunctor] }
  naturality K K' f := NatTrans.ext <| funext fun L => HomologicalComplex.hom_ext _ _ fun n =>
    mapBifunctor.hom_ext fun p q h => by
      simp [mapBifunctorBicomplexMap, ιMapBifunctor]

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphic bifunctors induce isomorphic bifunctors on complexes. -/
def map₂CochainComplexMapIso (e : F ≅ F') :
    F.map₂CochainComplex ≅ F'.map₂CochainComplex where
  hom := map₂CochainComplexMap e.hom
  inv := map₂CochainComplexMap e.inv
  hom_inv_id := NatTrans.ext <| funext fun K => NatTrans.ext <| funext fun L =>
    HomologicalComplex.hom_ext _ _ fun n => mapBifunctor.hom_ext fun p q h => by
      simp [map₂CochainComplexMap, mapBifunctorBicomplexMap, ιMapBifunctor]
      exact (Category.comp_id _).symm
  inv_hom_id := NatTrans.ext <| funext fun K => NatTrans.ext <| funext fun L =>
    HomologicalComplex.hom_ext _ _ fun n => mapBifunctor.hom_ext fun p q h => by
      simp [map₂CochainComplexMap, mapBifunctorBicomplexMap, ιMapBifunctor]
      exact (Category.comp_id _).symm

variable (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]

section Comp

variable (G : D ⥤ D') [G.Additive] [∀ J : Type, PreservesColimitsOfShape (Discrete J) G]
  [(F ⋙ (whiskeringRight _ _ _).obj G).Additive]
  [∀ X, ((F ⋙ (whiskeringRight _ _ _).obj G).obj X).Additive]

omit [(F ⋙ (whiskeringRight _ _ _).obj G).Additive] in
set_option backward.isDefEq.respectTransparency false in
theorem map₂_mapTotalIso_naturality {K K' : CochainComplex C₁ ℤ} {L L' : CochainComplex C₂ ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    mapBifunctorMap f g (F ⋙ (whiskeringRight _ _ _).obj G) (up ℤ) ≫
        (HomologicalComplex₂.mapTotalIso G
          (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K').obj L')).hom =
      (HomologicalComplex₂.mapTotalIso G
          (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L)).hom ≫
        (G.mapHomologicalComplex (up ℤ)).map (mapBifunctorMap f g F (up ℤ)) := by
  refine Eq.trans ?_ (HomologicalComplex₂.totalMapComparison_naturality G _
    (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).map f).app L ≫
      ((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K').map g))
  refine congrArg (· ≫ _) ?_
  refine HomologicalComplex.hom_ext _ _ fun n => mapBifunctor.hom_ext fun p q h => ?_
  simp [ιMapBifunctor]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- An additive functor preserving direct sums commutes with total complexes of a bifunctor. -/
def map₂CochainComplexCompIso :
    (F ⋙ (whiskeringRight _ _ _).obj G).map₂CochainComplex ≅
      F.map₂CochainComplex ⋙ (whiskeringRight _ _ _).obj (G.mapHomologicalComplex (up ℤ)) :=
  NatIso.ofComponents (fun K => NatIso.ofComponents
    (fun L => HomologicalComplex₂.mapTotalIso G
      (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L))
    (fun g => map₂_mapTotalIso_naturality F G (𝟙 K) g))
    (fun f => NatTrans.ext <| funext fun L => map₂_mapTotalIso_naturality F G f (𝟙 L))

end Comp

variable [F.flip.Additive] [∀ Y, (F.flip.obj Y).Additive]

set_option backward.isDefEq.respectTransparency false in
/-- The bifunctor on complexes of a flip. -/
def map₂CochainComplexFlipIso : F.flip.map₂CochainComplex ≅ F.map₂CochainComplex.flip :=
  NatIso.ofComponents (fun L => NatIso.ofComponents
    (fun K => mapBifunctorFlipIso K L F (up ℤ))
    (fun {K K'} f => mapBifunctorFlipIso_hom_naturality f (𝟙 L) F (up ℤ)))
    (fun {L L'} g => NatTrans.ext <| funext fun K =>
      mapBifunctorFlipIso_hom_naturality (𝟙 K) g F (up ℤ))

end

section Associator

variable {C₁ C₂ C₁₂ C₂₃ C₃ C₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [Category* C₄] [Category* C₁₂] [Category* C₂₃]
  [Preadditive C₁] [Preadditive C₂] [Preadditive C₃]
  [Preadditive C₁₂] [Preadditive C₂₃] [Preadditive C₄]
  [∀ K : HomologicalComplex₂ C₁₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ C₂₃ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ C₄ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {F₁₂ : C₁ ⥤ C₂ ⥤ C₁₂} {G : C₁₂ ⥤ C₃ ⥤ C₄} {F : C₁ ⥤ C₂₃ ⥤ C₄} {G₂₃ : C₂ ⥤ C₃ ⥤ C₂₃}
  [F₁₂.Additive] [∀ X, (F₁₂.obj X).Additive] [G.Additive] [∀ X, (G.obj X).Additive]
  [G₂₃.Additive] [∀ X, (G₂₃.obj X).Additive] [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (J : Type) (X : C₃), PreservesColimitsOfShape (Discrete J) (G.flip.obj X)]
  [∀ (J : Type) (X : C₁), PreservesColimitsOfShape (Discrete J) (F.obj X)]

set_option backward.isDefEq.respectTransparency false in
/-- **An associator of bifunctors gives one of the bifunctors on complexes.** -/
def map₂CochainComplexAssociator (e : bifunctorComp₁₂ F₁₂ G ≅ bifunctorComp₂₃ F G₂₃) :
    bifunctorComp₁₂ F₁₂.map₂CochainComplex G.map₂CochainComplex ≅
      bifunctorComp₂₃ F.map₂CochainComplex G₂₃.map₂CochainComplex :=
  have h₁ : ∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ) (K₃ : CochainComplex C₃ ℤ),
      HasGoodTrifunctor₁₂Obj F₁₂ G K₁ K₂ K₃ (up ℤ) (up ℤ) := fun _ _ _ _ _ => inferInstance
  have h₂ : ∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ) (K₃ : CochainComplex C₃ ℤ),
      HasGoodTrifunctor₂₃Obj F G₂₃ K₁ K₂ K₃ (up ℤ) (up ℤ) (up ℤ) := fun _ _ _ _ _ => inferInstance
  NatIso.ofComponents (fun K₁ => NatIso.ofComponents (fun K₂ => NatIso.ofComponents
    (fun K₃ => mapBifunctorAssociator e K₁ K₂ K₃ (up ℤ) (up ℤ) (up ℤ))
    (fun {K₃ K₃'} h => by
      show mapBifunctorMap (𝟙 ((F₁₂.map₂CochainComplex.obj K₁).obj K₂)) h G (up ℤ) ≫ _ = _
      rw [← (F₁₂.map₂CochainComplex.obj K₁).map_id K₂]
      exact mapBifunctorAssociator_naturality e (𝟙 K₁) (𝟙 K₂) h (up ℤ) (up ℤ) (up ℤ)))
    (fun {K₂ K₂'} g => NatTrans.ext <| funext fun K₃ =>
      mapBifunctorAssociator_naturality e (𝟙 K₁) g (𝟙 K₃) (up ℤ) (up ℤ) (up ℤ)))
    (fun {K₁ K₁'} f => NatTrans.ext <| funext fun K₂ => NatTrans.ext <| funext fun K₃ => by
      show _ = _ ≫ mapBifunctorMap f (𝟙 ((G₂₃.map₂CochainComplex.obj K₂).obj K₃)) F (up ℤ)
      rw [← (G₂₃.map₂CochainComplex.obj K₂).map_id K₃]
      exact mapBifunctorAssociator_naturality e f (𝟙 K₂) (𝟙 K₃) (up ℤ) (up ℤ) (up ℤ))

end Associator

section Localized

variable {C₁ C₂ C₁₂ C₂₃ C₃ C₀ C₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [Category* C₄] [Category* C₀] [Category* C₁₂] [Category* C₂₃]
  [Preadditive C₁] [Preadditive C₂] [Preadditive C₃]
  [Preadditive C₁₂] [Preadditive C₂₃] [Preadditive C₀] [Preadditive C₄]
  [∀ K : HomologicalComplex₂ C₁₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ C₂₃ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ C₀ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ C₄ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {D₁ D₂ D₁₂ D₂₃ D₃ D₀ D₄ : Type*} [Category* D₁] [Category* D₂] [Category* D₃]
  [Category* D₄] [Category* D₀] [Category* D₁₂] [Category* D₂₃]
  {L₁ : CochainComplex C₁ ℤ ⥤ D₁} (W₁ : MorphismProperty (CochainComplex C₁ ℤ))
  {L₂ : CochainComplex C₂ ℤ ⥤ D₂} (W₂ : MorphismProperty (CochainComplex C₂ ℤ))
  [W₁.ContainsIdentities] [W₂.ContainsIdentities]
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  {L₀ : CochainComplex C₀ ℤ ⥤ D₀} {L₄ : CochainComplex C₄ ℤ ⥤ D₄}
  (R : C₀ ⥤ C₄) [R.Additive] [∀ J : Type, PreservesColimitsOfShape (Discrete J) R]
  {R' : D₀ ⥤ D₄} (sq : L₀ ⋙ R' ≅ R.mapHomologicalComplex (up ℤ) ⋙ L₄)

section

variable {L₃ : CochainComplex C₃ ℤ ⥤ D₃} (W₃ : MorphismProperty (CochainComplex C₃ ℤ))
  {L₁₂ : CochainComplex C₁₂ ℤ ⥤ D₁₂} (W₁₂ : MorphismProperty (CochainComplex C₁₂ ℤ))
  {L₂₃ : CochainComplex C₂₃ ℤ ⥤ D₂₃} (W₂₃ : MorphismProperty (CochainComplex C₂₃ ℤ))
  [W₃.ContainsIdentities] [L₃.IsLocalization W₃]
  {F₁₂ : C₁ ⥤ C₂ ⥤ C₁₂} {G : C₁₂ ⥤ C₃ ⥤ C₄} {F : C₁ ⥤ C₂₃ ⥤ C₀} {G₂₃ : C₂ ⥤ C₃ ⥤ C₂₃}
  [F₁₂.Additive] [∀ X, (F₁₂.obj X).Additive] [G.Additive] [∀ X, (G.obj X).Additive]
  [G₂₃.Additive] [∀ X, (G₂₃.obj X).Additive] [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (J : Type) (X : C₃), PreservesColimitsOfShape (Discrete J) (G.flip.obj X)]
  [∀ (J : Type) (X : C₁), PreservesColimitsOfShape (Discrete J) (F.obj X)]

/-- **An associator of bifunctors up to `R`, on localised categories of complexes.** -/
def map₂LocalizedAssociator
    (e : bifunctorComp₁₂ F₁₂ G ≅
      bifunctorComp₂₃ (F ⋙ (whiskeringRight _ _ _).obj R) G₂₃)
    (F₁₂' : D₁ ⥤ D₂ ⥤ D₁₂) (G' : D₁₂ ⥤ D₃ ⥤ D₄) (F' : D₁ ⥤ D₂₃ ⥤ D₀) (G₂₃' : D₂ ⥤ D₃ ⥤ D₂₃)
    [Localization.Lifting₂ L₁ L₂ W₁ W₂
      (F₁₂.map₂CochainComplex ⋙ (whiskeringRight _ _ _).obj L₁₂) F₁₂']
    [Localization.Lifting₂ L₁₂ L₃ W₁₂ W₃
      (G.map₂CochainComplex ⋙ (whiskeringRight _ _ _).obj L₄) G']
    [Localization.Lifting₂ L₁ L₂₃ W₁ W₂₃
      (F.map₂CochainComplex ⋙ (whiskeringRight _ _ _).obj L₀) F']
    [Localization.Lifting₂ L₂ L₃ W₂ W₃
      (G₂₃.map₂CochainComplex ⋙ (whiskeringRight _ _ _).obj L₂₃) G₂₃'] :
    bifunctorComp₁₂ F₁₂' G' ≅
      bifunctorComp₂₃ (F' ⋙ (whiskeringRight _ _ _).obj R') G₂₃' :=
  have : ∀ (J : Type) (X : C₁), PreservesColimitsOfShape (Discrete J)
      ((F ⋙ (whiskeringRight _ _ _).obj R).obj X) := fun J X =>
    inferInstanceAs (PreservesColimitsOfShape (Discrete J) (F.obj X ⋙ R))
  letI := Localization.Lifting₂.compSquare (L₁ := L₁) (L₂ := L₂₃) W₁ W₂₃ sq
    F.map₂CochainComplex F'
  Localization.associator L₁ L₂ L₃ L₁₂ L₂₃ L₄ W₁ W₂ W₃ W₁₂ W₂₃
    (map₂CochainComplexAssociator e ≪≫
      (bifunctorComp₂₃Functor.mapIso (map₂CochainComplexCompIso F R)).app _) _ _ _ _

end

/-- **A symmetry of bifunctors up to `R`, on localised categories of complexes.** -/
def map₂LocalizedSwap {F : C₁ ⥤ C₂ ⥤ C₄} {F₀ : C₂ ⥤ C₁ ⥤ C₀}
    [F.Additive] [∀ X, (F.obj X).Additive] [F₀.Additive] [∀ X, (F₀.obj X).Additive]
    (e : F ≅ F₀.flip ⋙ (whiskeringRight _ _ _).obj R)
    (F' : D₁ ⥤ D₂ ⥤ D₄) (F₀' : D₂ ⥤ D₁ ⥤ D₀)
    [Localization.Lifting₂ L₁ L₂ W₁ W₂
      (F.map₂CochainComplex ⋙ (whiskeringRight _ _ _).obj L₄) F']
    [Localization.Lifting₂ L₂ L₁ W₂ W₁
      (F₀.map₂CochainComplex ⋙ (whiskeringRight _ _ _).obj L₀) F₀'] :
    F' ≅ F₀'.flip ⋙ (whiskeringRight _ _ _).obj R' :=
  letI : Localization.Lifting₂ L₁ L₂ W₁ W₂
      (F₀.map₂CochainComplex.flip ⋙ (whiskeringRight _ _ _).obj L₀) F₀'.flip :=
    inferInstanceAs (Localization.Lifting₂ L₁ L₂ W₁ W₂
      (F₀.map₂CochainComplex ⋙ (whiskeringRight _ _ _).obj L₀).flip F₀'.flip)
  letI := Localization.Lifting₂.compSquare (L₁ := L₁) (L₂ := L₂) W₁ W₂ sq
    F₀.map₂CochainComplex.flip F₀'.flip
  Localization.lift₂NatIso L₁ L₂ W₁ W₂
    (F.map₂CochainComplex ⋙ (whiskeringRight _ _ _).obj L₄)
    ((F₀.map₂CochainComplex.flip ⋙ (whiskeringRight _ _ _).obj
      (R.mapHomologicalComplex (up ℤ))) ⋙ (whiskeringRight _ _ _).obj L₄) _ _
    (isoWhiskerRight (map₂CochainComplexMapIso e ≪≫ map₂CochainComplexCompIso F₀.flip R ≪≫
      isoWhiskerRight (map₂CochainComplexFlipIso F₀) _) _)

end Localized

end CategoryTheory.Functor

end
