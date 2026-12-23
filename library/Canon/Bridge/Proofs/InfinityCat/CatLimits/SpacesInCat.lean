import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.CoherentQuasiHorn
import Canon.Lemmas.InfinityCat.Stable.FullInclusion

/-!
# Spaces among infinity-categories

A Kan complex is an infinity-category whose mapping spaces to another one consist of all maps.  So
the infinity-category of spaces is the full part of the infinity-category of infinity-categories
on the Kan complexes, and the elements of a diagram of spaces are its elements as a diagram of
infinity-categories (Lurie, *Higher topos theory*, Section 3.3.2).

## Main definitions and results

* `InfinityCat.kanToCat`, `InfinityCat.spacesToCat`: the inclusion.
* `InfinityCat.isFullInclusion_spacesToCat`.
* `InfinityCat.spaceElementsIso`: the identification of elements.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet

namespace InfinityCat

/-- All simplices of the simplicial set of maps between Kan complexes lie in its core. -/
theorem range_id_le_core_sHom (X Y : SSet.{u}) [KanComplex Y] :
    Subcomplex.range (𝟙 (sHom X Y)) ≤ core (sHom X Y) := by
  have : KanComplex (sHom X Y) := inferInstanceAs (KanComplex ((ihom X).obj Y))
  intro m s _ f
  exact (isInvertibleEdge_iff_isEquivalenceEdge _).2
    (nonempty_invStruct_of_kanComplex (Edge.mk' ((sHom X Y).map f.op s)))

/-- The inclusion of Kan complexes in infinity-categories, as a simplicial functor. -/
noncomputable def kanToCat :
    EnrichedFunctor SSet.{u} (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u}))
      CatObj.{u} where
  obj X := ⟨X.obj, have : KanComplex X.obj := X.property; inferInstance⟩
  map X Y := have : KanComplex Y.obj := Y.property
    Subcomplex.lift (𝟙 (sHom X.obj Y.obj)) (range_id_le_core_sHom X.obj Y.obj)
  map_id X := by
    apply (SSet.unitHomEquiv _).injective
    refine Eq.trans (Subtype.ext ?_) (Equiv.apply_symm_apply _ _).symm
    exact congrArg (SSet.unitHomEquiv _) (eHomEquiv_id SSet.{u} X.obj).symm
  map_comp X Y Z := rfl

/-- The inclusion of the infinity-category of spaces in that of infinity-categories. -/
noncomputable def spacesToCat : SSet.infinityCategoryOfSpaces.{u} ⟶ CatInfty.{u} :=
  CoherentNerve.mapOfEnriched kanToCat

/-- The infinity-category of infinity-categories is a quasicategory. -/
theorem quasicategory_catInfty : Quasicategory CatInfty.{u} := by
  have : ∀ X Y : CatObj.{u}, KanComplex (sHom X Y) := fun X Y =>
    have : Quasicategory (sHom X.carrier Y.carrier) :=
      inferInstanceAs (Quasicategory ((ihom X.carrier).obj Y.carrier))
    kanComplex_core (sHom X.carrier Y.carrier)
  exact CoherentNerve.quasicategory_simplicialNerve

/-- A simplicial functor to infinity-categories all of whose values are Kan complexes, as one to
Kan complexes. -/
noncomputable def liftKan {J : Type u} [LinearOrder J]
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatObj.{u})
    (h : ∀ j, KanComplex (S.obj j).carrier) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J)
      (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})) where
  obj j := ⟨(S.obj j).carrier, h j⟩
  map i j := S.map i j ≫ (CatObj.mappingSpace (S.obj i) (S.obj j)).ι
  map_id j := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (S.map_id j)).trans (by
    apply (SSet.unitHomEquiv _).injective
    rfl))
  map_comp i j k :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (S.map_comp i j k)).trans rfl)

/-- The infinity-category of spaces is the full part of the infinity-category of
infinity-categories on the Kan complexes. -/
theorem isFullInclusion_spacesToCat : IsFullInclusion spacesToCat.{u} := by
  have hinj : ∀ m, Function.Injective (spacesToCat.{u}.app m) := fun m S S' h => by
    have hS : ∀ (T : EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (m.unop.len + 1)))) CatObj.{u}) (hT),
        T = spacesToCat.app m S → liftKan T hT = S := by
      rintro _ _ rfl
      rfl
    exact (hS _ (fun j => (S.obj j).property) rfl).symm.trans
      (by
        have key : ∀ (T T' : EnrichedFunctor SSet.{u}
          (SimplicialThickening (ULift.{u} (Fin (m.unop.len + 1)))) CatObj.{u}) hT hT',
          T = T' → liftKan T hT = liftKan T' hT' := by rintro _ _ _ _ rfl; rfl
        exact key _ (spacesToCat.app m S') _ (fun j => (S'.obj j).property) h)
  refine ⟨?_, fun {T} f hf => ?_⟩
  · have : ∀ m, Mono (spacesToCat.{u}.app m) := fun m => (mono_iff_injective _).2 (hinj m)
    exact NatTrans.mono_of_mono_app _
  · have hkan : ∀ (m : SimplexCategoryᵒᵖ) (t : T.obj m) j,
        KanComplex (((f.app m t : EnrichedFunctor SSet.{u}
          (SimplicialThickening (ULift.{u} (Fin (m.unop.len + 1))))
            CatObj.{u}).obj j)).carrier := by
      intro m t j
      obtain ⟨s, hs⟩ := hf (T.map (SimplexCategory.const ⦋0⦌ m.unop j.as.down).op t)
      have h := congrArg (fun x : CatInfty.{u} _⦋0⦌ => (CatInfty.obj x).obj)
        (hs.trans (NatTrans.naturality_apply f _ t))
      exact Eq.subst (motive := KanComplex) h
        ((s : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
          (ObjectProperty.FullSubcategory
            (KanComplex : ObjectProperty SSet.{u}))).obj ⟨⟨0⟩⟩).property
    have hlift : ∀ m (t : T.obj m), spacesToCat.{u}.app m (liftKan _ (hkan m t)) = f.app m t :=
      fun _ _ => rfl
    refine ⟨{ app := fun m => ↾fun t => liftKan _ (hkan m t), naturality := fun m m' θ => ?_ },
      NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ (hlift m))⟩
    refine ConcreteCategory.hom_ext _ _ fun t => hinj m' ?_
    refine (hlift m' (T.map θ t)).trans ((NatTrans.naturality_apply f θ t).trans ?_)
    exact (congrArg _ (hlift m t).symm).trans (NatTrans.naturality_apply spacesToCat θ _).symm

/-- A map of Kan complexes is the functor that its image is. -/
theorem underlying_comp_kanToCat
    {X Y : ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})}
    (w : 𝟙_ SSet.{u} ⟶ sHom X Y) :
    (eHomEquiv SSet.{u}).symm (w ≫ kanToCat.map X Y) = ((eHomEquiv SSet.{u}).symm w).hom := by
  obtain ⟨f, rfl⟩ := (eHomEquiv SSet.{u}).surjective w
  rw [Equiv.symm_apply_apply]
  apply (eHomEquiv SSet.{u} (C := CatObj.{u}) (X := kanToCat.obj X) (Y := kanToCat.obj Y)).injective
  refine (Equiv.apply_symm_apply _ _).trans ?_
  apply (SSet.unitHomEquiv _).injective
  exact Eq.trans (Subtype.ext rfl) (Equiv.apply_symm_apply _ _).symm

/-- The functor that the image of an edge of spaces is, is its map of spaces. -/
theorem functor_map_spacesToCat {x y : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} (e : Edge x y) :
    (CatInfty.functor (e.map spacesToCat)).hom = Spaces.map e := by
  obtain ⟨s, rfl, rfl⟩ := e
  refine Eq.trans (b := (CatInfty.mapOf (spacesToCat.app _ s)).hom) ?_
    (Eq.trans (b := Spaces.mapOf s) ?_ ?_)
  · exact congrArg InducedCategory.Hom.hom ((Category.id_comp _).trans (Category.comp_id _))
  · let σ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
        (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})) := s
    exact underlying_comp_kanToCat (X := σ.obj ⟨⟨0⟩⟩) (Y := σ.obj ⟨⟨1⟩⟩)
      (eHomEquiv SSet.{u} (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩
        (Fin.zero_le (1 : Fin 2))) ≫ σ.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {K : SSet.{u}}
  (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ SSet.infinityCategoryOfSpaces.{u})

/-- The elements of a diagram of spaces are its elements as a diagram of infinity-categories. -/
noncomputable def spaceElementsIso : spaceElements p ≅ catElements (p ≫ spacesToCat) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {d d'} g => by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine elements.Simplex.ext CatObj.forget (p ≫ spacesToCat) rfl ?_
    refine (eqRec_heq _ _).trans (HEq.symm ?_)
    unfold catElements elements
    exact eqRec_heq _ _

/-- The identification of elements lies over the base. -/
theorem spaceElementsIso_hom_proj :
    (spaceElementsIso p).hom ≫ catElements.proj (p ≫ spacesToCat) = spaceElements.proj p :=
  rfl

/-- The identification of elements carries the values to the values. -/
theorem inclusion_spaceElementsIso_hom (k : K _⦋0⦌) :
    spaceElements.inclusion p k ≫ (spaceElementsIso p).hom =
      catElements.inclusion (p ≫ spacesToCat) k := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine elements.Simplex.ext CatObj.forget (p ≫ spacesToCat) rfl ?_
  refine (eqRec_heq _ _).trans (HEq.symm ?_)
  exact eqRec_heq _ _

end InfinityCat
