import Canon.Bridge.Proofs.InfinityCat.ClassifyingFibrant.OneIndex
import Canon.HigherFusion.GappedBoundary.Proofs.QuasicategoryColimits.MapsOut
import Canon.Lemmas.InfinityCat.MultilinearCurrying

/-!
# Functors of infinity-categories as coherent maps

The core of the functors from a simplicial set `L` to an infinity-category `C` is equivalent to the
space of homotopy coherent maps from `L`, with discrete levels, to the complete Segal space of `C`.

## Main results

* `HigherFusion.QuasicategoryDiagrams.isWeakEquivalence_coherentMaps`
* `HigherFusion.QuasicategoryDiagrams.isIso_cellProduct`: the product of `L` with a walking cell is
  the product of `L` with a simplex.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat
  HigherFusion InfinityCat AdditionalLemmas.InfinityTwo

namespace HigherFusion.QuasicategoryDiagrams

variable {C K L : SSet.{0}}

/-- Restriction of compatible families is restriction of maps. -/
theorem shapeToMaps_precomp (i : K ⟶ L) (H : SimplicialObject SSet.{0}) :
    shapeToMaps L H ≫ Canon.mapSpace.precomp (discreteSpace.map i) _ =
      shapeSpace.res i H ≫ shapeToMaps K H := by
  refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun s =>
    NatTrans.ext (funext fun l => ?_)
  ext r ⟨x, t⟩
  rfl

/-- The maps from `L` to `C`, as maps to the complete Segal space of `C`. -/
noncomputable def spaceMaps (C L : SSet.{0}) : (core ((ihom L).obj C) : SSet.{0}) ⟶
    Canon.mapSpace (discreteSpace.obj L) (classifyingSegalSpace.obj C) :=
  toShapeSpace (mapCores C) L ≫ shapeToMaps L (classifyingDiagram C)

/-- The core of the functors is the space of maps to the complete Segal space. -/
instance isIso_spaceMaps [SSet.Quasicategory C] (L : SSet.{0}) : IsIso (spaceMaps C L) := by
  have h := isIso_toShapeSpace_mapCores (C := C) L
  have h' := isIso_shapeToMaps L (classifyingDiagram C)
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h h'

/-- Restriction along a map of simplicial sets. -/
theorem spaceMaps_precomp (i : K ⟶ L) :
    spaceMaps C L ≫ Canon.mapSpace.precomp (discreteSpace.map i) _ =
      coreMap ((MonoidalClosed.pre i).app C) ≫ spaceMaps C K := by
  have h' := toShapeSpace_res (D := mapCores C) i
  have h := shapeToMaps_precomp i (classifyingDiagram C)
  refine (Category.assoc _ _ _).trans ((congrArg (toShapeSpace (mapCores C) L ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ shapeToMaps K (classifyingDiagram C))
    h').trans (Category.assoc _ _ _))

/-- The maps from `L` to `C`, as coherent maps to the complete Segal space of `C`. -/
noncomputable def coherentMaps (C L : SSet.{0}) : (core ((ihom L).obj C) : SSet.{0}) ⟶
    coherentNat (discreteSpace.obj L) (classifyingSegalSpace.obj C) :=
  spaceMaps C L ≫ CobordismLurie.FunctorCategory.mapsToCoherent _ _

/-- The classifying diagram is injectively fibrant, so the coherent maps to it are the maps. -/
theorem isWeakEquivalence_coherentMaps [SSet.Quasicategory C] (L : SSet.{0}) :
    IsWeakEquivalence (coherentMaps C L) :=
  (isWeakEquivalence_of_isIso (spaceMaps C L)).comp ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (CobordismLurie.FunctorCategory.isWeakEquivalence_mapsToCoherent (discreteSpace.obj L)
      (isInjectivelyFibrant_classifyingDiagram_oneIndex (S := C))))

/-- The coherent map of a restriction is the restriction of the coherent map. -/
theorem coherentMaps_precomp (i : K ⟶ L) :
    coherentMaps C L ≫ coherentNat.precomp (discreteSpace.map i) _ =
      coreMap ((MonoidalClosed.pre i).app C) ≫ coherentMaps C K := by
  rw [coherentMaps, coherentMaps, Category.assoc,
    FurtherTheorems.TangleHypothesis.mapsToCoherent_comp_precomp, ← Category.assoc, spaceMaps_precomp,
    Category.assoc]

/-- The simplex of a cell of the walking cell with one index. -/
def cellSimplex {l k : Fin 1 → SimplexCategory} (c : Quot (NUpleSimplicialSpace.CellRel (l := l)
    (k := k))) : (SSet.stdSimplex.{0}.obj (k 0)).obj (op (l 0)) :=
  SSet.stdSimplex.objEquiv.symm (Quot.lift (fun f : l ⟶ k => f 0)
    (by rintro f g ⟨i, hi, -⟩; exact hi 0 (Subsingleton.elim (α := Fin 1) 0 i).le) c)

/-- The product of a shape with the walking cell of multi-index `k` is the shape of its product with
the simplex. -/
def cellProduct (L : SSet.{0}) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    discreteSpace.obj L ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj k.unop) ⟶
      discreteSpace.obj (SSet.stdSimplex.obj (k.unop 0) ⊗ L) where
  app l :=
    { app := fun r => ↾fun p => (cellSimplex p.2.down, p.1)
      naturality := fun r r' θ => rfl }
  naturality l l' f := by
    refine SSet.hom_ext fun r => ?_
    ext ⟨x, ⟨⟨c⟩⟩⟩
    rfl

/-- The cells of a shape times the walking cell are pairs of a simplex of the shape and one of the
standard simplex. -/
instance isIso_cellProduct (L : SSet.{0}) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsIso (cellProduct L k) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun l => (NatTrans.isIso_iff_isIso_app _).2 fun r =>
    (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · rintro ⟨x, ⟨⟨f⟩⟩⟩ ⟨x', ⟨⟨f'⟩⟩⟩ h
    have h₁ : f 0 = f' 0 := SSet.stdSimplex.objEquiv.symm.injective (Prod.ext_iff.1 h).1
    have h₂ : f = f' := funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact h₁
    exact Prod.ext (Prod.ext_iff.1 h).2 (congrArg (fun g => ULift.up (Quot.mk _ g)) h₂)
  · rintro ⟨t, x⟩
    refine ⟨(x, ⟨Quot.mk _ fun i => eqToHom (congrArg l.unop (Subsingleton.elim i 0)) ≫
      SSet.stdSimplex.objEquiv t ≫ eqToHom (congrArg k.unop (Subsingleton.elim 0 i))⟩), ?_⟩
    exact Prod.ext ((congrArg SSet.stdSimplex.objEquiv.symm ((Category.id_comp _).trans
      (Category.comp_id _))).trans (Equiv.symm_apply_apply _ _)) rfl

/-- Uncurrying is natural in the first variable. -/
theorem pre_comp_uncurryFunctors {A B : SSet.{0}} (s : A ⟶ B) (L C : SSet.{0}) :
    (MonoidalClosed.pre s).app ((ihom L).obj C) ≫ uncurryFunctors A L C =
      uncurryFunctors B L C ≫ (MonoidalClosed.pre (s ▷ L)).app C := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [uncurry_comp_uncurryFunctors, MonoidalClosed.uncurry_pre_app,
    ← Category.id_comp (uncurryFunctors B L C), uncurry_comp_uncurryFunctors]
  ext m ⟨⟨a, l⟩, g⟩
  rfl

/-- Uncurrying is natural in the second variable. -/
theorem map_comp_uncurryFunctors (A : SSet.{0}) (i : K ⟶ L) (C : SSet.{0}) :
    (ihom A).map ((MonoidalClosed.pre i).app C) ≫ uncurryFunctors A K C =
      uncurryFunctors A L C ≫ (MonoidalClosed.pre (A ◁ i)).app C := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [uncurry_comp_uncurryFunctors, MonoidalClosed.uncurry_pre_app,
    ← Category.id_comp (uncurryFunctors A L C), uncurry_comp_uncurryFunctors]
  ext m ⟨⟨a, l⟩, g⟩
  rfl

end HigherFusion.QuasicategoryDiagrams
