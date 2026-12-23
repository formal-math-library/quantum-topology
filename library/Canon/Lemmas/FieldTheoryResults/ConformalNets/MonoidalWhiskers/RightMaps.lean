/-
The right whisker on morphisms of composable pairs.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalVacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Whiskers

/-!
# The right whisker on composable pairs

A sector and a defect whose white net is the black net of the sector have a whisker, and so do
morphisms of the two that agree on that net: it lies over the composites of the two pairs of
morphisms of defects and its operator is the horizontal fusion with the map of vacuum sectors. It
is the only such morphism, so whiskering preserves identities and composites.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.whiskerRightObj`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerRightMap`: the whisker.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.whiskerRightMap_eq`: it is the only morphism with its
  properties.
* `FieldTheoryResults.ConformalNets.Operations.whiskerRightMap_id`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerRightMap_comp`: it is functorial.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

section Cast

variable {Y Y' Y'' : DefectObj} {P P' P'' : FiniteNet}

/-- A defect seen from an equal net, an object of the category of defects. -/
abbrev castObj (e : P = Y.src) : DefectObj :=
  ⟨P, Y.tgt, castSrc e⟩

/-- A morphism of defects seen from equal nets. -/
def castHom (e : P = Y.src) (e' : P' = Y'.src) (φ : P ⟶ P') (g : Y ⟶ Y')
    (w : φ ≫ eqToHom e' = eqToHom e ≫ g.src) : castObj e ⟶ castObj e' :=
  ⟨φ, g.tgt, castSrcIso e e' φ g w⟩

/-- Seeing an identity from equal nets gives the identity. -/
theorem castHom_id (e : P = Y.src)
    (w : 𝟙 P ≫ eqToHom e = eqToHom e ≫ DefectObj.srcFunctor.map (𝟙 Y)) :
    castHom e e (𝟙 P) (𝟙 Y) w = 𝟙 (castObj e) := by
  subst e
  rfl

/-- Seeing morphisms from equal nets respects composition. -/
theorem castHom_comp (e : P = Y.src) (e' : P' = Y'.src) (e'' : P'' = Y''.src) (φ : P ⟶ P')
    (φ' : P' ⟶ P'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') (w : φ ≫ eqToHom e' = eqToHom e ≫ g.src)
    (w' : φ' ≫ eqToHom e'' = eqToHom e' ≫ g'.src)
    (w'' : (φ ≫ φ') ≫ eqToHom e'' = eqToHom e ≫ (g ≫ g').src) :
    castHom e e'' (φ ≫ φ') (g ≫ g') w'' = castHom e e' φ g w ≫ castHom e' e'' φ' g' w' := by
  subst e e' e''
  rfl

end Cast

namespace Operations

variable (O : Operations) {H H' H'' : SectorObj} {Y Y' Y'' : DefectObj}

/-- The white net of the map of vacuum sectors of a morphism seen from equal nets. -/
theorem src_vacuumFunctor_castHom {P P' : FiniteNet} (e : P = Y.src) (e' : P' = Y'.src)
    (φ : P ⟶ P') (g : Y ⟶ Y') (w : φ ≫ eqToHom e' = eqToHom e ≫ g.src) :
    SectorHom.src (O.vacuumFunctor.map (castHom e e' φ g w)) = φ :=
  congrArg DefectHom.src (O.upper_vacuumFunctor_map (castHom e e' φ g w))

/-- The whisker of a sector with a defect on its black side. -/
def whiskerRightObj (H : SectorObj) (Y : DefectObj) (e : H.tgt = Y.src) : SectorObj :=
  ⟨H.src, Y.tgt, O.comp H.upper (castSrc e), O.comp H.lower (castSrc e),
    O.whiskerRight H.sector (castSrc e)⟩

/-- An operator between whiskers is the horizontal fusion with a map of vacuum sectors. -/
abbrev IsRightWhiskerValue (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src) (f : H ⟶ H') (g : Y ⟶ Y')
    (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src)
    (T : (O.whiskerRightObj H Y e).sector.sector.space →L[ℂ]
      (O.whiskerRightObj H' Y' e').sector.sector.space) : Prop :=
  IsHorizontalValue (O.rightFusion H.sector (castSrc e)) (O.rightFusion H'.sector (castSrc e')) f
    (O.vacuumFunctor.map (castHom e e' f.tgt g w)) T

/-- Morphisms that agree on the middle net induce a morphism of whiskers. -/
theorem exists_whiskerRightMap (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src) (f : H ⟶ H')
    (g : Y ⟶ Y') (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src) :
    ∃ k : O.whiskerRightObj H Y e ⟶ O.whiskerRightObj H' Y' e',
      upperFunctor.map k = O.compMap (X := upperFunctor.obj H) (X' := upperFunctor.obj H') e e'
          (upperFunctor.map f) g w ∧
        lowerFunctor.map k = O.compMap (X := lowerFunctor.obj H) (X' := lowerFunctor.obj H') e e'
          (lowerFunctor.map f) g w ∧
        O.IsRightWhiskerValue e e' f g w k.toCLM := by
  obtain ⟨k, hs, ht, hu, hl, hk⟩ := O.exists_whiskerRightHom (H := H.sector) (H' := H'.sector) f
    (castHom e e' f.tgt g w) rfl
    (O.compMap (X := upperFunctor.obj H) (X' := upperFunctor.obj H') e e'
      (upperFunctor.map f) g w).iso
    (O.compMap (X := lowerFunctor.obj H) (X' := lowerFunctor.obj H') e e'
      (lowerFunctor.map f) g w).iso
    (O.isFusedIso_compMap (X := upperFunctor.obj H) (X' := upperFunctor.obj H') e e' _ g w)
    (O.isFusedIso_compMap (X := lowerFunctor.obj H) (X' := lowerFunctor.obj H') e e' _ g w)
  exact ⟨k, DefectHom.ext hs ht hu, DefectHom.ext hs ht hl, hk⟩

/-- The whisker of two morphisms that agree on the middle net. -/
def whiskerRightMap (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src) (f : H ⟶ H') (g : Y ⟶ Y')
    (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src) :
    O.whiskerRightObj H Y e ⟶ O.whiskerRightObj H' Y' e' :=
  (O.exists_whiskerRightMap e e' f g w).choose

/-- Its upper defect is the composite of the two. -/
theorem upper_whiskerRightMap (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src) (f : H ⟶ H')
    (g : Y ⟶ Y') (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src) :
    upperFunctor.map (O.whiskerRightMap e e' f g w) =
      O.compMap (X := upperFunctor.obj H) (X' := upperFunctor.obj H') e e'
        (upperFunctor.map f) g w :=
  (O.exists_whiskerRightMap e e' f g w).choose_spec.1

/-- Its lower defect is the composite of the two. -/
theorem lower_whiskerRightMap (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src) (f : H ⟶ H')
    (g : Y ⟶ Y') (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src) :
    lowerFunctor.map (O.whiskerRightMap e e' f g w) =
      O.compMap (X := lowerFunctor.obj H) (X' := lowerFunctor.obj H') e e'
        (lowerFunctor.map f) g w :=
  (O.exists_whiskerRightMap e e' f g w).choose_spec.2.1

/-- Its operator is the horizontal fusion with the map of vacuum sectors. -/
theorem isRightWhiskerValue_whiskerRightMap (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src)
    (f : H ⟶ H') (g : Y ⟶ Y') (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src) :
    O.IsRightWhiskerValue e e' f g w (O.whiskerRightMap e e' f g w).toCLM :=
  (O.exists_whiskerRightMap e e' f g w).choose_spec.2.2

/-- **The whisker is the only morphism with its properties.** -/
theorem whiskerRightMap_eq (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src) (f : H ⟶ H') (g : Y ⟶ Y')
    (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src)
    {k : O.whiskerRightObj H Y e ⟶ O.whiskerRightObj H' Y' e'}
    (hu : upperFunctor.map k = O.compMap (X := upperFunctor.obj H) (X' := upperFunctor.obj H')
      e e' (upperFunctor.map f) g w)
    (hl : lowerFunctor.map k = O.compMap (X := lowerFunctor.obj H) (X' := lowerFunctor.obj H')
      e e' (lowerFunctor.map f) g w)
    (hk : O.IsRightWhiskerValue e e' f g w k.toCLM) : O.whiskerRightMap e e' f g w = k := by
  refine SectorObj.hom_ext ((O.upper_whiskerRightMap e e' f g w).trans hu.symm)
    ((O.lower_whiskerRightMap e e' f g w).trans hl.symm) ?_
  exact IsConnesFusionMap.unique (X := H.sector.sector.firstBimodule)
    (X' := H'.sector.sector.firstBimodule) (O.isRightWhiskerValue_whiskerRightMap e e' f g w) hk

/-- **Whiskering preserves identities.** -/
theorem whiskerRightMap_id (e : H.tgt = Y.src)
    (w : SectorHom.tgt (𝟙 H) ≫ eqToHom e = eqToHom e ≫ DefectObj.srcFunctor.map (𝟙 Y)) :
    O.whiskerRightMap e e (𝟙 H) (𝟙 Y) w = 𝟙 _ := by
  refine O.whiskerRightMap_eq e e (𝟙 H) (𝟙 Y) w ?_ ?_ ?_
  · exact (O.compMap_id (X := upperFunctor.obj H) e w).symm
  · exact (O.compMap_id (X := lowerFunctor.obj H) e w).symm
  · have hv : O.vacuumFunctor.map (castHom e e (SectorHom.tgt (𝟙 H)) (𝟙 Y) w) =
        𝟙 (O.vacuumFunctor.obj (castObj e)) :=
      (congrArg O.vacuumFunctor.map (castHom_id e w)).trans (CategoryTheory.Functor.map_id _ _)
    exact (congrArg (fun v => IsHorizontalValue (O.rightFusion H.sector (castSrc e))
      (O.rightFusion H.sector (castSrc e)) (SectorHom.id H) v (ContinuousLinearMap.id ℂ _)) hv).mpr
      (isHorizontalValue_id _)

/-- **Whiskering preserves composites.** -/
theorem whiskerRightMap_comp (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src) (e'' : H''.tgt = Y''.src)
    (f : H ⟶ H') (g : Y ⟶ Y') (f' : H' ⟶ H'') (g' : Y' ⟶ Y'')
    (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src)
    (w' : f'.tgt ≫ eqToHom e'' = eqToHom e' ≫ g'.src)
    (w'' : (f ≫ f').tgt ≫ eqToHom e'' = eqToHom e ≫ (g ≫ g').src) :
    O.whiskerRightMap e e'' (f ≫ f') (g ≫ g') w'' =
      O.whiskerRightMap e e' f g w ≫ O.whiskerRightMap e' e'' f' g' w' := by
  refine O.whiskerRightMap_eq e e'' (f ≫ f') (g ≫ g') w'' ?_ ?_ ?_
  · exact ((upperFunctor.map_comp _ _).trans (congrArg₂ (fun a b => a ≫ b)
      (O.upper_whiskerRightMap e e' f g w) (O.upper_whiskerRightMap e' e'' f' g' w'))).trans
      (O.compMap_comp (X := upperFunctor.obj H) (X' := upperFunctor.obj H')
        (X'' := upperFunctor.obj H'') e e' e'' (upperFunctor.map f) g (upperFunctor.map f') g'
        w w' w'').symm
  · exact ((lowerFunctor.map_comp _ _).trans (congrArg₂ (fun a b => a ≫ b)
      (O.lower_whiskerRightMap e e' f g w) (O.lower_whiskerRightMap e' e'' f' g' w'))).trans
      (O.compMap_comp (X := lowerFunctor.obj H) (X' := lowerFunctor.obj H')
        (X'' := lowerFunctor.obj H'') e e' e'' (lowerFunctor.map f) g (lowerFunctor.map f') g'
        w w' w'').symm
  · have hv : O.vacuumFunctor.map (castHom e e'' (f ≫ f').tgt (g ≫ g') w'') =
        (O.vacuumFunctor.map (castHom e e' f.tgt g w)).comp
          (O.vacuumFunctor.map (castHom e' e'' f'.tgt g' w')) :=
      (congrArg O.vacuumFunctor.map (castHom_comp e e' e'' f.tgt f'.tgt g g' w w' w'')).trans
        (CategoryTheory.Functor.map_comp _ _ _)
    exact (congrArg (fun v => IsHorizontalValue (O.rightFusion H.sector (castSrc e))
      (O.rightFusion H''.sector (castSrc e'')) (f.comp f') v _) hv).mpr
      (isHorizontalValue_comp
        (O.isRightWhiskerValue_whiskerRightMap e e' f g w)
        (O.isRightWhiskerValue_whiskerRightMap e' e'' f' g' w'))

end Operations

end FieldTheoryResults.ConformalNets
