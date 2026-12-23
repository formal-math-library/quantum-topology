/-
The left whisker on morphisms of composable pairs.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.CastSectors

/-!
# The left whisker on composable pairs

A defect and a sector whose white net is the black net of the defect have a whisker, and so do
morphisms of the two that agree on that net: it lies over the composites of the two pairs of
morphisms of defects and its operator is the horizontal fusion of the map of vacuum sectors with
the morphism of sectors. It is the only such morphism, so whiskering preserves identities and
composites.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.whiskerLeftObj`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerLeftMap`: the whisker.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.whiskerLeftMap_eq`: it is the only morphism with its
  properties.
* `FieldTheoryResults.ConformalNets.Operations.whiskerLeftMap_id`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerLeftMap_comp`: it is functorial.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

/-- The white net of a morphism seen from equal nets. -/
theorem src_castSectorHom {H H' : SectorObj} {P P' : FiniteNet} (e : P = H.src) (e' : P' = H'.src)
    (φ : P ⟶ P') (f : H ⟶ H') (w : φ ≫ eqToHom e' = eqToHom e ≫ f.src) :
    SectorHom.src (castSectorHom e e' φ f w) = φ :=
  congrArg DefectHom.src (upper_castSectorHom e e' φ f w)

namespace Operations

variable (O : Operations) {Y Y' Y'' : DefectObj} {H H' H'' : SectorObj}

/-- The black net of a map of vacuum sectors. -/
theorem tgt_vacuumFunctor_map (g : Y ⟶ Y') :
    SectorHom.tgt (O.vacuumFunctor.map g) = g.tgt :=
  congrArg DefectHom.tgt (O.upper_vacuumFunctor_map g)

/-- The whisker of a defect with a sector on its black side. -/
def whiskerLeftObj (Y : DefectObj) (H : SectorObj) (e : Y.tgt = H.src) : SectorObj :=
  ⟨Y.src, H.tgt, O.comp Y.defect (castSrc (Y := upperFunctor.obj H) e),
    O.comp Y.defect (castSrc (Y := lowerFunctor.obj H) e),
    O.whiskerLeft Y.defect (castSector e)⟩

/-- An operator between whiskers is the horizontal fusion of a map of vacuum sectors with a
morphism of sectors. -/
abbrev IsLeftWhiskerValue (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) (g : Y ⟶ Y') (f : H ⟶ H')
    (w : g.tgt ≫ eqToHom e' = eqToHom e ≫ f.src)
    (T : (O.whiskerLeftObj Y H e).sector.sector.space →L[ℂ]
      (O.whiskerLeftObj Y' H' e').sector.sector.space) : Prop :=
  IsHorizontalValue (O.leftFusion Y.defect (castSector e))
    (O.leftFusion Y'.defect (castSector e')) (O.vacuumFunctor.map g)
    (castSectorHom e e' g.tgt f w) T

/-- Morphisms that agree on the middle net induce a morphism of whiskers. -/
theorem exists_whiskerLeftMap (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) (g : Y ⟶ Y')
    (f : H ⟶ H') (w : g.tgt ≫ eqToHom e' = eqToHom e ≫ f.src) :
    ∃ k : O.whiskerLeftObj Y H e ⟶ O.whiskerLeftObj Y' H' e',
      upperFunctor.map k = O.compMap (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H') e e' g
          (upperFunctor.map f) w ∧
        lowerFunctor.map k = O.compMap (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H') e e'
          g (lowerFunctor.map f) w ∧
        O.IsLeftWhiskerValue e e' g f w k.toCLM := by
  have hu : ∀ I x, (castSectorHom e e' g.tgt f w).upper.hom I x =
      (castSrcIso (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H') e e' g.tgt
        (upperFunctor.map f) w).hom I x := fun I x =>
    congrArg (fun h : castObj (Y := upperFunctor.obj H) e ⟶
      castObj (Y := upperFunctor.obj H') e' => h.iso.hom I x) (upper_castSectorHom e e' g.tgt f w)
  have hl : ∀ I x, (castSectorHom e e' g.tgt f w).lower.hom I x =
      (castSrcIso (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H') e e' g.tgt
        (lowerFunctor.map f) w).hom I x := fun I x =>
    congrArg (fun h : castObj (Y := lowerFunctor.obj H) e ⟶
      castObj (Y := lowerFunctor.obj H') e' => h.iso.hom I x) (lower_castSectorHom e e' g.tgt f w)
  have ht : (castSectorHom e e' g.tgt f w).tgt = f.tgt :=
    congrArg DefectHom.tgt (upper_castSectorHom e e' g.tgt f w)
  let κ₁ := (O.compMap (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H') e e' g
    (upperFunctor.map f) w).iso
  let κ₂ := (O.compMap (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H') e e' g
    (lowerFunctor.map f) w).iso
  have h₁ := O.isFusedIso_compMap (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H') e e' g
    (upperFunctor.map f) w
  have h₂ := O.isFusedIso_compMap (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H') e e' g
    (lowerFunctor.map f) w
  obtain ⟨k, hs, ht', hku, hkl, hk⟩ := O.exists_whiskerLeftHom g (castSectorHom e e' g.tgt f w)
    (src_castSectorHom e e' g.tgt f w).symm
    ⟨κ₁.hom, κ₁.bijective, κ₁.natural, κ₁.natural_white,
      fun q x => (κ₁.natural_black q x).trans (by rw [ht]; rfl)⟩
    ⟨κ₂.hom, κ₂.bijective, κ₂.natural, κ₂.natural_white,
      fun q x => (κ₂.natural_black q x).trans (by rw [ht]; rfl)⟩
    (fun I => ⟨(h₁ I).1, fun y => ((h₁ I).2 y).trans (congrArg _ (hu _ y).symm)⟩)
    (fun I => ⟨(h₂ I).1, fun y => ((h₂ I).2 y).trans (congrArg _ (hl _ y).symm)⟩)
  exact ⟨k, DefectHom.ext hs (ht'.trans ht) hku, DefectHom.ext hs (ht'.trans ht) hkl, hk⟩

/-- The whisker of two morphisms that agree on the middle net. -/
def whiskerLeftMap (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) (g : Y ⟶ Y') (f : H ⟶ H')
    (w : g.tgt ≫ eqToHom e' = eqToHom e ≫ f.src) :
    O.whiskerLeftObj Y H e ⟶ O.whiskerLeftObj Y' H' e' :=
  (O.exists_whiskerLeftMap e e' g f w).choose

/-- Its upper defect is the composite of the two. -/
theorem upper_whiskerLeftMap (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) (g : Y ⟶ Y')
    (f : H ⟶ H') (w : g.tgt ≫ eqToHom e' = eqToHom e ≫ f.src) :
    upperFunctor.map (O.whiskerLeftMap e e' g f w) =
      O.compMap (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H') e e' g
        (upperFunctor.map f) w :=
  (O.exists_whiskerLeftMap e e' g f w).choose_spec.1

/-- Its lower defect is the composite of the two. -/
theorem lower_whiskerLeftMap (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) (g : Y ⟶ Y')
    (f : H ⟶ H') (w : g.tgt ≫ eqToHom e' = eqToHom e ≫ f.src) :
    lowerFunctor.map (O.whiskerLeftMap e e' g f w) =
      O.compMap (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H') e e' g
        (lowerFunctor.map f) w :=
  (O.exists_whiskerLeftMap e e' g f w).choose_spec.2.1

/-- Its operator is the horizontal fusion with the map of vacuum sectors. -/
theorem isLeftWhiskerValue_whiskerLeftMap (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src)
    (g : Y ⟶ Y') (f : H ⟶ H') (w : g.tgt ≫ eqToHom e' = eqToHom e ≫ f.src) :
    O.IsLeftWhiskerValue e e' g f w (O.whiskerLeftMap e e' g f w).toCLM :=
  (O.exists_whiskerLeftMap e e' g f w).choose_spec.2.2

/-- **The whisker is the only morphism with its properties.** -/
theorem whiskerLeftMap_eq (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) (g : Y ⟶ Y') (f : H ⟶ H')
    (w : g.tgt ≫ eqToHom e' = eqToHom e ≫ f.src)
    {k : O.whiskerLeftObj Y H e ⟶ O.whiskerLeftObj Y' H' e'}
    (hu : upperFunctor.map k = O.compMap (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H')
      e e' g (upperFunctor.map f) w)
    (hl : lowerFunctor.map k = O.compMap (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H')
      e e' g (lowerFunctor.map f) w)
    (hk : O.IsLeftWhiskerValue e e' g f w k.toCLM) : O.whiskerLeftMap e e' g f w = k := by
  refine SectorObj.hom_ext ((O.upper_whiskerLeftMap e e' g f w).trans hu.symm)
    ((O.lower_whiskerLeftMap e e' g f w).trans hl.symm) ?_
  exact IsConnesFusionMap.unique (X := (O.vacuum Y.defect).sector.firstBimodule)
    (X' := (O.vacuum Y'.defect).sector.firstBimodule)
    (O.isLeftWhiskerValue_whiskerLeftMap e e' g f w) hk

/-- **Whiskering preserves identities.** -/
theorem whiskerLeftMap_id (e : Y.tgt = H.src)
    (w : DefectObj.tgtFunctor.map (𝟙 Y) ≫ eqToHom e = eqToHom e ≫ SectorHom.src (𝟙 H)) :
    O.whiskerLeftMap e e (𝟙 Y) (𝟙 H) w = 𝟙 _ := by
  refine O.whiskerLeftMap_eq e e (𝟙 Y) (𝟙 H) w ?_ ?_ ?_
  · exact (O.compMap_id (Y := upperFunctor.obj H) e w).symm
  · exact (O.compMap_id (Y := lowerFunctor.obj H) e w).symm
  · have hv : O.vacuumFunctor.map (𝟙 Y) = 𝟙 (O.vacuumFunctor.obj Y) :=
      CategoryTheory.Functor.map_id _ _
    have hc : castSectorHom e e (DefectObj.tgtFunctor.map (𝟙 Y)) (𝟙 H) w = 𝟙 (castSectorObj e) :=
      castSectorHom_id e w
    exact (congrArg₂ (fun v c => IsHorizontalValue (O.leftFusion Y.defect (castSector e))
      (O.leftFusion Y.defect (castSector e)) v c (ContinuousLinearMap.id ℂ _)) hv hc).mpr
      (isHorizontalValue_id _)

/-- **Whiskering preserves composites.** -/
theorem whiskerLeftMap_comp (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) (e'' : Y''.tgt = H''.src)
    (g : Y ⟶ Y') (f : H ⟶ H') (g' : Y' ⟶ Y'') (f' : H' ⟶ H'')
    (w : g.tgt ≫ eqToHom e' = eqToHom e ≫ f.src)
    (w' : g'.tgt ≫ eqToHom e'' = eqToHom e' ≫ f'.src)
    (w'' : (g ≫ g').tgt ≫ eqToHom e'' = eqToHom e ≫ (f ≫ f').src) :
    O.whiskerLeftMap e e'' (g ≫ g') (f ≫ f') w'' =
      O.whiskerLeftMap e e' g f w ≫ O.whiskerLeftMap e' e'' g' f' w' := by
  refine O.whiskerLeftMap_eq e e'' (g ≫ g') (f ≫ f') w'' ?_ ?_ ?_
  · exact ((upperFunctor.map_comp _ _).trans (congrArg₂ (fun a b => a ≫ b)
      (O.upper_whiskerLeftMap e e' g f w) (O.upper_whiskerLeftMap e' e'' g' f' w'))).trans
      (O.compMap_comp (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H')
        (Y'' := upperFunctor.obj H'') e e' e'' g (upperFunctor.map f) g' (upperFunctor.map f')
        w w' w'').symm
  · exact ((lowerFunctor.map_comp _ _).trans (congrArg₂ (fun a b => a ≫ b)
      (O.lower_whiskerLeftMap e e' g f w) (O.lower_whiskerLeftMap e' e'' g' f' w'))).trans
      (O.compMap_comp (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H')
        (Y'' := lowerFunctor.obj H'') e e' e'' g (lowerFunctor.map f) g' (lowerFunctor.map f')
        w w' w'').symm
  · have hv : O.vacuumFunctor.map (g ≫ g') =
        (O.vacuumFunctor.map g).comp (O.vacuumFunctor.map g') :=
      CategoryTheory.Functor.map_comp _ _ _
    have hc : castSectorHom e e'' (g ≫ g').tgt (f ≫ f') w'' =
        (castSectorHom e e' g.tgt f w).comp (castSectorHom e' e'' g'.tgt f' w') :=
      castSectorHom_comp e e' e'' g.tgt g'.tgt f f' w w' w''
    exact (congrArg₂ (fun v c => IsHorizontalValue (O.leftFusion Y.defect (castSector e))
      (O.leftFusion Y''.defect (castSector e'')) v c _) hv hc).mpr
      (isHorizontalValue_comp
        (O.isLeftWhiskerValue_whiskerLeftMap e e' g f w)
        (O.isLeftWhiskerValue_whiskerLeftMap e' e'' g' f' w'))

end Operations

end FieldTheoryResults.ConformalNets
