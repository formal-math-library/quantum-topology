/-
The left whisker as a symmetric monoidal functor on composable pairs.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.Braided
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalSectors.Pairs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftReassociation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftRemoval
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs.Lift

/-!
# The left whisker as a symmetric monoidal functor

On the pairs of a defect and a sector on its black side the left whisker is a functor, made
symmetric monoidal by the comparisons with tensor products. With their structures its upper and
lower defects are composition after the pairs of the defect and the upper, resp. lower, defects.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.whiskerLeftFunctor`: the left whisker.
* `FieldTheoryResults.ConformalNets.Operations.whiskerLeftBraided`: its symmetric monoidal structure.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.isLeftWhiskerFunctor_whiskerLeftFunctor`: it is the left
  whisker.
* `FieldTheoryResults.ConformalNets.Operations.whiskerLeftFunctor_upper`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerLeftFunctor_lower`: upper and lower defects, with
  their structures.
-/

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory
  DefectObj.srcBraided DefectObj.tgtBraided SectorObj.upperBraided SectorObj.lowerBraided
  ConcreteTwoCategory.liftBraided

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations) (M : O.MiddleSplitting)

/-- The left whisker as a functor on pairs of a defect and a sector on its black side. -/
def whiskerLeftFunctor : LeftWhiskerPairs ⥤ SectorObj where
  obj x := O.whiskerLeftObj x.fst x.snd x.eq
  map {x y} f := O.whiskerLeftMap x.eq y.eq f.fst f.snd f.w
  map_id x := O.whiskerLeftMap_id x.eq _
  map_comp {x y z} _ _ := O.whiskerLeftMap_comp x.eq y.eq z.eq _ _ _ _ _ _ _

/-- **The left whisker functor is a left whisker.** -/
theorem isLeftWhiskerFunctor_whiskerLeftFunctor :
    IsLeftWhiskerFunctor O O.whiskerLeftFunctor :=
  ⟨fun {A A₁ B B₁ C C₁ D D₁ E E' E₁ E₁' K K₁} α g δ => by
    let H₀ : SectorObj := ⟨B, C, E, E', K⟩
    let H₂ : SectorObj := ⟨B₁, C₁, E₁, E₁', K₁⟩
    let d : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A₁, B₁, D₁⟩ := ⟨α, g.src, δ⟩
    have w : d.tgt ≫ eqToHom (rfl : B₁ = B₁) = eqToHom (rfl : B = B) ≫ g.src :=
      (Category.comp_id (X := B) (Y := B₁) g.src).trans
        (Category.id_comp (X := B) (Y := B₁) g.src).symm
    exact ⟨O.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A₁, B₁, D₁⟩) (H := H₀) (H' := H₂)
        rfl rfl d g w,
      (O.compMap (X := ⟨A, B, D⟩) (X' := ⟨A₁, B₁, D₁⟩) (Y := upperFunctor.obj H₀)
        (Y' := upperFunctor.obj H₂) rfl rfl d (upperFunctor.map g) w).iso,
      (O.compMap (X := ⟨A, B, D⟩) (X' := ⟨A₁, B₁, D₁⟩) (Y := lowerFunctor.obj H₀)
        (Y' := lowerFunctor.obj H₂) rfl rfl d (lowerFunctor.map g) w).iso,
      (O.vacuumFunctor.map d).toCLM, rfl, rfl,
      (Category.comp_id _).trans (Category.id_comp _).symm,
      ⟨O.isFusedIso_compMap (X := ⟨A, B, D⟩) (X' := ⟨A₁, B₁, D₁⟩) (Y := upperFunctor.obj H₀)
          (Y' := upperFunctor.obj H₂) rfl rfl d (upperFunctor.map g) w,
        O.upper_whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A₁, B₁, D₁⟩) (H := H₀) (H' := H₂)
          rfl rfl d g w⟩,
      ⟨O.isFusedIso_compMap (X := ⟨A, B, D⟩) (X' := ⟨A₁, B₁, D₁⟩) (Y := lowerFunctor.obj H₀)
          (Y' := lowerFunctor.obj H₂) rfl rfl d (lowerFunctor.map g) w,
        O.lower_whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A₁, B₁, D₁⟩) (H := H₀) (H' := H₂)
          rfl rfl d g w⟩,
      O.isVacuumMap_vacuumFunctor d,
      O.isConnesFusionMap_whiskerLeftMap (Y := ⟨A, B, D⟩) (Y₂ := ⟨A₁, B₁, D₁⟩) (H := H₀)
        (H₂ := H₂) rfl rfl d g w⟩⟩

/-- The comparisons of left whiskers of tensor products split the left whisker. -/
def whiskerLeftSplitting : StrictPullback.Splitting O.whiskerLeftFunctor where
  split x y := @asIso _ _ _ _ (O.splitWhiskerLeft M x.eq y.eq)
    (O.isIso_splitWhiskerLeft M x.eq y.eq)
  unit := @asIso _ _ _ _ (O.whiskerLeftUnit M) (O.isIso_whiskerLeftUnit M)
  natural {x x' y y'} f g :=
    O.splitWhiskerLeft_natural M x.eq y.eq x'.eq y'.eq f.fst f.snd g.fst g.snd f.w g.w _
  split_assoc x y z χ h₁ h₂ := by
    obtain ⟨_, _, w⟩ := χ
    subst h₁ h₂
    rw [← tensorHom_id, ← id_tensorHom]
    exact O.splitWhiskerLeft_reassociation M x.eq y.eq z.eq w
  split_braiding x y χ h₁ h₂ := by
    obtain ⟨_, _, w⟩ := χ
    subst h₁ h₂
    exact O.splitWhiskerLeft_exchange M x.eq y.eq w
  split_removal x χ h₁ h₂ := by
    obtain ⟨_, _, w⟩ := χ
    subst h₁ h₂
    rw [← id_tensorHom]
    exact O.splitWhiskerLeft_removal M x.eq w

/-- **The symmetric monoidal structure of the left whisker.** -/
abbrev whiskerLeftBraided : O.whiskerLeftFunctor.Braided :=
  (O.whiskerLeftSplitting M).braided

attribute [local instance] compBraided

/-- **The upper defect of the left whisker** is composition after the pair of the defect and the
upper defect, with its structure. -/
theorem whiskerLeftFunctor_upper
    (h : StrictPullback.π₁ DefectObj.tgtFunctor (upperFunctor ⋙ DefectObj.srcFunctor) ⋙
        DefectObj.tgtFunctor =
      (StrictPullback.π₂ DefectObj.tgtFunctor (upperFunctor ⋙ DefectObj.srcFunctor) ⋙
        upperFunctor) ⋙ DefectObj.srcFunctor) [NatTrans.IsMonoidal (eqToHom h)] :
    letI := O.whiskerLeftBraided M
    (⟨O.whiskerLeftFunctor ⋙ upperFunctor, inferInstance⟩ :
        Σ J : LeftWhiskerPairs ⥤ DefectObj, J.Braided) =
      ⟨StrictPullback.lift _ _ h ⋙ O.compFunctor, inferInstance⟩ := by
  refine (O.whiskerLeftSplitting M).comp_eq_comp O.compSplitting
    (CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_) rfl (fun _ _ => rfl)
    ⟨rfl, rfl, ?_⟩ (fun x y => ⟨rfl, rfl, ?_⟩)
    (StrictPullback.comparisons_lift h rfl (fun _ _ => rfl)
      StrictPullback.comparisons_π₁ (StrictPullback.comparisons_snd upperFunctor))
  · exact (O.upper_whiskerLeftMap x.eq y.eq f.fst f.snd f.w).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (O.upper_whiskerLeftUnit M).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (O.upper_splitWhiskerLeft M x.eq y.eq).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The lower defect of the left whisker** is composition after the pair of the defect and the
lower defect, with its structure. -/
theorem whiskerLeftFunctor_lower
    (h : StrictPullback.π₁ DefectObj.tgtFunctor (upperFunctor ⋙ DefectObj.srcFunctor) ⋙
        DefectObj.tgtFunctor =
      (StrictPullback.π₂ DefectObj.tgtFunctor (upperFunctor ⋙ DefectObj.srcFunctor) ⋙
        lowerFunctor) ⋙ DefectObj.srcFunctor) [NatTrans.IsMonoidal (eqToHom h)] :
    letI := O.whiskerLeftBraided M
    (⟨O.whiskerLeftFunctor ⋙ lowerFunctor, inferInstance⟩ :
        Σ J : LeftWhiskerPairs ⥤ DefectObj, J.Braided) =
      ⟨StrictPullback.lift _ _ h ⋙ O.compFunctor, inferInstance⟩ := by
  refine (O.whiskerLeftSplitting M).comp_eq_comp O.compSplitting
    (CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_) rfl (fun _ _ => rfl)
    ⟨rfl, rfl, ?_⟩ (fun x y => ⟨rfl, rfl, ?_⟩)
    (StrictPullback.comparisons_lift h rfl (fun _ _ => rfl)
      StrictPullback.comparisons_π₁ (StrictPullback.comparisons_snd lowerFunctor))
  · exact (O.lower_whiskerLeftMap x.eq y.eq f.fst f.snd f.w).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (O.lower_whiskerLeftUnit M).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (O.lower_splitWhiskerLeft M x.eq y.eq).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end Operations

end FieldTheoryResults.ConformalNets
