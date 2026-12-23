/-
The right whisker as a symmetric monoidal functor on composable pairs.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.Braided
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalSectors.Pairs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightReassociation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightRemoval
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs.Lift

/-!
# The right whisker as a symmetric monoidal functor

On the pairs of a sector and a defect on its black side the right whisker is a functor, made
symmetric monoidal by the comparisons with tensor products. With their structures its upper and
lower defects are composition after the pairs of upper, resp. lower, defects and the defect.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.whiskerRightFunctor`: the right whisker.
* `FieldTheoryResults.ConformalNets.Operations.whiskerRightBraided`: its symmetric monoidal structure.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.isRightWhiskerFunctor_whiskerRightFunctor`: it is the right
  whisker.
* `FieldTheoryResults.ConformalNets.Operations.whiskerRightFunctor_upper`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerRightFunctor_lower`: upper and lower defects, with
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

/-- The right whisker as a functor on pairs of a sector and a defect on its black side. -/
def whiskerRightFunctor : RightWhiskerPairs ⥤ SectorObj where
  obj x := O.whiskerRightObj x.fst x.snd x.eq
  map {x y} f := O.whiskerRightMap x.eq y.eq f.fst f.snd f.w
  map_id x := O.whiskerRightMap_id x.eq _
  map_comp {x y z} _ _ := O.whiskerRightMap_comp x.eq y.eq z.eq _ _ _ _ _ _ _

/-- **The right whisker functor is a right whisker.** -/
theorem isRightWhiskerFunctor_whiskerRightFunctor :
    IsRightWhiskerFunctor O O.whiskerRightFunctor :=
  ⟨fun {A A₁ B B₁ C C₁ D D' D₁ D₁' H H₁ E E₁} f γ ε => by
    let H₀ : SectorObj := ⟨A, B, D, D', H⟩
    let H₂ : SectorObj := ⟨A₁, B₁, D₁, D₁', H₁⟩
    let g : (⟨B, C, E⟩ : DefectObj) ⟶ ⟨B₁, C₁, E₁⟩ := ⟨f.tgt, γ, ε⟩
    have w : f.tgt ≫ eqToHom (rfl : B₁ = B₁) = eqToHom (rfl : B = B) ≫ g.src :=
      (Category.comp_id (X := B) (Y := B₁) f.tgt).trans
        (Category.id_comp (X := B) (Y := B₁) f.tgt).symm
    exact ⟨O.whiskerRightMap (H := H₀) (H' := H₂) (Y := ⟨B, C, E⟩) (Y' := ⟨B₁, C₁, E₁⟩)
        rfl rfl f g w,
      (O.compMap (X := upperFunctor.obj H₀) (X' := upperFunctor.obj H₂) (Y := ⟨B, C, E⟩)
        (Y' := ⟨B₁, C₁, E₁⟩) rfl rfl (upperFunctor.map f) g w).iso,
      (O.compMap (X := lowerFunctor.obj H₀) (X' := lowerFunctor.obj H₂) (Y := ⟨B, C, E⟩)
        (Y' := ⟨B₁, C₁, E₁⟩) rfl rfl (lowerFunctor.map f) g w).iso,
      (O.vacuumFunctor.map g).toCLM, rfl, rfl,
      (Category.comp_id _).trans (Category.id_comp _).symm,
      ⟨O.isFusedIso_compMap (X := upperFunctor.obj H₀) (X' := upperFunctor.obj H₂)
          (Y := ⟨B, C, E⟩) (Y' := ⟨B₁, C₁, E₁⟩) rfl rfl _ g w,
        O.upper_whiskerRightMap (H := H₀) (H' := H₂) (Y := ⟨B, C, E⟩) (Y' := ⟨B₁, C₁, E₁⟩)
          rfl rfl f g w⟩,
      ⟨O.isFusedIso_compMap (X := lowerFunctor.obj H₀) (X' := lowerFunctor.obj H₂)
          (Y := ⟨B, C, E⟩) (Y' := ⟨B₁, C₁, E₁⟩) rfl rfl _ g w,
        O.lower_whiskerRightMap (H := H₀) (H' := H₂) (Y := ⟨B, C, E⟩) (Y' := ⟨B₁, C₁, E₁⟩)
          rfl rfl f g w⟩,
      O.isVacuumMap_vacuumFunctor g,
      O.isConnesFusionMap_whiskerRightMap (H := H₀) (H₂ := H₂) (Y := ⟨B, C, E⟩)
        (Y₂ := ⟨B₁, C₁, E₁⟩) rfl rfl f g w⟩⟩

/-- The comparisons of whiskers of tensor products split the right whisker. -/
def whiskerRightSplitting : StrictPullback.Splitting O.whiskerRightFunctor where
  split x y := @asIso _ _ _ _ (O.splitWhiskerRight M x.eq y.eq)
    (O.isIso_splitWhiskerRight M x.eq y.eq)
  unit := @asIso _ _ _ _ (O.whiskerRightUnit M) (O.isIso_whiskerRightUnit M)
  natural {x x' y y'} f g :=
    O.splitWhiskerRight_natural M x.eq y.eq x'.eq y'.eq f.fst f.snd g.fst g.snd f.w g.w _
  split_assoc x y z χ h₁ h₂ := by
    obtain ⟨_, _, w⟩ := χ
    subst h₁ h₂
    rw [← tensorHom_id, ← id_tensorHom]
    exact O.splitWhiskerRight_reassociation M x.eq y.eq z.eq w
  split_braiding x y χ h₁ h₂ := by
    obtain ⟨_, _, w⟩ := χ
    subst h₁ h₂
    exact O.splitWhiskerRight_exchange M x.eq y.eq w
  split_removal x χ h₁ h₂ := by
    obtain ⟨_, _, w⟩ := χ
    subst h₁ h₂
    rw [← id_tensorHom]
    exact O.splitWhiskerRight_removal M x.eq w

/-- **The symmetric monoidal structure of the right whisker.** -/
abbrev whiskerRightBraided : O.whiskerRightFunctor.Braided :=
  (O.whiskerRightSplitting M).braided

attribute [local instance] compBraided

/-- **The upper defect of the right whisker** is composition after the pair of the upper defect
and the defect, with its structure. -/
theorem whiskerRightFunctor_upper
    (h : (StrictPullback.π₁ (lowerFunctor ⋙ DefectObj.tgtFunctor) DefectObj.srcFunctor ⋙
        upperFunctor) ⋙ DefectObj.tgtFunctor =
      StrictPullback.π₂ (lowerFunctor ⋙ DefectObj.tgtFunctor) DefectObj.srcFunctor ⋙
        DefectObj.srcFunctor) [NatTrans.IsMonoidal (eqToHom h)] :
    letI := O.whiskerRightBraided M
    (⟨O.whiskerRightFunctor ⋙ upperFunctor, inferInstance⟩ :
        Σ J : RightWhiskerPairs ⥤ DefectObj, J.Braided) =
      ⟨StrictPullback.lift _ _ h ⋙ O.compFunctor, inferInstance⟩ := by
  refine (O.whiskerRightSplitting M).comp_eq_comp O.compSplitting
    (CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_) rfl (fun _ _ => rfl)
    ⟨rfl, rfl, ?_⟩ (fun x y => ⟨rfl, rfl, ?_⟩)
    (StrictPullback.comparisons_lift h rfl (fun _ _ => rfl)
      (StrictPullback.comparisons_fst upperFunctor) StrictPullback.comparisons_π₂)
  · exact (O.upper_whiskerRightMap x.eq y.eq f.fst f.snd f.w).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (O.upper_whiskerRightUnit M).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (O.upper_splitWhiskerRight M x.eq y.eq).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The lower defect of the right whisker** is composition after the pair of the lower defect
and the defect, with its structure. -/
theorem whiskerRightFunctor_lower
    (h : (StrictPullback.π₁ (lowerFunctor ⋙ DefectObj.tgtFunctor) DefectObj.srcFunctor ⋙
        lowerFunctor) ⋙ DefectObj.tgtFunctor =
      StrictPullback.π₂ (lowerFunctor ⋙ DefectObj.tgtFunctor) DefectObj.srcFunctor ⋙
        DefectObj.srcFunctor) [NatTrans.IsMonoidal (eqToHom h)] :
    letI := O.whiskerRightBraided M
    (⟨O.whiskerRightFunctor ⋙ lowerFunctor, inferInstance⟩ :
        Σ J : RightWhiskerPairs ⥤ DefectObj, J.Braided) =
      ⟨StrictPullback.lift _ _ h ⋙ O.compFunctor, inferInstance⟩ := by
  refine (O.whiskerRightSplitting M).comp_eq_comp O.compSplitting
    (CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_) rfl (fun _ _ => rfl)
    ⟨rfl, rfl, ?_⟩ (fun x y => ⟨rfl, rfl, ?_⟩)
    (StrictPullback.comparisons_lift h rfl (fun _ _ => rfl)
      (StrictPullback.comparisons_fst lowerFunctor) StrictPullback.comparisons_π₂)
  · exact (O.lower_whiskerRightMap x.eq y.eq f.fst f.snd f.w).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (O.lower_whiskerRightUnit M).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (O.lower_splitWhiskerRight M x.eq y.eq).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end Operations

end FieldTheoryResults.ConformalNets
