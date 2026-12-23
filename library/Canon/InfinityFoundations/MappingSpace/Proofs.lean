import Canon.Bridge.Proofs.InfinityCat.MappingSpaces.Comparison
import Canon.InfinityFoundations.HomotopyEquivalence
import Canon.InfinityFoundations.MappingSpace.Proofs.FatFibres
import Canon.InfinityFoundations.MappingSpace.Statements

/-!
# Comparison of the mapping spaces of an ∞-category, proved

The comparison maps to `Map(x, y)` are those of the slice and the fat slice read in the models by
simplices of one dimension more, so they are homotopy equivalences.

## Main results

* `InfinityFoundations.mappingSpaces_kanComplex_and_homotopyEquivalent_proved`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite SSet

namespace InfinityFoundations

variable {C : SSet.{u}}

/-- The uncurried form of a map to paths given on each simplex by a curried prism. -/
theorem uncurry_app_of_eq {S : SSet.{u}} (F : S ⟶ (ihom Δ[1]).obj C) {n : SimplexCategoryᵒᵖ}
    (s : S.obj n) (h : Δ[1] ⊗ stdSimplex.obj n.unop ⟶ C)
    (hs : F.app n s = yonedaEquiv (curry h)) (e : (Δ[1] : SSet.{u}).obj n) :
    (uncurry F).app n (e, s) = h.app n (e, stdSimplex.objEquiv.symm (𝟙 n.unop)) := by
  have h' : (yonedaEquiv (n := n.unop)).symm s ≫ F = curry h :=
    yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans
      ((congrArg (F.app n) ((yonedaEquiv (n := n.unop)).apply_symm_apply s)).trans hs))
  have h'' := congrArg uncurry h'
  rw [uncurry_natural_left, uncurry_curry] at h''
  refine Eq.trans ?_ (congrArg (fun g : Δ[1] ⊗ stdSimplex.obj n.unop ⟶ C ↦
    g.app n (e, stdSimplex.objEquiv.symm (𝟙 n.unop))) h'')
  exact congrArg (fun w ↦ (uncurry F).app n (e, w))
    ((yonedaEquiv (n := n.unop)).apply_symm_apply s).symm

/-- The arrows of the comparison of slices over a vertex are the collapsing cylinder. -/
theorem braiding_uncurry_sliceOverToFat (y : C _⦋0⦌) :
    (β_ (sliceOverVertex y) Δ[1]).hom ≫ uncurry (sliceOverToFat y ≫ fatSliceOverArrow _) =
      (Export.SliceOverVertexBridge.iso y).hom ▷ Δ[1] ≫
        InfinityCat.altSliceOver.slimCocone y := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  refine (uncurry_app_of_eq (sliceOverToFat y ≫ fatSliceOverArrow _) p.1
    (prismOver n.unop ≫ collapseOver n.unop ≫ yonedaEquiv.symm (coneOver p.1)) rfl p.2).trans ?_
  change C.map _ (coneOver p.1) =
    C.map (SSet.overVertex.initialFace n.unop).op
      (C.map (SSet.overVertex.collapseExtend (stdSimplex.objEquiv p.2)).op (coneOver p.1))
  rw [← Functor.map_comp_apply, ← op_comp]
  refine congrArg (fun f ↦ C.map (Quiver.Hom.op f) (coneOver p.1))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
  change (if (stdSimplex.objEquiv p.2).toOrderHom i = 0
      then (AugmentedSimplexCategory.inl' n.unop ⦋0⦌).toOrderHom i
      else (AugmentedSimplexCategory.inr' n.unop ⦋0⦌).toOrderHom 0) =
    (SSet.overVertex.collapseExtend _).toOrderHom i.castSucc
  rw [SSet.overVertex.collapseExtend_castSucc, Export.SliceOverVertexBridge.inl_point,
    Export.SliceOverVertexBridge.inr_point]
  rfl

variable (x y : C _⦋0⦌)

/-- A map to `Map(x, y)` with the arrows of the comparison of slices over `y`, read in the fat slice
over the vertex. -/
theorem rightMappingSpace_ofHomSpace {R : SSet.{u}}
    {i : R ⟶ sliceOverVertex y} {φ : R ⟶ homSpace C x y}
    (hp : φ ≫ homSpacePaths C x y = i ≫ sliceOverToFat y ≫ fatSliceOverArrow _) :
    φ ≫ InfinityCat.altSliceOver.ofHomSpace x y =
      i ≫ (Export.SliceOverVertexBridge.iso y).hom ≫
        InfinityCat.altSliceOver.ofSlim y := by
  refine InfinityCat.altSliceOver.hom_ext_cocone ?_
  rw [InfinityCat.altSliceOver.comp_ofHomSpace_cocone, homSpaceCylinder, hp, uncurry_natural_left,
    comp_whiskerRight_assoc, comp_whiskerRight_assoc, InfinityCat.altSliceOver.ofSlim_cocone,
    ← braiding_uncurry_sliceOverToFat, BraidedCategory.braiding_naturality_left_assoc]

/-- The arrows of the comparison map from the right mapping space. -/
theorem rightToMapSpace_paths :
    rightToMapSpace x y ≫ homSpacePaths C x y =
      pullback.fst _ _ ≫ sliceOverToFat y ≫ fatSliceOverArrow _ := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
    (Category.assoc _ _ _))

/-- The arrows of the comparison map from the left mapping space. -/
theorem leftToMapSpace_paths :
    leftToMapSpace x y ≫ homSpacePaths C x y =
      pullback.fst _ _ ≫ sliceUnderToFat x ≫ fatSliceUnderArrow _ := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
    (Category.assoc _ _ _))

/-- The arrows of the comparison of slices under a vertex are, in the opposite, the collapsing
cylinder. -/
theorem opCylinder_uncurry_sliceUnderToFat :
    InfinityCat.opCylinder (sliceUnderVertex x) ≫
        opFunctor.map ((β_ (sliceUnderVertex x) Δ[1]).hom ≫
          uncurry (sliceUnderToFat x ≫ fatSliceUnderArrow _)) =
      (InfinityCat.SliceUnderVertexBridge.iso x).hom ▷ Δ[1] ≫
        InfinityCat.altSliceOver.slimCocone (opObjEquiv.symm x : C.op _⦋0⦌) := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  refine (congrArg opObjEquiv.symm (uncurry_app_of_eq (sliceUnderToFat x ≫ fatSliceUnderArrow _)
    (opObjEquiv p.1)
    (prismUnder n.unop ≫ collapseUnder n.unop ≫ yonedaEquiv.symm (coneUnder (opObjEquiv p.1))) rfl
    (opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app n p.2)))).trans ?_
  change opObjEquiv.symm (C.map _ (coneUnder (opObjEquiv p.1))) =
    C.op.map (SSet.overVertex.initialFace n.unop).op
      (C.op.map (SSet.overVertex.collapseExtend (stdSimplex.objEquiv p.2)).op
        (opObjEquiv.symm (InfinityCat.SliceUnderVertexBridge.leg x (n := n.unop)
          (opObjEquiv p.1))))
  rw [← Functor.map_comp_apply, ← op_comp, InfinityCat.SliceUnderVertexBridge.leg]
  change _ = C.map _ (C.map _ (coneUnder (opObjEquiv p.1)))
  rw [← Functor.map_comp_apply]
  refine congrArg (fun f ↦ C.map f (coneUnder (opObjEquiv p.1)))
    (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))))
  change (if ((stdSimplex.objEquiv p.2).toOrderHom i.rev).rev = 0
      then (AugmentedSimplexCategory.inl' ⦋0⦌ n.unop).toOrderHom 0
      else (AugmentedSimplexCategory.inr' ⦋0⦌ n.unop).toOrderHom i) =
    (InfinityCat.SliceUnderVertexBridge.castTensor n.unop).toOrderHom
      ((SSet.overVertex.collapseExtend (stdSimplex.objEquiv p.2)).toOrderHom i.rev.castSucc).rev
  rw [SSet.overVertex.collapseExtend_castSucc, InfinityCat.SliceUnderVertexBridge.inl_point,
    InfinityCat.SliceUnderVertexBridge.inr_point]
  rcases Fin.exists_fin_two.1 ⟨(stdSimplex.objEquiv p.2).toOrderHom i.rev, rfl⟩ with h | h
  · rw [h, if_neg (by decide), if_pos rfl, Fin.rev_castSucc, Fin.rev_rev]
    rfl
  · rw [h]
    refine (if_pos rfl).trans (Eq.trans ?_ (congrArg (fun j ↦ (_ : _ →o _) (Fin.rev j))
      (if_neg one_ne_zero)).symm)
    exact congrArg (InfinityCat.SliceUnderVertexBridge.castTensor n.unop).toOrderHom
      (Fin.rev_last _).symm

/-- A map to `Map(x, y)` with the arrows of the comparison of slices under `x`, read in the fat slice
over the vertex in the opposite. -/
theorem leftMappingSpace_ofHomSpace {R : SSet.{u}}
    {i : R ⟶ sliceUnderVertex x} {φ : R ⟶ homSpace C x y}
    (hp : φ ≫ homSpacePaths C x y = i ≫ sliceUnderToFat x ≫ fatSliceUnderArrow _) :
    (opFunctor.map φ ≫ (homSpaceOpIso C x y).hom) ≫ InfinityCat.altSliceOver.ofHomSpace _ _ =
      opFunctor.map i ≫
        (InfinityCat.SliceUnderVertexBridge.iso x).hom ≫ InfinityCat.altSliceOver.ofSlim _ := by
  have e : ∀ {A B : SSet.{u}} (f : A ⟶ B), opFunctor.map f ▷ Δ[1] ≫ InfinityCat.opCylinder B =
      InfinityCat.opCylinder A ≫ opFunctor.map (f ▷ Δ[1]) := fun _ ↦ rfl
  refine InfinityCat.altSliceOver.hom_ext_cocone ?_
  refine (InfinityCat.altSliceOver.comp_ofHomSpace_cocone _).trans
    ((InfinityCat.homSpaceCylinder_op φ).trans ?_)
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, InfinityCat.altSliceOver.ofSlim_cocone,
    ← opCylinder_uncurry_sliceUnderToFat, homSpaceCylinder, hp, uncurry_natural_left]
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (e _)).trans
    (Category.assoc _ _ _))).symm
  rw [← Functor.map_comp, BraidedCategory.braiding_naturality_left_assoc]

/-- In an ∞-category `Hom^R(x, y)`, `Hom^L(x, y)` and `Map(x, y)` are Kan complexes, `Map(x, y)`
is the fibre over `x` of the fat slice over `y` and the fibre over `y` of the fat slice under
`x`, and the canonical maps from `Hom^R(x, y)` and `Hom^L(x, y)` to `Map(x, y)` are homotopy
equivalences.

Route: Higher topos theory, Corollary 4.2.1.8, as two cases of Corollary 4.2.1.7, which is
`InfinityCat.altSliceOver.isHomotopyEquivalence_fibre_ofSlim`; Proposition 4.2.1.5 is
`InfinityCat.altSliceOver.exists_inverse_ofSlim`, and that the projections of slices are
fibrations (Proposition 2.1.2.1) is `SSet.isRightFibration_overVertex_forget`.
Departures: that inverse is built over `C` from the terminal vertex of the slice by lifting
homotopies, and `InfinityCat.isHomotopyEquivalence_of_over` restricts it to fibres, in place of
the categorical equivalence and Proposition 3.3.1.5; the left mapping space is reduced to the
right one of `Cᵒᵖ` by `InfinityCat.isHomotopyEquivalence_underFibre`; the fat fibres are
identified with `Map(x, y)` directly, which is a Kan complex by
`SSet.kanComplex_homSpace_of_quasicategory`, in place of Proposition 4.2.1.6. -/
theorem mappingSpaces_kanComplex_and_homotopyEquivalent_proved (C : SSet.{u}) [C.Quasicategory]
    (x y : C _⦋0⦌) :
    IsIso (fatSliceOverFibreToMapSpace x y) ∧ IsIso (fatSliceUnderFibreToMapSpace x y) ∧
      SSet.KanComplex (rightMappingSpace x y) ∧ SSet.KanComplex (leftMappingSpace x y) ∧
        SSet.KanComplex (SSet.mapSpace C x y) ∧
          IsHomotopyEquivalence (rightToMapSpace x y) ∧
            IsHomotopyEquivalence (leftToMapSpace x y) := by
  have hq : ∀ (n : SimplexCategory) (η : (sliceUnderVertex x).obj (op n)) t,
      (sliceUnderVertexForget x).app (op n) η = η.1.app (op WithInitial.star) t := by
    intro n η t
    obtain rfl : t = Types.terminalIso.inv PUnit.unit :=
      Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    exact Functor.map_id_apply (Export.SliceOverVertexBridge.aug C) (op (WithInitial.of n)) _
  have hR := IsPullback.of_hasPullback (Export.sliceOverVertexForget y) (SSet.const x : Δ[0] ⟶ C)
  have hL := IsPullback.of_hasPullback (sliceUnderVertexForget x) (SSet.const y : Δ[0] ⟶ C)
  exact ⟨isIso_fatSliceOverFibreToMapSpace x y, isIso_fatSliceUnderFibreToMapSpace x y,
    InfinityCat.kanComplex_overFibre hR, InfinityCat.kanComplex_underFibre hq hL,
    SSet.kanComplex_homSpace_of_quasicategory x y,
    InfinityCat.isHomotopyEquivalence_overFibre hR _
      (rightMappingSpace_ofHomSpace x y (rightToMapSpace_paths x y)),
    InfinityCat.isHomotopyEquivalence_underFibre hq hL _
      (leftMappingSpace_ofHomSpace x y (leftToMapSpace_paths x y))⟩

end InfinityFoundations
