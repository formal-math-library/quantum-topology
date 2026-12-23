import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SpaceModel.BundleFibration
import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SpaceModel.Equivalences
import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SpaceModel.Squares
import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SpaceModel.Unit
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.MilnorJoin.Principal
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismLurie.LiftedTopologicalEquivariant
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Canon.Lemmas.CobordismGeneral.Localisation.SmallUniverse

/-!
# Every simplicial action of the singular group is that of a space

A Kan complex in any universe with an action of the lifted singular group of a small topological
group is joined by equivariant weak equivalences of Kan complexes to the singular simplices of a
space with a continuous action of the group.

## Main results

* `CobordismLurie.SpaceModel.isWeakEquivalence_compare`
* `CobordismLurie.SpaceModel.exists_model`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HomotopicalAlgebra
open HigherCat HigherBord
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLurie.SpaceModel

attribute [local instance] pairsModObj singModObj

section Compare

variable {G P X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P]
  [MulAction G P] [ContinuousSMul G P] [TopologicalSpace X] {π : P → X}
  (h : IsPrincipalBundle G π) (F : SSet.{w}) [ModObj (extL.{w} G) F] [SSet.KanComplex F]

/-- **The comparison map is a weak homotopy equivalence**: it is a map of pullback squares along
Kan fibrations that is restriction to standard simplices and the unit of the realisation. -/
theorem isWeakEquivalence_compare : IsWeakEquivalence (compare h F) := by
  have : Fibration (projL.{w} h) := fibration_extL_proj h
  have : Fibration (singProj.{w} h) := fibration_sing_proj h
  have : SSet.KanComplex (orbits G P F) := kanComplex_orbits h F
  have : SSet.KanComplex (extL.{w} X) :=
    CobordismGeneral.Localisation.kanComplex_ulift.{w} _
  have : SSet.KanComplex (sing (SSet.toTop.obj (orbits G P F))) := TopCat.kanComplex_toSSet_obj _
  have : SSet.KanComplex (sing (ULift.{w} X)) := TopCat.kanComplex_toSSet_obj _
  have hm := Canon.IsWeakEquivalence.pullback_map (f := projL.{w} h) (g := baseMap h F)
    (f' := singProj h) (g' := singMark h F) (projL_liftToSing h) (baseMap_liftToSing h F)
    ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_liftToSing P))
    ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_unit (orbits G P F)))
    ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_liftToSing X))
  refine (Bridge.isWeakEquivalence_iff _).1 ?_
  have e : compare h F = (isPullback_pairs h F).isoPullback.hom ≫
      Limits.pullback.map (projL h) (baseMap h F) (singProj h) (singMark h F) _ _ _
        (projL_liftToSing h) (baseMap_liftToSing h F) ≫
      (isPullback_total h F).isoPullback.inv := by
    refine (isPullback_total h F).hom_ext ?_ ?_
    · simp only [compare_totalToBundle, Category.assoc, IsPullback.isoPullback_inv_fst,
        Limits.pullback.map, Limits.pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]
    · simp only [compare_totalToMark, Category.assoc, IsPullback.isoPullback_inv_snd,
        Limits.pullback.map, Limits.pullback.lift_snd, IsPullback.isoPullback_hom_snd_assoc]
  rw [e]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp (hm.comp (Canon.IsWeakEquivalence.of_isIso _))

end Compare

/-- Restriction to standard simplices is equivariant. -/
theorem isModHom_toSing (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Y : Type w) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    IsModHom (extL.{w} G) (extSing.toSing Y) := by
  refine (isModHom_iff_smulApp (extL.{w} G) _ _ _).2 fun n g y => ?_
  apply ((TopCat.of Y).toSSetObjEquiv n).injective
  refine ContinuousMap.ext fun x => ?_
  refine (extSing.toSing_app_apply n _ x).trans ?_
  refine Eq.trans ?_ (toSSetObjEquiv_smulSing G Y n g _ x).symm
  exact congrArg
    (fun b => (ULift.down g : C(ExtSimplex n.unop.len, G)) (ExtSimplex.ofStdSimplex x) • b)
    (extSing.toSing_app_apply n y x).symm

/-- **Every simplicial action is that of a space.** A Kan complex with an action of the lifted
singular group is joined, by three equivariant weak equivalences of Kan complexes, to the extended
singular complex of a space with a continuous action of the group. -/
theorem exists_model (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (F : SSet.{w}) [ModObj (extL.{w} G) F] [SSet.KanComplex F] :
    ∃ (Y : Type w) (_ : TopologicalSpace Y) (_ : MulAction G Y) (_ : ContinuousSMul G Y)
      (K : SSet.{w}) (_ : SSet.KanComplex K) (_ : ModObj (extL.{w} G) K)
      (a : ContinuousMap.yonedaPresheaf extSimplexTop Y ⟶ sing Y) (b : K ⟶ sing Y) (c : K ⟶ F),
      SSet.KanComplex (ContinuousMap.yonedaPresheaf extSimplexTop Y) ∧
      SSet.KanComplex (sing Y) ∧
      (IsModHom (extL.{w} G) a ∧ IsWeakEquivalence a) ∧
      (IsModHom (extL.{w} G) b ∧ IsWeakEquivalence b) ∧
      IsModHom (extL.{w} G) c ∧ IsWeakEquivalence c := by
  let h := MilnorJoin.isPrincipalBundle_proj (G := G)
  have : SSet.KanComplex (extL.{w} (MilnorJoin.Point G)) :=
    CobordismGeneral.Localisation.kanComplex_ulift.{w} _
  exact ⟨Total h F, inferInstance, inferInstance, inferInstance, pairs (MilnorJoin.Point G) F,
    HigherCat.kanComplex_tensor _ _, pairsModObj G (MilnorJoin.Point G) F,
    extSing.toSing (Total h F), compare h F, snd (extL.{w} (MilnorJoin.Point G)) F,
    extSing.kanComplex _, TopCat.kanComplex_toSSet_obj _,
    ⟨isModHom_toSing G _, isWeakEquivalence_toSing _⟩,
    ⟨isModHom_compare h F, isWeakEquivalence_compare h F⟩,
    isModHom_snd_pairs, isWeakEquivalence_snd_pairs⟩

end CobordismLurie.SpaceModel
