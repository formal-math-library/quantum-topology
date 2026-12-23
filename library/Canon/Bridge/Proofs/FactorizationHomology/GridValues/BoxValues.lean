/-
The values of a map on families of pieces at the boxes in a bordism.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Unique
import Canon.Bridge.Proofs.FactorizationHomology.GridValues.CellSection
import Canon.Bridge.Proofs.FactorizationHomology.GridValues.PieceValues
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.BordismPieces
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.Restriction
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceRestriction

/-!
# Values at boxes

If the section of a map on families of pieces is topological chiral homology and a cell is the
chiral homology of a bordism, the values of the map at the open pieces over boxes are joined by an
invertible transformation, over the renumbering of the cells, to those of slice sections giving
the cell.

## Main results

* `InfinityCat.Rectification.valueAtLast_heq`
* `HigherBord.exists_transformation_boxes`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.Rectification
open CartesianMonoidalCategory (fst snd lift)
open FactorizationHomology (FrFam FrOp)
open Canon (MultiSimplex NerveSection DiscsAndOpens)

noncomputable section

namespace InfinityCat.Rectification

/-- The value at the last vertex does not depend on the name of the vertex. -/
theorem valueAtLast_heq {I : Type u} [Category.{0} I] {G : I ⥤ SSet.{u}} {m : ℕ}
    (s : Canon.RelativeNerve.Simplex G m) {c c' : I} (h : s.base.obj (Fin.last m) = c)
    (h' : s.base.obj (Fin.last m) = c') :
    HEq (Canon.RelativeNerve.valueAtLast s h) (Canon.RelativeNerve.valueAtLast s h') := by
  subst h h'
  rfl

end InfinityCat.Rectification

namespace HigherBord

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} (hq : IsGood q)
  {F : FrOp.{u + 1} n ⟶ V} (hF : IsSymMonFunctor (FrOp.proj n) q F)
  {Fl : FrOp.{u + 1} n ⟶ elements q} (hl : Fl ≫ elementsToTotal q = F)

include hl in
/-- The values at boxes of a map on families of pieces and of slice sections giving a cell which
is the chiral homology of the bordism. -/
theorem exists_transformation_boxes [Quasicategory V]
    {D : Canon.DiscAlgebra n (symmetricMonoidal hq.isSymmetricMonoidal)}
    {K : MultiSimplex (n + 1)}
    (b : ((Canon.PBordFr n).obj
      (Canon.SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj K))) _⦋0⦌)
    (c : (((symmetricMonoidal hq.isSymmetricMonoidal).moritaGamma n).obj
      (Canon.SegalGamma.mk 1, op K)) _⦋0⦌)
    (hb : D.IsChiralHomologyOfBordism K b c)
    (hext : D.IsChiralHomologyExtension (b.family.isBordismFamily_total.thickenedManifold b.str)
      (DiscsAndOpens.sectionOfFrOpLift
        (b.family.isBordismFamily_total.thickenedManifold b.str)
        (ContinuousLinearMap.id ℝ _) Function.injective_id hF hl))
    (L : NDelta.over.{u + 1} ((MultiSimplex.firstIndices n).obj K) ⟶
      (gammaSections q n).obj (1 : ℕ))
    (hs : AreNaturallyEquivalentOver
      (HigherCat.Bridge.diagramBase
        (((symmetricMonoidal hq.isSymmetricMonoidal).gridDiagram n).obj (Canon.SegalGamma.mk 1)))
      (L ≫ (gammaToRelative q n).app (1 : ℕ) ≫ Canon.RelativeNerve.mapNat
        ((gammaDiagramsIso hq.isSymmetricMonoidal n).inv.app (1 : ℕ)))
      ((HigherCat.Bridge.overChainIso ((MultiSimplex.firstIndices n).obj K)).hom ≫
        (Canon.RelativeNerve.sectionEquiv (c.1.atVertex 0 0)).1)) :
    let T := Canon.Bordism.CutBoxes.toOver ((MultiSimplex.firstIndices n).obj K) b.family.intervals
    let P := Canon.Bordism.CutBoxes.pieces
      (b.family.isBordismFamily_total.thickenedManifold b.str)
      ((MultiSimplex.firstIndices n).obj K) b.family.intervals
    let M := SSet.uliftFunctor.{u + 1, 0}.map (nerveMap T) ≫
      (HigherCat.Bridge.overChainIso ((MultiSimplex.firstIndices n).obj K)).inv ≫ L
    ∃ H : SSet.uliftFunctor.{u + 1, 0}.obj (nerve _) ⊗ Δ[1] ⟶ V,
      ι₀ ≫ H = (SSet.uliftFunctor.{u + 1, 0}.map (nerveMap P ≫
          (DiscsAndOpens.ofOpens _).ofNerve) ≫
        DiscsAndOpens.upToFrOp.{u + 1} (b.family.isBordismFamily_total.thickenedManifold b.str)
          (ContinuousLinearMap.id ℝ _) Function.injective_id) ≫ F ∧
      ι₁ ≫ H = M ≫ alongToTotal q ((gammaIndex n).obj (1 : ℕ)) ∧
      IsInvertibleTransformation H ∧
      ∀ v, q.app _ (track H v) = ComposableArrows.mk₁ ((cellIndexIso.{u + 1} n).inv.app
        (((M ≫ alongBase q ((gammaIndex n).obj (1 : ℕ))).app _ v :
          ComposableArrows (DeltaN.{u + 1} n)ᵒᵖ 0).obj 0)) := by
  intro T P M
  have hm := hq.isSymmetricMonoidal
  let Mf := b.family.isBordismFamily_total.thickenedManifold b.str
  let S := symmetricMonoidal hm
  obtain ⟨H₀, hH₀, hc⟩ := hb
  let j₀ := lift (𝟙 (nerve (Canon.Bordism.CutBoxes ((MultiSimplex.firstIndices n).obj K)
    b.family.intervals))) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm
      (0 : Fin ((K (Fin.last n)).len + 1))) :
      _ ⟶ (SSet.stdSimplex.obj (K (Fin.last n)) : SSet.{0}))
  let φ := fst (nerve (Canon.Bordism.CutBoxes ((MultiSimplex.firstIndices n).obj K)
      b.family.intervals)) (SSet.stdSimplex.obj (K (Fin.last n))) ≫
    nerveMap P ≫ (DiscsAndOpens.ofOpens Mf).ofNerve
  have h₁ := ((((hH₀.isEquivalentTo hq.isGood_straighten hext).symm S.isQuasicategory).pullback
    φ).trans S.isQuasicategory hc).pullback j₀
  have hj : j₀ ≫ φ = nerveMap P ≫ (DiscsAndOpens.ofOpens Mf).ofNerve := by
    rw [← Category.assoc]
    exact congrArg (· ≫ (nerveMap P ≫ (DiscsAndOpens.ofOpens Mf).ofNerve))
      (CartesianMonoidalCategory.lift_fst _ _) |>.trans (Category.id_comp _)
  have hb' : (j₀ ≫ φ) ≫ (DiscsAndOpens.toGamma Mf).toNerve = nerveMap (boxCells T) := by
    rw [hj]
    exact DiscsAndOpens.pieces_ofOpens_toNerve Mf _ _
  let j := SSet.uliftFunctor.{u + 1, 0}.map (nerveMap P ≫ (DiscsAndOpens.ofOpens Mf).ofNerve) ≫
    DiscsAndOpens.upToFrOp.{u + 1} Mf (ContinuousLinearMap.id ℝ _) Function.injective_id
  have hp : j ≫ FrOp.proj n = SSet.uliftFunctor.map (nerveMap (boxCells T)) ≫ segalNerve := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (DiscsAndOpens.upToFrOp_proj Mf (ContinuousLinearMap.id ℝ _) Function.injective_id)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ segalNerve) ?_)
    exact (Functor.map_comp _ _ _).symm.trans (congrArg SSet.uliftFunctor.{u + 1, 0}.map
      (DiscsAndOpens.pieces_ofOpens_toNerve Mf _ _))
  obtain ⟨H, e₀, e₁, hH, hv⟩ := exists_transformation_of_cellSection hm (c.1.atVertex 0 0) T L hs
    (j ≫ Fl) (Canon.lift_comp_base hF hl hp) (h₁.congr
      ((Category.assoc _ _ _).symm.trans hb')
      (fun {m} σ => valueAtLast_heq (G := straighten q)
        ((elementsToRelativeNerve q).app m ((j ≫ Fl).app m (upSimplex σ))) _ _)
      (fun {m} σ => by
        refine heq_of_eq ?_
        refine congrArg ((S.diagram.map (Canon.SegalGamma.oneSmash _)).app m) ?_
        exact eq_of_heq (NerveSection.app_heq c.1 (Prod.ext rfl (Prod.ext rfl
          (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))))))
  exact ⟨H, e₀.trans (Canon.lift_comp_total hl j), e₁, hH, hv⟩

end HigherBord
