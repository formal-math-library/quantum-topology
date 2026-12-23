/-
Slice sections along appending a block of coordinates.
-/
import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveFamily
import Canon.Bridge.Proofs.HigherCat.Morita.Reindexing
import Canon.Bridge.Proofs.InfinityCat.Powers.SwapBlocks
import Canon.Bridge.Proofs.InfinityCat.Rectification.AlongSections
import Canon.Lemmas.HigherCat.SlicePowerMap

/-!
# The powers of an infinity-category with `n + m` tensor products and relative nerves

For an object `J` of `Δᵐ` the slice sections along appending `J` map naturally in `J`, over the
base, to the `J`-th power, by a categorical equivalence, and to the relative nerve of the rectified
diagram there, which is an outer value of the rectification with the last `m` directions first.

## Main definitions and results

* `InfinityCat.Rectification.deltaSections`, `deltaToPower`, `deltaToRelative`.
* `InfinityCat.Rectification.isCategoricalEquivalence_deltaToPower`.
* `InfinityCat.Rectification.deltaDiagramsIso`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CategoryTheory.Prod

namespace InfinityCat.Rectification

noncomputable section

variable {n m : ℕ} {C' : SSet.{u}} (p' : C' ⟶ NDelta.{u} (n + m))

/-- Appending an object of `Δᵐ`, natural in it. -/
def deltaIndex (n m : ℕ) :
    (Fin m → SimplexCategory)ᵒᵖ ⥤ (DeltaN.{u} n)ᵒᵖ ⥤ (DeltaN.{u} (n + m))ᵒᵖ :=
  Functor.curry.obj (DeltaN.appendBase.{u} n m)

/-- The functor defining the base map of the `J`-th power. -/
abbrev sliceIndex (n : ℕ) (J : Fin m → SimplexCategory) :
    (Over (DeltaN.of.{u} J))ᵒᵖ × (DeltaN.{u} n)ᵒᵖ ⥤ (DeltaN.{u} (n + m))ᵒᵖ :=
  ((Over.forget (DeltaN.of.{u} J)).op.prod (𝟭 (DeltaN.{u} n)ᵒᵖ)) ⋙
    CategoryTheory.Prod.swap _ _ ⋙ (prodOpEquiv (DeltaN.{u} n)).inverse ⋙
      (DeltaN.append.{u} n m).op

/-- The appended map into `J`. -/
def sliceArrow (n : ℕ) (J : (Fin m → SimplexCategory)ᵒᵖ) :
    CategoryTheory.Prod.snd (Over (DeltaN.of.{u} J.unop))ᵒᵖ (DeltaN.{u} n)ᵒᵖ ⋙
        (deltaIndex n m).obj J ⟶
      sliceIndex n J.unop where
  app y := ((DeltaN.append.{u} n m).map (Prod.mkHom (𝟙 y.2.unop) y.1.unop.hom :
    (y.2.unop, y.1.unop.left) ⟶ (y.2.unop, DeltaN.of.{u} J.unop))).op
  naturality y y' g := by
    refine Quiver.Hom.unop_inj (((DeltaN.append.{u} n m).map_comp _ _).symm.trans
      (Eq.trans ?_ ((DeltaN.append.{u} n m).map_comp _ _)))
    refine congrArg (DeltaN.append.{u} n m).map (Prod.ext ?_ ?_)
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.comp_id _).trans (Over.w g.1.unop).symm

/-- Slice sections along appending, as a functor on the opposite of `Δᵐ`. -/
def deltaSections : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  deltaIndex.{u} n m ⋙ alongFunctor p'

/-- Their projection to the base. -/
abbrev deltaSections.proj (J : (Fin m → SimplexCategory)ᵒᵖ) :
    (deltaSections p').obj J ⟶ NDelta.{u} n :=
  alongBase p' ((deltaIndex n m).obj J)

/-- Slice sections along appending `J` give sections of the power. -/
def deltaToPower : deltaSections p' ⟶ slicePowerFunctor n p' where
  app J := alongToSections p' (sliceArrow n J)
  naturality J J' f := by
    refine (cancel_mono (slicePower n p' J'.unop).ι).1 ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_
      ((congrArg (_ ≫ ·) (slicePowerMap_ι p' f.unop).symm).trans (Category.assoc _ _ _).symm))
    exact alongMap_alongToSections (Over.map ((DeltaN.lift.{u} m).map f.unop)).op
      ((deltaIndex n m).map f) (sliceArrow n J) (sliceArrow n J') fun x a => by
        refine Quiver.Hom.unop_inj (((DeltaN.append.{u} n m).map_comp _ _).symm.trans
          (congrArg (DeltaN.append.{u} n m).map (Prod.ext ?_ rfl)))
        exact Category.id_comp _

/-- It lies over the base. -/
theorem deltaToPower_proj (J : (Fin m → SimplexCategory)ᵒᵖ) :
    (deltaToPower p').app J ≫ slicePower.proj n p' J.unop = deltaSections.proj p' J :=
  alongToSections_base (sliceArrow n J)

/-- It is a categorical equivalence at every object. -/
theorem isCategoricalEquivalence_deltaToPower (hp : IsCoCartesianFibration p')
    (J : (Fin m → SimplexCategory)ᵒᵖ) :
    IsCategoricalEquivalence_o ((deltaToPower p').app J) := by
  have hG : (deltaIndex n m).obj J = Functor.prod' ((Functor.const (DeltaN.{u} n)ᵒᵖ).obj
      (op (Over.mk (𝟙 (DeltaN.of.{u} J.unop))))) (𝟭 _) ⋙ sliceIndex n J.unop :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun a b g => by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      rfl
  refine isCategoricalEquivalence_alongToSections hp
    (initialOpOfTerminal Over.mkIdTerminal) (sliceArrow n J) hG fun a => ?_
  exact Quiver.Hom.unop_inj ((DeltaN.append.{u} n m).map_id _)

/-- The rectified diagrams on the appended objects. -/
def deltaDiagrams : (Fin m → SimplexCategory)ᵒᵖ ⥤ (Canon.MultiSimplex n)ᵒᵖ ⥤ SSet.{u} :=
  deltaIndex.{u} n m ⋙ (Functor.whiskeringRight _ _ _).obj (straighten p') ⋙
    (Functor.whiskeringLeft _ _ _).obj (DeltaN.lift.{u} n).op

/-- The rectified diagrams are the outer values of the rectification with the appended directions
first. -/
def deltaDiagramsIso (hp : IsDeltaMonoidal (n + m) p') :
    deltaDiagrams p' ≅ (enMonoidal hp).swapBlocks.outerDiagram :=
  Functor.curry.mapIso (NatIso.ofComponents
    (F := (𝟭 _).prod (DeltaN.lift.{u} n).op ⋙ DeltaN.appendBase n m ⋙ straighten p')
    (G := (prodOpEquiv (Canon.MultiSimplex m)).inverse ⋙ (Canon.MultiSimplex.joinIndex m n).op ⋙
      (enMonoidal hp).swapBlocks.diagram)
    (fun x => (straighten p').mapIso
      ((DeltaN.appendJoinIso.{u} n m).app (x.1.unop, x.2.unop)).symm.op)
    fun f => by
      refine ((straighten p').map_comp _ _).symm.trans
        (Eq.trans ?_ ((straighten p').map_comp _ _))
      exact congrArg (straighten p').map (Quiver.Hom.unop_inj
        ((DeltaN.appendJoinIso.{u} n m).inv.naturality (Prod.mkHom f.1.unop f.2.unop)).symm))

/-- Slice sections along appending give simplices of the relative nerve. -/
def deltaToRelative :
    deltaSections p' ⟶ HigherCat.Bridge.diagramFamily (deltaDiagrams p') where
  app J := alongToRelativeNerve p' ((deltaIndex n m).obj J) ≫
    (HigherCat.Bridge.reindexIso ((deltaIndex n m).obj J ⋙ straighten p')).inv
  naturality J J' f := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (alongMap_alongToRelativeNerve ((deltaIndex n m).map f))).trans ?_)
    rfl

/-- It lies over the base. -/
theorem deltaToRelative_diagramBase (J : (Fin m → SimplexCategory)ᵒᵖ) :
    (deltaToRelative p').app J ≫ HigherCat.Bridge.diagramBase ((deltaDiagrams p').obj J) =
      deltaSections.proj p' J :=
  alongToRelativeNerve_base (p := p') (G := (deltaIndex n m).obj J)

end

end InfinityCat.Rectification
