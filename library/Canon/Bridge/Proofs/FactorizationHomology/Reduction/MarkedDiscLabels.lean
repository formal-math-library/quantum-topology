/-
Planes of the reading of marked surfaces read in labels.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.DiscLabels
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedCocone
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PlanesPair
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PointSiteUnits

/-!
# The planes of the reading, in labels

Coordinates of planes at the families without marks put labels at the plane, two planes and no
plane of the reading of marked surfaces. With the cells of strips the exchange of two discs is the
braiding of the labels and no disc beside a disc is the unitor.

## Main definitions

* `FactorizationHomology.Bridge.markedLabels`: the discs in labels; `markedLabelIso`.

## Main results

* `markedLabels_braid`: the exchange is the braiding.
* `markedLabels_unitDisc_last`, `markedLabels_unitDisc_first`: no disc is the unit.
-/

universe w uA vA

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve
open FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  {A : Type uA} [Category.{vA} A]

/-- The planes of the reading of marked surfaces, in labels. -/
def markedLabels (β : Path planesMulHom.{w + 1} (crossHom plane plane ≫ planesMulHom))
    (K : PlaneCoordinates (unmarkedPart 𝔾) A) : DiscLabels (planeOperations h hG β) K where
  ofOne := 𝟙 (markedOne plane)
  ofTwo := planesPairHom
  ofTwo_fst := planesPairHom_fst.trans (Category.comp_id _).symm
  ofTwo_snd := planesPairHom_snd.trans (Category.comp_id _).symm
  ofTwo_mul := planesPairHom_mul.trans (Category.comp_id _).symm
  ofNone := dropMembers _
  ofNone_one := markedHom_ext fun i => i.elim0

/-- The labels at the plane are the coordinate of one plane. -/
def markedLabelIso (β : Path planesMulHom.{w + 1} (crossHom plane plane ≫ planesMulHom))
    (K : PlaneCoordinates (unmarkedPart 𝔾) A) :
    (markedLabels h hG β K).label ≅ K.one :=
  Functor.isoWhiskerLeft K.one ((markedReading 𝔾).mapId ⟨markedOne plane, trivial⟩) ≪≫
    K.one.rightUnitor

/-- The exchange of two planes, seen without marks, is the isotopy of the braiding. -/
theorem planesPairHom_turned (t : unitInterval) :
    planesPairHom.{w} ≫ planesTurned (Real.pi * t) =
      unmarkedFamilies.map (braidIsotopy t).toHom := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact comp_pairTo_zero (A := plane.{w + 1}) (B := plane.{w + 1})
      (T := unmarkedFamilies.obj (planes.{w + 1} 2)) (i := (0 : Fin 2))
      (unmarkedFunctor.map (planeTurned
        (Surface.planeProd IncreasingMap.negExp IncreasingMap.id) (Real.pi * t)))
      (unmarkedFunctor.map (planeTurned
        (Surface.planeProd IncreasingMap.exp IncreasingMap.id) (Real.pi * t)))
      (disjoint_planeTurned disjoint_halves _) (fun _ hq => absurd hq (Finset.notMem_empty _))
      (𝟙 plane) (Category.id_comp _)
  · exact comp_pairTo_one (A := plane.{w + 1}) (B := plane.{w + 1})
      (T := unmarkedFamilies.obj (planes.{w + 1} 2)) (i := (1 : Fin 2))
      (unmarkedFunctor.map (planeTurned
        (Surface.planeProd IncreasingMap.negExp IncreasingMap.id) (Real.pi * t)))
      (unmarkedFunctor.map (planeTurned
        (Surface.planeProd IncreasingMap.exp IncreasingMap.id) (Real.pi * t)))
      (disjoint_planeTurned disjoint_halves _) (fun _ hq => absurd hq (Finset.notMem_empty _))
      (𝟙 plane) (Category.id_comp _)

variable [MonoidalCategory A] [BraidedCategory A] [Canon.BalancedBraided A]
  {K : PlaneCoordinates (unmarkedPart 𝔾) A} {S : StripMultiplication K}
  (hS : S.HasCells (fun a b c => α_ a b c) (fun a => λ_ a) (fun a => ρ_ a) (fun a b => β_ a b)
    fun a => Canon.BalancedBraided.twist a)

include hS in
/-- **The exchange of two discs of the reading is the braiding of the labels.** -/
theorem markedLabels_braid (a b : A) :
    ((planeOperations h hG planesBraidPath).braid ((markedLabels h hG _ K).label.obj a)
          ((markedLabels h hG _ K).label.obj b)).hom ≫
        ((markedLabels h hG planesBraidPath K).mulIso S b a).hom =
      ((markedLabels h hG planesBraidPath K).mulIso S a b).hom ≫
        (markedLabels h hG planesBraidPath K).label.map (β_ a b).hom :=
  (markedLabels h hG planesBraidPath K).braid_mulIso S hS
    (fun t => (planesPairHom_turned t).trans (Category.comp_id _).symm) a b

include hS in
/-- **No disc after a disc at the marked point is the right unitor of the labels.** -/
theorem markedLabels_unitDisc_last (a : A) :
    ((pointLastNone h hG).unitDisc ((markedLabels h hG planesBraidPath K).label.obj a)).hom =
      ((planeOperations h hG planesBraidPath).mul.obj _).map
          ((markedLabels h hG planesBraidPath K).oneIso S).hom ≫
        ((markedLabels h hG planesBraidPath K).mulIso S a (𝟙_ A)).hom ≫
          (markedLabels h hG planesBraidPath K).label.map (ρ_ a).hom :=
  (markedLabels h hG planesBraidPath K).unitRight_eq S hS (pointLastNone h hG).addOne_fst
    (pointLastNone h hG).addOne_snd (pointLastNone h hG).unitDiscPath
    (fun t => (Category.id_comp _).trans ((pointLastNone_unitDiscPath h hG t).trans
      (Category.comp_id _).symm)) a

include hS in
/-- **No disc before a disc at the marked point is the left unitor of the labels.** -/
theorem markedLabels_unitDisc_first (a : A) :
    ((pointFirstNone h hG).unitDisc ((markedLabels h hG planesBraidPath K).label.obj a)).hom =
      ((planeOperations h hG planesBraidPath).mul.map
          ((markedLabels h hG planesBraidPath K).oneIso S).hom).app _ ≫
        ((markedLabels h hG planesBraidPath K).mulIso S (𝟙_ A) a).hom ≫
          (markedLabels h hG planesBraidPath K).label.map (λ_ a).hom :=
  (markedLabels h hG planesBraidPath K).unitLeft_eq S hS (pointFirstNone h hG).addOne_fst
    (pointFirstNone h hG).addOne_snd (pointFirstNone h hG).unitDiscPath
    (fun t => (Category.id_comp _).trans ((pointFirstNone_unitDiscPath h hG t).trans
      (Category.comp_id _).symm)) a

end FactorizationHomology.Bridge

end
