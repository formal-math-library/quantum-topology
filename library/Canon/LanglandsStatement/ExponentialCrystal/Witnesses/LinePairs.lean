import Canon.Lemmas.InfinityCat.CoherentTransformation
import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.LineTuples
import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.PlanePoints

/-!
# Lines at the points of the plane

The exponentials of the displacements of both coordinates give pairs of lines over the points of the
plane, and each map of positions gives tuples of products of these lines.  The maps from the pairs
of lines to the products are natural.

## Main definitions and results

* `LanglandsStatement.PlanePoint.toLines β`: the products of the lines along a map of positions.
* `LanglandsStatement.PlanePoint.isNatural_pairMap`: the natural maps.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve InfinityCat

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

namespace CyclePoint

variable {X Y : CyclePoint k} {d : SimplexCategoryᵒᵖ}

/-- The maps of lines of a path multiply by its end. -/
theorem inclusion_frameSimplex (p : (paths X Y).obj d) :
    ((Frame.inclusion k PUnit.{u + 1}).map X.alg Y.alg).app d (frameSimplex p) =
      lineSimplex (m := 1) (n := 1) p.1.1 (𝟙 _) fun _ => p.2.value := by
  refine eq_lineSimplex _ (algebraPart_frameSimplex p) ((frameSimplex p).2.2 d _) fun j =>
    Eq.trans ?_ (congrFun (congrFun (simplexMatrix_frameSimplex p) PUnit.unit) PUnit.unit)
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine Subtype.ext (Eq.trans ?_ (Frame.coe_matrix _ _ _ _).symm)
  exact congrArg (fun z : PUnit.{u + 1} →₀ ((tensorForms Y.alg.1).obj d).obj.carrier =>
    z PUnit.unit) (SemifreeTuple.coe_genValue (X := frameTuple PUnit X.alg)
      ((frameSimplex p).1.app d (𝟙 d)) (Frame.fibre_eq _ ((frameSimplex p).2.2 d _)) PUnit.unit
        (lineGens 1 X.alg d) rfl).symm

end CyclePoint

namespace PlanePoint

variable {X Y Z : PlanePoint k} {d d' : SimplexCategoryᵒᵖ}

/-- The ends of the two paths. -/
def values (q : (paths X Y : SSet.{u}).obj d) : Fin 2 → levelCycles Y.alg d :=
  ![q.1.1.2.value, q.1.2.2.value]

/-- The ends of restricted pairs of paths. -/
theorem values_map (θ : d ⟶ d') (q : (paths X Y : SSet.{u}).obj d) (j : Fin 2) :
    values ((paths X Y : SSet.{u}).map θ q) j =
      zeroCyclesMap ((tensorForms Y.alg.1).map θ) (values q j) := by
  fin_cases j
  · exact IsExpPath.value_map _ q.1.1.2
  · exact IsExpPath.value_map _ q.1.2.2

/-- The ends of the constant paths. -/
theorem values_id (X : PlanePoint k) (d : SimplexCategoryᵒᵖ) (j : Fin 2) :
    values (idPaths X d) j = 1 := by
  fin_cases j <;> exact IsExpPath.value_one

/-- The ends of composites. -/
theorem values_comp (p : (paths X Y : SSet.{u}).obj d) (q : (paths Y Z : SSet.{u}).obj d)
    (j : Fin 2) : values (compPaths p q) j =
      zeroCyclesMap (CyclePoint.component (X := Y.left) (Y := Z.left) q.1.1.1.1) (values p j) *
        values q j := by
  fin_cases j
  · exact (IsExpPath.value_mul (p.1.1.2.map (CyclePoint.component q.1.1.1.1)) q.1.1.2).trans
      (congrArg (· * _) (IsExpPath.value_map _ p.1.1.2))
  · refine (IsExpPath.value_mul (p.1.2.2.map (CyclePoint.component q.1.2.1.1)) q.1.2.2).trans
      (congrArg (· * _) ((IsExpPath.value_map _ p.1.2.2).trans ?_))
    exact congrArg (fun F => zeroCyclesMap (CyclePoint.component F) p.1.2.2.value) q.2.symm

variable {n : ℕ} (β : FinPtd.of.{u} 2 ⟶ FinPtd.of n)

/-- The maps of lines that multiply by products of the ends of the two paths. -/
def linesSimplex (q : (paths X Y : SSet.{u}).obj d) :
    (tupleMaps (lineTuple n X.alg) (lineTuple n Y.alg) : SSet.{u}).obj d :=
  lineSimplex q.1.1.1.1 (𝟙 _) fun l => ∏ j ∈ Koszul.fibre β l, values q j

/-- The maps of lines commute with restriction. -/
theorem linesSimplex_map (θ : d ⟶ d') (q : (paths X Y : SSet.{u}).obj d) :
    linesSimplex β ((paths X Y : SSet.{u}).map θ q) =
      (tupleMaps (lineTuple n X.alg) (lineTuple n Y.alg) : SSet.{u}).map θ (linesSimplex β q) := by
  refine Eq.trans ?_ (lineSimplex_map _ _ _ θ).symm
  refine congrArg (lineSimplex _ _) (funext fun l => ?_)
  exact (Finset.prod_congr rfl fun j _ => values_map θ q j).trans (map_prod _ _ _).symm

/-- The constant paths give the identity of the lines. -/
theorem linesSimplex_id (X : PlanePoint k) (d : SimplexCategoryᵒᵖ) :
    linesSimplex β (idPaths X d) = sId (C := (moduleTuples k).Obj) (lineTuple n X.alg) d := by
  refine Eq.trans ?_ (lineSimplex_id n X.alg d)
  refine congrArg (lineSimplex _ _) (funext fun l => ?_)
  exact Finset.prod_eq_one fun j _ => values_id X d j

/-- Composites of pairs of paths give composites of maps of lines. -/
theorem linesSimplex_comp (p : (paths X Y : SSet.{u}).obj d) (q : (paths Y Z : SSet.{u}).obj d) :
    linesSimplex β (compPaths p q) = sComp (C := (moduleTuples k).Obj) (X := lineTuple n X.alg)
      (Y := lineTuple n Y.alg) (Z := lineTuple n Z.alg) (linesSimplex β p) (linesSimplex β q) := by
  refine Eq.trans ?_ (lineSimplex_comp _ _ _ _ _ _).symm
  refine congrArg (lineSimplex _ _) (funext fun l => ?_)
  rw [ModuleTuple.fibre_id (n := FinPtd.of.{u} n) l, Finset.prod_singleton]
  refine (Finset.prod_congr rfl fun j _ => values_comp p q j).trans ?_
  exact Finset.prod_mul_distrib.trans (congrArg (· * _) (map_prod _ _ _).symm)

/-- The products of the lines of both coordinates along a map of positions. -/
def toLines : EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} (PlanePoint k))
    (moduleTuples k).Obj where
  obj X := lineTuple n (ForgetEnrichment.to SSet.{u} X).alg
  map X Y :=
    { app := fun d => ↾fun q => linesSimplex β q
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ (linesSimplex_map β θ) }
  map_id X := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_)
    exact linesSimplex_id β (ForgetEnrichment.to SSet.{u} X) d
  map_comp X Y Z := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact linesSimplex_comp β p.1 p.2

/-- The map from the pair of free modules that takes the generators to generators. -/
def pairMap (R : (semifreeAlgebras k).Obj) :
    @Quiver.Hom (moduleTuples k).Obj _ (lineTuple 2 R) (lineTuple n R) :=
  (homEquiv' (C := (moduleTuples k).Obj) _ _).symm (lineSimplex (sId R (op ⦋0⦌)) β fun _ => 1)

/-- The constant simplices at the map from the pair of lines. -/
theorem constSimplex_pairMap (R : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ) :
    constSimplex (pairMap β R) d = lineSimplex (sId R d) β fun _ => 1 := by
  refine (congrArg ((sHom (C := (moduleTuples k).Obj) (lineTuple 2 R) (lineTuple n R)).map
    (d.unop.const ⦋0⦌ 0).op) (Equiv.apply_symm_apply _ _)).trans ?_
  refine (lineSimplex_map _ _ _ _).trans ?_
  exact congrArg₂ (fun ψ v => lineSimplex ψ β v)
    (NatTrans.naturality_apply (eId SSet R) (d.unop.const ⦋0⦌ 0).op PUnit.unit).symm
      (funext fun _ => map_one _)

/-- **The maps from the pairs of lines to their products are natural.** -/
theorem isNatural_pairMap : IsNatural (F₀ := toLines (k := k) (𝟙 (FinPtd.of.{u} 2)))
    (F₁ := toLines β) fun X => pairMap β (ForgetEnrichment.to SSet.{u} X).alg := by
  intro X Y d q
  refine (congrArg (fun s => sComp (C := (moduleTuples k).Obj) s (linesSimplex β q))
    (constSimplex_pairMap β (ForgetEnrichment.to SSet.{u} X).alg d)).trans
      ((lineSimplex_comp _ _ _ _ _ _).trans (Eq.trans ?_ ((congrArg (sComp
        (C := (moduleTuples k).Obj) (linesSimplex (𝟙 (FinPtd.of.{u} 2)) q)) (constSimplex_pairMap β
          (ForgetEnrichment.to SSet.{u} Y).alg d)).trans (lineSimplex_comp _ _ _ _ _ _)).symm))
  refine lineSimplex_congr ((sId_comp _).trans (sComp_id _).symm)
    ((Category.comp_id β).trans (Category.id_comp β).symm) (funext fun l => ?_)
  rw [Finset.prod_const_one, map_one, one_mul, mul_one]
  refine Subtype.ext (congrArg Subtype.val (Finset.prod_congr rfl fun j _ => ?_))
  rw [ModuleTuple.fibre_id (n := FinPtd.of.{u} 2) j, Finset.prod_singleton]

end PlanePoint

end LanglandsStatement
