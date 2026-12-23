/-
States on a closed curve as 2-morphisms.
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.Fillings
import Canon.HigherFusion.GappedBoundary.FramedCircle
import Canon.Lemmas.HigherCat.Suspension

/-!
# States as 2-morphisms

The states on a closed curve are cells with strictly prescribed faces, while the morphisms of a
higher category are computed by homotopy fibres. For a diagram with a single cell over `⟨0⟩` in
every level the states map to the 2-morphisms from the identity of the unit to the value of the
curve, with constant paths. So notions for 2-morphisms apply to states.

## Main definitions

* `AdditionalLemmas.loopCells R m`: the arrows over `m` whose two ends are the unit.
* `AdditionalLemmas.bordLoop p h`: a bordism from the empty manifold to itself as such an arrow.
* `AdditionalLemmas.Fillings.toTwoHom`: the states on a closed curve as 2-morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open CartesianMonoidalCategory (lift comp_lift)
open scoped Prod

noncomputable section

namespace AdditionalLemmas

variable {n : ℕ}

/-- The map to the point. -/
def toPoint (W : NUpleSimplicialSpace.{u} n) : W ⟶ (Functor.const _).obj Δ[0] where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Cells whose two ends are the degenerate images of `x` and `y`, as arrows from `x` to `y` with
constant paths. -/
def toHomSpace {X : NUpleSimplicialSpace.{u} (n + 1)} {W : NUpleSimplicialSpace.{u} n} {x y : X.Obj}
    (a : W ⟶ X.curry _⦋1⦌)
    (h₀ : a ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = toPoint W ≫ X.objPoint x)
    (h₁ : a ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = toPoint W ≫ X.objPoint y) :
    W ⟶ X.homSpace x y :=
  hoPullbackFunctor.lift (a := a) (b := toPoint W) (by rw [comp_lift, comp_lift, h₀, h₁])

variable (R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)) (m : SegalGamma)

/-- The structure maps of the grids in the first direction. -/
theorem grids_map_left {a a' : SimplexCategoryᵒᵖ} (α : a ⟶ a') (b : SimplexCategoryᵒᵖ) :
    (grids R).map (𝟙 m ×ₘ α ×ₘ 𝟙 b) = (curryMap ((R.obj m).curry.map α)).app b := by
  simp [grids, curryMap_id]

/-- The structure maps of the grids in the second direction. -/
theorem grids_map_right (a : SimplexCategoryᵒᵖ) {b b' : SimplexCategoryᵒᵖ} (β : b ⟶ b') :
    (grids R).map (𝟙 m ×ₘ 𝟙 a ×ₘ β) = ((R.obj m).curry.obj a).curry.map β := by
  simp [grids, curryMap_id]

/-- The maps of the grids that change the labels. -/
theorem grids_map_gamma {m m' : SegalGamma} (γ : m ⟶ m') (a b : SimplexCategoryᵒᵖ) :
    (grids R).map (γ ×ₘ 𝟙 (a, b)) = (curryMap ((curryMap (R.map γ)).app a)).app b := by
  simp [grids]

/-- The end `i` of an arrow `T` over `m` is a cell of the unit. -/
def HasUnitEnd {k l} (T : (((R.obj m).curry _⦋1⦌).obj k).obj l) (i : Fin 2) : Prop :=
  ∃ x, (((curryMap (R.map (SegalGamma.unitHom m))).app (op ⦋0⦌)).app k).app l x =
    (((R.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app k).app l T

/-- The arrows of `R` over `m` whose two ends are cells of the unit. -/
def loopCells : NUpleSimplicialSpace.{u} (n + 1) :=
  subdiagram ((R.obj m).curry _⦋1⦌) (fun k =>
    { obj l := {T | ∀ i, HasUnitEnd R m T i}
      map θ T hT i := by
        obtain ⟨x, hx⟩ := hT i
        refine ⟨((((R.obj (0 : ℕ)).curry.obj (op ⦋0⦌)).obj k).map θ) x, ?_⟩
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hx] })
    fun {k k'} φ l T hT i => by
      obtain ⟨x, hx⟩ := hT i
      exact ⟨(((R.obj (0 : ℕ)).curry.obj (op ⦋0⦌)).map φ).app l x,
        (congrArg (fun t => t.app l x)
          (((curryMap (R.map (SegalGamma.unitHom m))).app (op ⦋0⦌)).naturality φ)).trans
        ((congrArg _ hx).trans (congrArg (fun t => t.app l T) (((R.obj m).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).naturality φ)).symm)⟩

/-- The inclusion of the arrows with the unit at both ends. -/
def loopCellsι : loopCells R m ⟶ (R.obj m).curry _⦋1⦌ where
  app _ := SSet.Subcomplex.ι _
  naturality _ _ _ := rfl

variable {R m} (hR : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
  (e : (R.obj (0 : ℕ)).Obj)

/-- The arrows with the unit at both ends, as endomorphisms of the unit. -/
def loopCellsToHom : loopCells R m ⟶ (R.obj m).homSpace (gammaBase R e m) (gammaBase R e m) :=
  have h (i : Fin 2) : loopCellsι R m ≫
      (R.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
        toPoint _ ≫ (R.obj m).objPoint (gammaBase R e m) := by
    ext k l T
    obtain ⟨x, hx⟩ := T.2 i
    have := hR (op ((consFunctor (n + 1)).obj (⦋0⦌, k.unop))) l
    refine hx.symm.trans ?_
    rw [← objPoint_comp_curryMap]
    exact congrArg _ (Subsingleton.elim (α := ((R.obj (0 : ℕ)).obj _).obj l) _ _)
  toHomSpace _ (h 0) (h 1)

/-- A strict functor keeps arrows with the unit at both ends. -/
def loopCellsMap {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (f : A ⟶ R) :
    loopCells A m ⟶ loopCells R m where
  app k := SSet.Subcomplex.lift (SSet.Subcomplex.ι _ ≫ ((curryMap (f.app m)).app (op ⦋1⦌)).app k)
    (by
      rintro l _ ⟨T, rfl⟩ i
      obtain ⟨x, hx⟩ := T.2 i
      refine ⟨(((curryMap (f.app (0 : ℕ))).app (op ⦋0⦌)).app k).app l x, ?_⟩
      have h₁ := congrArg (fun t => (((curryMap t).app (op ⦋0⦌)).app k).app l x)
        (f.naturality (SegalGamma.unitHom m))
      have h₂ := congrArg (fun t => (t.app k).app l T.1)
        (curryMap_naturality (f.app m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
      exact h₁.symm.trans ((congrArg _ hx).trans h₂))
  naturality k k' φ := by
    ext l T
    exact Subtype.ext (congrArg (fun t => t.app l T.1)
      (((curryMap (f.app m)).app (op ⦋1⦌)).naturality φ))

/-- A bordism from the empty manifold to itself, as an arrow with the unit at both ends. -/
def bordLoop (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op HigherFusion.arrowLevel)) _⦋0⦌)
    (h : HigherFusion.HasEmptyEnds p) : (loopCells (PBordFrGamma 3 3) (1 : ℕ)).Obj :=
  ⟨p, fun i => by
    let q := ((((PBordFrGamma 3 3).obj (1 : ℕ)).map (HigherFusion.endHom i).op).app (op ⦋0⦌)) p
    refine ⟨⟨(q.1.1, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩, ?_⟩
    refine Subtype.ext (Prod.ext rfl (Eq.trans ?_ (h i).symm))
    funext β
    refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨β', -⟩ := Set.mem_iUnion.1 hz
    exact β'.elim0⟩

/-- The identity of the unit. -/
def unitLoop : (loopCells R m).Obj :=
  ⟨((R.map (SegalGamma.unitHom m)).app _).app _ (((R.obj (0 : ℕ)).map (toZero _).op).app _ e), by
    intro i
    have h := congrArg (fun t => (t.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)
      (((R.obj (0 : ℕ)).map (toZero _).op).app _ e))
      (curryMap_naturality (R.map (SegalGamma.unitHom m)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
    exact ⟨_, h⟩⟩

/-- An arrow as a chain without steps in the second direction. -/
def curve (c : ((R.obj m).curry _⦋1⦌).Obj) : ((grids R).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj :=
  (((R.obj m).curry _⦋1⦌).map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app _ c

namespace Fillings

/-- States are cells between arrows with the unit at both ends. -/
def toLoops {s : ((grids R).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj} :
    Fillings s ⟶ (loopCells R m).curry _⦋1⦌ where
  app k := SSet.Subcomplex.lift (SSet.Subcomplex.ι _) (by
    rintro l _ ⟨T, rfl⟩
    intro i
    obtain ⟨x, hx⟩ := T.2.2.2 i
    refine ⟨x, ?_⟩
    have h₁ := congrArg (fun t => (t.app k).app l x)
      (grids_map_gamma R (SegalGamma.unitHom m) (op ⦋0⦌) (op ⦋1⦌))
    have h₂ := congrArg (fun t => (t.app k).app l T.1)
      (grids_map_left R m (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (op ⦋1⦌))
    exact h₁.symm.trans (hx.trans h₂))
  naturality _ _ _ := by
    ext l T
    rfl

include hR in
/-- A state begins at the identity of the unit. -/
theorem toLoops_source {s : ((grids R).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj} :
    toLoops (s := s) ≫ (loopCells R m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      toPoint _ ≫ (loopCells R m).objPoint (unitLoop e) := by
  ext k l T
  obtain ⟨x, hx⟩ := T.2.2.1
  apply Subtype.ext
  have h₁ := congrArg (fun t => (t.app k).app l x)
    (grids_map_gamma R (SegalGamma.unitHom m) (op ⦋1⦌) (op ⦋0⦌))
  have h₂ : ((gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ 0)).app k).app l T.1 =
      ((((R.obj m).curry.obj (op ⦋1⦌)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k).app l
        T.1 :=
    congrArg (fun t => (t.app k).app l T.1)
      (grids_map_right R m (op ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
  refine h₂.symm.trans (hx.symm.trans (h₁.trans ?_))
  have := hR (op ((consFunctor (n + 1)).obj (⦋1⦌, (consFunctor n).obj (⦋0⦌, k.unop)))) l
  have h₃ := objPoint_comp_curryMap ((curryMap (R.map (SegalGamma.unitHom m))).app (op ⦋1⦌))
    (((R.obj (0 : ℕ)).map (toZero _).op).app _ e)
  have h₄ := objPoint_comp_curryMap (loopCellsι R m) (unitLoop e)
  refine Eq.trans ?_ (congrArg (fun q => (q.app k).app l (((toPoint (Fillings s)).app k).app l T))
    (h₃.trans h₄.symm))
  exact congrArg _ (Subsingleton.elim (α := ((R.obj (0 : ℕ)).obj _).obj l) _ _)

/-- A state on a closed curve ends at the curve. -/
theorem toLoops_target (c : (loopCells R m).Obj) :
    toLoops (s := curve c.1) ≫ (loopCells R m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      toPoint _ ≫ (loopCells R m).objPoint c := by
  ext k l T
  obtain ⟨x, hx⟩ := T.2.1
  apply Subtype.ext
  have e : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by decide
  have h₂ : ((gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 2))).app k).app l T.1 =
      ((((R.obj m).curry.obj (op ⦋1⦌)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k).app l
        T.1 :=
    (congrArg (fun β => ((gridsMap (R := R) (𝟙 m) (𝟙 ⦋1⦌) β).app k).app l T.1) e).trans
      (congrArg (fun t => (t.app k).app l T.1)
        (grids_map_right R m (op ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
  have h₄ := objPoint_comp_curryMap (loopCellsι R m) c
  refine Eq.trans ?_ (congrArg (fun q => (q.app k).app l (((toPoint (Fillings _)).app k).app l T))
    h₄.symm)
  refine h₂.symm.trans (hx.symm.trans ?_)
  have h₅ : (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op ≫
      ((consFunctor n).map ((𝟙 ⦋0⦌, toZero k.unop) : (⦋0⦌, k.unop) ⟶ (⦋0⦌, zeroIndex n))).op =
        (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  have h₆ := congrArg (fun t => (((R.obj m).curry.obj (op ⦋1⦌)).map t).app (op ⦋0⦌) c.1) h₅
  rw [Functor.map_comp] at h₆
  obtain rfl : x = (SimplexCategory.const l.unop ⦋0⦌ 0).op :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  exact congrArg _ h₆

/-- The states on a closed curve `c` as 2-morphisms from the identity of the unit to `c`, with
constant paths, for a diagram with at most one cell over `⟨0⟩` in every level. -/
def toTwoHom (c : (loopCells R m).Obj) : Fillings (curve c.1) ⟶
    ((R.obj m).homSpace (gammaBase R e m) (gammaBase R e m)).homSpace
      (objMap (loopCellsToHom hR e) (unitLoop e)) (objMap (loopCellsToHom hR e) c) :=
  toHomSpace toLoops (toLoops_source hR e) (toLoops_target c) ≫ homSpaceMap _ _ _

end Fillings

section Values

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {f : A ⟶ R}

/-- A strict functor sends a closed curve to its value. -/
theorem objMap_gridsHom_curve (f : A ⟶ R) (p : (loopCells A m).Obj) :
    objMap ((gridsHom f).app _) (curve p.1) = curve (objMap (loopCellsMap f) p).1 :=
  congrArg (fun t => t.app (op ⦋0⦌) p.1) (((curryMap (f.app m)).app (op ⦋1⦌)).naturality
    (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)

/-- The states on the value of a closed curve `p` as 2-morphisms from the identity of the unit to
this value. -/
def Fill.toTwoHom (p : (loopCells A m).Obj) : Fill f (curve p.1) ⟶
    ((R.obj m).homSpace (gammaBase R e m) (gammaBase R e m)).homSpace
      (objMap (loopCellsToHom hR e) (unitLoop e))
      (objMap (loopCellsToHom hR e) (objMap (loopCellsMap f) p)) :=
  Fillings.map (𝟙 m) (β := 𝟙 _) (β' := 𝟙 _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((congrArg (fun t => objMap t _) ((grids R).map_id _)).trans (objMap_gridsHom_curve f p)) ≫
  Fillings.toTwoHom hR e (objMap (loopCellsMap f) p)

end Values

end AdditionalLemmas

end
