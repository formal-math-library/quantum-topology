import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.ArrowVertex
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.TripleSpace

/-!
# Arrows of a shape

In a multi-simplicial space with only constant paths, as a shape with discrete levels is, an
arrow between two objects, a witness of composition, or an arrow between two of these, is a cell
with the given vertices. The arrows between arrows are read at three indices, those of the
shapes of monads and adjunctions.

## Main definitions

* `HigherFusion.homCell`, `HigherFusion.witnessCell`: the cells under points.
* `HigherFusion.twoCell`: the cell under an arrow between arrows.

## Main results

* `HigherFusion.exists_homCell_eq`, `exists_twoCell_eq`, `exists_witnessCell_eq`,
  `exists_witnessArrow_eq`, `exists_tripleCell_eq`: points from cells.
* `HigherFusion.homCell_injective`, `twoCell_injective`, `witnessCell_injective`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {n : ℕ}

/-- An object, degenerate at a multi-index. -/
abbrev objAt (S : NUpleSimplicialSpace.{u} (n + 1)) (x : S.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : ((S.curry _⦋0⦌).obj K) _⦋0⦌ :=
  (S.map (toZero ((consFunctor n).obj (⦋0⦌, K.unop))).op).app (op ⦋0⦌) x

/-- A vertex of a line at a cell. -/
abbrev shapeVertexAt (S : NUpleSimplicialSpace.{u} (n + 1)) {a : ℕ} (i : Fin (a + 1))
    {K : (Fin n → SimplexCategory)ᵒᵖ} (c : ((S.curry _⦋a⦌).obj K) _⦋0⦌) :
    ((S.curry _⦋0⦌).obj K) _⦋0⦌ :=
  ((S.curry.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op).app K).app (op ⦋0⦌) c

theorem objPoint_app_vertex (S : NUpleSimplicialSpace.{u} (n + 1)) (x : S.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((S.objPoint x).app K).app (op ⦋0⦌) pointVertex = objAt S x K :=
  const_app_vertex _ _

section One

variable {S : NUpleSimplicialSpace.{u} (n + 1)} {x y z w : S.Obj}
  {K K' : (Fin n → SimplexCategory)ᵒᵖ}

/-- The projection of a level of a space of arrows, forgetting the paths. -/
def homProj : (S.homSpace x y).obj K ⟶ (S.curry _⦋1⦌).obj K :=
  hoPullback.fst _ _

/-- The cell under a point of a space of arrows. -/
def homCell (p : ((S.homSpace x y).obj K) _⦋0⦌) : ((S.curry _⦋1⦌).obj K) _⦋0⦌ :=
  homProj.app (op ⦋0⦌) p

/-- The projection of a level of a space of witnesses, forgetting the paths. -/
def witProj : (S.compSpace x y z).obj K ⟶ (S.curry _⦋2⦌).obj K :=
  hoPullback.fst _ _

/-- The cell under a point of a space of witnesses. -/
def witnessCell (p : ((S.compSpace x y z).obj K) _⦋0⦌) : ((S.curry _⦋2⦌).obj K) _⦋0⦌ :=
  witProj.app (op ⦋0⦌) p

/-- The projection of a level of a space of composable triples, forgetting the paths. -/
def tripleProj : (S.tripleSpace x y z w).obj K ⟶ (S.curry _⦋3⦌).obj K :=
  hoPullback.fst _ _

/-- The cell under a point of a space of composable triples. -/
def tripleCell (p : ((S.tripleSpace x y z w).obj K) _⦋0⦌) : ((S.curry _⦋3⦌).obj K) _⦋0⦌ :=
  tripleProj.app (op ⦋0⦌) p

theorem homCell_map (φ : K ⟶ K') (p : ((S.homSpace x y).obj K) _⦋0⦌) :
    homCell (((S.homSpace x y).map φ).app (op ⦋0⦌) p) =
      ((S.curry _⦋1⦌).map φ).app (op ⦋0⦌) (homCell p) :=
  congrArg (fun t => t.app (op ⦋0⦌) p)
    (show (S.homSpace x y).map φ ≫ homProj (K := K') =
        homProj ≫ (S.curry _⦋1⦌).map φ by
    dsimp only [homSpace, NUpleSimplicialSpace.compSpace, tripleSpace, compFirst, compSecond,
      compComposite, tripleFace₃, tripleFace₂, tripleFace₁, tripleFace₀, hoPullbackFunctor,
      hoPullbackFunctor.map, homProj, witProj, tripleProj]
    exact hoPullback.map_fst _ _ _ _ _)

theorem witnessCell_map (φ : K ⟶ K') (p : ((S.compSpace x y z).obj K) _⦋0⦌) :
    witnessCell (((S.compSpace x y z).map φ).app (op ⦋0⦌) p) =
      ((S.curry _⦋2⦌).map φ).app (op ⦋0⦌) (witnessCell p) :=
  congrArg (fun t => t.app (op ⦋0⦌) p)
    (show (S.compSpace x y z).map φ ≫ witProj (K := K') =
        witProj ≫ (S.curry _⦋2⦌).map φ by
    dsimp only [homSpace, NUpleSimplicialSpace.compSpace, tripleSpace, compFirst, compSecond,
      compComposite, tripleFace₃, tripleFace₂, tripleFace₁, tripleFace₀, hoPullbackFunctor,
      hoPullbackFunctor.map, homProj, witProj, tripleProj]
    exact hoPullback.map_fst _ _ _ _ _)

theorem homCell_compFirst (p : ((S.compSpace x y z).obj K) _⦋0⦌) :
    homCell (((S.compFirst x y z).app K).app (op ⦋0⦌) p) =
      ((S.curry.δ (2 : Fin 3)).app K).app (op ⦋0⦌) (witnessCell p) :=
  congrArg (fun t => t.app (op ⦋0⦌) p)
    (show (S.compFirst x y z).app K ≫ homProj =
        witProj ≫ (S.curry.δ (2 : Fin 3)).app K by
    dsimp only [homSpace, NUpleSimplicialSpace.compSpace, tripleSpace, compFirst, compSecond,
      compComposite, tripleFace₃, tripleFace₂, tripleFace₁, tripleFace₀, hoPullbackFunctor,
      hoPullbackFunctor.map, homProj, witProj, tripleProj]
    exact hoPullback.map_fst _ _ _ _ _)

theorem homCell_compSecond (p : ((S.compSpace x y z).obj K) _⦋0⦌) :
    homCell (((S.compSecond x y z).app K).app (op ⦋0⦌) p) =
      ((S.curry.δ (0 : Fin 3)).app K).app (op ⦋0⦌) (witnessCell p) :=
  congrArg (fun t => t.app (op ⦋0⦌) p)
    (show (S.compSecond x y z).app K ≫ homProj =
        witProj ≫ (S.curry.δ (0 : Fin 3)).app K by
    dsimp only [homSpace, NUpleSimplicialSpace.compSpace, tripleSpace, compFirst, compSecond,
      compComposite, tripleFace₃, tripleFace₂, tripleFace₁, tripleFace₀, hoPullbackFunctor,
      hoPullbackFunctor.map, homProj, witProj, tripleProj]
    exact hoPullback.map_fst _ _ _ _ _)

theorem homCell_compComposite (p : ((S.compSpace x y z).obj K) _⦋0⦌) :
    homCell (((S.compComposite x y z).app K).app (op ⦋0⦌) p) =
      ((S.curry.δ (1 : Fin 3)).app K).app (op ⦋0⦌) (witnessCell p) :=
  congrArg (fun t => t.app (op ⦋0⦌) p)
    (show (S.compComposite x y z).app K ≫ homProj =
        witProj ≫ (S.curry.δ (1 : Fin 3)).app K by
    dsimp only [homSpace, NUpleSimplicialSpace.compSpace, tripleSpace, compFirst, compSecond,
      compComposite, tripleFace₃, tripleFace₂, tripleFace₁, tripleFace₀, hoPullbackFunctor,
      hoPullbackFunctor.map, homProj, witProj, tripleProj]
    exact hoPullback.map_fst _ _ _ _ _)

theorem witnessCell_tripleFace₃ (p : ((S.tripleSpace x y z w).obj K) _⦋0⦌) :
    witnessCell (((S.tripleFace₃ x y z w).app K).app (op ⦋0⦌) p) =
      ((S.curry.δ (3 : Fin 4)).app K).app (op ⦋0⦌) (tripleCell p) :=
  congrArg (fun t => t.app (op ⦋0⦌) p)
    (show (S.tripleFace₃ x y z w).app K ≫ witProj =
        tripleProj ≫ (S.curry.δ (3 : Fin 4)).app K by
    dsimp only [homSpace, NUpleSimplicialSpace.compSpace, tripleSpace, compFirst, compSecond,
      compComposite, tripleFace₃, tripleFace₂, tripleFace₁, tripleFace₀, hoPullbackFunctor,
      hoPullbackFunctor.map, homProj, witProj, tripleProj]
    exact hoPullback.map_fst _ _ _ _ _)

theorem witnessCell_tripleFace₂ (p : ((S.tripleSpace x y z w).obj K) _⦋0⦌) :
    witnessCell (((S.tripleFace₂ x y z w).app K).app (op ⦋0⦌) p) =
      ((S.curry.δ (2 : Fin 4)).app K).app (op ⦋0⦌) (tripleCell p) :=
  congrArg (fun t => t.app (op ⦋0⦌) p)
    (show (S.tripleFace₂ x y z w).app K ≫ witProj =
        tripleProj ≫ (S.curry.δ (2 : Fin 4)).app K by
    dsimp only [homSpace, NUpleSimplicialSpace.compSpace, tripleSpace, compFirst, compSecond,
      compComposite, tripleFace₃, tripleFace₂, tripleFace₁, tripleFace₀, hoPullbackFunctor,
      hoPullbackFunctor.map, homProj, witProj, tripleProj]
    exact hoPullback.map_fst _ _ _ _ _)

theorem witnessCell_tripleFace₁ (p : ((S.tripleSpace x y z w).obj K) _⦋0⦌) :
    witnessCell (((S.tripleFace₁ x y z w).app K).app (op ⦋0⦌) p) =
      ((S.curry.δ (1 : Fin 4)).app K).app (op ⦋0⦌) (tripleCell p) :=
  congrArg (fun t => t.app (op ⦋0⦌) p)
    (show (S.tripleFace₁ x y z w).app K ≫ witProj =
        tripleProj ≫ (S.curry.δ (1 : Fin 4)).app K by
    dsimp only [homSpace, NUpleSimplicialSpace.compSpace, tripleSpace, compFirst, compSecond,
      compComposite, tripleFace₃, tripleFace₂, tripleFace₁, tripleFace₀, hoPullbackFunctor,
      hoPullbackFunctor.map, homProj, witProj, tripleProj]
    exact hoPullback.map_fst _ _ _ _ _)

theorem witnessCell_tripleFace₀ (p : ((S.tripleSpace x y z w).obj K) _⦋0⦌) :
    witnessCell (((S.tripleFace₀ x y z w).app K).app (op ⦋0⦌) p) =
      ((S.curry.δ (0 : Fin 4)).app K).app (op ⦋0⦌) (tripleCell p) :=
  congrArg (fun t => t.app (op ⦋0⦌) p)
    (show (S.tripleFace₀ x y z w).app K ≫ witProj =
        tripleProj ≫ (S.curry.δ (0 : Fin 4)).app K by
    dsimp only [homSpace, NUpleSimplicialSpace.compSpace, tripleSpace, compFirst, compSecond,
      compComposite, tripleFace₃, tripleFace₂, tripleFace₁, tripleFace₀, hoPullbackFunctor,
      hoPullbackFunctor.map, homProj, witProj, tripleProj]
    exact hoPullback.map_fst _ _ _ _ _)

/-- **A cell with given ends is under an arrow.** -/
theorem exists_homCell_eq (c : ((S.curry _⦋1⦌).obj K) _⦋0⦌)
    (h₀ : shapeVertexAt S 0 c = objAt S x K) (h₁ : shapeVertexAt S 1 c = objAt S y K) :
    ∃ p : ((S.homSpace x y).obj K) _⦋0⦌, homCell p = c :=
  hoPullback.exists_fst_app_eq _ _ c (Prod.ext (h₀.trans (objPoint_app_vertex S x K).symm)
    (h₁.trans (objPoint_app_vertex S y K).symm))

/-- **A cell with given vertices is under a witness.** -/
theorem exists_witnessCell_eq (c : ((S.curry _⦋2⦌).obj K) _⦋0⦌)
    (h₀ : shapeVertexAt S 0 c = objAt S x K) (h₁ : shapeVertexAt S 1 c = objAt S y K)
    (h₂ : shapeVertexAt S 2 c = objAt S z K) :
    ∃ p : ((S.compSpace x y z).obj K) _⦋0⦌, witnessCell p = c :=
  hoPullback.exists_fst_app_eq _ _ c (Prod.ext (h₀.trans (objPoint_app_vertex S x K).symm)
    (Prod.ext (h₁.trans (objPoint_app_vertex S y K).symm)
      (h₂.trans (objPoint_app_vertex S z K).symm)))

/-- **A cell with given vertices is under a composable triple.** -/
theorem exists_tripleCell_eq (c : ((S.curry _⦋3⦌).obj K) _⦋0⦌)
    (h₀ : shapeVertexAt S 0 c = objAt S x K) (h₁ : shapeVertexAt S 1 c = objAt S y K)
    (h₂ : shapeVertexAt S 2 c = objAt S z K) (h₃ : shapeVertexAt S 3 c = objAt S w K) :
    ∃ p : ((S.tripleSpace x y z w).obj K) _⦋0⦌, tripleCell p = c :=
  hoPullback.exists_fst_app_eq _ _ c (Prod.ext (h₀.trans (objPoint_app_vertex S x K).symm)
    (Prod.ext (h₁.trans (objPoint_app_vertex S y K).symm)
      (Prod.ext (h₂.trans (objPoint_app_vertex S z K).symm)
        (h₃.trans (objPoint_app_vertex S w K).symm))))

variable (hS : ∀ L, HasConstantPaths (S.obj L))

include hS

/-- A point of a space of arrows is determined by its cell. -/
theorem homCell_injective : Function.Injective (homCell (S := S) (x := x) (y := y) (K := K)) :=
  hoPullback.fst_app_injective ((hS _).tensor (hS _)) _ _

/-- A witness is determined by its cell. -/
theorem witnessCell_injective :
    Function.Injective (witnessCell (S := S) (x := x) (y := y) (z := z) (K := K)) :=
  hoPullback.fst_app_injective ((hS _).tensor ((hS _).tensor (hS _))) _ _

omit hS

/-- The cell under an identity arrow is the degenerate one. -/
theorem homCell_idHom (x : S.Obj) :
    homCell (K := op (zeroIndex n)) (S.idHom x) =
      ((S.curry.σ (0 : Fin 1)).app (op (zeroIndex n))).app (op ⦋0⦌) (objAt S x _) :=
  (arrowVertex_idHom x).trans (congrArg _ (SSet.yonedaEquiv_const _))

/-- The image of a point of a space of arrows lies over the image of its cell. -/
theorem homCell_homSpaceMapOfEq {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) {x y : X.Obj}
    {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y')
    {K : (Fin n → SimplexCategory)ᵒᵖ} (a : ((X.homSpace x y).obj K) _⦋0⦌) :
    homCell (((homSpaceMapOfEq f hx hy).app K).app (op ⦋0⦌) a) =
      (((curryMap f).app (op ⦋1⦌)).app K).app (op ⦋0⦌) (homCell a) :=
  congrArg (fun t => t.app (op ⦋0⦌) a)
    (show (homSpaceMapOfEq f hx hy).app K ≫ homProj =
        homProj ≫ ((curryMap f).app (op ⦋1⦌)).app K by
      dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map, homProj]
      exact hoPullback.map_fst _ _ _ _ _)

/-- The levels of the spaces of witnesses have only constant paths. -/
theorem hasConstantPaths_compSpace {S : NUpleSimplicialSpace.{u} (n + 1)}
    (hS : ∀ L, HasConstantPaths (S.obj L)) (x y z : S.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : HasConstantPaths ((S.compSpace x y z).obj K) :=
  HasConstantPaths.hoPullback (hS _) hasConstantPaths_point
    ((hS _).tensor ((hS _).tensor (hS _))) _ _

end One

section Two

variable {S : NUpleSimplicialSpace.{u} 3} {x y z : S.Obj}

/-- The cell under an arrow between arrows. -/
def twoCell {A B : (S.homSpace x y).Obj} (a : ((S.homSpace x y).homSpace A B).Obj) :
    (((S.curry _⦋1⦌).curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌ :=
  homCell (S := S) (x := x) (y := y)
    (homCell (S := S.homSpace x y) (x := A) (y := B) (K := op (zeroIndex 1)) a)

/-- The cell under an arrow between witnesses. -/
def witnessArrowCell {t t' : (S.compSpace x y z).Obj}
    (u : ((S.compSpace x y z).homSpace t t').Obj) :
    (((S.curry _⦋2⦌).curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌ :=
  witnessCell (S := S) (x := x) (y := y) (z := z)
    (homCell (S := S.compSpace x y z) (x := t) (y := t') (K := op (zeroIndex 1)) u)

theorem twoCell_compFirst {t t' : (S.compSpace x y z).Obj} {A A' : (S.homSpace x y).Obj}
    (h : objMap (S.compFirst x y z) t = A) (h' : objMap (S.compFirst x y z) t' = A')
    (u : ((S.compSpace x y z).homSpace t t').Obj) :
    twoCell (objMap (homSpaceMapOfEq (S.compFirst x y z) h h') u) =
      (((curryMap (S.curry.δ (2 : Fin 3))).app (op ⦋1⦌)).app (op (zeroIndex 1))).app (op ⦋0⦌)
        (witnessArrowCell u) :=
  (congrArg (homCell (S := S) (x := x) (y := y) (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))))
      (homCell_homSpaceMapOfEq (X := S.compSpace x y z) (Y := S.homSpace x y) _ h h' u)).trans
    (homCell_compFirst (S := S) (x := x) (y := y) (z := z)
      (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))
      (homCell (S := S.compSpace x y z) (x := t) (y := t') (K := op (zeroIndex 1)) u))

theorem twoCell_compSecond {t t' : (S.compSpace x y z).Obj} {A A' : (S.homSpace y z).Obj}
    (h : objMap (S.compSecond x y z) t = A) (h' : objMap (S.compSecond x y z) t' = A')
    (u : ((S.compSpace x y z).homSpace t t').Obj) :
    twoCell (objMap (homSpaceMapOfEq (S.compSecond x y z) h h') u) =
      (((curryMap (S.curry.δ (0 : Fin 3))).app (op ⦋1⦌)).app (op (zeroIndex 1))).app (op ⦋0⦌)
        (witnessArrowCell u) :=
  (congrArg (homCell (S := S) (x := y) (y := z) (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))))
      (homCell_homSpaceMapOfEq (X := S.compSpace x y z) (Y := S.homSpace y z) _ h h' u)).trans
    (homCell_compSecond (S := S) (x := x) (y := y) (z := z)
      (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))
      (homCell (S := S.compSpace x y z) (x := t) (y := t') (K := op (zeroIndex 1)) u))

theorem twoCell_compComposite {t t' : (S.compSpace x y z).Obj} {A A' : (S.homSpace x z).Obj}
    (h : objMap (S.compComposite x y z) t = A) (h' : objMap (S.compComposite x y z) t' = A')
    (u : ((S.compSpace x y z).homSpace t t').Obj) :
    twoCell (objMap (homSpaceMapOfEq (S.compComposite x y z) h h') u) =
      (((curryMap (S.curry.δ (1 : Fin 3))).app (op ⦋1⦌)).app (op (zeroIndex 1))).app (op ⦋0⦌)
        (witnessArrowCell u) :=
  (congrArg (homCell (S := S) (x := x) (y := z) (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))))
      (homCell_homSpaceMapOfEq (X := S.compSpace x y z) (Y := S.homSpace x z) _ h h' u)).trans
    (homCell_compComposite (S := S) (x := x) (y := y) (z := z)
      (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))
      (homCell (S := S.compSpace x y z) (x := t) (y := t') (K := op (zeroIndex 1)) u))

/-- The cell under an identity arrow between arrows is the degenerate one. -/
theorem twoCell_idHom (A : (S.homSpace x y).Obj) :
    twoCell ((S.homSpace x y).idHom A) =
      (((S.curry _⦋1⦌).curry.σ (0 : Fin 1)).app (op (zeroIndex 1))).app (op ⦋0⦌)
        (objAt (S.curry _⦋1⦌) (homCell A) _) :=
  (congrArg (homCell (S := S) (x := x) (y := y) (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))))
      (homCell_idHom (S := S.homSpace x y) A)).trans
    ((homCell_map (S := S) (x := x) (y := y) _ _).trans
      (congrArg _ (homCell_map (S := S) (x := x) (y := y) _ A)))

variable (hS : ∀ L, HasConstantPaths (S.obj L))

include hS

/-- An arrow between arrows is determined by its cell. -/
theorem twoCell_injective {A B : (S.homSpace x y).Obj} :
    Function.Injective (twoCell (S := S) (A := A) (B := B)) := fun _ _ h =>
  homCell_injective (S := S.homSpace x y) (x := A) (y := B) (K := op (zeroIndex 1))
    (hasConstantPaths_homSpace _ hS x y)
    (homCell_injective (S := S) (x := x) (y := y)
      (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))) hS h)

/-- **A cell with given sides is under an arrow between arrows.** -/
theorem exists_twoCell_eq {A B : (S.homSpace x y).Obj}
    (c : (((S.curry _⦋1⦌).curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (h₀ : shapeVertexAt S 0 c = objAt S x _) (h₁ : shapeVertexAt S 1 c = objAt S y _)
    (hA : shapeVertexAt (S.curry _⦋1⦌) 0 c = objAt (S.curry _⦋1⦌) (homCell A) _)
    (hB : shapeVertexAt (S.curry _⦋1⦌) 1 c = objAt (S.curry _⦋1⦌) (homCell B) _) :
    ∃ a : ((S.homSpace x y).homSpace A B).Obj, twoCell a = c := by
  obtain ⟨p, hp⟩ := exists_homCell_eq (S := S) (x := x) (y := y)
    (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))) c h₀ h₁
  have hp' : ∀ (i : Fin 2) {C : (S.homSpace x y).Obj},
      shapeVertexAt (S.curry _⦋1⦌) i c = objAt (S.curry _⦋1⦌) (homCell C) _ →
        shapeVertexAt (S.homSpace x y) (K := op (zeroIndex 1)) i p =
          objAt (S.homSpace x y) C (op (zeroIndex 1)) := fun i C h =>
    homCell_injective (S := S) (x := x) (y := y)
      (K := op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))) hS
      ((homCell_map (S := S) (x := x) (y := y) _ p).trans
        ((congrArg _ hp).trans (h.trans (homCell_map (S := S) (x := x) (y := y) _ C).symm)))
  obtain ⟨a, ha⟩ := exists_homCell_eq (S := S.homSpace x y) (x := A) (y := B)
    (K := op (zeroIndex 1)) p (hp' 0 hA) (hp' 1 hB)
  exact ⟨a, (congrArg (homCell (S := S) (x := x) (y := y)
    (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) ha).trans hp⟩

/-- **A cell with given sides is under an arrow between witnesses.** -/
theorem exists_witnessArrow_eq {t t' : (S.compSpace x y z).Obj}
    (c : (((S.curry _⦋2⦌).curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (h₀ : shapeVertexAt S 0 c = objAt S x _) (h₁ : shapeVertexAt S 1 c = objAt S y _)
    (h₂ : shapeVertexAt S 2 c = objAt S z _)
    (ht : shapeVertexAt (S.curry _⦋2⦌) 0 c = objAt (S.curry _⦋2⦌) (witnessCell t) _)
    (ht' : shapeVertexAt (S.curry _⦋2⦌) 1 c = objAt (S.curry _⦋2⦌) (witnessCell t') _) :
    ∃ u : ((S.compSpace x y z).homSpace t t').Obj, witnessArrowCell u = c := by
  obtain ⟨p, hp⟩ := exists_witnessCell_eq (S := S) (x := x) (y := y) (z := z)
    (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))) c h₀ h₁ h₂
  have hp' : ∀ (i : Fin 2) {C : (S.compSpace x y z).Obj},
      shapeVertexAt (S.curry _⦋2⦌) i c = objAt (S.curry _⦋2⦌) (witnessCell C) _ →
        shapeVertexAt (S.compSpace x y z) (K := op (zeroIndex 1)) i p =
          objAt (S.compSpace x y z) C (op (zeroIndex 1)) := fun i C h =>
    witnessCell_injective (S := S) (x := x) (y := y) (z := z)
      (K := op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))) hS
      ((witnessCell_map (S := S) (x := x) (y := y) (z := z) _ p).trans ((congrArg _ hp).trans
        (h.trans (witnessCell_map (S := S) (x := x) (y := y) (z := z) _ C).symm)))
  obtain ⟨u, hu⟩ := exists_homCell_eq (S := S.compSpace x y z) (x := t) (y := t')
    (K := op (zeroIndex 1)) p (hp' 0 ht) (hp' 1 ht')
  exact ⟨u, (congrArg (witnessCell (S := S) (x := x) (y := y) (z := z)
    (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) hu).trans hp⟩

/-- **A cell with two rows of steps makes the composite of two arrows between arrows the third.** -/
theorem homMk_comp_of_cell {A B C : (S.homSpace x y).Obj}
    (c : (((S.curry _⦋1⦌).curry _⦋2⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (h₀ : shapeVertexAt S 0 c = objAt S x _) (h₁ : shapeVertexAt S 1 c = objAt S y _)
    (hA : shapeVertexAt (S.curry _⦋1⦌) 0 c = objAt (S.curry _⦋1⦌) (homCell A) _)
    (hB : shapeVertexAt (S.curry _⦋1⦌) 1 c = objAt (S.curry _⦋1⦌) (homCell B) _)
    (hC : shapeVertexAt (S.curry _⦋1⦌) 2 c = objAt (S.curry _⦋1⦌) (homCell C) _)
    (a : ((S.homSpace x y).homSpace A B).Obj) (b : ((S.homSpace x y).homSpace B C).Obj)
    (d : ((S.homSpace x y).homSpace A C).Obj)
    (ha : (((S.curry _⦋1⦌).curry.δ (2 : Fin 3)).app (op (zeroIndex 1))).app (op ⦋0⦌) c =
      twoCell a)
    (hb : (((S.curry _⦋1⦌).curry.δ (0 : Fin 3)).app (op (zeroIndex 1))).app (op ⦋0⦌) c =
      twoCell b)
    (hd : (((S.curry _⦋1⦌).curry.δ (1 : Fin 3)).app (op (zeroIndex 1))).app (op ⦋0⦌) c =
      twoCell d) :
    hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk d := by
  obtain ⟨p, hp⟩ := exists_homCell_eq (S := S) (x := x) (y := y)
    (K := op ((consFunctor 1).obj (⦋2⦌, zeroIndex 1))) c h₀ h₁
  have hp' : ∀ (i : Fin 3) {D : (S.homSpace x y).Obj},
      shapeVertexAt (S.curry _⦋1⦌) i c = objAt (S.curry _⦋1⦌) (homCell D) _ →
        shapeVertexAt (S.homSpace x y) (K := op (zeroIndex 1)) i p =
          objAt (S.homSpace x y) D (op (zeroIndex 1)) := fun i D h =>
    homCell_injective (S := S) (x := x) (y := y)
      (K := op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))) hS
      ((homCell_map (S := S) (x := x) (y := y) _ p).trans
        ((congrArg _ hp).trans (h.trans (homCell_map (S := S) (x := x) (y := y) _ D).symm)))
  obtain ⟨T, hT⟩ := exists_witnessCell_eq (S := S.homSpace x y) (x := A) (y := B) (z := C)
    (K := op (zeroIndex 1)) p (hp' 0 hA) (hp' 1 hB) (hp' 2 hC)
  have e₂ : objMap ((S.homSpace x y).compFirst A B C) T = a := twoCell_injective hS
    ((congrArg (homCell (S := S) (x := x) (y := y)
      (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))))
        ((homCell_compFirst (S := S.homSpace x y) (K := op (zeroIndex 1)) T).trans
          (congrArg _ hT))).trans
      (((homCell_map (S := S) (x := x) (y := y) _ p).trans (congrArg _ hp)).trans ha))
  have e₀ : objMap ((S.homSpace x y).compSecond A B C) T = b := twoCell_injective hS
    ((congrArg (homCell (S := S) (x := x) (y := y)
      (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))))
        ((homCell_compSecond (S := S.homSpace x y) (K := op (zeroIndex 1)) T).trans
          (congrArg _ hT))).trans
      (((homCell_map (S := S) (x := x) (y := y) _ p).trans (congrArg _ hp)).trans hb))
  have e₁ : objMap ((S.homSpace x y).compComposite A B C) T = d := twoCell_injective hS
    ((congrArg (homCell (S := S) (x := x) (y := y)
      (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))))
        ((homCell_compComposite (S := S.homSpace x y) (K := op (zeroIndex 1)) T).trans
          (congrArg _ hT))).trans
      (((homCell_map (S := S) (x := x) (y := y) _ p).trans (congrArg _ hp)).trans hd))
  rw [← e₂, ← e₀, ← e₁]
  exact hoCat.homMk_comp T

end Two

end HigherFusion
