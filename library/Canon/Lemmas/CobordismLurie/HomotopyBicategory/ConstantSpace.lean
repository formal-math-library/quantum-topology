/-
The homotopy 2-category of a constant space.
-/
import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.HigherCat.LevelPoints
import Canon.Lemmas.HigherCat.LoopDelooping

/-!
# The homotopy 2-category of a constant space

The 1-morphisms of the constant n-fold Segal space on a Kan complex `K` are the points of `K` with
paths to the two objects. A point that a path joins to an object `x` gives a 1-morphism that is
isomorphic to the identity of `x`.

## Main results

* `CobordismLurie.constPoint`: the point under a simplex.
* `CobordismLurie.exists_iso_id_and_ne`: isomorphic 1-morphisms that differ.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLurie.LabelledSimplex CobordismLurie.IsSegalDiagram

namespace CobordismLurie

variable {n : ℕ} {K : SSet.{u}}

/-- The point of `K` under a simplex of the constant space. -/
def constPoint {N : ℕ} {v : Fin (N + 1) → (NUpleSimplicialSpace.const (n + 2) K).Obj}
    (τ : (simplexSpace (n := n + 1) (NUpleSimplicialSpace.const (n + 2) K) v).Obj) : K _⦋0⦌ :=
  objMap (hoPullbackFunctor.fst _ _) τ

/-- Faces and degeneracies of a simplex have the same point. -/
theorem constPoint_simplexMap {s t : LabelledSimplex (NUpleSimplicialSpace.const (n + 2) K).Obj}
    (f : s ⟶ t) (τ : (simplexSpace (n := n + 1) _ t.vert).Obj) :
    constPoint (objMap (simplexMap _ f) τ) = constPoint τ :=
  congrArg (fun φ : simplexSpace _ t.vert ⟶ _ => objMap φ τ) (hoPullbackFunctor.map_fst
    ((NUpleSimplicialSpace.const (n + 2) K).curry.map f.1.op) (𝟙 _)
    (tupleLift fun i => tuplePr _ (f.1.toOrderHom i)) (vertexTuple_comp _ f.1) (objTuple_comp _ f))

variable [SSet.KanComplex K] {hX : IsNFoldSegal (NUpleSimplicialSpace.const (n + 2) K)}
  {x y : K _⦋0⦌}

/-- A point in the component of the object `x`, as a point over `x`. -/
theorem exists_constPoint_eq (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    ∃ z : (simplexSpace (n := n + 1) (NUpleSimplicialSpace.const (n + 2) K) ![x]).Obj,
      constPoint z = y := by
  have : SSet.KanComplex ((tuplePow ((NUpleSimplicialSpace.const (n + 2) K).curry _⦋0⦌) 0).obj
    (op (zeroIndex (n + 1)))) := inferInstanceAs (SSet.KanComplex K)
  exact Bridge.exists_hoPullback_point
    ((vertexTuple (NUpleSimplicialSpace.const (n + 2) K) 0).app (op (zeroIndex (n + 1))))
    ((objTuple (NUpleSimplicialSpace.const (n + 2) K) ![x]).app (op (zeroIndex (n + 1))))
    (a := y) (b := pointVertex)
    (h.symm.trans (congrArg SSet.π₀.mk (const_app_vertex x pointVertex).symm))

/-- Two points in one component give an endomorphism of the first that is isomorphic to the identity
and different from it. -/
theorem exists_iso_id_and_ne (h : SSet.π₀.mk x = SSet.π₀.mk y) (hxy : x ≠ y) :
    ∃ f : (⟨x⟩ : HomotopyBicategory (NUpleSimplicialSpace.const (n + 2) K) hX) ⟶ ⟨x⟩,
      Nonempty (f ≅ 𝟙 _) ∧ f ≠ 𝟙 _ := by
  obtain ⟨z, hz⟩ := exists_constPoint_eq (n := n) h
  let W : level (simplexDiagram hX).toFunctor (LabelledSimplex.point x) := ⟨z⟩
  let W₀ := HomotopyBicategory.basePoint hX x
  refine ⟨(pr _ (degen x)).obj W, ⟨(pr _ (degen x)).mapIso
    ((isSegalDiagram_simplexDiagram hX).zeroIso W W₀)⟩, fun e => ?_⟩
  have h₁ : constPoint (objMap (simplexMap _ (degen x)) W.obj) =
      constPoint (objMap (simplexMap _ (degen x)) W₀.obj) :=
    congrArg (fun g : level (simplexDiagram hX).toFunctor (pair x x) => constPoint g.obj) e
  rw [constPoint_simplexMap, constPoint_simplexMap] at h₁
  obtain ⟨_, h₀⟩ := HomotopyBicategory.obj_basePoint hX x
  have h₂ : constPoint W₀.obj = x := (congrArg constPoint h₀).trans
    ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const x)))
  exact hxy (hz.symm.trans (h₁.trans h₂)).symm

end CobordismLurie
