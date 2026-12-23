/-
The matching objects of a simplicial object at the levels zero and one.
-/
import Canon.AlgebraicTopology.Reedy.Latching
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# The matching objects of levels zero and one

The matching object `M_n X` of a simplicial object `X` is the limit of `X` weighted by the
boundary of the `n`-simplex. This file computes it at the two lowest levels.

* `CategoryTheory.SimplicialObject.isTerminalMatchingObjectZero`: the boundary of the `0`-simplex
  is empty, so `M_0 X` is terminal;
* `CategoryTheory.SimplicialObject.matchingObjectOneπ`, `matchingObject_one_hom_ext`,
  `matchingObjectOneLift`: the boundary of the `1`-simplex is two points, so `M_1 X` has two
  projections to `X_0` and is the product of two copies of `X_0`;
* `CategoryTheory.SimplicialObject.matchingMap_one_π`: the composites of the matching map
  `X_1 ⟶ M_1 X` with the two projections are the source and the target;
* `CategoryTheory.SimplicialObject.matchingObjectOneIso`,
  `matchingMap_one_comp_matchingObjectOneIso_hom`: in a cartesian monoidal category `M_1 X` is
  `X_0 ⊗ X_0`, and the matching map is the pair `(d₁, d₀)`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace CategoryTheory.SimplicialObject

variable {𝒞 : Type*} [Category 𝒞]

/-! ### Level zero -/

/-- The matching object of level zero is terminal: the boundary of the 0-simplex is empty. -/
def isTerminalMatchingObjectZero (X : SimplicialObject 𝒞)
    [HasWeightedLimit (∂Δ[0] : SSet.{0}) X] : IsTerminal (matchingObject 0 X) :=
  have h : ∀ (j : SimplexCategoryᵒᵖ) (_ : (∂Δ[0] : SSet.{0}).obj j), False := fun j ⟨y, hy⟩ => by
    rw [boundary_zero] at hy
    simp at hy
  IsTerminal.ofUniqueHom
    (fun Z => ((∂Δ[0] : SSet.{0}).isLimitWeightedLimCone X).lift (Z := Z)
      (fun j x => (h j x).elim) (fun _ _ x _ => (h _ x).elim))
    (fun _ _ => Functor.weightedLimObjObj.hom_ext fun x => (h _ x).elim)

/-! ### Level one -/

/-- A simplex of the boundary of the 1-simplex is constant: it misses a vertex. -/
theorem boundary_one_apply_eq {j : SimplexCategoryᵒᵖ} (x : (∂Δ[1] : SSet.{0}).obj j)
    (a b : Fin (j.unop.len + 1)) :
    stdSimplex.asOrderHom x.1 a = stdSimplex.asOrderHom x.1 b := by
  by_contra hne
  refine x.2 fun k => ?_
  have h : ∀ k p q : Fin 2, p ≠ q → k = p ∨ k = q := by decide
  rcases h k _ _ hne with h | h
  exacts [⟨a, h.symm⟩, ⟨b, h.symm⟩]

/-- The vertex `v` of the boundary of the 1-simplex. -/
def boundaryOneVertex (v : Fin 2) : (∂Δ[1] : SSet.{0}).obj (op ⦋0⦌) :=
  ⟨stdSimplex.obj₀Equiv.symm v, by rw [boundary_obj_eq_univ 0 1]; trivial⟩

variable (X : SimplicialObject 𝒞) [HasWeightedLimit (∂Δ[1] : SSet.{0}) X]

/-- The projection of the matching object of level one to the object of level zero at the
vertex `v` of the boundary of the 1-simplex. -/
def matchingObjectOneπ (v : Fin 2) : matchingObject 1 X ⟶ X.obj (op ⦋0⦌) :=
  (∂Δ[1] : SSet.{0}).weightedLimObjObjπ X (boundaryOneVertex v)

/-- Every projection of the matching object of level one is the projection at a vertex followed
by a degeneracy. -/
theorem weightedLimObjObjπ_boundary_one {j : SimplexCategoryᵒᵖ} (x : (∂Δ[1] : SSet.{0}).obj j) :
    (∂Δ[1] : SSet.{0}).weightedLimObjObjπ X x =
      matchingObjectOneπ X (stdSimplex.asOrderHom x.1 0) ≫
        X.map (SimplexCategory.const j.unop ⦋0⦌ 0).op := by
  refine (congrArg (fun y => (∂Δ[1] : SSet.{0}).weightedLimObjObjπ X y) ?_).trans
    (Functor.weightedLimObjObj_w (∂Δ[1] : SSet.{0}) X
      (boundaryOneVertex (stdSimplex.asOrderHom x.1 0))
      (SimplexCategory.const j.unop ⦋0⦌ 0).op).symm
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  ext k : 3
  exact boundary_one_apply_eq x k 0

/-- Two maps into the matching object of level one with the same composites with the two
projections are equal. -/
theorem matchingObject_one_hom_ext {Z : 𝒞} {f g : Z ⟶ matchingObject 1 X}
    (h : ∀ v, f ≫ matchingObjectOneπ X v = g ≫ matchingObjectOneπ X v) : f = g := by
  apply Functor.weightedLimObjObj.hom_ext
  intro j x
  rw [weightedLimObjObjπ_boundary_one, ← Category.assoc, ← Category.assoc, h]

/-- The map into the matching object of level one with given composites with the two
projections. -/
def matchingObjectOneLift {Z : 𝒞} (a : Fin 2 → (Z ⟶ X.obj (op ⦋0⦌))) : Z ⟶ matchingObject 1 X :=
  ((∂Δ[1] : SSet.{0}).isLimitWeightedLimCone X).lift
    (fun j x => a (stdSimplex.asOrderHom x.1 0) ≫ X.map (SimplexCategory.const j.unop ⦋0⦌ 0).op)
    (fun j₁ j₂ x f => by
      rw [Category.assoc, ← X.map_comp]
      congr 2
      exact boundary_one_apply_eq x _ _)

theorem matchingObjectOneLift_π {Z : 𝒞} (a : Fin 2 → (Z ⟶ X.obj (op ⦋0⦌))) (v : Fin 2) :
    matchingObjectOneLift X a ≫ matchingObjectOneπ X v = a v := by
  refine (Functor.isLimitWeightedLimCone_fac (∂Δ[1] : SSet.{0}) X _ _ _).trans ?_
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.hom_zero_zero _
  change a v ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = a v
  rw [h, op_id, X.map_id, Category.comp_id]

/-- The composite of the matching map of level one with the projection at the vertex `v` is the
operator of the vertex `v` of the 1-simplex: the source for `v = 0`, the target for `v = 1`. -/
theorem matchingMap_one_π (v : Fin 2) :
    matchingMap 1 X ≫ matchingObjectOneπ X v =
      X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op :=
  (Functor.isLimitWeightedLimCone_fac (∂Δ[1] : SSet.{0}) X _ _ _).trans rfl

variable [CartesianMonoidalCategory 𝒞]

/-- In a cartesian monoidal category, the matching object of level one of a simplicial object
is the product of two copies of its level zero. -/
def matchingObjectOneIso : matchingObject 1 X ≅ X.obj (op ⦋0⦌) ⊗ X.obj (op ⦋0⦌) where
  hom := lift (matchingObjectOneπ X 0) (matchingObjectOneπ X 1)
  inv := matchingObjectOneLift X ![fst _ _, snd _ _]
  hom_inv_id := matchingObject_one_hom_ext X fun v => by
    rw [Category.assoc, matchingObjectOneLift_π, Category.id_comp]
    fin_cases v
    · exact lift_fst _ _
    · exact lift_snd _ _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, matchingObjectOneLift_π, Category.id_comp]
      rfl
    · rw [Category.assoc, lift_snd, matchingObjectOneLift_π, Category.id_comp]
      rfl

/-- Under the identification of the matching object of level one with the product of two copies
of level zero, the matching map is the pair of the source and the target. -/
theorem matchingMap_one_comp_matchingObjectOneIso_hom :
    matchingMap 1 X ≫ (matchingObjectOneIso X).hom = lift (X.δ 1) (X.δ 0) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst]
    exact ((congrArg (matchingMap 1 X ≫ ·) (lift_fst _ _)).trans (matchingMap_one_π X 0)).trans
      (congrArg (fun f => X.map f.op) SimplexCategory.δ_one_eq_const.symm)
  · rw [Category.assoc, lift_snd]
    exact ((congrArg (matchingMap 1 X ≫ ·) (lift_snd _ _)).trans (matchingMap_one_π X 1)).trans
      (congrArg (fun f => X.map f.op) SimplexCategory.δ_zero_eq_const.symm)

end CategoryTheory.SimplicialObject
