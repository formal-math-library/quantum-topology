import Canon.CobordismLurie.HomotopyBicategory.Diagram

/-!
# The bicategory of the spaces of simplices over given objects

For an n-fold Segal space `X` with `n ≥ 2` the homotopy categories of the spaces of simplices over
given objects make the objects of `X` the objects of a bicategory: the inverse Segal equivalences
give the composition and the degenerate points the identities.

## Main definitions

* `CobordismLurie.IsSegalDiagram.bicategory hX`: the bicategory.
-/

universe u

open CategoryTheory CategoryTheory.Prod Simplicial Opposite HigherCat MonoidalCategory
  CartesianMonoidalCategory

namespace CobordismLurie

open LabelledSimplex

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

namespace HomotopyBicategory

/-- The object chosen over a single object `a`: the degenerate point, with the constant path. -/
noncomputable def basePoint (hX : IsNFoldSegal X) (a : X.Obj) :
    level (simplexDiagram hX).toFunctor (point a) :=
  (pr (simplexDiagram hX).toFunctor ((pair a a).vertex 0)).obj
    (show level (simplexDiagram hX).toFunctor (pair a a) from
      (⟨X.idHom a⟩ : FirstHoCat (X.homSpace a a) (isSegalSpace_zeroSlice (hX.homSpace a a))))

/-- The object chosen over `a` is the degenerate point with the constant path. -/
theorem obj_basePoint (hX : IsNFoldSegal X) (a : X.Obj) :
    ∃ h, FirstHoCat.obj (basePoint hX a) = SSet.yonedaEquiv (hoPullback.lift
      (f := (vertexTuple X 0).app (op (zeroIndex (n + 1))))
      (g := (objTuple X ![a]).app (op (zeroIndex (n + 1))))
      (a := (X.objPoint a).app (op (zeroIndex (n + 1)))) (b := 𝟙 Δ[0]) h) := by
  have h' : X.objPoint a ≫ vertexTuple X 0 = 𝟙 _ ≫ objTuple X ![a] := by
    rw [Category.id_comp]
    show X.objPoint a ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = X.objPoint a
    rw [SimplexCategory.const_eq_id, op_id, X.curry.map_id, Category.comp_id]
  refine ⟨congrArg (fun t => t.app (op (zeroIndex (n + 1)))) h', ?_⟩
  show ((simplexMap X ((pair a a).vertex 0)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)
    (SSet.yonedaEquiv (hoPullback.lift _)) = _
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _) _).symm.trans ?_
  congr 1
  dsimp only [simplexMap, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  apply hoPullback.lift_congr
  · rw [Category.assoc, ← NatTrans.comp_app]
    erw [← X.curry.map_comp]
    simp only [← op_comp]
    rw [show _ ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _]
    simp
  · exact Category.comp_id _

end HomotopyBicategory

/-- The bicategory on the objects of an n-fold Segal space `X`, `n ≥ 2`, of the Segal conditions
in the first direction. The category of 1-morphisms from `a` to `b` is h₁ of the fibre of
`X_{1, •}` over `(a, b)`. Composition is a quasi-inverse of the restriction of the fibre of
`X_{2, •}` over three objects to the two short edges, followed by the long edge; the identity of
`a` is the degenerate point at `a`; the associator compares the two readings of a 3-simplex, and
the unitors read the degeneracies.

See more: calaque-scheimbauer-infinity-n-cobordisms p.14
See more: lurie-classification-tft-cobordism-hypothesis p.30
Convention: h₂ of an n-fold Segal space, complete or not: objects are points, hom categories h₁ of homotopy fibres, so 2-morphisms are path components; composition is the inverse of the Segal equivalence, one quasi-inverse chosen, then the long edge; `f ≫ g` is `f` then `g`. -/
@[reducible]
noncomputable def IsSegalDiagram.bicategory (hX : IsNFoldSegal X) :
    Bicategory.{u, u} X.Obj :=
  let hP := isSegalDiagram_simplexDiagram hX
  let base := HomotopyBicategory.basePoint hX
  { Hom a b := level (simplexDiagram hX).toFunctor (pair a b)
    id a := IsSegalDiagram.unitObj base a
    comp {a b c} f g := (hP.compFunctor a b c).obj (f, g)
    homCategory a b := inferInstanceAs (Category (level (simplexDiagram hX).toFunctor (pair a b)))
    whiskerLeft {a b c} f _ _ ψ := (hP.compFunctor a b c).map (𝟙 f ×ₘ ψ)
    whiskerRight {a b c} _ _ φ g := (hP.compFunctor a b c).map (φ ×ₘ 𝟙 g)
    associator f g k := hP.assocIso f g k
    leftUnitor f := hP.leftIso base f
    rightUnitor f := hP.rightIso base f
    whiskerLeft_id {a b c} f g := (hP.compFunctor a b c).map_id (f, g)
    whiskerLeft_comp {a b c} f _ _ _ ψ ψ' := by
      rw [← Functor.map_comp]
      exact congrArg _ (CategoryTheory.Prod.hom_ext (Category.id_comp _).symm rfl)
    id_whiskerLeft {a b} f f' ψ := hP.map_unit_left (x := f) (x' := f') base ψ
    comp_whiskerLeft {a b c d} f g k k' χ :=
      hP.map_assoc_left (x := f) (y := g) (z := k) (z' := k') χ
    id_whiskerRight {a b c} f g := (hP.compFunctor a b c).map_id (f, g)
    comp_whiskerRight {a b c} _ _ _ φ φ' g := by
      rw [← Functor.map_comp]
      exact congrArg _ (CategoryTheory.Prod.hom_ext rfl (Category.id_comp _).symm)
    whiskerRight_id {a b} f f' φ := hP.map_unit_right (x := f) (x' := f') base φ
    whiskerRight_comp {a b c d} f f' φ g k :=
      hP.map_assoc_right (x := f) (x' := f') (y := g) (z := k) φ
    whisker_assoc {a b c d} f g g' ψ k :=
      hP.map_assoc_middle (x := f) (y := g) (y' := g') (z := k) ψ
    whisker_exchange {a b c f g h i} φ ψ := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (CategoryTheory.Prod.hom_ext
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
    pentagon f g k l := hP.pentagon f g k l
    triangle f g := hP.triangle base f g }

end CobordismLurie
