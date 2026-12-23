import Canon.DerivedGeometry.MappingPrestack.Proofs.ConeMaps
import Canon.Lemmas.InfinityCat.CoherentStrictSquare
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# A strict square under an object as a square of arrows

A cone from an object `R` to a commutative square of a simplicial category is a map from the
square to the arrows out of `R` in the coherent nerve.  Its end is the square and its corners are
the edges of the legs.

## Main definitions and results

* `CoherentNerve.commSquareFunctor`: the functor of a commutative square.
* `CoherentNerve.coneSquare`: the map to the arrows out of the apex.
* `CoherentNerve.coneSquare_sliceEnd`, `CoherentNerve.sliceEdge_coneSquare`: its end and corners.
-/

universe v u w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace CoherentNerve

attribute [local instance 2000] Preorder.smallCategory

section Functors

variable {α β : Type} [Preorder α] [Preorder β] {C : Type u} [Category.{v} C]

/-- A functor of two variables as a functor on pairs. -/
def preorderUncurry (F : α ⥤ β ⥤ C) :
    @CategoryTheory.Functor (α × β) (Preorder.smallCategory _) C _ where
  obj p := (F.obj p.1).obj p.2
  map {p q} h := (F.map (homOfLE h.down.down.1)).app p.2 ≫ (F.obj q.1).map (homOfLE h.down.down.2)
  map_id p := by simp
  map_comp {p q r} f g := by
    have h₁ : homOfLE (le_trans f.down.down g.down.down).1 =
        homOfLE f.down.down.1 ≫ homOfLE g.down.down.1 := rfl
    have h₂ : homOfLE (le_trans f.down.down g.down.down).2 =
        homOfLE f.down.down.2 ≫ homOfLE g.down.down.2 := rfl
    rw [h₁, h₂, Functor.map_comp, Functor.map_comp, NatTrans.comp_app]
    simp only [Category.assoc, NatTrans.naturality_assoc]

/-- The functor of a commutative square. -/
def commSquareFunctor {A X Y Z : C} (p : A ⟶ X) (q : A ⟶ Y) (u : X ⟶ Z) (v : Y ⟶ Z)
    (h : p ≫ u = q ≫ v) : Fin 2 × Fin 2 ⥤ C :=
  preorderUncurry (ComposableArrows.mk₁
    (ComposableArrows.homMk₁ p v h.symm : ComposableArrows.mk₁ q ⟶ ComposableArrows.mk₁ u))

end Functors

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {R : C} {S : Fin 2 × Fin 2 ⥤ C}
  (c : (Functor.const (Fin 2 × Fin 2)).obj R ⟶ S)

/-- The cone with its square, as a cube with constant first face. -/
def coneCube : Fin 2 × (Fin 2 × Fin 2) ⥤ C :=
  preorderUncurry (ComposableArrows.mk₁ c)

/-- The homotopy of the cone. -/
def coneHomotopy : (Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) : SSet.{max u v}) ⟶ SimplicialNerve C where
  app d := ↾fun x => (ofNerve C).app d
    (((stdSimplex.asOrderHom x.1).prod (squareVertices x.2)).monotone.functor ⋙ coneCube c)
  naturality d d' θ := by
    ext x
    exact NatTrans.naturality_apply (ofNerve C) θ
      (((stdSimplex.asOrderHom x.1).prod (squareVertices x.2)).monotone.functor ⋙ coneCube c)

/-- The homotopy starts at the apex. -/
theorem coneHomotopy_zero :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{max u v})) ≫
      coneHomotopy c = SSet.const ((ofNerve C).app (op ⦋0⦌) (nerveEquiv.symm R)) := by
  ext d x
  refine Eq.trans ?_ (NatTrans.naturality_apply (ofNerve C)
    (SimplexCategory.const d.unop ⦋0⦌ 0).op (nerveEquiv.symm R))
  refine congrArg ((ofNerve C).app d) ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact (Category.id_comp _).trans rfl

/-- The cone as a map from the square to the arrows out of the apex. -/
def coneSquare : ((Δ[1] : SSet.{max u v}) ⊗ Δ[1] : SSet.{max u v}) ⟶
    slice ((ofNerve C).app (op ⦋0⦌) (nerveEquiv.symm R)) :=
  sliceLift (coneHomotopy c) (coneHomotopy_zero c)

/-- The end of the cone is the square. -/
theorem coneSquare_sliceEnd :
    coneSquare c ≫ sliceEnd _ = strictSquare S := by
  rw [coneSquare, sliceLift_sliceEnd]
  ext d x
  refine congrArg ((ofNerve C).app d) ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact (Category.id_comp _).trans rfl

/-- The corners of the cone are the edges of its legs. -/
theorem sliceEdge_coneSquare (x : ((Δ[1] : SSet.{max u v}) ⊗ Δ[1] : SSet.{max u v}) _⦋0⦌) :
    (sliceEdge ((coneSquare c).app _ x)).edge = (ofNerve C).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (c.app (squareVertices x 0))) := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    (whiskerLeft_sliceLift_sliceEval (coneHomotopy c) (coneHomotopy_zero c)) (op ⦋1⦌))
    (show (Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) : SSet.{max u v}).obj (op ⦋1⦌) from
      (arrow, ((Δ[1] : SSet.{max u v}) ⊗ Δ[1] : SSet.{max u v}).σ 0 x))
  refine Eq.trans ?_ (e.trans (congrArg ((ofNerve C).app (op ⦋1⦌)) ?_))
  · refine congrArg ((sliceEval _).app _) (Prod.ext rfl ?_)
    exact (NatTrans.naturality_apply (coneSquare c) (SimplexCategory.σ (0 : Fin 1)).op x).symm
  · refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.id_comp _)).symm
    refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.comp_id _)
    exact S.map_id _

end CoherentNerve

end
