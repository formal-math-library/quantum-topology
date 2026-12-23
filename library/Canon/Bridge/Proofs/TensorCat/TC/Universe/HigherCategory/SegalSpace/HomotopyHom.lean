import Canon.Bridge.Proofs.TensorCat.TC.Universe.HigherCategory.SegalSpace.VertexFibre
import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom

/-!
# Spaces of morphisms as homotopy fibres

The homotopy fibres over tuples of objects are strictly functorial in `[a]` and in the simplicial
space. For an `(n + 1)`-uple simplicial space and two objects, the fibres at `a = 1` of the slices
in the first index form the `n`-uple simplicial space of morphisms.

A prime marks the version in every universe of a notion of universe `0`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon

namespace SimplicialSpace

variable {X : SimplicialSpace}

namespace vertexFibre'

variable {a b : SimplexCategory} {x : Fin (b.len + 1) → (X _⦋0⦌) _⦋0⦌}

theorem const_map_apply (θ : a ⟶ b) (i : Fin (a.len + 1)) (l : SimplexCategoryᵒᵖ)
    (σ : (X.obj (op b)).obj l) :
    (X.map (SimplexCategory.const ⦋0⦌ a i).op).app l ((X.map θ.op).app l σ) =
      (X.map (SimplexCategory.const ⦋0⦌ b (θ.toOrderHom i)).op).app l σ := by
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp]
  congr 4

/-- Restriction of homotopy fibres along an operator. -/
def reindex (θ : a ⟶ b) {x' : Fin (a.len + 1) → (X _⦋0⦌) _⦋0⦌}
    (h : ∀ i, x' i = x (θ.toOrderHom i)) : X.vertexFibre' x ⟶ X.vertexFibre' x' where
  app l := ↾fun s ↦
    { simplex := (X.map θ.op).app l s.simplex
      path := fun i ↦ s.path (θ.toOrderHom i)
      path_zero := fun i ↦ by rw [s.path_zero, h i]
      path_one := fun i ↦ by rw [s.path_one, const_map_apply] }
  naturality l l' g := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ VertexFibreSimplex'.ext ?_ ?_
    · exact NatTrans.naturality_apply (X.map θ.op) g _
    · rfl

variable {Y : SimplicialSpace}

/-- The map of homotopy fibres induced by a map of simplicial spaces. -/
def map (F : X ⟶ Y) {y : Fin (b.len + 1) → (Y _⦋0⦌) _⦋0⦌}
    (h : ∀ i, y i = (F.app (op ⦋0⦌)).app _ (x i)) : X.vertexFibre' x ⟶ Y.vertexFibre' y where
  app l := ↾fun s ↦
    { simplex := (F.app (op b)).app l s.simplex
      path := fun i ↦ s.path i ≫ F.app (op ⦋0⦌)
      path_zero := fun i ↦ by
        simp [h i, ← SSet.const_comp, ← Category.assoc, s.path_zero]
      path_one := fun i ↦ by
        rw [← Category.assoc, s.path_one, SSet.yonedaEquiv_symm_comp]
        exact congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom
          (NatTrans.congr_app (F.naturality (SimplexCategory.const ⦋0⦌ b i).op) l) _) }
  naturality l l' g := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ VertexFibreSimplex'.ext ?_ (funext fun i ↦ ?_)
    · exact NatTrans.naturality_apply (F.app (op b)) g _
    · exact Category.assoc _ _ _

/-- The point of the homotopy fibre given by a simplex over its own vertices. -/
noncomputable def ofSimplex (σ : (X.obj (op b)) _⦋0⦌)
    (h : ∀ i, x i = (X.map (SimplexCategory.const ⦋0⦌ b i).op).app _ σ) :
    (X.vertexFibre' x) _⦋0⦌ where
  simplex := σ
  path i := CartesianMonoidalCategory.fst _ _ ≫ SSet.const (x i)
  path_zero i := by simp
  path_one i := by
    rw [h i]
    simp only [SSet.ι₁_fst_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]

end vertexFibre'

end SimplicialSpace

namespace MultiSimplicialSpace

variable {n : ℕ}

/-- The simplicial space `[a] ↦ X_{a, k}`. -/
def sliceAt' (X : MultiSimplicialSpace (n + 1)) (k : (MultiSimplex n)ᵒᵖ) : SimplicialSpace :=
  X.slice ⋙ (evaluation _ _).obj k

/-- The space of morphisms between two objects, `{x} ×ʰ X_{1, •, …, •} ×ʰ {y}` over
`X_{0, •, …, •}`, as an `n`-uple simplicial space: at each multi-index, the homotopy fibre of
source and target.


-/
def homotopyHom' {X : MultiSimplicialSpace (n + 1)} (x y : X.Object) : MultiSimplicialSpace n where
  obj k := (X.sliceAt' k).vertexFibre' (a := ⦋1⦌) ![objectSimplex x k.unop, objectSimplex y k.unop]
  map {k k'} g := SimplicialSpace.vertexFibre'.map
    (Functor.whiskerLeft X.slice ((evaluation _ _).map g))
    (Fin.forall_fin_two.2 ⟨(objectSimplex_map x g.unop).symm, (objectSimplex_map y g.unop).symm⟩)
  map_id k := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    refine SimplicialSpace.VertexFibreSimplex'.ext ?_ (funext fun i ↦ ?_)
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app ((X.slice.obj (op ⦋1⦌)).map_id k) l) _
    · exact (congrArg (s.path i ≫ ·) ((X.slice.obj (op ⦋0⦌)).map_id k)).trans
        (Category.comp_id _)
  map_comp g g' := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    refine SimplicialSpace.VertexFibreSimplex'.ext ?_ (funext fun i ↦ ?_)
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app ((X.slice.obj (op ⦋1⦌)).map_comp g g') l) _
    · exact (congrArg (s.path i ≫ ·) ((X.slice.obj (op ⦋0⦌)).map_comp g g')).trans
        (Category.assoc _ _ _).symm

end MultiSimplicialSpace

end Canon
