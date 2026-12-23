import Canon.CobordismLurie.LabelledSimplex.Category
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Spaces of simplices over given objects

For objects `v 0, …, v N` of an (n+1)-uple simplicial space `X` the n-uple simplicial space of
`N`-simplices over them is the levelwise homotopy fibre over `(v 0, …, v N)` of the map sending a
simplex of the first direction to its vertices. For `N = 1` this is the space of arrows and for
`N = 2` the space of composition witnesses. It is contravariant in the labelled simplex.

## Main definitions

* `CobordismLurie.simplexSpace X v`: the space of simplices over the objects `v`.
* `CobordismLurie.simplexMap X f`: the operator of a map of labelled simplices.
-/

universe u v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace CobordismLurie

section Tuple

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The product of `N + 1` copies of `M`, nested to the right. -/
abbrev tuplePow (M : C) : ℕ → C
  | 0 => M
  | N + 1 => M ⊗ tuplePow M N

/-- The projection of a tuple to one entry. -/
def tuplePr (M : C) : ∀ {N : ℕ}, Fin (N + 1) → (tuplePow M N ⟶ M)
  | 0, _ => 𝟙 M
  | _ + 1, i => Fin.cases (fst M _) (fun j => snd M _ ≫ tuplePr M j) i

/-- The map to a product with given components. -/
def tupleLift {T M : C} : ∀ {N : ℕ}, (Fin (N + 1) → (T ⟶ M)) → (T ⟶ tuplePow M N)
  | 0, f => f 0
  | _ + 1, f => lift (f 0) (tupleLift fun i => f i.succ)

/-- The components of a map to a product. -/
theorem tupleLift_pr {T M : C} : ∀ {N : ℕ} (f : Fin (N + 1) → (T ⟶ M)) (i : Fin (N + 1)),
    tupleLift f ≫ tuplePr M i = f i
  | 0, f, i => (Category.comp_id _).trans (congrArg f (Subsingleton.elim (α := Fin 1) 0 i))
  | N + 1, f, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact lift_fst _ _
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ tuplePr M j) (lift_snd _ _)).trans (tupleLift_pr _ j))

/-- Maps to a product with the same components are equal. -/
theorem tuple_hom_ext {T M : C} : ∀ {N : ℕ} {f g : T ⟶ tuplePow M N},
    (∀ i, f ≫ tuplePr M i = g ≫ tuplePr M i) → f = g
  | 0, f, g, h => by simpa [tuplePr] using h 0
  | N + 1, f, g, h => by
    refine CartesianMonoidalCategory.hom_ext _ _ (h 0) (tuple_hom_ext fun i => ?_)
    simpa [tuplePr] using h i.succ

/-- Precomposition with a map to a product. -/
theorem comp_tupleLift {S T M : C} {N : ℕ} (g : S ⟶ T) (f : Fin (N + 1) → (T ⟶ M)) :
    g ≫ tupleLift f = tupleLift fun i => g ≫ f i :=
  tuple_hom_ext fun i => by rw [Category.assoc, tupleLift_pr, tupleLift_pr]

end Tuple

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The vertices of the simplices of the first direction. -/
noncomputable abbrev vertexTuple (N : ℕ) :
    X.curry _⦋N⦌ ⟶ tuplePow (X.curry _⦋0⦌) N :=
  tupleLift fun i => X.curry.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ i).op

/-- The degenerate images of a tuple of objects. -/
noncomputable abbrev objTuple {N : ℕ} (v : Fin (N + 1) → X.Obj) :
    (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶ tuplePow (X.curry _⦋0⦌) N :=
  tupleLift fun i => X.objPoint (v i)

/-- The n-uple simplicial space of `N`-simplices of the first direction of `X` over the objects
`v`: at each level the homotopy fibre over their degenerate images of the map to the vertices. -/
noncomputable def simplexSpace {N : ℕ} (v : Fin (N + 1) → X.Obj) : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor (vertexTuple X N) (objTuple X v)

/-- The vertices of a face are the vertices with their places. -/
theorem vertexTuple_comp {M N : ℕ} (θ : (⦋M⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    vertexTuple X N ≫ tupleLift (fun i => tuplePr (X.curry _⦋0⦌) (θ.toOrderHom i)) =
      X.curry.map θ.op ≫ vertexTuple X M := by
  rw [comp_tupleLift, comp_tupleLift]
  refine congrArg tupleLift (funext fun i => ?_)
  rw [tupleLift_pr, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]

/-- The labels of a face are the labels at the places of its vertices. -/
theorem objTuple_comp {s t : LabelledSimplex X.Obj} (f : s ⟶ t) :
    objTuple X t.vert ≫ tupleLift (fun i => tuplePr (X.curry _⦋0⦌) (f.1.toOrderHom i)) =
      𝟙 _ ≫ objTuple X s.vert := by
  rw [comp_tupleLift, Category.id_comp]
  refine congrArg tupleLift (funext fun i => ?_)
  rw [tupleLift_pr, f.2 i]

/-- The map of the spaces of simplices given by a map of labelled simplices: the face or
degeneracy operator of the first direction, with the projection of the paths to the places of the
vertices. -/
noncomputable def simplexMap {s t : LabelledSimplex X.Obj} (f : s ⟶ t) :
    simplexSpace X t.vert ⟶ simplexSpace X s.vert :=
  hoPullbackFunctor.map (X.curry.map f.1.op) (𝟙 _)
    (tupleLift fun i => tuplePr (X.curry _⦋0⦌) (f.1.toOrderHom i))
    (vertexTuple_comp X f.1) (objTuple_comp X f)

/-- The identity gives the identity. -/
theorem simplexMap_id (s : LabelledSimplex X.Obj) :
    simplexMap X (𝟙 s) = 𝟙 (simplexSpace X s.vert) := by
  have hc : (tupleLift fun i => tuplePr (X.curry _⦋0⦌) i) = 𝟙 (tuplePow (X.curry _⦋0⦌) s.len) :=
    tuple_hom_ext fun i => (tupleLift_pr _ i).trans (Category.id_comp _).symm
  refine (hoPullbackFunctor.map_congr (vertexTuple_comp X (𝟙 s : s ⟶ s).1)
    (objTuple_comp X (𝟙 s)) (X.curry.map_id (op ⦋s.len⦌)) rfl hc).trans ?_
  ext K : 2
  exact hoPullback.map_id _ _

/-- A composite gives the composite. -/
theorem simplexMap_comp {s t r : LabelledSimplex X.Obj} (f : s ⟶ t) (g : t ⟶ r) :
    simplexMap X (f ≫ g) = simplexMap X g ≫ simplexMap X f := by
  refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
  apply hoPullbackFunctor.map_congr
  · exact X.curry.map_comp g.1.op f.1.op
  · exact (Category.comp_id _).symm
  · exact tuple_hom_ext fun i => by
      simp only [tupleLift_pr, Category.assoc]
      rfl

end CobordismLurie
