import Canon.HigherCat.ArrowSpace.Sanity
import Canon.HigherCat.FibreCategory
import Canon.Lemmas.HigherCat.MonoidNerveTwoCategory
import Canon.Lemmas.HigherCat.WitnessEdges

/-!
# Tests of the categories of simplices with given vertices and of their face functors

Over two objects the category is the category of the space of arrows, over three that of the
space of witnesses, whose edges are the two arrows and the composite. In the double nerve of a
monoid a monotone map of vertices restricts chains, degeneracies giving `1`.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

namespace FibreCategorySanity

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2))

/-- Over two objects the simplices are the arrows from the first to the second. -/
theorem fibre_pair (x y : X.Obj) : X.vertexFibre ![x, y] = X.homSpace x y := rfl

/-- Over three objects the simplices are the composition witnesses. -/
theorem fibre_triple (x y z : X.Obj) : X.vertexFibre ![x, y, z] = X.compSpace x y z := rfl

/-- The three edges of a triangle are the two arrows and the composite of the witness. -/
theorem edges_triangle (x y z : X.Obj) :
    X.firstEdge x y z = componentMap (W := X.compSpace x y z) (V := X.homSpace x y)
        (X.compFirst x y z) ∧
      X.secondEdge x y z = componentMap (W := X.compSpace x y z) (V := X.homSpace y z)
        (X.compSecond x y z) ∧
      X.longEdge x y z = componentMap (W := X.compSpace x y z) (V := X.homSpace x z)
        (X.compComposite x y z) :=
  ⟨X.firstEdge_eq_compFirst x y z, X.secondEdge_eq_compSecond x y z,
    X.longEdge_eq_compComposite x y z⟩

/-- The functor of the identity of the vertices is the identity. -/
theorem faceFunctor_identity {m : ℕ} (a : Fin (m + 1) → X.Obj) :
    X.faceFunctor (𝟙 ⦋m⦌) (a := a) (b := a) (fun _ => rfl) = 𝟭 _ :=
  X.faceFunctor_id rfl _

/-- The functor of a composite is the composite of the functors. -/
theorem faceFunctor_composite {k l m : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) (ψ : ⦋k⦌ ⟶ ⦋l⦌)
    (a : Fin (m + 1) → X.Obj) :
    X.faceFunctor φ (a := a) (b := a ∘ φ.toOrderHom) (fun _ => rfl) ⋙
        X.faceFunctor ψ (b := a ∘ φ.toOrderHom ∘ ψ.toOrderHom) (fun _ => rfl) =
      X.faceFunctor (ψ ≫ φ) (fun _ => rfl) :=
  X.faceFunctor_comp rfl _ _ _

/-- In the nerve of `0 < 1`, placed in the first direction, no edge runs from `1` to `0`: the
vertices of the simplices are the given ones, in their order. -/
theorem isEmpty_edges_backwards :
    IsEmpty (FibreCat (n := 0) ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op ⋙
      nerve (Fin 2) ⋙ SimplicialObject.const Type)
      ![nerveEquiv.symm 1, nerveEquiv.symm 0]) := by
  obtain ⟨e⟩ := nonempty_obj_homSpace_nerveInDirection_zero_equiv (Fin 2) 1 0
  exact ⟨fun f => absurd (leOfHom (e f)) (by decide)⟩

variable {M : Type u} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

/-- In the double nerve of a monoid a map of vertices restricts chains along it. -/
theorem chain_restriction {l m : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌)
    {a : Fin (m + 1) → (monoidFibre.space M).Obj} {b : Fin (l + 1) → (monoidFibre.space M).Obj}
    (h : ∀ i, b i = a (φ.toOrderHom i)) (f : FibreCat (monoidFibre.space M) a) :
    monoidFibre.chain (((monoidFibre.space M).faceFunctor φ h).obj f) =
      MonoidChain.reindex φ.toOrderHom (monoidFibre.chain f) :=
  monoidFibre.chain_faceFunctor φ h f

/-- Every chain lies under a simplex with given vertices. -/
theorem exists_simplex {m : ℕ} (a : Fin (m + 1) → (monoidFibre.space M).Obj)
    (c : MonoidChain M m) : ∃ f : FibreCat (monoidFibre.space M) a, monoidFibre.chain f = c :=
  monoidFibre.exists_chain_eq a c

/-- The long edge of a triangle carries the product of its two edges, first edge first. -/
theorem long_edge_product {a b c : (monoidFibre.space M).Obj}
    (t : FibreCat (monoidFibre.space M) ![a, b, c]) :
    monoidFibre.value (((monoidFibre.space M).longEdge a b c).obj t) =
      monoidFibre.value (((monoidFibre.space M).firstEdge a b c).obj t) *
        monoidFibre.value (((monoidFibre.space M).secondEdge a b c).obj t) :=
  monoidFibre.value_longEdge t

end FibreCategorySanity

end HigherCat
