/-
Tensor products of commutative and skew-commutative cubes.
-/
import Canon.Khovanov.CommutativeCube
import Canon.Khovanov.SkewCube
import Canon.Lemmas.Khovanov.TensorHom

/-!
# Tensor products of cubes

Two cubes on the same index set over a monoidal preadditive category are multiplied vertex by
vertex and edge by edge.  A square face of the product commutes when the faces of the two factors
both commute or both anticommute, and anticommutes when one commutes and the other anticommutes.
Khovanov multiplies the commutative cube of a link diagram with a skew cube of signs in this way,
to get a skew cube and from it a complex.

## Main definitions

* `KhovanovB.cubeTensor V W`: the tensor product of two cubes, each commutative or skew.
-/

namespace KhovanovB

universe u v w

open CategoryTheory MonoidalCategory

variable {I : Type u} [DecidableEq I] {B : Type v} [Category.{w} B] [MonoidalCategory B]

/-- The tensor product of two commutative cubes, a commutative cube: the object at `L` is
`V(L) ⊗ W(L)` and the structure map at `(L, a)` is the tensor product of the structure maps of
`V` and of `W` at `(L, a)`. -/
def CommutativeCube.tensor (V W : CommutativeCube I B) : CommutativeCube I B where
  obj L := V.obj L ⊗ W.obj L
  map L a ha := V.map L a ha ⊗ₘ W.map L a ha
  comm L a b ha hb hab hba := by
    rw [eqToHom_tensorObj V.obj W.obj (Finset.insert_comm a b L), tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      V.comm L a b ha hb hab hba, W.comm L a b ha hb hab hba]

variable [Preadditive B] [MonoidalPreadditive B]

/-- The tensor product of a commutative cube with a skew cube, a skew cube: the object at `L` is
`V(L) ⊗ W(L)` and the structure map at `(L, a)` is the tensor product of the structure maps of
`V` and of `W` at `(L, a)`. -/
def CommutativeCube.tensorSkew (V : CommutativeCube I B) (W : SkewCube I B) : SkewCube I B where
  obj L := V.obj L ⊗ W.obj L
  map L a ha := V.map L a ha ⊗ₘ W.map L a ha
  anticomm L a b ha hb hab hba := by
    rw [eqToHom_tensorObj V.obj W.obj (Finset.insert_comm a b L), tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ← V.comm L a b ha hb hab hba, ← MonoidalPreadditive.tensor_add,
      W.anticomm L a b ha hb hab hba, MonoidalPreadditive.tensor_zero]

/-- The tensor product of a skew cube with a commutative cube, a skew cube: the object at `L` is
`V(L) ⊗ W(L)` and the structure map at `(L, a)` is the tensor product of the structure maps of
`V` and of `W` at `(L, a)`. -/
def SkewCube.tensorCommutative (V : SkewCube I B) (W : CommutativeCube I B) : SkewCube I B where
  obj L := V.obj L ⊗ W.obj L
  map L a ha := V.map L a ha ⊗ₘ W.map L a ha
  anticomm L a b ha hb hab hba := by
    rw [eqToHom_tensorObj V.obj W.obj (Finset.insert_comm a b L), tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ← W.comm L a b ha hb hab hba, ← MonoidalPreadditive.add_tensor,
      V.anticomm L a b ha hb hab hba, MonoidalPreadditive.zero_tensor]

/-- The tensor product of two skew cubes, a commutative cube: the object at `L` is
`V(L) ⊗ W(L)` and the structure map at `(L, a)` is the tensor product of the structure maps of
`V` and of `W` at `(L, a)`. -/
def SkewCube.tensor (V W : SkewCube I B) : CommutativeCube I B where
  obj L := V.obj L ⊗ W.obj L
  map L a ha := V.map L a ha ⊗ₘ W.map L a ha
  comm L a b ha hb hab hba := by
    rw [eqToHom_tensorObj V.obj W.obj (Finset.insert_comm a b L), tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      eq_neg_of_add_eq_zero_left (V.anticomm L a b ha hb hab hba),
      eq_neg_of_add_eq_zero_left (W.anticomm L a b ha hb hab hba), neg_tensorHom_neg]

/-- The tensor product `V ⊗ W` of two `I`-cubes, each of which is a commutative cube or a skew
cube.  Its object at a subset `L` is `V(L) ⊗ W(L)`, and its structure map at `(L, a)` is the
tensor product `ξ^V_a(L) ⊗ ξ^W_a(L)` of the structure maps of `V` and of `W`.  It is a
commutative cube when `V` and `W` are of the same kind, both commutative or both skew, and a skew
cube when one of them is commutative and the other skew.

See more: khovanov-functor-valued-tangles p.31
See more: khovanov-functor-valued-tangles p.32
See more: khovanov-functor-valued-tangles p.31
Convention: the cubes are over any monoidal preadditive category; the source's is the graded modules over the integer polynomials in `c`, `c` of degree two, with the maps that preserve degree and the tensor product over that ring; a cube of either kind is a term of the sum type: commutative left, skew right. -/
def cubeTensor : CommutativeCube I B ⊕ SkewCube I B → CommutativeCube I B ⊕ SkewCube I B →
    CommutativeCube I B ⊕ SkewCube I B
  | .inl V, .inl W => .inl (V.tensor W)
  | .inl V, .inr W => .inr (V.tensorSkew W)
  | .inr V, .inl W => .inr (V.tensorCommutative W)
  | .inr V, .inr W => .inl (V.tensor W)

end KhovanovB
