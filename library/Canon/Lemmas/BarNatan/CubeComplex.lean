import Canon.BarNatan.Bracket
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The formal complex of a commutative cube

Let `ι` be a finite type (in the application, the set of crossings of a tangle diagram).  The
vertices of the cube `{0,1}^ι` are the functions `s : ι → Bool`, and there is an edge from `s`
to `s'` when `s'` is `s` with one coordinate changed from `0` to `1`.  A *cube* in a category
`C` consists of an object `X s` at every vertex and of a morphism `e s s' : X s ⟶ X s'` along
every edge (given here as a family indexed by all pairs of vertices, of which only the values
on edges are used); it is *commutative* (`BarNatan.IsCommCube`) when the two ways around every
square face agree.

For a preadditive category `C`, the objects `BarNatan.cubeObj` and the differentials
`BarNatan.cubeD` of Bar-Natan's construction of the Khovanov bracket form a complex
`BarNatan.cubeComplex e h lo so shift : CochainComplex (Mat_ C) ℤ` over the additive closure
`Mat_ C` of `C` as soon as the cube is commutative: every square face of the cube carries an
odd number of minus signs, so the commuting faces anticommute after the signs are put in, which
is why the differential squares to zero (`BarNatan.cubeD_comp_cubeD`).  The chain objects vanish
outside the degrees `-shift, …, |ι| - shift` (`BarNatan.isZero_cubeComplex_X`).
-/

open CategoryTheory

namespace BarNatan

universe v u

variable {ι : Type} [Fintype ι]

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A cube of morphisms `e s s' : X s ⟶ X s'` is *commutative* when its square faces commute:
for every vertex `s`, the two paths of two edges from `s` to a vertex `t` two steps higher,
through the intermediate vertices `s₁` and `s₂`, have the same composite. -/
def IsCommCube {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s') : Prop :=
  ∀ s s₁ s₂ t, IsCubeEdge s s₁ → IsCubeEdge s₁ t → IsCubeEdge s s₂ → IsCubeEdge s₂ t →
    e s s₁ ≫ e s₁ t = e s s₂ ≫ e s₂ t

section DecidableEq

variable [DecidableEq ι]

/-- The **formal complex of a commutative cube** in a preadditive category `C`, with objects
`X s` at the vertices and morphisms `e s s'` along the edges: a cochain complex over the
additive closure `Mat_ C`.  Its chain object in degree `j` is the formal direct sum of the
objects at the vertices of height `j + shift`, listed in increasing order for `so`; its
differential is the matrix of the edge maps, the edge changing the coordinate `c` of `s` being
multiplied by `(-1)^m`, with `m` the number of ones of `s` before `c` in the order `lo`. -/
noncomputable def cubeComplex {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift : ℤ) :
    CochainComplex (Mat_ C) ℤ :=
  CochainComplex.of (cubeObj X so shift) (cubeD e lo so shift)
    (cubeD_comp_cubeD e he lo so shift)

/-- The differential of the formal complex of a cube between consecutive degrees is the matrix
of signed edge maps. -/
theorem cubeComplex_d {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s') (he : IsCommCube e)
    (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift j : ℤ) :
    (cubeComplex e he lo so shift).d j (j + 1) = cubeD e lo so shift j :=
  CochainComplex.of_d _ _ _

/-- The formal complex of a cube is of finite length: its chain objects are zero in the
degrees below `-shift` and above `|ι| - shift`. -/
theorem isZero_cubeComplex_X {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift j : ℤ)
    (hj : j < -shift ∨ (Fintype.card ι : ℤ) - shift < j) :
    Limits.IsZero ((cubeComplex e he lo so shift).X j) :=
  isZero_cubeObj X so shift j hj

/-- The formal complex of a commutative cube has finite length. -/
theorem finiteLength_cubeComplex {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift : ℤ) :
    finiteLength (Mat_ C) (cubeComplex e he lo so shift) :=
  ⟨-shift, (Fintype.card ι : ℤ) - shift, fun j hj => isZero_cubeComplex_X e he lo so shift j hj⟩

end DecidableEq

end BarNatan
