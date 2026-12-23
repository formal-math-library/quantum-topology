import Canon.Khovanov.CubeTensor
import Canon.Khovanov.CubeTensor.Witnesses.GradedModule
import Canon.Lemmas.Khovanov.CubeFunctor
import Canon.Lemmas.Khovanov.SignCube
import Canon.Topology.Knot.Khovanov.Invariance.TriplePoint
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Polynomial.Basic

/-!
# Tests for the tensor product of cubes

The tensor product of two cubes, each commutative or skew, has the tensor products of the objects
and of the structure maps, and is commutative exactly when the two factors are of the same kind.
The kind is forced: the product of a commutative cube and a skew cube of abelian groups can have
a square face that does not commute.  The tensor product of a commutative cube with a constant
cube tensors the structure maps with an identity.  The tensor product of a commutative cube with
the sign cube at the unit object, or of a sign cube with a commutative cube, multiplies the
structure maps by the signs of the edges; the tensor product of two sign cubes has no signs.
Over the modules over the polynomial ring `ℤ[c]` the objects are the tensor products over `ℤ[c]`
and the structure maps send `x ⊗ y` to the tensor of the images.  The examples there are the
product of a commutative cube with the cube of orientation modules and the product of the cube of
a plane diagram with it.  The product of two commutative cubes is the cube of
`CategoryTheory.CommCube.tensor`, and the product of a commutative cube with a skew cube is the
cube of `CategoryTheory.CommCube.tensorSkew`.

The last section takes the source's category itself: the graded modules over `ℤ[c]`, in which `c`
has degree two, with the homomorphisms that preserve the degree, under the tensor product over
`ℤ[c]` of `Canon.Khovanov.CubeTensor.Witnesses.GradedModule`.  There the module of the product
at `L` is the tensor product over `ℤ[c]` of the two modules at `L`, its part of degree `n` is
spanned by the tensors of homogeneous elements whose degrees add up to `n`, a tensor of
homogeneous elements that is not zero has one degree only, `c` raises the degree by two, and
the structure maps are the tensor products of the structure maps and preserve the degree.  The
examples are the product of the constant cube and the sign cube at `ℤ[c]`, in which `1 ⊗ c` has
degree two, and the product of the cube of a plane diagram, with its grading, and the sign cube
at `ℤ[c]` on the crossings; with the grading forgotten, the latter is the skew cube from which
the Khovanov complex of the diagram is made.
-/

namespace KhovanovB

namespace CubeTensorSanity

universe u v w

open CategoryTheory MonoidalCategory

section General

variable {I : Type u} [DecidableEq I] {B : Type v} [Category.{w} B] [MonoidalCategory B]
  [Preadditive B] [MonoidalPreadditive B]

/-- The object at `L` of a cube of either kind. -/
def objOf (X : CommutativeCube I B ⊕ SkewCube I B) (L : Finset I) : B :=
  Sum.elim (fun V => V.obj L) (fun V => V.obj L) X

/-- The structure map at `(L, a)` of a cube of either kind. -/
def mapOf (X : CommutativeCube I B ⊕ SkewCube I B) (L : Finset I) (a : I) (ha : a ∉ L) :
    objOf X L ⟶ objOf X (insert a L) :=
  Sum.rec (motive := fun X => objOf X L ⟶ objOf X (insert a L)) (fun V => V.map L a ha)
    (fun V => V.map L a ha) X

/-! ### Objects, structure maps and kind of the product -/

/-- The object of the tensor product at `L` is the tensor product of the objects at `L`, for
cubes of either kind. -/
theorem objOf_cubeTensor (X Y : CommutativeCube I B ⊕ SkewCube I B) (L : Finset I) :
    objOf (cubeTensor X Y) L = objOf X L ⊗ objOf Y L := by
  rcases X with V | V <;> rcases Y with W | W <;> rfl

/-- The structure map of the tensor product at `(L, a)` is the tensor product of the structure
maps at `(L, a)`, for cubes of either kind. -/
theorem mapOf_cubeTensor (X Y : CommutativeCube I B ⊕ SkewCube I B) (L : Finset I) (a : I)
    (ha : a ∉ L) :
    HEq (mapOf (cubeTensor X Y) L a ha) (mapOf X L a ha ⊗ₘ mapOf Y L a ha) := by
  rcases X with V | V <;> rcases Y with W | W <;> rfl

/-- The tensor product is a commutative cube exactly when the two cubes are of the same kind. -/
theorem isLeft_cubeTensor (X Y : CommutativeCube I B ⊕ SkewCube I B) :
    (cubeTensor X Y).isLeft = (X.isLeft == Y.isLeft) := by
  rcases X with V | V <;> rcases Y with W | W <;> rfl

/-- Tensoring a commutative cube with the constant cube at an object `X`, all of whose structure
maps are the identity of `X`, tensors its structure maps with the identity of `X`. -/
theorem mapOf_cubeTensor_const (V : CommutativeCube I B) (X : B) (L : Finset I) (a : I)
    (ha : a ∉ L) :
    HEq (mapOf (cubeTensor (.inl V)
        (.inl (CommutativeCube.ofFunctor ((Functor.const (Finset I)).obj X)))) L a ha)
      (V.map L a ha ⊗ₘ 𝟙 X) :=
  HEq.rfl

/-! ### The older forms of the notion -/

/-- The product of two commutative cubes is the cube of the internal tensor product
`CategoryTheory.CommCube.tensor` of the functors that extend them. -/
theorem cubeTensor_inl_inl_eq_tensor (V W : CommutativeCube I B) :
    cubeTensor (.inl V) (.inl W) =
      .inl (CommutativeCube.ofFunctor (CommCube.tensor V.toFunctor W.toFunctor)) := by
  refine congrArg Sum.inl ?_
  simp only [CommutativeCube.tensor, CommutativeCube.ofFunctor, CommutativeCube.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_⟩
  funext L a ha
  exact (congrArg₂ (· ⊗ₘ ·) (CommutativeCube.toFunctor_map_homOfLE V L a ha)
    (CommutativeCube.toFunctor_map_homOfLE W L a ha)).symm

end General

/-! ### Products with sign cubes -/

section Sign

variable {I : Type u} [LinearOrder I] {B : Type v} [Category.{w} B] [MonoidalCategory B]
  [Preadditive B] [MonoidalPreadditive B]

/-- Tensoring a commutative cube with the sign cube at the unit object multiplies its structure
maps by the signs of the edges. -/
theorem mapOf_cubeTensor_sign (V : CommutativeCube I B) (L : Finset I) (a : I) (ha : a ∉ L) :
    HEq (mapOf (cubeTensor (.inl V) (.inr (SkewCube.sign I (𝟙_ B)))) L a ha)
      (cubeSign L a • (V.map L a ha ⊗ₘ 𝟙 (𝟙_ B))) :=
  heq_of_eq (tensorHom_zsmul _ _ _)

/-- Tensoring the sign cube at an object `X`, on the left, with a commutative cube multiplies the
structure maps of the cube, tensored with the identity of `X`, by the signs of the edges. -/
theorem mapOf_cubeTensor_sign_left (X : B) (V : CommutativeCube I B) (L : Finset I) (a : I)
    (ha : a ∉ L) :
    HEq (mapOf (cubeTensor (.inr (SkewCube.sign I X)) (.inl V)) L a ha)
      (cubeSign L a • (𝟙 X ⊗ₘ V.map L a ha)) :=
  heq_of_eq (zsmul_tensorHom _ _ _)

/-- The tensor product of two sign cubes has identity structure maps: the signs cancel. -/
theorem mapOf_cubeTensor_sign_sign (X Y : B) (L : Finset I) (a : I) (ha : a ∉ L) :
    HEq (mapOf (cubeTensor (.inr (SkewCube.sign I X)) (.inr (SkewCube.sign I Y))) L a ha)
      (𝟙 (X ⊗ Y)) := by
  refine heq_of_eq ?_
  change (cubeSign L a • 𝟙 X) ⊗ₘ (cubeSign L a • 𝟙 Y) = 𝟙 (X ⊗ Y)
  rw [zsmul_tensorHom, tensorHom_zsmul, smul_smul, cubeSign_mul_self, one_smul, tensorHom_id,
    id_whiskerRight]

end Sign

/-! ### The kind of a mixed product is forced -/

section Fails

open TensorProduct

private theorem neg_id_tensorUnit_ne :
    -𝟙 (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ (ModuleCat.{0} ℤ)) ≠
      𝟙 (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ (ModuleCat.{0} ℤ)) := by
  intro h
  have h1 := congrArg (fun f => TensorProduct.lid ℤ ℤ (f.hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)))) h
  simp at h1

/-- The product of a commutative cube and a skew cube need not be a commutative cube: for the
constant cube at `ℤ` and the sign cube at `ℤ` on two indices, the two composites of the structure
maps of the product around the square are different. -/
theorem exists_cubeTensor_comp_ne :
    ∃ (V : CommutativeCube (Fin 2) (ModuleCat.{0} ℤ)) (W : SkewCube (Fin 2) (ModuleCat.{0} ℤ))
      (h₀ : (0 : Fin 2) ∉ (∅ : Finset (Fin 2))) (h₁ : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)))
      (h₀₁ : (1 : Fin 2) ∉ insert (0 : Fin 2) ∅) (h₁₀ : (0 : Fin 2) ∉ insert (1 : Fin 2) ∅),
      mapOf (cubeTensor (.inl V) (.inr W)) ∅ 0 h₀ ≫
          mapOf (cubeTensor (.inl V) (.inr W)) (insert 0 ∅) 1 h₀₁ ≠
        mapOf (cubeTensor (.inl V) (.inr W)) ∅ 1 h₁ ≫
          mapOf (cubeTensor (.inl V) (.inr W)) (insert 1 ∅) 0 h₁₀ ≫
            eqToHom (congrArg (objOf (cubeTensor (.inl V) (.inr W)))
              (Finset.insert_comm 0 1 ∅)) := by
  refine ⟨CommutativeCube.ofFunctor ((Functor.const _).obj (𝟙_ _)), SkewCube.sign (Fin 2) (𝟙_ _),
    by decide, by decide, by decide, by decide, ?_⟩
  have e : ∀ (L : Finset (Fin 2)) (a : Fin 2) (ha : a ∉ L),
      mapOf (cubeTensor (.inl (CommutativeCube.ofFunctor ((Functor.const _).obj (𝟙_ _))))
        (.inr (SkewCube.sign (Fin 2) (𝟙_ (ModuleCat.{0} ℤ))))) L a ha =
        cubeSign L a • 𝟙 (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ (ModuleCat.{0} ℤ)) := by
    intro L a ha
    change 𝟙 (𝟙_ (ModuleCat.{0} ℤ)) ⊗ₘ (cubeSign L a • 𝟙 (𝟙_ (ModuleCat.{0} ℤ))) = _
    rw [tensorHom_zsmul, tensorHom_id, id_whiskerRight]
  rw [e, e, e, e]
  change (cubeSign ∅ (0 : Fin 2) • 𝟙 (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ (ModuleCat.{0} ℤ))) ≫
      (cubeSign (insert (0 : Fin 2) ∅) (1 : Fin 2) •
        𝟙 (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ (ModuleCat.{0} ℤ))) ≠
    (cubeSign ∅ (1 : Fin 2) • 𝟙 (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ (ModuleCat.{0} ℤ))) ≫
      (cubeSign (insert (1 : Fin 2) ∅) (0 : Fin 2) •
        𝟙 (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ (ModuleCat.{0} ℤ))) ≫
        𝟙 (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ (ModuleCat.{0} ℤ))
  have c1 : cubeSign (∅ : Finset (Fin 2)) 0 = 1 := by decide
  have c2 : cubeSign (insert (0 : Fin 2) ∅) (1 : Fin 2) = -1 := by decide
  have c3 : cubeSign (∅ : Finset (Fin 2)) 1 = 1 := by decide
  have c4 : cubeSign (insert (1 : Fin 2) ∅) (0 : Fin 2) = 1 := by decide
  rw [c1, c2, c3, c4, one_smul, neg_smul, one_smul, Category.id_comp, Category.id_comp,
    Category.id_comp]
  exact neg_id_tensorUnit_ne

end Fails

/-! ### Modules over `ℤ[c]` -/

section Polynomial

open Polynomial TensorProduct

variable {I : Type} [DecidableEq I]

/-- Over the modules over `ℤ[c]`, the object at `L` of the product of a commutative cube `V` and
a skew cube `W` is the tensor product of `V(L)` and `W(L)` over `ℤ[c]`, and the structure map at
`(L, a)` sends `x ⊗ y` to the tensor of the images of `x` and `y` under the structure maps of
`V` and `W`. -/
theorem mapOf_cubeTensor_tmul (V : CommutativeCube I (ModuleCat.{0} ℤ[X]))
    (W : SkewCube I (ModuleCat.{0} ℤ[X])) (L : Finset I) (a : I) (ha : a ∉ L) (x : V.obj L)
    (y : W.obj L) :
    (mapOf (cubeTensor (.inl V) (.inr W)) L a ha).hom (x ⊗ₜ[ℤ[X]] y) =
      (V.map L a ha).hom x ⊗ₜ[ℤ[X]] (W.map L a ha).hom y :=
  rfl

end Polynomial

/-! ### Graded modules over `ℤ[c]` with the homomorphisms that preserve the degree -/

section Graded

open TensorProduct Khovanov

variable {I : Type} [DecidableEq I]

/-- Over the graded modules over `ℤ[c]` with the homomorphisms that preserve the degree, the
module at `L` of the product of two cubes, each commutative or skew, is the tensor product over
`ℤ[c]` of the modules at `L`. -/
theorem carrier_objOf_cubeTensor_gradedModule
    (X Y : CommutativeCube I GradedModule.{0} ⊕ SkewCube I GradedModule.{0}) (L : Finset I) :
    (objOf (cubeTensor X Y) L).carrier =
      ((objOf X L).carrier ⊗[GroundRing] (objOf Y L).carrier) := by
  rcases X with V | V <;> rcases Y with W | W <;> rfl

/-- Over the graded modules over `ℤ[c]`, the part of degree `n` of the module at `L` of the
product of a commutative cube `V` and a skew cube `W` is spanned by the tensors `x ⊗ y` of an
element `x` of `V(L)` of degree `i` and an element `y` of `W(L)` of degree `j` with
`i + j = n`. -/
theorem grading_objOf_cubeTensor_gradedModule (V : CommutativeCube I GradedModule.{0})
    (W : SkewCube I GradedModule.{0}) (L : Finset I) (n : ℤ) :
    (objOf (cubeTensor (.inl V) (.inr W)) L).grading n =
      Submodule.span ℤ {z | ∃ (i j : ℤ) (x : (V.obj L).carrier) (y : (W.obj L).carrier),
        x ∈ (V.obj L).grading i ∧ y ∈ (W.obj L).grading j ∧ i + j = n ∧
          z = x ⊗ₜ[GroundRing] y} :=
  rfl

/-- Over the graded modules over `ℤ[c]`, a tensor `x ⊗ y` of homogeneous elements that is not
zero lies in the part of degree `n` of the module at `L` of the product exactly when `n` is the
sum of the degrees of `x` and `y`. -/
theorem tmul_mem_grading_objOf_cubeTensor_iff (V : CommutativeCube I GradedModule.{0})
    (W : SkewCube I GradedModule.{0}) (L : Finset I) {i j n : ℤ} {x : (V.obj L).carrier}
    {y : (W.obj L).carrier} (hx : x ∈ (V.obj L).grading i) (hy : y ∈ (W.obj L).grading j)
    (h0 : x ⊗ₜ[GroundRing] y ≠ 0) :
    x ⊗ₜ[GroundRing] y ∈ (objOf (cubeTensor (.inl V) (.inr W)) L).grading n ↔ n = i + j := by
  constructor
  · intro hn
    by_contra hne
    have h1 := GradedModule.projTensor_of_mem (i + j) hn
    rw [if_neg hne, GradedModule.projTensor_of_mem (i + j)
      (GradedModule.tmul_mem_tensorGrading hx hy), if_pos rfl] at h1
    exact h0 h1
  · rintro rfl
    exact GradedModule.tmul_mem_tensorGrading hx hy

/-- Over the graded modules over `ℤ[c]`, the variable `c` raises the degree by two in the module
at `L` of the product of two cubes. -/
theorem c_smul_mem_grading_objOf_cubeTensor
    (X Y : CommutativeCube I GradedModule.{0} ⊕ SkewCube I GradedModule.{0}) (L : Finset I)
    {n : ℤ} {z : (objOf (cubeTensor X Y) L).carrier}
    (hz : z ∈ (objOf (cubeTensor X Y) L).grading n) :
    GroundRing.c • z ∈ (objOf (cubeTensor X Y) L).grading (n + 2) := by
  have hc : GroundRing.c ∈ GroundRing.grading 2 :=
    (MvPolynomial.mem_weightedHomogeneousSubmodule ℤ _ _ _).2
      (MvPolynomial.isWeightedHomogeneous_X ℤ (fun _ : Unit => (2 : ℤ)) ())
  have h := SetLike.GradedSMul.smul_mem hc hz
  rwa [vadd_eq_add, add_comm] at h

/-- Over the graded modules over `ℤ[c]`, the structure map at `(L, a)` of the product of a
commutative cube `V` and a skew cube `W` sends `x ⊗ y` to the tensor of the images of `x` and
`y` under the structure maps of `V` and `W`. -/
theorem mapOf_cubeTensor_gradedModule_tmul (V : CommutativeCube I GradedModule.{0})
    (W : SkewCube I GradedModule.{0}) (L : Finset I) (a : I) (ha : a ∉ L)
    (x : (V.obj L).carrier) (y : (W.obj L).carrier) :
    GradedModule.HomOfDegree.toLinearMap (mapOf (cubeTensor (.inl V) (.inr W)) L a ha)
        (x ⊗ₜ[GroundRing] y) =
      GradedModule.HomOfDegree.toLinearMap (V.map L a ha) x ⊗ₜ[GroundRing]
        GradedModule.HomOfDegree.toLinearMap (W.map L a ha) y :=
  rfl

/-- Over the graded modules over `ℤ[c]`, the structure maps of the product of two cubes preserve
the degree. -/
theorem mapOf_cubeTensor_gradedModule_mem_grading
    (X Y : CommutativeCube I GradedModule.{0} ⊕ SkewCube I GradedModule.{0}) (L : Finset I)
    (a : I) (ha : a ∉ L) {n : ℤ} {z : (objOf (cubeTensor X Y) L).carrier}
    (hz : z ∈ (objOf (cubeTensor X Y) L).grading n) :
    GradedModule.HomOfDegree.toLinearMap (mapOf (cubeTensor X Y) L a ha) z ∈
      (objOf (cubeTensor X Y) (insert a L)).grading n := by
  have h := GradedModule.HomOfDegree.map_mem (mapOf (cubeTensor X Y) L a ha) hz
  rwa [zero_add] at h

/-- The functor that forgets the grading carries the structure maps of the product of a
commutative cube and a skew cube of graded modules over `ℤ[c]` to the tensor products over `ℤ[c]`
of the underlying linear maps. -/
theorem forget_map_mapOf_cubeTensor_gradedModule (V : CommutativeCube I GradedModule.{0})
    (W : SkewCube I GradedModule.{0}) (L : Finset I) (a : I) (ha : a ∉ L) :
    GradedModule.toModuleCat.map (mapOf (cubeTensor (.inl V) (.inr W)) L a ha) =
      GradedModule.toModuleCat.map (V.map L a ha) ⊗ₘ GradedModule.toModuleCat.map (W.map L a ha) :=
  rfl

/-- In the product of the constant cube at `ℤ[c]` and the sign cube at `ℤ[c]`, two cubes of
graded modules over `ℤ[c]`, the element `1 ⊗ c` of the module `ℤ[c] ⊗ ℤ[c]` at `L` has degree
two and does not have degree zero. -/
theorem one_tmul_c_mem_grading_objOf_cubeTensor {J : Type} [LinearOrder J] (L : Finset J) :
    (1 : GroundRing) ⊗ₜ[GroundRing] GroundRing.c ∈
        (objOf (cubeTensor
          (.inl (CommutativeCube.ofFunctor ((Functor.const (Finset J)).obj (𝟙_ GradedModule.{0}))))
          (.inr (SkewCube.sign J (𝟙_ GradedModule.{0})))) L).grading 2 ∧
      (1 : GroundRing) ⊗ₜ[GroundRing] GroundRing.c ∉
        (objOf (cubeTensor
          (.inl (CommutativeCube.ofFunctor ((Functor.const (Finset J)).obj (𝟙_ GradedModule.{0}))))
          (.inr (SkewCube.sign J (𝟙_ GradedModule.{0})))) L).grading 0 := by
  have h1 : (1 : GroundRing) ∈ GroundRing.grading 0 := SetLike.GradedOne.one_mem
  have hc : GroundRing.c ∈ GroundRing.grading 2 :=
    (MvPolynomial.mem_weightedHomogeneousSubmodule ℤ _ _ _).2
      (MvPolynomial.isWeightedHomogeneous_X ℤ (fun _ : Unit => (2 : ℤ)) ())
  have h0 : (1 : GroundRing) ⊗ₜ[GroundRing] GroundRing.c ≠ 0 := by
    intro h
    have h' := congrArg (TensorProduct.lid GroundRing GroundRing) h
    rw [TensorProduct.lid_tmul, one_smul, map_zero] at h'
    exact MvPolynomial.X_ne_zero () h'
  have key := fun n : ℤ => tmul_mem_grading_objOf_cubeTensor_iff (n := n)
    (CommutativeCube.ofFunctor ((Functor.const (Finset J)).obj (𝟙_ GradedModule.{0})))
    (SkewCube.sign J (𝟙_ GradedModule.{0})) L h1 hc h0
  exact ⟨(key 2).2 (by norm_num), fun h => by simpa using (key 0).1 h⟩

/-- The sign cube at `ℤ[c]` on the crossings of a plane diagram, a skew cube of graded modules
over `ℤ[c]`: the module `ℤ[c]` at every set of crossings, and on the edge from `L` to `La` the
sign `-1` to the number of crossings in `L` that come after `a` in the lexicographic order of the
plane. -/
noncomputable def diagramSignCube (D : Khovanov.PlaneDiagram) :
    SkewCube D.crossingFinset GradedModule.{0} :=
  letI : LinearOrder D.crossingFinset :=
    { LinearOrder.lift' (fun a : D.crossingFinset => OrderDual.toDual (toLex a.1))
        (fun _ _ h => Subtype.ext (toLex.injective (OrderDual.toDual.injective h))) with
      toDecidableEq := inferInstance }
  SkewCube.sign D.crossingFinset (𝟙_ GradedModule.{0})

/-- The product of the cube of a plane diagram, a commutative cube of graded modules over `ℤ[c]`,
and the sign cube at `ℤ[c]` on its crossings is a skew cube of graded modules.  Its module at a
set `L` of crossings is the tensor product over `ℤ[c]` of the module of the resolution at `L` and
`ℤ[c]`, in which `x ⊗ 1` has the degree of `x`. -/
theorem cubeTensor_gradedModule_cubeOfResolutions {D : Khovanov.PlaneDiagram}
    (Q : D.CubeOfResolutions) (L : Finset D.crossingFinset) :
    (cubeTensor (.inl (CommutativeCube.ofFunctor Q.toCommCube))
        (.inr (diagramSignCube D))).isRight = true ∧
      (objOf (cubeTensor (.inl (CommutativeCube.ofFunctor Q.toCommCube))
          (.inr (diagramSignCube D))) L).carrier =
        ((Q.toCommCube.obj L).carrier ⊗[GroundRing] GroundRing) ∧
      ∀ (n : ℤ) (x : (Q.toCommCube.obj L).carrier), x ∈ (Q.toCommCube.obj L).grading n →
        x ⊗ₜ[GroundRing] (1 : GroundRing) ∈
          (objOf (cubeTensor (.inl (CommutativeCube.ofFunctor Q.toCommCube))
            (.inr (diagramSignCube D))) L).grading n := by
  refine ⟨rfl, rfl, fun n x hx => ?_⟩
  have h1 : (1 : GroundRing) ∈ GroundRing.grading 0 := SetLike.GradedOne.one_mem
  have h := GradedModule.tmul_mem_tensorGrading (N := 𝟙_ GradedModule.{0}) hx h1
  rwa [add_zero] at h

/-- In the product of the cube of a plane diagram and the sign cube at `ℤ[c]` on its crossings,
cubes of graded modules over `ℤ[c]`, the structure map at `(L, a)` sends `x ⊗ r` to the tensor of
the image of `x` under the map of the diagram and `r`, multiplied by the sign of the edge from
`L` to `La` in the Khovanov complex of the diagram. -/
theorem mapOf_cubeTensor_gradedModule_cubeOfResolutions_tmul {D : Khovanov.PlaneDiagram}
    (Q : D.CubeOfResolutions) (L : Finset D.crossingFinset)
    (a : D.crossingFinset) (ha : a ∉ L) (x : (Q.toCommCube.obj L).carrier) (r : GroundRing) :
    GradedModule.HomOfDegree.toLinearMap
        (mapOf (cubeTensor (.inl (CommutativeCube.ofFunctor Q.toCommCube))
          (.inr (diagramSignCube D))) L a ha) (x ⊗ₜ[GroundRing] r) =
      D.crossingOrderSign L a •
        (GradedModule.HomOfDegree.toLinearMap (Q.toCommCube.structureMap L a) x
          ⊗ₜ[GroundRing] r) := by
  have h : ∀ (k : ℤ) (y : (Q.toCommCube.obj (insert a L)).carrier),
      y ⊗ₜ[GroundRing] (k • r) = k • (y ⊗ₜ[GroundRing] r) :=
    fun k y => TensorProduct.tmul_smul k y r
  exact h _ _

/-- With the grading forgotten, the product of the cube of a plane diagram and the sign cube at
`ℤ[c]`, cubes of graded modules over `ℤ[c]`, is the skew cube from which the Khovanov complex of
the diagram is made: the isomorphisms `V_D(L) ⊗ ℤ[c] ≅ V_D(L)` carry the structure maps of the
product to the structure maps of that skew cube. -/
theorem forget_map_mapOf_cubeTensor_comp_rightUnitor {D : Khovanov.PlaneDiagram}
    (Q : D.CubeOfResolutions) (L : Finset D.crossingFinset) (a : D.crossingFinset)
    (ha : a ∉ L) :
    GradedModule.toModuleCat.map (mapOf (cubeTensor (.inl (CommutativeCube.ofFunctor Q.toCommCube))
        (.inr (diagramSignCube D))) L a ha) ≫
        (ρ_ (GradedModule.toModuleCat.obj (Q.toCommCube.obj (insert a L)))).hom =
      (ρ_ (GradedModule.toModuleCat.obj (Q.toCommCube.obj L))).hom ≫ Q.signedCube.map L a ha := by
  ext1
  refine TensorProduct.ext' ?_
  intro (x : (Q.toCommCube.obj L).carrier) (r : GroundRing)
  change (D.crossingOrderSign L a • r) •
      GradedModule.HomOfDegree.toLinearMap (Q.toCommCube.structureMap L a) x =
    D.crossingOrderSign L a •
      GradedModule.HomOfDegree.toLinearMap (Q.toCommCube.structureMap L a) (r • x)
  rw [map_smul, smul_assoc]

end Graded

end CubeTensorSanity

end KhovanovB
