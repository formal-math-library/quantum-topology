import Mathlib.Algebra.Module.PUnit
import Mathlib.Algebra.RingQuot
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.FreeCommRing
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The equivariant real K-theory of a space

Let a compact group `G` act on a compact space `X`.  By a theorem of Segal each equivariant real
vector bundle over `X` is a direct summand of the trivial bundle `X × ℝ^n` of a representation of
`G` on `ℝ^n`.  So it is the family of the images of idempotent matrices that depend continuously
on the point and are carried along by the group.  The ring `KO_G(X)` of virtual bundles has the
classes of these bundles as generators; the sum is the direct sum and the product is the tensor
product.

* `ComplementaryLemmas.RealIdempotent G X` : equivariant real vector bundles over `X`, given in this way.
* `ComplementaryLemmas.EquivariantKO G X` : the ring `KO_G(X)`.
* `ComplementaryLemmas.EquivariantKO.pullback` : the homomorphism induced by an equivariant map.
* `ComplementaryLemmas.EquivariantKO.reduced` : the ideal of the classes that vanish at the base point.
-/

open Matrix
open scoped Kronecker

namespace ComplementaryLemmas

/-- An equivariant real vector bundle over a space `X` with an action of `G`, given as a direct
summand of a trivial bundle: a continuous representation of `G` by real matrices and an idempotent
matrix `e(x)` of the same size, continuous in `x`, with `ρ(g) e(x) = e(g x) ρ(g)`.  The fibre over
`x` is the image of `e(x)`, and `g` maps it to the fibre over `g x` by `ρ(g)`.

This is the real form of `KTheory.EquivariantIdempotent` for the continuous functions on `X`.  For
a compact group and a compact space all equivariant real vector bundles arise so. -/
structure RealIdempotent (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] where
  /-- The finite set that indexes the rows and columns. -/
  index : Type
  /-- It is finite. -/
  [fintype : Fintype index]
  /-- Its equality is decidable. -/
  [decidableEq : DecidableEq index]
  /-- The representation `ρ`. -/
  rep : G →* Matrix index index ℝ
  /-- It is continuous. -/
  continuous_rep : Continuous rep
  /-- The matrix `e(x)` at a point `x`. -/
  matrix : C(X, Matrix index index ℝ)
  /-- It is idempotent. -/
  isIdempotentElem : ∀ x, IsIdempotentElem (matrix x)
  /-- The group carries it along. -/
  equivariant : ∀ g x, rep g * matrix x = matrix (g • x) * rep g

namespace RealIdempotent

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y]

instance (P : RealIdempotent G X) : Fintype P.index := P.fintype

instance (P : RealIdempotent G X) : DecidableEq P.index := P.decidableEq

/-- Two bundles are isomorphic: there are families of matrices, continuous in `x` and compatible
with the group, that are mutually inverse between the images of the idempotents. -/
def Isomorphic (P Q : RealIdempotent G X) : Prop :=
  ∃ (u : C(X, Matrix Q.index P.index ℝ)) (v : C(X, Matrix P.index Q.index ℝ)),
    (∀ x, v x * u x = P.matrix x) ∧ (∀ x, u x * v x = Q.matrix x) ∧
    (∀ g x, Q.rep g * u x = u (g • x) * P.rep g) ∧ ∀ g x, P.rep g * v x = v (g • x) * Q.rep g

variable (X) in
/-- The trivial bundle `X × ℝ^n` of a continuous representation of `G` by matrices. -/
def ofRep {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℝ) (hρ : Continuous ρ) :
    RealIdempotent G X where
  index := ι
  rep := ρ
  continuous_rep := hρ
  matrix := .const X 1
  isIdempotentElem _ := IsIdempotentElem.one
  equivariant _ _ := by rw [ContinuousMap.const_apply, ContinuousMap.const_apply, mul_one, one_mul]

/-- The direct sum of two bundles. -/
def sum (P Q : RealIdempotent G X) : RealIdempotent G X where
  index := P.index ⊕ Q.index
  rep :=
    { toFun := fun g => fromBlocks (P.rep g) 0 0 (Q.rep g)
      map_one' := by rw [map_one, map_one, fromBlocks_one]
      map_mul' := fun g h => by simp [fromBlocks_multiply] }
  continuous_rep := P.continuous_rep.matrix_fromBlocks continuous_const continuous_const
    Q.continuous_rep
  matrix := ⟨fun x => fromBlocks (P.matrix x) 0 0 (Q.matrix x),
    (map_continuous P.matrix).matrix_fromBlocks continuous_const continuous_const
      (map_continuous Q.matrix)⟩
  isIdempotentElem x := by
    simp [IsIdempotentElem, fromBlocks_multiply, (P.isIdempotentElem x).eq,
      (Q.isIdempotentElem x).eq]
  equivariant g x := by simp [fromBlocks_multiply, P.equivariant, Q.equivariant]

/-- The tensor product of two bundles. -/
def tensor (P Q : RealIdempotent G X) : RealIdempotent G X where
  index := P.index × Q.index
  rep :=
    { toFun := fun g => P.rep g ⊗ₖ Q.rep g
      map_one' := by rw [map_one, map_one, one_kronecker_one]
      map_mul' := fun g h => by rw [map_mul, map_mul, mul_kronecker_mul] }
  continuous_rep := continuous_matrix fun i j =>
    (P.continuous_rep.matrix_elem i.1 j.1).mul (Q.continuous_rep.matrix_elem i.2 j.2)
  matrix := ⟨fun x => P.matrix x ⊗ₖ Q.matrix x, continuous_matrix fun i j =>
    ((map_continuous P.matrix).matrix_elem i.1 j.1).mul
      ((map_continuous Q.matrix).matrix_elem i.2 j.2)⟩
  isIdempotentElem x := by
    change P.matrix x ⊗ₖ Q.matrix x * P.matrix x ⊗ₖ Q.matrix x = P.matrix x ⊗ₖ Q.matrix x
    rw [← mul_kronecker_mul, (P.isIdempotentElem x).eq, (Q.isIdempotentElem x).eq]
  equivariant g x := by
    change P.rep g ⊗ₖ Q.rep g * P.matrix x ⊗ₖ Q.matrix x =
      P.matrix (g • x) ⊗ₖ Q.matrix (g • x) * P.rep g ⊗ₖ Q.rep g
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, P.equivariant, Q.equivariant]

/-- The pullback of a bundle along a continuous equivariant map. -/
def pullback (f : Y →[G] X) (hf : Continuous f) (P : RealIdempotent G X) : RealIdempotent G Y where
  index := P.index
  rep := P.rep
  continuous_rep := P.continuous_rep
  matrix := P.matrix.comp ⟨f, hf⟩
  isIdempotentElem y := P.isIdempotentElem (f y)
  equivariant g y := by
    change P.rep g * P.matrix (f y) = P.matrix (f (g • y)) * P.rep g
    rw [map_smul, P.equivariant]

/-- The relations of the ring `KO_G(X)`: isomorphic bundles are equal, the sum is the direct sum,
the product is the tensor product, and the unit is the trivial line bundle. -/
inductive Relation : FreeCommRing (RealIdempotent G X) → FreeCommRing (RealIdempotent G X) → Prop
  | of_isomorphic {P Q : RealIdempotent G X} (h : P.Isomorphic Q) : Relation (.of P) (.of Q)
  | of_sum (P Q : RealIdempotent G X) : Relation (.of (P.sum Q)) (.of P + .of Q)
  | of_tensor (P Q : RealIdempotent G X) : Relation (.of (P.tensor Q)) (.of P * .of Q)
  | of_one : Relation (.of (ofRep X (1 : G →* Matrix Unit Unit ℝ) continuous_const)) 1

end RealIdempotent

/-- The ring `KO_G(X)` of virtual equivariant real vector bundles over a space `X` with an action
of `G`: the commutative ring generated by the classes of the bundles, in which the sum is the
direct sum and the product is the tensor product.  It is the usual ring for a compact group `G`
and a compact space `X`; for other spaces only summands of trivial bundles are counted. -/
def EquivariantKO (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] : Type _ :=
  RingQuot (RealIdempotent.Relation (G := G) (X := X))

namespace EquivariantKO

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y]

noncomputable instance : CommRing (EquivariantKO G X) :=
  inferInstanceAs (CommRing (RingQuot _))

/-- The class of a bundle. -/
noncomputable def of (P : RealIdempotent G X) : EquivariantKO G X :=
  RingQuot.mkRingHom RealIdempotent.Relation (.of P)

theorem of_eq_of_isomorphic {P Q : RealIdempotent G X} (h : P.Isomorphic Q) : of P = of Q :=
  RingQuot.mkRingHom_rel (.of_isomorphic h)

theorem of_sum (P Q : RealIdempotent G X) : of (P.sum Q) = of P + of Q :=
  (RingQuot.mkRingHom_rel (.of_sum P Q)).trans (map_add _ _ _)

theorem of_tensor (P Q : RealIdempotent G X) : of (P.tensor Q) = of P * of Q :=
  (RingQuot.mkRingHom_rel (.of_tensor P Q)).trans (map_mul _ _ _)

theorem of_one : of (.ofRep X (1 : G →* Matrix Unit Unit ℝ) continuous_const) = 1 :=
  (RingQuot.mkRingHom_rel .of_one).trans (map_one _)

/-- The homomorphism `KO_G(X) → KO_G(Y)` induced by a continuous equivariant map `Y → X`. -/
noncomputable def pullback (f : Y →[G] X) (hf : Continuous f) :
    EquivariantKO G X →+* EquivariantKO G Y :=
  RingQuot.lift ⟨FreeCommRing.lift fun P => of (P.pullback f hf), by
    rintro _ _ (⟨u, v, hvu, huv, hu, hv⟩ | ⟨P, Q⟩ | ⟨P, Q⟩ | _)
    · simp only [FreeCommRing.lift_of]
      exact of_eq_of_isomorphic
        ⟨u.comp ⟨f, hf⟩, v.comp ⟨f, hf⟩, fun y => hvu (f y), fun y => huv (f y),
          fun g y => (hu g (f y)).trans (congrArg (u · * _) (map_smul f g y).symm),
          fun g y => (hv g (f y)).trans (congrArg (v · * _) (map_smul f g y).symm)⟩
    · simp only [FreeCommRing.lift_of, map_add]
      exact of_sum (P.pullback f hf) (Q.pullback f hf)
    · simp only [FreeCommRing.lift_of, map_mul]
      exact of_tensor (P.pullback f hf) (Q.pullback f hf)
    · simp only [FreeCommRing.lift_of, map_one]
      exact of_one⟩

@[simp]
theorem pullback_of (f : Y →[G] X) (hf : Continuous f) (P : RealIdempotent G X) :
    pullback f hf (of P) = of (P.pullback f hf) :=
  (RingQuot.lift_mkRingHom_apply _ _ _).trans (FreeCommRing.lift_of _ _)

/-- The restriction `KO_G(X) → KO_G(pt)` to a point of `X` fixed by `G`. -/
noncomputable def atPoint (x : MulAction.fixedPoints G X) :
    EquivariantKO G X →+* EquivariantKO G PUnit.{1} :=
  pullback ⟨fun _ => (x : X), fun g _ => (x.2 g).symm⟩ continuous_const

/-- The reduced ring of `X` with a base point fixed by `G`: the ideal of the classes in `KO_G(X)`
whose restriction to the base point is zero. -/
noncomputable def reduced (x : MulAction.fixedPoints G X) : Ideal (EquivariantKO G X) :=
  RingHom.ker (atPoint x)

end EquivariantKO

end ComplementaryLemmas
