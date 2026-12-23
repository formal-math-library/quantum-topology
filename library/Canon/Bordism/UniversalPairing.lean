/-
The universal Hermitian pairing of manifolds along their common boundary.
-/
import Canon.Bordism.DiffeoClass
import Canon.Bordism.SigmaManifold
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# The universal pairing

The complex vector spaces with bases the classes of `S`-manifolds and of closed oriented
manifolds are the spaces of finitely supported functions on the classes.  The universal pairing
along `S` is the sesquilinear form which sends two classes to the class of their union along `S`
with the second manifold reversed; for empty `S` it is the product by disjoint union with the
reverse.

## Main definitions

* `BordismB.DiffeoClass.reverseConj n`: the conjugate-linear involution of the span of the closed
  manifolds which reverses every manifold.
* `BordismB.closedUniversalPairing n`: the pairing of closed manifolds.
* `BordismB.IsUniversalPairing S f`: the form `f` is the universal pairing along `S`.

## Implementation notes

The pairing along `S` is described by its values and not built: that the union of two classes is
well defined, so that the form exists, is a theorem.
-/

open scoped ComplexConjugate

noncomputable section

namespace BordismB

/-- The conjugate-linear map of the space spanned by the closed oriented manifolds which sends
each manifold to itself with the opposite orientation: the coefficient of a class becomes the
conjugate coefficient of the reversed class.

See more: fknsww-universal-manifold-pairings p.3 -/
def DiffeoClass.reverseConj (n : ℕ) :
    (DiffeoClass n →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass n →₀ ℂ) where
  toFun x := x.sum fun M a => Finsupp.single M.reverse (conj a)
  map_add' x y := Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by simp
  map_smul' c x := by
    rw [Finsupp.sum_smul_index' fun _ => by simp, Finsupp.smul_sum]
    simp

/-- The universal pairing of closed oriented manifolds, linear in the first variable and
conjugate-linear in the second: the manifolds `M` and `N` pair to the disjoint union of `M` and
`N` with the opposite orientation.

See more: cfw-positivity-universal-pairing p.8
See more: fknsww-universal-manifold-pairings p.6
Convention: this is the case of an empty surface of the pairing, in which the union along it is the disjoint union; any dimension `n` (the result takes 3); the second variable is the conjugate-linear one. -/
def closedUniversalPairing (n : ℕ) :
    (DiffeoClass n →₀ ℂ) →ₗ[ℂ] (DiffeoClass n →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass n →₀ ℂ) :=
  Finsupp.lsum ℂ fun M => LinearMap.toSpanSingleton ℂ _
    { toFun := fun y => y.sum fun N b => Finsupp.single (M.disjointUnion N.reverse) (conj b)
      map_add' := fun x y => Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by simp
      map_smul' := fun c x => by
        rw [Finsupp.sum_smul_index' fun _ => by simp, Finsupp.smul_sum]
        simp }

/-- The form `f`, linear in the first variable and conjugate-linear in the second, is the
universal pairing along `S`: on the classes of two `S`-manifolds `A` and `B` its value is the
class of every union of `A` and the reverse of `B` along `S`.

See more: cfw-positivity-universal-pairing p.8
Convention: the formula on sums follows from the two linearities; the value is prescribed for every choice of representatives and collars, so existence of such a form includes that the union is well defined. -/
def IsUniversalPairing {m : ℕ} (S : ClosedOrientedManifold m)
    (f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)) : Prop :=
  ∀ (A B : SigmaManifold S) (X : ClosedOrientedManifold (m + 1)), A.IsUnion B X →
    f (Finsupp.single (SigmaManifold.Class.mk A) 1) (Finsupp.single (SigmaManifold.Class.mk B) 1) =
      Finsupp.single (DiffeoClass.mk X) 1

end BordismB
