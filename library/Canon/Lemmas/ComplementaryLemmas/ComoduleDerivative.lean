/-
The points of an affine group scheme and their derivative on a representation.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.AffineGroup.GeneralLinearTwo
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.ComoduleAction

/-!
# A representation of an affine group scheme and its derivative

Let `K = Spec H` be an affine group scheme over a field `k` and `M` a representation of `K`, a
comodule over `H` of any dimension.  The group `K(k)` acts on `M`, and the Lie algebra of `K` acts
on `M` by the derivative `RightComodule.lieAction` of this action.  The derivative is equivariant
for the adjoint action of `K(k)`, it is zero where `K` acts trivially, and every vector lies in a
finite-dimensional subspace that both actions keep.

## Main results

All names are in `ComplementaryLemmas.ComoduleDerivative`.

* `points`: the representation of `K(k)` on a comodule.
* `points_lieAction`: the derivative is equivariant.
* `lieAction_of_coact_eq`: the derivative of a trivial action is zero.
* `exists_finite_stable`: local finiteness.
* `points_plane`, `lieAction_plane`: on the plane, `GL₂` and its Lie algebra act by matrices, so
  that the unit matrix acts by `1` and not nilpotently.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace ComplementaryLemmas.ComoduleDerivative

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {M : Type*} [AddCommGroup M] [Module k M] (P : RightComodule k H M)

/-- The representation of the group of `k`-points of `Spec H` on a comodule: a point `g` sends `m`
to `(id ⊗ g) (coact m)`. -/
def points : Representation k (WithConv (H →ₐ[k] k)) M where
  toFun g := P.convAction (toConv g.ofConv.toLinearMap)
  map_one' := by rw [AlgHom.toLinearMap_convOne, map_one]
  map_mul' g h := by rw [AlgHom.toLinearMap_convMul, map_mul]

/-- The action of a point through the coaction. -/
theorem points_apply (g : WithConv (H →ₐ[k] k)) (m : M) :
    points P g m = TensorProduct.rid k M (g.ofConv.toLinearMap.lTensor M (P.coact m)) :=
  rfl

/-- **The derivative is equivariant**: `g (ξ m) = (Ad g ξ) (g m)`. -/
theorem points_lieAction (g : WithConv (H →ₐ[k] k)) (ξ : PointDerivation k H) (m : M) :
    points P g (P.lieAction ξ m) =
      P.lieAction (lieAdjointRepresentation k H g ξ) (points P g m) := by
  have h : toConv (pointInv g.ofConv).toLinearMap * toConv g.ofConv.toLinearMap =
      (1 : WithConv (H →ₗ[k] k)) := by
    have h' : toConv (pointInv g.ofConv) * g = 1 := inv_mul_cancel g
    rw [show (pointInv g.ofConv) = (toConv (pointInv g.ofConv)).ofConv from rfl,
      ← AlgHom.toLinearMap_convMul, h', AlgHom.toLinearMap_convOne]
  change (P.convAction _ * P.convAction _) m = (P.convAction _ * P.convAction _) m
  rw [← map_mul, ← map_mul]
  change P.convAction (toConv g.ofConv.toLinearMap * toConv (PointDerivation.toForm k H ξ)) m =
    P.convAction (toConv (PointDerivation.toForm k H (PointDerivation.adjoint g.ofConv ξ)) *
      toConv g.ofConv.toLinearMap) m
  rw [PointDerivation.toConv_toForm_adjoint, mul_assoc, h, mul_one]

/-- The derivative kills the vectors that the group scheme fixes. -/
theorem lieAction_of_coact_eq {m : M} (hm : P.coact m = m ⊗ₜ[k] (1 : H))
    (ξ : PointDerivation k H) : P.lieAction ξ m = 0 := by
  rw [RightComodule.lieAction_apply, RightComodule.convAction_apply, hm]
  simp [PointDerivation.toForm_one]

/-- Every vector lies in a finite-dimensional subspace that is stable under the points and under
the Lie algebra. -/
theorem exists_finite_stable (m : M) : ∃ W : Submodule k M, m ∈ W ∧ FiniteDimensional k W ∧
    (∀ g, W ≤ W.comap (points P g)) ∧ ∀ ξ, W ≤ W.comap (P.lieAction ξ) := by
  obtain ⟨W, hm, hfin, hW⟩ := P.exists_finite_stable m
  exact ⟨W, hm, hfin, fun g x hx ↦ hW.convAction_mem _ hx, fun ξ x hx ↦ hW.convAction_mem _ hx⟩

section Plane

open AffineGroup.GLTwo HopfPoint HopfPoint.GLTwo

variable (k)

/-- The plane as a representation of `GL₂`. -/
def planeComodule : RightComodule k (GLTwo k) (Fin 2 → k) where
  coact := (standardRep k).coact
  coassoc := (standardRep k).coassoc
  coact_counit := LinearMap.ext fun v ↦ by
    have h := LinearMap.congr_fun (standardRep k).counit v
    exact (TensorProduct.rid k (Fin 2 → k)).eq_symm_apply.1 h

/-- The tangent vector of `GL₂` at the unit matrix in the direction of a matrix. -/
def matrixTangent (a : Matrix (Fin 2) (Fin 2) k) : PointDerivation k (GLTwo k) :=
  ∑ i, ∑ l, a i l • PointDerivation.mk (elementary k i l).1.ofConv (elementary k i l).2

/-- The Lie algebra of `GL₂` acts on the plane by matrices. -/
theorem lieAction_plane (a : Matrix (Fin 2) (Fin 2) k) (v : Fin 2 → k) :
    (planeComodule k).lieAction (matrixTangent k a) v = a.mulVec v := by
  have h : ∀ i l j : Fin 2, (planeComodule k).lieAction
      (PointDerivation.mk (elementary k i l).1.ofConv (elementary k i l).2)
        (Pi.basisFun k (Fin 2) j) = if j = l then Pi.basisFun k (Fin 2) i else 0 :=
    infinitesimalAction_standardRep k
  have h' : ((planeComodule k).lieAction (matrixTangent k a)) = Matrix.mulVecLin a := by
    refine (Pi.basisFun k (Fin 2)).ext fun j ↦ ?_
    simp only [matrixTangent, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h]
    ext i
    fin_cases i <;> fin_cases j <;> simp
  exact LinearMap.congr_fun h' v

/-- The points of `GL₂` act on the plane by matrices. -/
theorem points_plane (a : Matrix (Fin 2) (Fin 2) k)
    (ha : IsUnit (a 0 0 * a 1 1 - a 0 1 * a 1 0)) (v : Fin 2 → k) :
    points (planeComodule k) (toConv (GLTwo.lift a ha)) v = a.mulVec v := by
  have hx : ∀ i j, GLTwo.lift a ha (x i j : GLTwo k) = a i j := GLTwo.lift_x _ _
  have h' : points (planeComodule k) (toConv (GLTwo.lift a ha)) = Matrix.mulVecLin a := by
    refine (Pi.basisFun k (Fin 2)).ext fun j ↦ ?_
    rw [points_apply]
    change TensorProduct.rid k (Fin 2 → k) ((GLTwo.lift a ha).toLinearMap.lTensor (Fin 2 → k)
      ((Pi.basisFun k (Fin 2)).constr k _ (Pi.basisFun k (Fin 2) j))) = _
    simp only [Module.Basis.constr_basis, map_sum, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, AlgHom.toLinearMap_apply, hx]
    ext i
    fin_cases i <;> fin_cases j <;> simp
  exact LinearMap.congr_fun h' v

end Plane

end ComplementaryLemmas.ComoduleDerivative
