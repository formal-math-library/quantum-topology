/-
The adjoint action of a connected group is trivial on the abelian quotients of its Lie algebra.
-/
import Canon.Lemmas.ComplementaryLemmas.ConnectedComodule
import Canon.RingTheory.HopfAlgebra.AdjointPoints

/-!
# The adjoint action on the cocenter

Let `G = Spec H` be an affine algebraic group over a field `k`.  The points of `G` with values in a
commutative algebra `S` act on `S ⊗ Lie G`.  This action is the coaction of the adjoint
representation, evaluated at the point.  In characteristic zero and for connected `G` it is trivial
on every quotient of `Lie G` on which the bracket is zero.

## Main results

* `ComplementaryLemmas.AdjointPoints.adjointPoints_one_tmul_eq_coact`: the action of a point by the
  coaction.
* `ComplementaryLemmas.AdjointPoints.lTensor_adjointPoints`: the action on the abelian quotients.
* `ComplementaryLemmas.AdjointPoints.isInvariantForm_of_lie_eq_zero`: the invariant forms on an abelian Lie
  algebra.
-/

universe u v w

noncomputable section

open WithConv Coalgebra HopfAlgebra
open scoped TensorProduct

namespace ComplementaryLemmas.AdjointPoints

section Convolution

variable {k C S S' : Type*} [CommRing k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S'] {L : S →ₗ[k] S'}

/-- A linear map that turns the values of `A` on the left into those of `A'`, applied to a
convolution product. -/
theorem comp_convMul_of_left {A : WithConv (C →ₗ[k] S)} {A' : WithConv (C →ₗ[k] S')}
    (h : ∀ x z, L (A x * z) = A' x * L z) (B : WithConv (C →ₗ[k] S)) :
    toConv (L ∘ₗ (A * B).ofConv) = A' * toConv (L ∘ₗ B.ofConv) := by
  ext x
  change L ((A * B) x) = (A' * toConv (L ∘ₗ B.ofConv)) x
  simp only [LinearMap.convMul_apply]
  induction comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => exact h u _
  | add u v hu hv => simp only [map_add, hu, hv]

/-- A linear map that turns the values of `B` on the right into those of `B'`, applied to a
convolution product. -/
theorem comp_convMul_of_right {B : WithConv (C →ₗ[k] S)} {B' : WithConv (C →ₗ[k] S')}
    (h : ∀ x z, L (z * B x) = L z * B' x) (A : WithConv (C →ₗ[k] S)) :
    toConv (L ∘ₗ (A * B).ofConv) = toConv (L ∘ₗ A.ofConv) * B' := by
  ext x
  change L ((A * B) x) = (toConv (L ∘ₗ A.ofConv) * B') x
  simp only [LinearMap.convMul_apply]
  induction comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => exact h v _
  | add u v hu hv => simp only [map_add, hu, hv]

end Convolution

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {S : Type w} [CommRing S] [Algebra k S]

/-- The adjoint action of a point `γ` on `1 ⊗ ξ` is the coaction of the adjoint representation on
`ξ`, evaluated at `γ`. -/
theorem adjointPoints_one_tmul_eq_coact (γ : Points k H S) (ξ : PointDerivation k H) :
    adjointPoints k H S γ (1 ⊗ₜ ξ) = TensorProduct.comm k _ S
      ((pointForm k H S γ).ofConv.lTensor _ (adjointCoact k H ξ)) := by
  let L : H ⊗[k] H →ₗ[k] S := LinearMap.mul' k S ∘ₗ
    TensorProduct.map (Algebra.linearMap k S ∘ₗ PointDerivation.toForm k H ξ)
      (pointForm k H S γ).ofConv
  have hL : ∀ x y, L (x ⊗ₜ y) =
      algebraMap k S (PointDerivation.toForm k H ξ x) * γ.val.ofConv y := fun _ _ => rfl
  let r : Points k H (H ⊗[k] H) := Points.ofAlgHom k H Algebra.TensorProduct.includeRight
  let l : Points k H (H ⊗[k] H) := Points.ofAlgHom k H Algebra.TensorProduct.includeLeft
  have hr : ∀ (δ : Points k H H) (x : H) (z : H ⊗[k] H),
      L ((pointForm k H _ (pointsMap k H Algebra.TensorProduct.includeRight δ)) x * z) =
        pointForm k H S (pointsMap k H γ.val.ofConv δ) x * L z := fun δ x z => by
    change L ((1 ⊗ₜ δ.val.ofConv x) * z) = γ.val.ofConv (δ.val.ofConv x) * L z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
    | tmul a b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hL, hL, map_mul]
      ring
  have hγ : pointsMap k H γ.val.ofConv (universalPoint k H) = γ :=
    Points.val_injective (AlgHom.comp_id _)
  have hconj : toConv (L ∘ₗ (conjugationAlgHom k H).toLinearMap) =
      pointForm k H S γ * toConv (tensorForm k H S (1 ⊗ₜ ξ)) * pointForm k H S γ⁻¹ := by
    have h1 : toConv (L ∘ₗ (conjugationAlgHom k H).toLinearMap) =
        toConv (L ∘ₗ (pointForm k H _ r * pointForm k H _ l * pointForm k H _ r⁻¹).ofConv) := by
      rw [← map_mul, ← map_mul]
      rfl
    have h2 : toConv (L ∘ₗ (pointForm k H _ l).ofConv) = toConv (tensorForm k H S (1 ⊗ₜ ξ)) := by
      ext x
      change L (l.val.ofConv x) = tensorForm k H S (1 ⊗ₜ ξ) x
      rw [Points.val_ofAlgHom]
      change L (x ⊗ₜ 1) = _
      rw [hL, map_one, mul_one, tensorForm_tmul, one_mul]
    have h3 : ∀ x z, L (z * pointForm k H _ r⁻¹ x) = L z * pointForm k H S γ⁻¹ x := fun x z => by
      rw [mul_comm, mul_comm (L z)]
      have := hr (universalPoint k H)⁻¹ x z
      rwa [map_inv (pointsMap k H _), map_inv (pointsMap k H _), hγ] at this
    have h4 : ∀ x z, L (pointForm k H _ r x * z) = pointForm k H S γ x * L z := fun x z => by
      have := hr (universalPoint k H) x z
      rwa [hγ] at this
    rw [h1, comp_convMul_of_right h3, comp_convMul_of_left h4, h2]
  refine tensorForm_injective (toConv_injective ?_)
  rw [toConv_tensorForm_adjointPoints, ← hconj]
  congr 1
  ext f
  have h5 : ∀ z : PointDerivation k H ⊗[k] H, tensorForm k H S (TensorProduct.comm k _ S
      ((pointForm k H S γ).ofConv.lTensor _ z)) f =
        γ.val.ofConv (evalTensor k H H z f) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul η a =>
      rw [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, tensorForm_tmul, evalTensor_tmul,
        map_smul, Algebra.smul_def, mul_comm]
      rfl
  have h6 : ∀ z : H ⊗[k] H, L z = γ.val.ofConv (TensorProduct.lid k H
      ((PointDerivation.toForm k H ξ).rTensor H z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x y =>
      rw [hL, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, Algebra.smul_def]
  rw [h5, evalTensor_adjointCoact, conjugatedForm_apply]
  exact h6 _

/-- A connected group acts trivially on every quotient of its Lie algebra on which the bracket is
zero. -/
theorem lTensor_adjointPoints [CharZero k] [IsDomain H] {W : Type*} [AddCommGroup W] [Module k W]
    {π : PointDerivation k H →ₗ[k] W} (hπ : ∀ ξ η : PointDerivation k H, π ⁅ξ, η⁆ = 0)
    (γ : Points k H S)
    (u : S ⊗[k] PointDerivation k H) :
    π.lTensor S (adjointPoints k H S γ u) = π.lTensor S u := by
  let T : RightComodule k H W :=
    { coact := (TensorProduct.mk k W H).flip 1
      coassoc := by ext; simp [Algebra.TensorProduct.one_def]
      coact_counit := by ext; simp }
  have hT : ∀ ξ w, T.lieAction ξ w = 0 := fun ξ w => by
    rw [RightComodule.lieAction_apply, RightComodule.convAction_apply]
    simp [T, PointDerivation.toForm_one]
  have hc : ∀ ξ, π ξ ⊗ₜ[k] (1 : H) = π.rTensor H (adjointCoact k H ξ) :=
    coact_apply_of_lieAction (P := (adjointComodule k H).toRightComodule) (Q := T) fun ξ η =>
      (congrArg π (lieAction_adjointComodule ξ η)).trans ((hπ ξ η).trans (hT _ _).symm)
  have hz : ∀ z : PointDerivation k H ⊗[k] H, π.lTensor S (TensorProduct.comm k _ S
      ((pointForm k H S γ).ofConv.lTensor _ z)) = TensorProduct.comm k _ S
        ((pointForm k H S γ).ofConv.lTensor _ (π.rTensor H z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul η a => simp
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul s ξ =>
    have h1 : adjointPoints k H S γ (s ⊗ₜ ξ) = s • adjointPoints k H S γ (1 ⊗ₜ ξ) := by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have h2 : ∀ x : S ⊗[k] PointDerivation k H, π.lTensor S (s • x) = s • π.lTensor S x :=
      (π.baseChange S).map_smul s
    rw [h1, h2, adjointPoints_one_tmul_eq_coact, hz, ← hc]
    simp [pointForm_apply, TensorProduct.smul_tmul']

/-- Every bilinear form on the Lie algebra of a connected group with abelian Lie algebra is
invariant. -/
theorem isInvariantForm_of_lie_eq_zero [CharZero k] [IsDomain H]
    (h : ∀ ξ η : PointDerivation k H, ⁅ξ, η⁆ = 0)
    (κ : LinearMap.BilinForm k (PointDerivation k H)) : IsInvariantForm k H κ := by
  intro S _ _ γ u v
  have e : ∀ u, adjointPoints k H S γ u = u := fun u => by
    have := lTensor_adjointPoints (π := LinearMap.id) h γ u
    rwa [LinearMap.lTensor_id, LinearMap.id_apply, LinearMap.id_apply] at this
  rw [e, e]

end ComplementaryLemmas.AdjointPoints
