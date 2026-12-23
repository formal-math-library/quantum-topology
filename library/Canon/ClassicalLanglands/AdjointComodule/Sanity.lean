import Canon.ClassicalLanglands.AdjointComodule
import Canon.ClassicalLanglands.AdjointRepresentation.Sanity
import Canon.Comodule.Basic.Sanity
import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.Cofree
import Canon.Lemmas.MainEquivalence.ParabolicComodules.FiniteSubcomodules
import Canon.RingTheory.HopfAlgebra.PointDerivation.Sanity
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the adjoint representation as a comodule

Points act by conjugation, over every commutative algebra, and the derivative of the action is the
bracket. The coaction does not depend on the basis and the dual functions in which it is written.
Commutative groups act trivially, `SL_n` acts by conjugation of matrices, and the diagonal point
`diag(2, 1/2)` of `SL₂` multiplies the upper tangent vector by `4`.

Restriction along the identity changes nothing, and restriction along a composite is restriction
twice. Restriction keeps maps, tensor products and the trivial representation. Every representation
is a subquotient of a restriction exactly when the map of functions is surjective. On the diagonal
torus the adjoint representation of `SL₂` has the weights `2`, `0` and `-2`.
-/

noncomputable section

open TensorProduct Coalgebra WithConv

universe u

namespace HopfAlgebra.AdjointComoduleSanity

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- A point acts on the adjoint comodule by the adjoint representation of the points. -/
theorem adjointComodule_point (g : WithConv (H →ₐ[k] k)) (ξ : PointDerivation k H) :
    TensorProduct.rid k (PointDerivation k H)
        (g.ofConv.toLinearMap.lTensor (PointDerivation k H) ((adjointComodule k H).coact ξ)) =
      lieAdjointRepresentation k H g ξ := by
  refine PointDerivation.ext fun f => ?_
  have h1 : ∀ z : PointDerivation k H ⊗[k] H,
      PointDerivation.toForm k H (TensorProduct.rid k (PointDerivation k H)
          (g.ofConv.toLinearMap.lTensor (PointDerivation k H) z)) f =
        g.ofConv (evalTensor k H H z f) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul η a => simp [mul_comm]
  show PointDerivation.toForm k H (TensorProduct.rid k (PointDerivation k H)
    (g.ofConv.toLinearMap.lTensor (PointDerivation k H) (adjointCoact k H ξ))) f = _
  rw [h1, evalTensor_adjointCoact, lieAdjointRepresentation_apply, PointDerivation.adjoint_apply,
    conjugatedForm_apply]
  let φ : H ⊗[k] H →ₐ[k] H := (Algebra.TensorProduct.rid k k H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) g.ofConv)
  have hgen : ∀ z : H ⊗[k] H,
      g.ofConv (TensorProduct.lid k H ((PointDerivation.toForm k H ξ).rTensor H z)) =
        PointDerivation.toForm k H ξ (φ z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [φ, mul_comm]
  rw [hgen]
  congr 1
  let c : H →ₐ[k] H := (Algebra.ofId k H).comp g.ofConv
  let c' : H →ₐ[k] H := (Algebra.ofId k H).comp (pointInv g.ofConv)
  have hr : φ.comp Algebra.TensorProduct.includeRight = c :=
    AlgHom.ext fun a => by simp [φ, c, Algebra.algebraMap_eq_smul_one]
  have hl : φ.comp Algebra.TensorProduct.includeLeft = AlgHom.id k H :=
    AlgHom.ext fun a => by simp [φ]
  have hconj : toConv (φ.comp (conjugationAlgHom k H)) =
      toConv c * toConv (AlgHom.id k H) * toConv c' := by
    have h := congrArg Units.val (comp_conjugationAlgHom φ)
    rw [hr, hl] at h
    simp only [Units.val_mul, Points.val_ofAlgHom] at h
    rw [h]
    congr 1
  have hshiftL : ∀ b : H, leftShift g.ofConv b = (toConv c * toConv (AlgHom.id k H)).ofConv b := by
    intro b
    rw [AlgHom.convMul_apply]
    simp only [leftShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
    induction comul (R := k) b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [c, Algebra.algebraMap_eq_smul_one]
  have hshiftR : ∀ b : H, rightShift (pointInv g.ofConv) b =
      (toConv (AlgHom.id k H) * toConv c').ofConv b := by
    intro b
    rw [AlgHom.convMul_apply]
    simp only [rightShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
    induction comul (R := k) b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [c', Algebra.algebraMap_eq_smul_one]
  have hmap : ∀ (ψ : H →ₐ[k] H) (u v : WithConv (H →ₐ[k] H)) (b : H),
      ψ ((u * v).ofConv b) = ((toConv (ψ.comp u.ofConv)) * toConv (ψ.comp v.ofConv)).ofConv b :=
    fun ψ u v b => DFunLike.congr_fun (AlgHom.comp_convMul_distrib ψ u v) b
  rw [show φ (conjugationAlgHom k H f) = (toConv c * toConv (AlgHom.id k H) * toConv c').ofConv f
    from DFunLike.congr_fun (congrArg ofConv hconj) f, pointConjugation, AlgHom.comp_apply,
    hshiftR, hmap]
  congr 2
  congr 1
  · exact ofConv_injective (AlgHom.ext fun b => (hshiftL b).symm)
  · exact ofConv_injective (AlgHom.ext fun b => ((leftShift g.ofConv).commutes _).symm)

/-- The coaction does not depend on the basis in which it is written, nor on the dual functions:
for every basis `b` of `Lie G` and all functions `h_i` with `b_i (h_j) = δ_ij` it is
`ξ ↦ ∑ b_i ⊗ (g ↦ ξ (x ↦ h_i (g x g⁻¹)))`. -/
theorem adjointComodule_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k (PointDerivation k H)) (h : ι → H)
    (hb : ∀ i j, PointDerivation.toForm k H (b i) (h j) = if i = j then 1 else 0)
    (ξ : PointDerivation k H) :
    (adjointComodule k H).coact ξ = ∑ i, b i ⊗ₜ[k] conjugatedForm ξ (h i) := by
  change adjointCoact k H ξ = _
  have h1 : ∀ η i, PointDerivation.toForm k H η (h i) = b.repr η i := fun η i => by
    have h2 : (LinearMap.applyₗ (h i) ∘ₗ PointDerivation.toForm k H) =
        Finsupp.lapply i ∘ₗ b.repr.toLinearMap := b.ext fun j => by
      simp [hb, Finsupp.single_apply]
    exact LinearMap.congr_fun h2 η
  have hz : ∀ z : PointDerivation k H ⊗[k] H, z = ∑ i, b i ⊗ₜ[k] evalTensor k H H z (h i) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
      rw [← hx, ← hy]
    | tmul η f =>
      conv_lhs => rw [← b.sum_repr η, TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [evalTensor_tmul, h1, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rw [hz (adjointCoact k H ξ), evalTensor_adjointCoact]

section Points

variable {R : Type*} [CommRing R] [Algebra k R]

omit [Algebra.FiniteType k H] in
/-- The values of an element of `Lie G ⊗ R` satisfy the Leibniz rule at the unit. -/
theorem evalTensor_mul (z : PointDerivation k H ⊗[k] R) (a b : H) :
    evalTensor k H R z (a * b) = counit (R := k) a • evalTensor k H R z b +
      counit (R := k) b • evalTensor k H R z a := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, smul_add]; abel
  | tmul ξ r =>
    simp only [evalTensor_tmul, PointDerivation.toForm_mul, add_smul, mul_smul]
    rw [smul_comm (PointDerivation.toForm k H ξ a)]

/-- The point `1 + ε z` of `G` over the dual numbers over `R`, for `z` in `Lie G ⊗ R`. -/
def tangentPoint (z : PointDerivation k H ⊗[k] R) : H →ₐ[k] DualNumber R :=
  AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom k R R).toLinearMap ∘ₗ Algebra.linearMap k R ∘ₗ counit +
      (TrivSqZeroExt.inrHom R R).restrictScalars k ∘ₗ evalTensor k H R z)
    (by
      have h : evalTensor k H R z 1 = 0 := by
        simpa [Bialgebra.counit_one] using evalTensor_mul z 1 1
      simp [h])
    fun a b => by
      show TrivSqZeroExt.inl (algebraMap k R (counit (a * b))) +
          TrivSqZeroExt.inr (evalTensor k H R z (a * b)) =
        (TrivSqZeroExt.inl (algebraMap k R (counit a)) + TrivSqZeroExt.inr (evalTensor k H R z a)) *
          (TrivSqZeroExt.inl (algebraMap k R (counit b)) +
            TrivSqZeroExt.inr (evalTensor k H R z b))
      refine TrivSqZeroExt.ext ?_ ?_
      · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, Bialgebra.counit_mul, map_mul]
      · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, zero_add, evalTensor_mul, op_smul_eq_smul,
          algebraMap_smul]

omit [Algebra.FiniteType k H] in
/-- The value of `1 + ε z`. -/
theorem tangentPoint_apply (z : PointDerivation k H ⊗[k] R) (f : H) :
    tangentPoint z f = TrivSqZeroExt.inl (algebraMap k R (counit f)) +
      TrivSqZeroExt.inr (evalTensor k H R z f) :=
  rfl

/-- The adjoint action in its textbook form, over every commutative algebra `R`: for a point `g` of
`G` over `R` and a tangent vector `ξ` the coaction gives `Ad(g) ξ` with
`1 + ε Ad(g) ξ = g (1 + ε ξ) g⁻¹` over the dual numbers over `R`. -/
theorem adjointComodule_dualNumber (g : H →ₐ[k] R) (ξ : PointDerivation k H) :
    Points.ofAlgHom k H (tangentPoint
        (g.toLinearMap.lTensor (PointDerivation k H) ((adjointComodule k H).coact ξ))) =
      Points.ofAlgHom k H ((TrivSqZeroExt.inlAlgHom k R R).comp g) *
        Points.ofAlgHom k H (tangentPoint (ξ ⊗ₜ[k] (1 : R))) *
          (Points.ofAlgHom k H ((TrivSqZeroExt.inlAlgHom k R R).comp g))⁻¹ := by
  let φ : H ⊗[k] H →ₐ[k] DualNumber R :=
    Algebra.TensorProduct.lift (tangentPoint (ξ ⊗ₜ[k] (1 : R)))
      ((TrivSqZeroExt.inlAlgHom k R R).comp g) fun _ _ => Commute.all _ _
  have hl : φ.comp Algebra.TensorProduct.includeLeft = tangentPoint (ξ ⊗ₜ[k] (1 : R)) :=
    AlgHom.ext fun a => by simp [φ]
  have hr : φ.comp Algebra.TensorProduct.includeRight =
      (TrivSqZeroExt.inlAlgHom k R R).comp g := AlgHom.ext fun a => by simp [φ]
  have h := comp_conjugationAlgHom φ
  rw [hl, hr] at h
  rw [← h]
  congr 1
  refine AlgHom.ext fun f => ?_
  have h1 : ∀ z : PointDerivation k H ⊗[k] H,
      evalTensor k H R (g.toLinearMap.lTensor (PointDerivation k H) z) f =
        g (evalTensor k H H z f) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul η a => simp
  have h2 : ∀ z : H ⊗[k] H, φ z =
      TrivSqZeroExt.inl (g (Algebra.TensorProduct.lid k H
        (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H) z))) +
      TrivSqZeroExt.inr (g (TensorProduct.lid k H
        ((PointDerivation.toForm k H ξ).rTensor H z))) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, hx, hy, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]; abel
    | tmul x y =>
      show tangentPoint (ξ ⊗ₜ[k] (1 : R)) x * TrivSqZeroExt.inl (g y) = _
      rw [tangentPoint_apply, evalTensor_tmul]
      simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul,
        Bialgebra.counitAlgHom_apply, AlgHom.id_apply, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, map_smul]
      refine TrivSqZeroExt.ext ?_ ?_
      · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, Algebra.smul_def]
      · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, zero_add, op_smul_eq_smul, smul_eq_mul, mul_zero,
          mul_smul_comm, mul_one]
  rw [tangentPoint_apply, AlgHom.comp_apply, h2, counitLeft_conjugationAlgHom, AlgHom.commutes]
  congr 2
  exact (h1 (adjointCoact k H ξ)).trans (by rw [evalTensor_adjointCoact, conjugatedForm_apply])

end Points

omit [Algebra.FiniteType k H] in
/-- The inverse of a point changes the sign of a tangent vector. -/
theorem toForm_antipode (η : PointDerivation k H) (c : H) :
    PointDerivation.toForm k H η (antipode k c) = -PointDerivation.toForm k H η c := by
  have h : ∀ z : H ⊗[k] H, PointDerivation.toForm k H η
      (LinearMap.mul' k H ((antipode k).lTensor H z)) =
        PointDerivation.toForm k H η (antipode k (TensorProduct.lid k H (counit.rTensor H z))) +
          PointDerivation.toForm k H η (TensorProduct.rid k H (counit.lTensor H z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | tmul a b => simp [PointDerivation.toForm_mul, mul_comm]
  have h1 := h (comul c)
  rw [mul_antipode_lTensor_comul_apply, rTensor_counit_comul, lTensor_counit_comul,
    Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero,
    TensorProduct.lid_tmul, TensorProduct.rid_tmul, one_smul] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

omit [Algebra.FiniteType k H] in
/-- Conjugation as a convolution product. -/
theorem conjugationAlgHom_eq (f : H) :
    conjugationAlgHom k H f =
      (toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) *
        toConv (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H) *
          toConv ((Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H).comp
            (antipodeAlgHom k H))).ofConv f := by
  unfold conjugationAlgHom
  simp only [Units.val_mul, Points.val_ofAlgHom]
  rfl

/-- The derivative of the adjoint representation is the bracket: `ad(η) ξ = [η, ξ]`. -/
theorem adjointComodule_lie (η ξ : PointDerivation k H) :
    TensorProduct.rid k (PointDerivation k H)
        ((PointDerivation.toForm k H η).lTensor (PointDerivation k H)
          ((adjointComodule k H).coact ξ)) = ⁅η, ξ⁆ := by
  refine PointDerivation.ext fun f => ?_
  have h1 : ∀ z : PointDerivation k H ⊗[k] H,
      PointDerivation.toForm k H (TensorProduct.rid k (PointDerivation k H)
          ((PointDerivation.toForm k H η).lTensor (PointDerivation k H) z)) f =
        PointDerivation.toForm k H η (evalTensor k H H z f) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul θ a => simp [mul_comm]
  refine (h1 (adjointCoact k H ξ)).trans ?_
  rw [evalTensor_adjointCoact, conjugatedForm_apply, PointDerivation.toForm_lie]
  let r : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  let l : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
  have hl : ∀ a c : H, PointDerivation.toForm k H η (TensorProduct.lid k H
      ((PointDerivation.toForm k H ξ).rTensor H
        ((toConv r * toConv l).ofConv a * r (antipode k c)))) =
      (toConv (PointDerivation.toForm k H η) * toConv (PointDerivation.toForm k H ξ)) a *
          counit (R := k) c -
        PointDerivation.toForm k H ξ a * PointDerivation.toForm k H η c := by
    intro a c
    have h2 : ∀ z : H ⊗[k] H, PointDerivation.toForm k H η (TensorProduct.lid k H
        ((PointDerivation.toForm k H ξ).rTensor H
          (Algebra.TensorProduct.lift r l (fun _ _ => Commute.all _ _) z * r (antipode k c)))) =
        LinearMap.mul' k k (TensorProduct.map (PointDerivation.toForm k H η)
            (PointDerivation.toForm k H ξ) z) * counit (R := k) c -
          PointDerivation.toForm k H ξ (TensorProduct.lid k H (counit.rTensor H z)) *
            PointDerivation.toForm k H η c := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_mul, hx, hy]; ring
      | tmul x y =>
        simp [r, l, PointDerivation.toForm_mul, toForm_antipode]
        ring
    have h3 := h2 (comul a)
    rw [rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at h3
    rw [LinearMap.convMul_apply, AlgHom.convMul_apply]
    exact h3
  have h4 : ∀ z : H ⊗[k] H, PointDerivation.toForm k H η (TensorProduct.lid k H
      ((PointDerivation.toForm k H ξ).rTensor H
        (Algebra.TensorProduct.lift (toConv r * toConv l).ofConv (r.comp (antipodeAlgHom k H))
          (fun _ _ => Commute.all _ _) z))) =
      (toConv (PointDerivation.toForm k H η) * toConv (PointDerivation.toForm k H ξ)).ofConv
          (TensorProduct.rid k H (counit.lTensor H z)) -
        LinearMap.mul' k k (TensorProduct.map (PointDerivation.toForm k H ξ)
          (PointDerivation.toForm k H η) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; ring
    | tmul x y =>
      refine (hl x y).trans ?_
      simp [mul_comm]
  have h5 := h4 (comul f)
  rw [lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at h5
  rw [conjugationAlgHom_eq, AlgHom.convMul_apply]
  exact h5

/-- For a commutative group the adjoint representation is trivial. -/
theorem adjointComodule_cocommutative [IsCocomm k H] (ξ : PointDerivation k H) :
    (adjointComodule k H).coact ξ = ξ ⊗ₜ[k] (1 : H) := by
  refine evalTensor_injective (LinearMap.ext fun f => ?_)
  show evalTensor k H H (adjointCoact k H ξ) f = _
  rw [evalTensor_adjointCoact, conjugatedForm_apply]
  have h : conjugationAlgHom k H = Algebra.TensorProduct.includeLeft := by
    have hc : Points.ofAlgHom k H Algebra.TensorProduct.includeRight *
        Points.ofAlgHom k H Algebra.TensorProduct.includeLeft =
          Points.ofAlgHom k H
              (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H)) *
            Points.ofAlgHom k H Algebra.TensorProduct.includeRight :=
      Units.ext (by rw [Units.val_mul, Units.val_mul]; exact mul_comm _ _)
    unfold conjugationAlgHom
    rw [hc, mul_inv_cancel_right, Points.val_ofAlgHom]
  rw [h]
  simp

/-- The adjoint representation of a torus is trivial. -/
theorem adjointComodule_torus (ξ : PointDerivation ℚ (AddMonoidAlgebra ℚ ℤ)) :
    (adjointComodule ℚ (AddMonoidAlgebra ℚ ℤ)).coact ξ = ξ ⊗ₜ[ℚ] (1 : AddMonoidAlgebra ℚ ℤ) :=
  adjointComodule_cocommutative ξ

omit [Algebra.FiniteType k H] in
/-- The restriction along a homomorphism lets a point act through its image. -/
theorem restrict_point {B : Type u} [CommRing B] [Bialgebra k B] (φ : H →ₗc[k] B)
    (M : FDComod k H) (g : B →ₗ[k] k) (v : M) :
    TensorProduct.rid k M (g.lTensor M ((M.restrict φ).coact v)) =
      TensorProduct.rid k M ((g ∘ₗ φ.toLinearMap).lTensor M (M.coact v)) := by
  show TensorProduct.rid k M (g.lTensor M (φ.toLinearMap.lTensor M (M.coact v))) = _
  rw [← LinearMap.lTensor_comp_apply]

omit [Algebra.FiniteType k H] in
/-- The restriction to the trivial group is the trivial representation. -/
theorem restrict_counit (M : FDComod k H) (v : M) :
    (M.restrict (Coalgebra.counitCoalgHom k H)).coact v = v ⊗ₜ[k] (1 : k) :=
  M.counit_apply v

/-- Restricting along the identity gives back the representation: the same space with the same
coaction. -/
theorem restrict_id (k : Type) [Field k] (M : FDComod k k) :
    ∃ e : (M.restrict (CoalgHom.id k k)).carrier ≃ₗ[k] M.carrier, ∀ v,
      e.toLinearMap.rTensor k ((M.restrict (CoalgHom.id k k)).coact v) = M.coact (e v) :=
  ⟨LinearEquiv.refl k M.carrier, fun v => by
    show (LinearMap.id : M.carrier →ₗ[k] M.carrier).rTensor k
      ((LinearMap.id : k →ₗ[k] k).lTensor M.carrier (M.coact v)) = M.coact v
    simp⟩

section SpecialLinear

open SpecialLinearFunctions

/-- The adjoint representation of `SL_n` is conjugation of matrices: the coaction of `ξ` has the
entries of `g ξ g⁻¹`, as functions of the matrix `g`. -/
theorem adjointComodule_specialLinear_entry (k : Type) [Field k] (n : ℕ)
    (ξ : PointDerivation k (SpecialLinearFunctions k n)) (i j : Fin n) :
    evalTensor k _ _ ((adjointComodule k (SpecialLinearFunctions k n)).coact ξ) (entry k n i j) =
      (generic k n * (PointDerivationSanity.toMatrix ξ).map
        (algebraMap k (SpecialLinearFunctions k n)) * (generic k n).adjugate) i j := by
  refine (congrArg (fun F => F (entry k n i j)) (evalTensor_adjointCoact ξ)).trans ?_
  rw [conjugatedForm_apply, conjugationAlgHom_eq, AlgHom.convMul_apply,
    PointDerivationSanity.comul_entry]
  simp only [map_sum, Algebra.TensorProduct.lift_tmul, AlgHom.convMul_apply,
    PointDerivationSanity.comul_entry, AlgHom.comp_apply, Finset.sum_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show antipodeAlgHom k _ (entry k n m j) = (generic k n).adjugate m j from
    antipodeAlg_entry k n m j]
  simp [PointDerivationSanity.toMatrix, generic, Algebra.smul_def]
  ring

/-- Non-triviality for `SL₂`: the point `diag(2, 1/2)` acts on a tangent vector with upper
entry `1` with upper entry `4`. -/
theorem adjointComodule_specialLinear [Algebra.FiniteType ℚ (SpecialLinearFunctions ℚ 2)]
    (g : SpecialLinearFunctions ℚ 2 →ₐ[ℚ] ℚ)
    (ξ : PointDerivation ℚ (SpecialLinearFunctions ℚ 2))
    (h00 : g (entry ℚ 2 0 0) = 2) (h01 : g (entry ℚ 2 0 1) = 0) (h10 : g (entry ℚ 2 1 0) = 0)
    (h11 : g (entry ℚ 2 1 1) = 1 / 2)
    (hξ : PointDerivation.toForm ℚ _ ξ (entry ℚ 2 0 1) = 1) :
    PointDerivation.toForm ℚ _
      (TensorProduct.rid ℚ (PointDerivation ℚ (SpecialLinearFunctions ℚ 2))
        (g.toLinearMap.lTensor _ ((adjointComodule ℚ (SpecialLinearFunctions ℚ 2)).coact ξ)))
      (entry ℚ 2 0 1) = 4 := by
  have h := adjointComodule_point (toConv g) ξ
  rw [ofConv_toConv] at h
  exact (congrArg (fun η => PointDerivation.toForm ℚ _ η (entry ℚ 2 0 1)) h).trans
    (PointDerivationSanity.adjoint_torus_upper g ξ h00 h01 h10 h11 hξ)

/-- The adjoint representation of `SL₂` is not trivial. -/
theorem adjointComodule_specialLinear_ne_trivial :
    ∃ ξ : PointDerivation ℚ (SpecialLinearFunctions ℚ 2),
      (adjointComodule ℚ (SpecialLinearFunctions ℚ 2)).coact ξ ≠
        ξ ⊗ₜ[ℚ] (1 : SpecialLinearFunctions ℚ 2) := by
  obtain ⟨ξ, hξ⟩ := PointDerivationSanity.exists_toMatrix_eq (k := ℚ) !![0, 1; 0, 0]
    (by simp [Matrix.trace_fin_two])
  refine ⟨ξ, fun h => ?_⟩
  let g : SpecialLinearFunctions ℚ 2 →ₐ[ℚ] ℚ :=
    SpecialLinearFunctions.lift !![(2 : ℚ), 0; 0, 1 / 2] (by simp [Matrix.det_fin_two])
  have hξ1 : PointDerivation.toForm ℚ _ ξ (entry ℚ 2 0 1) = 1 :=
    congrFun (congrFun hξ 0) 1
  have h4 := adjointComodule_specialLinear g ξ (by simp [g, lift_entry]) (by simp [g, lift_entry])
    (by simp [g, lift_entry]) (by simp [g, lift_entry]) hξ1
  rw [h] at h4
  simp [hξ1] at h4

end SpecialLinear

section Restrict

universe v

variable {k : Type u} [Field k] {A B C : Type v} [AddCommMonoid A] [Module k A] [Coalgebra k A]
  [AddCommMonoid B] [Module k B] [Coalgebra k B] [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- A comodule on the same space with the same coaction is the same. -/
theorem mk_eq (M : FDComod k A) {c : M →ₗ[k] M ⊗[k] A} (hc : c = M.coact) (h₁ h₂) :
    ({ carrier := M, coact := c, coassoc := h₁, counit := h₂ } : FDComod k A) = M := by
  subst hc
  rfl

/-- Restricting along the identity changes nothing. -/
theorem restrict_refl (M : FDComod k A) : M.restrict (CoalgHom.id k A) = M :=
  mk_eq M (by ext v; exact LinearMap.lTensor_id_apply _ _ _) _ _

/-- Restricting twice is restricting along the composite. -/
theorem restrict_restrict (M : FDComod k A) (φ : A →ₗc[k] B) (ψ : B →ₗc[k] C) :
    (M.restrict φ).restrict ψ = M.restrict (ψ.comp φ) :=
  mk_eq (M.restrict (ψ.comp φ)) (by
    ext v
    exact (LinearMap.lTensor_comp_apply _ _ _ _).symm) _ _

/-- The restricted coactions on the two sides of a linear map. -/
theorem lTensor_rTensor_coact (φ : A →ₗc[k] B) {M N : FDComod k A} (f : M →ₗ[k] N) (v : M) :
    f.rTensor B ((M.restrict φ).coact v) = φ.toLinearMap.lTensor N (f.rTensor A (M.coact v)) := by
  change f.rTensor B (φ.toLinearMap.lTensor M (M.coact v)) = _
  induction M.coact v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a => rfl

/-- A map of representations is a map of their restrictions. -/
theorem mem_homSubmodule_restrict (φ : A →ₗc[k] B) {M N : FDComod k A} {f : M →ₗ[k] N}
    (hf : f ∈ FDComod.homSubmodule M N) :
    f ∈ FDComod.homSubmodule (M.restrict φ) (N.restrict φ) :=
  LinearMap.ext fun v => (congrArg _ (LinearMap.congr_fun hf v)).trans
    (lTensor_rTensor_coact φ f v).symm

/-- For a quotient map, given by an injective map of functions, every map of the restrictions is a
map of the representations. -/
theorem mem_homSubmodule_restrict_iff {φ : A →ₗc[k] B} (hφ : Function.Injective φ)
    {M N : FDComod k A} (f : M →ₗ[k] N) :
    f ∈ FDComod.homSubmodule (M.restrict φ) (N.restrict φ) ↔ f ∈ FDComod.homSubmodule M N :=
  ⟨fun hf => LinearMap.ext fun v => Module.Flat.lTensor_preserves_injective_linearMap (M := N)
    φ.toLinearMap hφ ((LinearMap.congr_fun hf v).trans (lTensor_rTensor_coact φ f v)),
    mem_homSubmodule_restrict φ⟩

open CategoryTheory in
/-- Restriction as a functor: the linear maps stay as they are. -/
def restriction (φ : A →ₗc[k] B) : FDComod k A ⥤ FDComod k B where
  obj M := M.restrict φ
  map f := ⟨f.1, mem_homSubmodule_restrict φ f.2⟩

/-- Restriction is faithful, and for a quotient map it is also full. -/
theorem faithful_restriction (φ : A →ₗc[k] B) :
    (restriction φ).Faithful ∧ (Function.Injective φ → (restriction φ).Full) :=
  ⟨⟨fun {_ _ f g} h => FDComod.hom_ext (f := f) (g := g) (congrArg (fun z => z.1) h)⟩,
    fun hφ => ⟨fun f => ⟨⟨f.1, (mem_homSubmodule_restrict_iff hφ f.1).1 f.2⟩, rfl⟩⟩⟩

end Restrict

section Subquotient

variable {k : Type u} [Field k] {A B : Type u} [AddCommMonoid A] [Module k A] [Coalgebra k A]
  [AddCommMonoid B] [Module k B] [Coalgebra k B]

/-- A subquotient of a restriction has its coefficients in the image of `φ`. -/
theorem surjective_of_forall_subquotient_restrict (φ : A →ₗc[k] B)
    (h : ∀ N : FDComod k B, ∃ (M : FDComod k A) (P : FDComod k B) (i : P →ₗ[k] M.restrict φ)
      (p : P →ₗ[k] N), i ∈ FDComod.homSubmodule P (M.restrict φ) ∧ Function.Injective i ∧
        p ∈ FDComod.homSubmodule P N ∧ Function.Surjective p) : Function.Surjective φ := by
  let _ := Module.addCommMonoidToAddCommGroup k (M := B)
  intro b
  obtain ⟨N, f, -, hf⟩ :=
    (Comod.regular k B).exists_fdComod_le (Submodule.fg_span_singleton (R := k) b)
  obtain ⟨n, hn⟩ := hf (Submodule.mem_span_singleton_self b)
  obtain ⟨M, P, i, p, hi, hinj, hp, hsurj⟩ := h N
  obtain ⟨v, rfl⟩ := hsurj n
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  let F : N →ₗ[k] B := Comod.Hom.toLinearMap f
  let g : P →ₗ[k] B := F ∘ₗ p
  let l : M →ₗ[k] k := counit ∘ₗ g ∘ₗ r
  have h₁ : Coalgebra.comul (R := k) b = g.rTensor B (P.coact v) := by
    rw [← show F (p v) = b from hn, LinearMap.rTensor_comp_apply]
    exact (Comod.Hom.comm_apply f (p v)).trans (congrArg (F.rTensor B) (LinearMap.congr_fun hp v))
  have h₂ : (counit ∘ₗ g).rTensor B (P.coact v) =
      l.rTensor B (φ.toLinearMap.lTensor M (M.coact (i v))) := by
    have h₃ : (M.restrict φ).coact (i v) = i.rTensor B (P.coact v) := LinearMap.congr_fun hi v
    refine .trans ?_ (congrArg (LinearMap.rTensor B ((counit ∘ₗ g) ∘ₗ r)) h₃.symm)
    rw [← LinearMap.rTensor_comp_apply, LinearMap.comp_assoc, hr, LinearMap.comp_id]
  have h₄ : ∀ x : M ⊗[k] A, TensorProduct.lid k B (l.rTensor B (φ.toLinearMap.lTensor M x)) =
      φ (TensorProduct.lid k A (l.rTensor A x)) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m a => simp
  refine ⟨_, (h₄ (M.coact (i v))).symm.trans ?_⟩
  rw [← h₂, LinearMap.rTensor_comp_apply, ← h₁, Coalgebra.rTensor_counit_comul,
    TensorProduct.lid_tmul, one_smul]

/-- Restriction along `φ` reaches every representation up to subquotients exactly when `φ` is
surjective. -/
theorem forall_subquotient_restrict_iff (φ : A →ₗc[k] B) :
    (∀ N : FDComod k B, ∃ (M : FDComod k A) (P : FDComod k B) (i : P →ₗ[k] M.restrict φ)
      (p : P →ₗ[k] N), i ∈ FDComod.homSubmodule P (M.restrict φ) ∧ Function.Injective i ∧
        p ∈ FDComod.homSubmodule P N ∧ Function.Surjective p) ↔ Function.Surjective φ := by
  refine ⟨surjective_of_forall_subquotient_restrict φ, fun hφ N => ?_⟩
  let _ := Module.addCommMonoidToAddCommGroup k (M := B)
  let G : N ⊗[k] A →ₗ[k] N ⊗[k] B := φ.toLinearMap.lTensor N
  obtain ⟨s, hs⟩ := G.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (LinearMap.lTensor_surjective N hφ))
  obtain ⟨M, f, -, hf⟩ := ((Comod.cofree k A).obj (ModuleCat.of k N)).exists_fdComod_le
    (F := LinearMap.range (s ∘ₗ N.coact)) (Module.Finite.iff_fg.1 inferInstance)
  let F : M →ₗ[k] N ⊗[k] A := Comod.Hom.toLinearMap f
  let g : M.restrict φ →ₗ[k] N ⊗[k] B := G ∘ₗ F
  have hG : ∀ y : N ⊗[k] A, G.rTensor B (φ.toLinearMap.lTensor (N ⊗[k] A)
      ((TensorProduct.assoc k N A A).symm ((comul (R := k) (A := A)).lTensor N y))) =
        (TensorProduct.assoc k N B B).symm ((comul (R := k) (A := B)).lTensor N (G y)) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul n a =>
      have h : ∀ z : A ⊗[k] A, G.rTensor B (φ.toLinearMap.lTensor (N ⊗[k] A)
          ((TensorProduct.assoc k N A A).symm (n ⊗ₜ[k] z))) = (TensorProduct.assoc k N B B).symm
            (n ⊗ₜ[k] TensorProduct.map φ.toLinearMap φ.toLinearMap z) := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
        | tmul a b => rfl
      exact (h _).trans (congrArg (fun z => (TensorProduct.assoc k N B B).symm (n ⊗ₜ[k] z))
        (LinearMap.congr_fun φ.map_comp_comul a))
  have hg : ∀ (v : M) (n : N), g v = N.coact n →
      g.rTensor B ((M.restrict φ).coact v) = N.coact.rTensor B (N.coact n) := fun v n h => by
    have hx : ∀ x : M ⊗[k] A, (G ∘ₗ F).rTensor B (φ.toLinearMap.lTensor M x) =
        G.rTensor B (φ.toLinearMap.lTensor (N ⊗[k] A) (F.rTensor A x)) := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul m a => rfl
    refine (hx (M.coact v)).trans ((congrArg (fun y => G.rTensor B (φ.toLinearMap.lTensor _ y))
      (Comod.Hom.comm_apply f v).symm).trans ((hG (F v)).trans ?_))
    rw [show G (F v) = N.coact n from h, ← N.coassoc_apply, LinearEquiv.symm_apply_apply]
  let W : Submodule k (M.restrict φ) := (LinearMap.range N.coact).comap g
  have hW : ∀ w : W, (M.restrict φ).coact w ∈ LinearMap.range (W.subtype.rTensor B) := by
    rintro ⟨w, n, hn⟩
    have hex : Function.Exact W.subtype ((LinearMap.range N.coact).mkQ ∘ₗ g) := fun v => by
      simp [W]
    refine (Module.Flat.rTensor_exact B hex _).1 ?_
    rw [LinearMap.rTensor_comp_apply, hg w n hn.symm, ← LinearMap.rTensor_comp_apply,
      LinearMap.range_mkQ_comp, LinearMap.rTensor_zero, LinearMap.zero_apply]
  obtain ⟨c, hc, h₁, h₂⟩ := Comod.exists_comod_of_injective (M.restrict φ).toComod W.subtype
    W.injective_subtype hW
  let e : N ⊗[k] B →ₗ[k] N := (TensorProduct.rid k N).toLinearMap ∘ₗ counit.lTensor N
  have he : e ∘ₗ N.coact = LinearMap.id := LinearMap.ext fun n => by
    simp [e, N.counit_apply]
  refine ⟨M, { carrier := W, coact := c, coassoc := h₁, counit := h₂ }, W.subtype,
    e ∘ₗ g ∘ₗ W.subtype, hc.symm, W.injective_subtype, LinearMap.ext ?_, fun n => ?_⟩
  · rintro ⟨w, n, hn⟩
    have hcw : W.subtype.rTensor B (c ⟨w, n, hn⟩) = (M.restrict φ).coact w :=
      LinearMap.congr_fun hc _
    change N.coact (e (g w)) = ((e ∘ₗ g) ∘ₗ W.subtype).rTensor B (c ⟨w, n, hn⟩)
    rw [LinearMap.rTensor_comp_apply, hcw, LinearMap.rTensor_comp_apply, hg w n hn.symm,
      ← LinearMap.rTensor_comp_apply, he, LinearMap.rTensor_id, LinearMap.id_apply, ← hn,
      ← LinearMap.comp_apply e, he, LinearMap.id_apply]
  · obtain ⟨v, hv⟩ := hf ⟨n, rfl⟩
    have hgv : g v = N.coact n := (congrArg G hv).trans (LinearMap.congr_fun hs _)
    exact ⟨⟨v, n, hgv.symm⟩, (congrArg e hgv).trans (LinearMap.congr_fun he n)⟩

/-- A finite-dimensional coalgebra is a representation through its comultiplication, and `φ` is a
map of representations from the restriction of `A` to `B`. -/
theorem mem_homSubmodule_restrict_regular {A B : Type u} [AddCommGroup A] [Module k A]
    [Module.Finite k A] [Coalgebra k A] [AddCommGroup B] [Module k B] [Module.Finite k B]
    [Coalgebra k B] (φ : A →ₗc[k] B) :
    φ.toLinearMap ∈
      FDComod.homSubmodule ((FDComod.regular k A).restrict φ) (FDComod.regular k B) := by
  have h : comul ∘ₗ φ.toLinearMap =
      φ.toLinearMap.rTensor B ∘ₗ φ.toLinearMap.lTensor A ∘ₗ comul := by
    rw [← LinearMap.comp_assoc, LinearMap.rTensor_comp_lTensor, φ.map_comp_comul]
  exact h

end Subquotient

section Tensor

universe v

variable {k : Type u} [Field k] {A B : Type v} [Semiring A] [Bialgebra k A]
  [Semiring B] [Bialgebra k B]

/-- Restriction keeps tensor products. -/
theorem restrict_tensorObj (φ : A →ₐc[k] B) (M N : FDComod k A) :
    (FDComod.tensorObj M N).restrict (φ : A →ₗc[k] B) =
      FDComod.tensorObj (M.restrict (φ : A →ₗc[k] B)) (N.restrict (φ : A →ₗc[k] B)) :=
  mk_eq (FDComod.tensorObj (M.restrict (φ : A →ₗc[k] B)) (N.restrict (φ : A →ₗc[k] B)))
    (TensorProduct.ext' fun m n => LinearMap.congr_fun
      (FDComod.lTensor_comp_mulTensor (k := k) (M := M) (N := N) (φ : A →ₐ[k] B))
        (M.coact m ⊗ₜ[k] N.coact n)) _ _

/-- Restriction keeps the trivial representation. -/
theorem restrict_unitObj (φ : A →ₐc[k] B) :
    (FDComod.unitObj k A).restrict (φ : A →ₗc[k] B) = FDComod.unitObj k B :=
  mk_eq (FDComod.unitObj k B) (LinearMap.ext fun c => congrArg (c ⊗ₜ[k] ·) (map_one φ)) _ _

end Tensor

section Torus

open SpecialLinearFunctions AdjointRepresentationSanity

/-- Elements of `Lie SL_n ⊗ R` with the same values at the entries are equal. -/
theorem evalTensor_ext_entry {k : Type} [Field k] {n : ℕ} {R : Type} [CommRing R] [Algebra k R]
    {z z' : PointDerivation k (SpecialLinearFunctions k n) ⊗[k] R}
    (h : ∀ i j, evalTensor k _ R z (entry k n i j) = evalTensor k _ R z' (entry k n i j)) :
    z = z' := by
  refine evalTensor_injective (LinearMap.ext fun f => ?_)
  have : tangentPoint z = tangentPoint z' := algHom_ext fun i j => by
    rw [tangentPoint_apply, tangentPoint_apply, h]
  simpa [tangentPoint_apply] using congrArg (fun φ => TrivSqZeroExt.snd (φ f)) this

/-- The adjoint representation of `SL₂` restricted to the diagonal torus has the weights `2`, `0`
and `-2`, on the matrices `E₁₂`, `diag (1, -1)` and `E₂₁`. -/
theorem restrict_adjointComodule_torus (k : Type) [Field k]
    (ξ : PointDerivation k (SpecialLinearFunctions k 2)) :
    let M := (adjointComodule k (SpecialLinearFunctions k 2)).restrict
      (diagTorus k : SpecialLinearFunctions k 2 →ₗc[k] AddMonoidAlgebra k ℤ)
    (PointDerivationSanity.toMatrix ξ = !![0, 1; 0, 0] →
        M.coact ξ = ξ ⊗ₜ[k] AddMonoidAlgebra.single (2 : ℤ) (1 : k)) ∧
      (PointDerivationSanity.toMatrix ξ = !![1, 0; 0, -1] →
        M.coact ξ = ξ ⊗ₜ[k] AddMonoidAlgebra.single (0 : ℤ) (1 : k)) ∧
      (PointDerivationSanity.toMatrix ξ = !![0, 0; 1, 0] →
        M.coact ξ = ξ ⊗ₜ[k] AddMonoidAlgebra.single (-2 : ℤ) (1 : k)) := by
  intro M
  have hM : ∀ (z : PointDerivation k (SpecialLinearFunctions k 2) ⊗[k]
      SpecialLinearFunctions k 2) (f : SpecialLinearFunctions k 2),
      evalTensor k _ (AddMonoidAlgebra k ℤ)
        ((diagTorus k).toCoalgHom.toLinearMap.lTensor _ z) f =
          diagTorus k (evalTensor k _ _ z f) := fun z f => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul η a => simp; rfl
  let f : SpecialLinearFunctions k 2 →ₐ[k] AddMonoidAlgebra k ℤ :=
    AlgHomClass.toAlgHom (diagTorus k)
  have hmap : ∀ (X : Matrix (Fin 2) (Fin 2) (SpecialLinearFunctions k 2)) (i j : Fin 2),
      diagTorus k (X i j) = f.mapMatrix X i j := fun _ _ _ => rfl
  have hf : f.mapMatrix (generic k 2) = diagMatrix k := Matrix.ext fun i j => diagTorus_entry i j
  have hd : diagMatrix k = !![AddMonoidAlgebra.single 1 1, 0; 0, AddMonoidAlgebra.single (-1) 1] :=
    Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [diagMatrix]
  have key : ∀ i j, evalTensor k _ (AddMonoidAlgebra k ℤ) (M.coact ξ) (entry k 2 i j) =
      (diagMatrix k * (PointDerivationSanity.toMatrix ξ).map
        (algebraMap k (AddMonoidAlgebra k ℤ)) * (diagMatrix k).adjugate :
          Matrix (Fin 2) (Fin 2) (AddMonoidAlgebra k ℤ)) i j := fun i j => by
    refine (hM _ _).trans ((congrArg (diagTorus k)
      (adjointComodule_specialLinear_entry k 2 ξ i j)).trans ((hmap _ i j).trans ?_))
    refine congrFun (congrFun ?_ i) j
    rw [map_mul, map_mul, AlgHom.map_adjugate, hf]
    refine congrArg (· * _) (congrArg _ ?_)
    ext a b
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, f.commutes]
  refine ⟨fun h => evalTensor_ext_entry fun i j => ?_, fun h => evalTensor_ext_entry fun i j => ?_,
    fun h => evalTensor_ext_entry fun i j => ?_⟩
  all_goals
    rw [key, h, evalTensor_tmul, show PointDerivation.toForm k _ ξ (entry k 2 i j) =
      PointDerivationSanity.toMatrix ξ i j from rfl, h, hd, Matrix.adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero, map_one, map_neg, mul_zero,
        zero_mul, add_zero, zero_add, mul_one, neg_zero, mul_neg, neg_mul, zero_smul, one_smul,
        neg_smul, AddMonoidAlgebra.single_mul_single] <;> rfl

/-- A representation of the multiplicative group with a vector of weight `n` has one of weight
`m n` when the group acts through its `m`-th powers. -/
theorem exists_weight_restrict (k : Type) [Field k] (M : FDComod k (AddMonoidAlgebra k ℤ))
    (φ : AddMonoidAlgebra k ℤ →ₗc[k] AddMonoidAlgebra k ℤ) (m n : ℤ)
    (hφ : ∀ i, φ (AddMonoidAlgebra.single i 1) = AddMonoidAlgebra.single (m * i) 1)
    (h : ∃ v : M, v ≠ 0 ∧ M.coact v = v ⊗ₜ[k] AddMonoidAlgebra.single n (1 : k)) :
    ∃ w : M.restrict φ, w ≠ 0 ∧
      (M.restrict φ).coact w = w ⊗ₜ[k] AddMonoidAlgebra.single (m * n) (1 : k) := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, (congrArg (φ.toLinearMap.lTensor M) h).trans (congrArg (v ⊗ₜ[k] ·) (hφ n))⟩

end Torus

end HopfAlgebra.AdjointComoduleSanity

end
