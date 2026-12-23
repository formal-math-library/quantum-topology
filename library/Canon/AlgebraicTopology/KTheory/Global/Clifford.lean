import Canon.AlgebraicTopology.KTheory.Equivariant.Bundle
import Canon.Analysis.CStarAlgebra.Graded
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.NonUnitalStarAlgebra
import Mathlib.Topology.ContinuousMap.ZeroAtInfty


open Topology Filter
open scoped TensorProduct ZeroAtInfty

noncomputable section

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def euclideanForm : QuadraticForm ℝ V := LinearMap.BilinMap.toQuadraticMap (innerₗ V)

abbrev ComplexCliffordAlgebra : Type := ℂ ⊗[ℝ] CliffordAlgebra (euclideanForm V)

namespace ComplexCliffordAlgebra

def ι : V →ₗ[ℝ] ComplexCliffordAlgebra V :=
  (Algebra.TensorProduct.includeRight : CliffordAlgebra (euclideanForm V) →ₐ[ℝ] _).toLinearMap ∘ₗ
    CliffordAlgebra.ι (euclideanForm V)

variable {V} in
def map {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] (f : V →ₗᵢ[ℝ] V') :
    ComplexCliffordAlgebra V →ₐ[ℂ] ComplexCliffordAlgebra V' :=
  Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (CliffordAlgebra.map
    ⟨f.toLinearMap, fun v => by
      simp only [euclideanForm, LinearMap.BilinMap.toQuadraticMap_apply]
      exact f.inner_map_map v v⟩)

def ofComplexification :
    ℂ ⊗[ℝ] CliffordAlgebra (-euclideanForm V) →ₐ[ℂ] ComplexCliffordAlgebra V :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _)
    (CliffordAlgebra.lift _ ⟨Complex.I • ι V, fun v => by
      rw [LinearMap.smul_apply, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, ι,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← map_mul, CliffordAlgebra.ι_sq_scalar,
        AlgHom.commutes, show (-euclideanForm V) v = -euclideanForm V v from rfl, map_neg]⟩)
    fun z _ => Algebra.commute_algebraMap_left z _

def involution : ComplexCliffordAlgebra V →ₗ[ℝ] ComplexCliffordAlgebra V :=
  TensorProduct.map Complex.conjAe.toLinearMap CliffordAlgebra.reverse

instance : StarRing (ComplexCliffordAlgebra V) where
  star := involution V
  star_involutive x := by
    show involution V (involution V x) = x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul z x =>
      simp only [involution, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply,
        Complex.conjAe_coe, Complex.conj_conj, CliffordAlgebra.reverse_reverse]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  star_mul x y := by
    show involution V (x * y) = involution V y * involution V x
    induction x using TensorProduct.induction_on with
    | zero => simp only [zero_mul, mul_zero, map_zero]
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [zero_mul, mul_zero, map_zero]
      | tmul c d =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, involution, TensorProduct.map_tmul,
          AlgEquiv.toLinearMap_apply, map_mul, CliffordAlgebra.reverse.map_mul]
        rw [mul_comm (Complex.conjAe a)]
      | add y y' hy hy' => simp only [mul_add, add_mul, map_add, hy, hy']
    | add x x' hx hx' => simp only [add_mul, mul_add, map_add, hx, hx']
  star_add := map_add (involution V)

instance : StarModule ℂ (ComplexCliffordAlgebra V) where
  star_smul c x := by
    show involution V (c • x) = star c • involution V x
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul z x =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, involution, TensorProduct.map_tmul,
        AlgEquiv.toLinearMap_apply, map_mul, Complex.conjAe_coe, RCLike.star_def]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

def grading : ComplexCliffordAlgebra V →ₐ[ℂ] ComplexCliffordAlgebra V :=
  Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) CliffordAlgebra.involute

variable [FiniteDimensional ℝ V]

instance : Module.Finite ℝ (CliffordAlgebra (euclideanForm V)) := by
  have hE : Module.Finite ℝ (ExteriorAlgebra ℝ V) := by
    have htop : (⊤ : Submodule ℝ (ExteriorAlgebra ℝ V)) =
        ⨆ i : Fin (Module.finrank ℝ V + 1), ⋀[ℝ]^(i : ℕ) V := by
      refine le_antisymm ?_ le_top
      rw [← CliffordAlgebra.iSup_ι_range_eq_top]
      refine iSup_le fun i => ?_
      by_cases hi : i ≤ Module.finrank ℝ V
      · exact le_iSup_of_le (⟨i, Nat.lt_succ_of_le hi⟩ : Fin _) le_rfl
      · have h0 : ⋀[ℝ]^i V = ⊥ := by
          rw [← Submodule.finrank_eq_zero, exteriorPower.finrank_eq]
          exact Nat.choose_eq_zero_of_lt (by omega)
        exact (show LinearMap.range (ExteriorAlgebra.ι ℝ (M := V)) ^ i = ⊥ from h0) ▸ bot_le
    exact ⟨htop ▸ Submodule.fg_iSup _ fun i => Module.Finite.iff_fg.mp inferInstance⟩
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  exact Module.Finite.equiv (CliffordAlgebra.equivExterior (euclideanForm V)).symm

instance : TopologicalSpace (ComplexCliffordAlgebra V) := moduleTopology ℂ _

instance : IsModuleTopology ℂ (ComplexCliffordAlgebra V) := ⟨rfl⟩

instance : ContinuousAdd (ComplexCliffordAlgebra V) := IsModuleTopology.toContinuousAdd ℂ _

instance : ContinuousMul (ComplexCliffordAlgebra V) :=
  ⟨IsModuleTopology.continuous_mul_of_finite ℂ _⟩

instance : IsTopologicalRing (ComplexCliffordAlgebra V) :=
  IsModuleTopology.isTopologicalRing ℂ _

instance : ContinuousStar (ComplexCliffordAlgebra V) :=
  ⟨IsModuleTopology.continuous_of_linearMapₛₗ (σ := starRingEnd ℂ) Complex.continuous_conj
    (starLinearEquiv ℂ (A := ComplexCliffordAlgebra V)).toLinearMap⟩

instance : ContinuousSMul ℝ (ComplexCliffordAlgebra V) :=
  continuousSMul_of_algebraMap ℝ _ (by
    rw [IsScalarTower.algebraMap_eq ℝ ℂ (ComplexCliffordAlgebra V), RingHom.coe_comp]
    exact (continuous_algebraMap ℂ _).comp Complex.continuous_ofReal)

variable {V} in
def conjC0 {G : Type} [Group G] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (g : G)
    (f : C₀(V, ComplexCliffordAlgebra V)) : C₀(V, ComplexCliffordAlgebra V) where
  toFun v := map (ρ g).toLinearIsometry (f ((ρ g).symm v))
  continuous_toFun := (IsModuleTopology.continuous_of_linearMap (R := ℂ)
    (map (ρ g).toLinearIsometry).toLinearMap).comp (f.continuous.comp (ρ g).symm.continuous)
  zero_at_infty' := by
    have h := ((IsModuleTopology.continuous_of_linearMap (R := ℂ)
      (map (ρ g).toLinearIsometry).toLinearMap).tendsto 0).comp
        (f.comp (ρ g).symm.toHomeomorph.toCocompactMap).zero_at_infty'
    rwa [map_zero] at h

def functionalCalculus (v : V) : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] ComplexCliffordAlgebra V where
  toFun f := ((f ‖v‖ + f (-‖v‖)) / 2) • 1 + ((f ‖v‖ - f (-‖v‖)) / 2) • ι V (‖v‖⁻¹ • v)
  map_smul' c f := by
    simp only [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, MonoidHom.id_apply,
      smul_add, smul_smul]
    congr 2 <;> ring
  map_zero' := by
    simp only [ZeroAtInftyContinuousMap.coe_zero, Pi.zero_apply, add_zero, sub_zero, zero_div,
      zero_smul]
  map_add' f g := by
    simp only [ZeroAtInftyContinuousMap.coe_add, Pi.add_apply]
    match_scalars <;> ring
  map_mul' f g := by
    simp only [ZeroAtInftyContinuousMap.coe_mul, Pi.mul_apply, add_mul, mul_add,
      smul_mul_smul_comm, one_mul, mul_one]
    rcases eq_or_ne v 0 with h | h
    · simp only [h, norm_zero, neg_zero, smul_zero, map_zero, mul_zero, smul_zero, add_zero]
      congr 1; ring
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h
      have hx : ι V (‖v‖⁻¹ • v) * ι V (‖v‖⁻¹ • v) = 1 := by
        rw [ι, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← map_mul,
          CliffordAlgebra.ι_sq_scalar, AlgHom.commutes, show euclideanForm V (‖v‖⁻¹ • v) =
            ‖‖v‖⁻¹ • v‖ ^ 2 from real_inner_self_eq_norm_sq _]
        simp only [norm_smul, norm_inv, norm_norm, hn, ne_eq, not_false_eq_true,
          inv_mul_cancel₀, one_pow, Algebra.TensorProduct.algebraMap_apply,
          Complex.coe_algebraMap, Complex.ofReal_one, Algebra.TensorProduct.one_def]
      rw [hx]
      match_scalars <;> ring
  map_star' f := by
    have he : star (ι V (‖v‖⁻¹ • v)) = ι V (‖v‖⁻¹ • v) := by
      show involution V _ = _
      simp only [ι, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.includeRight_apply, involution, TensorProduct.map_tmul,
        AlgEquiv.toLinearMap_apply, map_one, CliffordAlgebra.reverse_ι]
    simp only [ZeroAtInftyContinuousMap.star_apply, star_add, star_smul, star_one, he, star_div₀,
      star_add, star_sub, star_ofNat]

def bottMap : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] C₀(V, ComplexCliffordAlgebra V) where
  toFun f :=
    { toFun := fun v => functionalCalculus V v f
      continuous_toFun := by
        show Continuous fun v => ((f ‖v‖ + f (-‖v‖)) / 2) • (1 : ComplexCliffordAlgebra V)
          + ((f ‖v‖ - f (-‖v‖)) / 2) • ι V (‖v‖⁻¹ • v)
        have hι : Continuous (ι V) := LinearMap.continuous_of_finiteDimensional (ι V)
        have hf : Continuous fun v : V => f ‖v‖ := f.continuous.comp continuous_norm
        have hf' : Continuous fun v : V => f (-‖v‖) := f.continuous.comp continuous_norm.neg
        have hS : Bornology.IsVonNBounded ℂ (ι V '' Metric.closedBall (0 : V) 1) :=
          ((isCompact_closedBall 0 1).image hι).isVonNBounded ℂ
        refine continuous_iff_continuousAt.2 fun v₀ => ?_
        refine ((((hf.add hf').div_const 2).smul
          (continuous_const (y := (1 : ComplexCliffordAlgebra V)))).continuousAt).add ?_
        rcases eq_or_ne v₀ 0 with rfl | h
        · have hφ : Tendsto (fun v : V => (f ‖v‖ - f (-‖v‖)) / 2) (𝓝 0) (𝓝 0) := by
            simpa only [Pi.sub_apply, norm_zero, neg_zero, sub_self, zero_div] using
              ((hf.sub hf').div_const 2).tendsto 0
          have := hS.smul_tendsto_zero (x := fun v => ι V (‖v‖⁻¹ • v))
            (Eventually.of_forall fun v => ⟨_, by
              rcases eq_or_ne v 0 with rfl | hv
              · simp only [norm_zero, inv_zero, smul_zero, Metric.mem_closedBall, dist_self,
                  zero_le_one]
              · simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
                  norm_norm, ne_eq, norm_ne_zero_iff.2 hv, not_false_eq_true, inv_mul_cancel₀,
                  le_refl], rfl⟩) hφ
          have h0 : ((f ‖(0 : V)‖ - f (-‖(0 : V)‖)) / 2) •
              ι V (‖(0 : V)‖⁻¹ • (0 : V)) = 0 := by
            simp only [norm_zero, inv_zero, smul_zero, map_zero]
          rw [ContinuousAt, h0]
          exact this
        · exact (((hf.sub hf').div_const 2).continuousAt).smul (hι.continuousAt.comp
            ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h)).smul continuousAt_id))
      zero_at_infty' := by
        show Tendsto (fun v => ((f ‖v‖ + f (-‖v‖)) / 2) • (1 : ComplexCliffordAlgebra V) +
          ((f ‖v‖ - f (-‖v‖)) / 2) • ι V (‖v‖⁻¹ • v)) _ _
        have hι : Continuous (ι V) := LinearMap.continuous_of_finiteDimensional (ι V)
        have hS : Bornology.IsVonNBounded ℂ (ι V '' Metric.closedBall (0 : V) 1) :=
          ((isCompact_closedBall 0 1).image hι).isVonNBounded ℂ
        have hn := tendsto_norm_cocompact_atTop (E := V)
        have h1 : Tendsto (fun v : V => f ‖v‖) (cocompact V) (𝓝 0) :=
          f.zero_at_infty'.comp
            (hn.mono_right (cocompact_eq_atBot_atTop (α := ℝ) ▸ le_sup_right))
        have h2 : Tendsto (fun v : V => f (-‖v‖)) (cocompact V) (𝓝 0) :=
          f.zero_at_infty'.comp ((tendsto_neg_atTop_atBot.comp hn).mono_right
            (cocompact_eq_atBot_atTop (α := ℝ) ▸ le_sup_left))
        have he : Tendsto
            (fun v : V => ((f ‖v‖ + f (-‖v‖)) / 2) • (1 : ComplexCliffordAlgebra V))
            (cocompact V) (𝓝 0) := by
          simpa only [add_zero, zero_div, zero_smul] using
            ((h1.add h2).div_const 2).smul_const (1 : ComplexCliffordAlgebra V)
        have ho := hS.smul_tendsto_zero (x := fun v => ι V (‖v‖⁻¹ • v))
          (Eventually.of_forall fun v => ⟨_, by
            rcases eq_or_ne v 0 with rfl | hv
            · simp only [norm_zero, inv_zero, smul_zero, Metric.mem_closedBall, dist_self,
                zero_le_one]
            · simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
                norm_norm, ne_eq, norm_ne_zero_iff.2 hv, not_false_eq_true, inv_mul_cancel₀,
                le_refl], rfl⟩)
          (by simpa only [sub_self, zero_div] using (h1.sub h2).div_const 2)
        have h := he.add ho
        rw [add_zero] at h
        exact h }
  map_smul' c f := ZeroAtInftyContinuousMap.ext fun _ => map_smul (functionalCalculus V _) c f
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero (functionalCalculus V _)
  map_add' f g := ZeroAtInftyContinuousMap.ext fun _ => map_add (functionalCalculus V _) f g
  map_mul' f g := ZeroAtInftyContinuousMap.ext fun _ => map_mul (functionalCalculus V _) f g
  map_star' f := ZeroAtInftyContinuousMap.ext fun _ => map_star (functionalCalculus V _) f

end ComplexCliffordAlgebra

variable (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def InnerProductSpace.realNormSqForm : QuadraticForm ℝ W :=
  letI : InnerProductSpace ℝ W := InnerProductSpace.complexToReal
  LinearMap.BilinMap.toQuadraticMap (innerₗ W)

open InnerProductSpace (realNormSqForm)

namespace ExteriorAlgebra

variable {W}

def wedgeLeft (w : W) : Module.End ℂ (ExteriorAlgebra ℂ W) :=
  LinearMap.mul ℂ _ (ExteriorAlgebra.ι ℂ w)

def wedgeLeftAdjoint (w : W) : Module.End ℂ (ExteriorAlgebra ℂ W) :=
  CliffordAlgebra.contractLeft (Q := 0) (innerₛₗ ℂ w)

def oddOperator (w : W) : Module.End ℂ (ExteriorAlgebra ℂ W) := wedgeLeft w - wedgeLeftAdjoint w

variable (W) in
def cliffordAction :
    ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm W) →ₐ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ W) :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _) (CliffordAlgebra.lift _ ⟨
    { toFun := oddOperator
      map_add' := fun w w' => by simp only [oddOperator, wedgeLeft, wedgeLeftAdjoint, map_add]; abel
      map_smul' := fun r w => by
        rw [RingHom.id_apply, algebra_compatible_smul ℂ r w, algebra_compatible_smul ℂ r]
        simp only [oddOperator, wedgeLeft, wedgeLeftAdjoint, map_smul, map_smulₛₗ, smul_sub,
          Complex.coe_algebraMap, Complex.conj_ofReal] },
    fun w => LinearMap.ext fun x => by
      have hq : algebraMap ℝ ℂ (realNormSqForm W w) = inner ℂ w w := inner_self_ofReal_re w
      have h0 : ExteriorAlgebra.ι ℂ w * (ExteriorAlgebra.ι ℂ w * x) = 0 := by
        rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
      rw [IsScalarTower.algebraMap_apply ℝ ℂ (Module.End ℂ _), Module.algebraMap_end_apply,
        show (-realNormSqForm W) w = -realNormSqForm W w from rfl, map_neg, hq, neg_smul]
      simp only [Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, oddOperator, wedgeLeft,
        wedgeLeftAdjoint, LinearMap.sub_apply, LinearMap.mul_apply', map_sub, h0,
        CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_contractLeft,
        innerₛₗ_apply_apply]
      abel⟩) fun z _ => Algebra.commute_algebraMap_left z _

end ExteriorAlgebra

structure SpincRepresentation (G : Type) [Group G] [TopologicalSpace G] where
  orth : G →* (W ≃ₗᵢ[ℝ] W)
  continuous_orth : Continuous fun p : G × W => orth p.1 p.2
  lift : G →* (ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm W))ˣ
  lift_mem : ∀ g, ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ x ∈ spinGroup (-realNormSqForm W),
    (lift g : ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm W)) = z ⊗ₜ x
  lift_conj : ∀ g w, (lift g : ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm W)) *
    (1 ⊗ₜ CliffordAlgebra.ι _ w) * (((lift g)⁻¹ : (ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm W))ˣ) :
      ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm W)) = 1 ⊗ₜ CliffordAlgebra.ι _ (orth g w)
  continuous_lift :
    Continuous[inferInstance, moduleTopology ℝ (ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm W))]
      fun g => (lift g : ℂ ⊗[ℝ] CliffordAlgebra (-realNormSqForm W))





















structure CStarAlgebra.IsSpatialTensorProduct (A B D : Type) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D] (ι : A →ₗ[ℂ] B →ₗ[ℂ] D) : Prop where
  map_mul : ∀ a a' b b', ι (a * a') (b * b') = ι a b * ι a' b'
  map_star : ∀ a b, ι (star a) (star b) = star (ι a b)
  injective : Function.Injective (TensorProduct.lift ι)
  dense : Dense (Submodule.span ℂ (Set.range fun p : A × B => ι p.1 p.2) : Set D)
  minimal : ∀ (D' : Type) [NonUnitalCStarAlgebra D'] (ι' : A →ₗ[ℂ] B →ₗ[ℂ] D'),
    (∀ a a' b b', ι' (a * a') (b * b') = ι' a b * ι' a' b') →
    (∀ a b, ι' (star a) (star b) = star (ι' a b)) → Function.Injective (TensorProduct.lift ι') →
    ∀ x, ‖TensorProduct.lift ι x‖ ≤ ‖TensorProduct.lift ι' x‖

open ZeroAtInftyContinuousMap (negGrading) in
structure ZeroAtInftyContinuousMap.SchwartzComultiplication (D : Type) [NonUnitalCStarAlgebra D]
    (δ : CStarAlgebra.Grading D) (ι : C₀(ℝ, ℂ) ⊗[ℂ] C₀(ℝ, ℂ) →ₗ[ℂ] D) where
  isGradedTensorProduct : CStarAlgebra.IsGradedTensorProduct negGrading negGrading δ ι
  toStarHom : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] D
  isGradedHom : CStarAlgebra.Grading.IsGradedHom negGrading δ toStarHom
  map_uPlus : ∀ u : C₀(ℝ, ℂ), (∀ t, u t = Real.exp (-t ^ 2)) → toStarHom u = ι (u ⊗ₜ u)
  map_uMinus : ∀ u u' : C₀(ℝ, ℂ), (∀ t, u t = Real.exp (-t ^ 2)) →
    (∀ t, u' t = t * Real.exp (-t ^ 2)) → toStarHom u' = ι (u' ⊗ₜ u) + ι (u ⊗ₜ u')

def ContinuousLinearMap.compactStarSubalgebra (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) :=
  (NonUnitalStarAlgebra.adjoin ℂ
    (Set.range fun p : H × H => (innerSL ℂ p.1).smulRight p.2)).topologicalClosure

structure SymmetricAlgebra.HilbertCompletion where
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [completeSpace : CompleteSpace carrier]
  emb : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] V) →ₗ[ℂ] carrier
  denseRange : DenseRange emb
  inner_pow : ∀ (v w : V) (n m : ℕ), inner ℂ (emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ v) ^ n))
    (emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ w) ^ m)) =
      if n = m then (n.factorial : ℂ) * (inner ℝ v w : ℂ) ^ n else 0
  act : (V ≃ₗᵢ[ℝ] V) →* (carrier ≃ₗᵢ[ℂ] carrier)
  act_pow : ∀ g (v : V) (n : ℕ), act g (emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ v) ^ n)) =
    emb (SymmetricAlgebra.ι ℂ _ ((1 : ℂ) ⊗ₜ g v) ^ n)

attribute [instance] SymmetricAlgebra.HilbertCompletion.normedAddCommGroup
  SymmetricAlgebra.HilbertCompletion.innerProductSpace
  SymmetricAlgebra.HilbertCompletion.completeSpace

structure CompleteHilbertUniverse (G : Type) [Group G] [TopologicalSpace G] where
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [completeSpace : CompleteSpace carrier]
  separable : TopologicalSpace.SeparableSpace carrier
  act : G →* (carrier ≃ₗᵢ[ℂ] carrier)
  continuous_act : Continuous fun p : G × carrier => act p.1 p.2
  exists_embedding : ∀ (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [FiniteDimensional ℂ M] (ρ : G →* (M ≃ₗᵢ[ℂ] M)), Continuous (fun p : G × M => ρ p.1 p.2) →
    ∀ F : Submodule ℂ carrier, FiniteDimensional ℂ F →
      ∃ j : M →ₗᵢ[ℂ] carrier, (∀ g m, j (ρ g m) = act g (j m)) ∧ ∀ m, j m ∈ Fᗮ

attribute [instance] CompleteHilbertUniverse.normedAddCommGroup
  CompleteHilbertUniverse.innerProductSpace CompleteHilbertUniverse.completeSpace

def inverseBottProjection : ComplexCliffordAlgebra ℂ :=
  (2⁻¹ : ℂ) •
    (1 - Complex.I • (ComplexCliffordAlgebra.ι ℂ 1 * ComplexCliffordAlgebra.ι ℂ Complex.I))

def inverseBottRepresentative (H : SymmetricAlgebra.HilbertCompletion ℂ) :
    C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] ComplexCliffordAlgebra ℂ ⊗[ℂ] (H.carrier →L[ℂ] H.carrier) where
  toFun f := f 0 • (inverseBottProjection ⊗ₜ (innerSL ℂ (H.emb 1)).smulRight (H.emb 1))
  map_smul' c f := by
    simp only [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, MonoidHom.id_apply,
      mul_smul]
  map_zero' := by simp only [ZeroAtInftyContinuousMap.coe_zero, Pi.zero_apply, zero_smul]
  map_add' f g := by simp only [ZeroAtInftyContinuousMap.coe_add, Pi.add_apply, add_smul]
  map_mul' f g := by
    have hq : inverseBottProjection * inverseBottProjection = inverseBottProjection := by
      unfold inverseBottProjection
      have hsq : ∀ w : ℂ, ‖w‖ = 1 →
          ComplexCliffordAlgebra.ι ℂ w * ComplexCliffordAlgebra.ι ℂ w = 1 := fun w hw => by
        rw [ComplexCliffordAlgebra.ι, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← map_mul,
          CliffordAlgebra.ι_sq_scalar, AlgHom.commutes,
          show euclideanForm ℂ w = ‖w‖ ^ 2 from real_inner_self_eq_norm_sq w, hw, one_pow, map_one]
      have hpol : QuadraticMap.polar (euclideanForm ℂ) 1 Complex.I = 0 := by
        simp only [euclideanForm, LinearMap.BilinMap.polar_toQuadraticMap, innerₗ_apply_apply,
          Complex.inner, map_one, mul_one, Complex.I_re, Complex.conj_I, mul_neg, one_mul,
          Complex.neg_re, neg_zero, add_zero]
      have hanti : ComplexCliffordAlgebra.ι ℂ 1 * ComplexCliffordAlgebra.ι ℂ Complex.I +
          ComplexCliffordAlgebra.ι ℂ Complex.I * ComplexCliffordAlgebra.ι ℂ 1 = 0 := by
        have h := congrArg (Algebra.TensorProduct.includeRight :
          CliffordAlgebra (euclideanForm ℂ) →ₐ[ℝ] ComplexCliffordAlgebra ℂ)
          (CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanForm ℂ) 1 Complex.I)
        rw [hpol, map_zero, map_zero, map_add, map_mul, map_mul] at h
        exact h
      have he := hsq 1 norm_one
      have hf := hsq Complex.I Complex.norm_I
      set e := ComplexCliffordAlgebra.ι ℂ 1
      set e' := ComplexCliffordAlgebra.ι ℂ Complex.I
      have hx' : e * e' * (e * e') + 1 = 0 := by
        calc e * e' * (e * e') + 1 = e * e' * (e * e') + e * e * (e' * e') := by
              rw [he, hf, one_mul]
          _ = e * (e' * e + e * e') * e' := by noncomm_ring
          _ = 0 := by rw [add_comm, hanti, mul_zero, zero_mul]
      have hx : e * e' * (e * e') = -1 := eq_neg_of_add_eq_zero_left hx'
      simp only [smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hx]
      match_scalars <;>
        simp only [Complex.I_mul_I, mul_neg, mul_one, neg_neg, sub_neg_eq_add, Complex.ext_iff,
          Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
          div_self_mul_self', Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div, mul_zero,
          sub_zero, Complex.add_re, Complex.one_re, Complex.mul_im, zero_mul, add_zero,
          Complex.add_im, Complex.one_im, and_true, Complex.sub_re, Complex.neg_re, Complex.I_re,
          sub_self, Complex.sub_im, Complex.neg_im, Complex.I_im, true_and] <;> norm_num
    have hv : inner ℂ (H.emb 1) (H.emb 1) = 1 := by simpa using H.inner_pow 0 0 0 0
    have hp : (innerSL ℂ (H.emb 1)).smulRight (H.emb 1) *
        (innerSL ℂ (H.emb 1)).smulRight (H.emb 1) = (innerSL ℂ (H.emb 1)).smulRight (H.emb 1) := by
      ext x
      simp only [mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_smul_right, hv, mul_one]
    simp only [ZeroAtInftyContinuousMap.coe_mul, Pi.mul_apply, smul_mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, hq, hp]
  map_star' f := by
    have hq : star inverseBottProjection = inverseBottProjection := by
      unfold inverseBottProjection
      have hs : ∀ w : ℂ, star (ComplexCliffordAlgebra.ι ℂ w) = ComplexCliffordAlgebra.ι ℂ w :=
        fun w => by
          show ComplexCliffordAlgebra.involution ℂ _ = _
          simp only [ComplexCliffordAlgebra.ι, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            Algebra.TensorProduct.includeRight_apply, ComplexCliffordAlgebra.involution,
            TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, map_one, CliffordAlgebra.reverse_ι]
      have hpol : QuadraticMap.polar (euclideanForm ℂ) 1 Complex.I = 0 := by
        simp only [euclideanForm, LinearMap.BilinMap.polar_toQuadraticMap, innerₗ_apply_apply,
          Complex.inner, map_one, mul_one, Complex.I_re, Complex.conj_I, mul_neg, one_mul,
          Complex.neg_re, neg_zero, add_zero]
      have hanti : ComplexCliffordAlgebra.ι ℂ 1 * ComplexCliffordAlgebra.ι ℂ Complex.I +
          ComplexCliffordAlgebra.ι ℂ Complex.I * ComplexCliffordAlgebra.ι ℂ 1 = 0 := by
        have h := congrArg (Algebra.TensorProduct.includeRight :
          CliffordAlgebra (euclideanForm ℂ) →ₐ[ℝ] ComplexCliffordAlgebra ℂ)
          (CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanForm ℂ) 1 Complex.I)
        rw [hpol, map_zero, map_zero, map_add, map_mul, map_mul] at h
        exact h
      have he := hs 1
      have hf := hs Complex.I
      set e := ComplexCliffordAlgebra.ι ℂ 1
      set e' := ComplexCliffordAlgebra.ι ℂ Complex.I
      have hfe : e' * e = (-1 : ℂ) • (e * e') := by
        rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right hanti
      simp only [star_smul, star_sub, star_one, star_mul, he, hf, hfe, smul_smul]
      match_scalars <;>
        simp only [star_inv₀, star_ofNat, mul_one, RCLike.star_def, Complex.conj_I, mul_neg,
          neg_neg]
    have hp : star ((innerSL ℂ (H.emb 1)).smulRight (H.emb 1)) =
        (innerSL ℂ (H.emb 1)).smulRight (H.emb 1) := by
      rw [ContinuousLinearMap.star_eq_adjoint, ← InnerProductSpace.rankOne_def,
        InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_def]
    simp only [ZeroAtInftyContinuousMap.star_apply, star_smul, TensorProduct.star_tmul, hq, hp]
