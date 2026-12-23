import Canon.Geometry.Manifold.ChernSimons.Form
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra


open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimonsFormDiscreteIntegersPair

abbrev chartedInt : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ) :=
  ChartedSpace.ofDiscreteTopology

attribute [local instance] chartedInt

theorem lieGroup_int : LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ (Multiplicative ℤ) :=
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ (Multiplicative ℤ) :=
    IsManifold.of_discreteTopology ∞
  have : ContMDiffMul 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ (Multiplicative ℤ) :=
    ⟨contMDiff_of_discreteTopology⟩
  ⟨contMDiff_of_discreteTopology⟩

attribute [local instance] lieGroup_int

theorem invariantForm_eq_zero {k : ℕ}
    (pol : LieGroup.invariantForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ) (k + 1))
    (m : Fin (k + 1) → GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ)) :
    pol.1 m = 0 := by
  have : Subsingleton (GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ)) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  rw [Subsingleton.elim m 0, MultilinearMap.map_zero]

theorem chernWeilProduct_eq_zero {k : ℕ}
    (pol : LieGroup.invariantForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ) (k + 1))
    (Θ : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ)) (x : ℝ) :
    LieGroup.chernWeilProduct 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, ℝ) pol Θ x = 0 := by
  ext
  exact invariantForm_eq_zero pol _

theorem chernWeilForm_eq_zero {k : ℕ}
    (pol : LieGroup.invariantForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ) (k + 1))
    (Θ : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ)) (x : ℝ) :
    LieGroup.invariantForms.chernWeilForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, ℝ) pol Θ x = 0 := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  show (2 ^ (k + 1) : ℝ)⁻¹ •
    MultilinearMap.alternatization
      (LieGroup.chernWeilProduct 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, ℝ) pol Θ x).1 v = 0
  rw [chernWeilProduct_eq_zero]
  simp

theorem chernSimonsForm_eq_zero {k : ℕ}
    (pol : LieGroup.invariantForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ) (k + 1))
    (Θ₀ Θ₁ : (⊤ : AffineSubspace ℝ (∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (Multiplicative ℤ))))
    (x : ℝ) :
    LieGroup.chernSimonsForm pol Θ₀ Θ₁ x = 0 := by
  have h (y : ℝ × ℝ) : LieGroup.invariantForms.chernWeilForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) pol (LieGroup.universalConnectionSegment Θ₀ Θ₁) y = 0 := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    show (2 ^ (k + 1) : ℝ)⁻¹ • MultilinearMap.alternatization
      (LieGroup.chernWeilProduct 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) pol
        (LieGroup.universalConnectionSegment Θ₀ Θ₁) y).1 v = 0
    have h0 : LieGroup.chernWeilProduct 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        pol (LieGroup.universalConnectionSegment Θ₀ Θ₁) y = 0 := by
      ext
      exact invariantForm_eq_zero pol _
    rw [h0]
    simp
  unfold LieGroup.chernSimonsForm
  change @Eq (ℝ [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ) _ 0
  simp only [h]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s _ ↦ ?_).trans
    intervalIntegral.integral_zero
  exact ContinuousAlternatingMap.ext fun _ ↦ rfl

theorem not_finite_connectedComponents : ¬ Finite (ConnectedComponents (Multiplicative ℤ)) := by
  intro hfin
  have hinj : Function.Injective (ConnectedComponents.mk : Multiplicative ℤ → _) := by
    intro x y hxy
    rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_singleton,
      connectedComponent_eq_singleton] at hxy
    exact Set.singleton_eq_singleton_iff.1 hxy
  have : Finite (Multiplicative ℤ) := Finite.of_injective _ hinj
  exact not_finite (Multiplicative ℤ)

theorem adjoint_prod_eq (g : ℝˣ × Multiplicative ℤ) :
    LieGroup.adjoint (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (ℝˣ × Multiplicative ℤ) g =
      ContinuousLinearMap.id ℝ _ := by
  have e : (fun h : ℝˣ × Multiplicative ℤ ↦ g * h * g⁻¹) = id := by
    funext h
    simp [mul_comm g h, mul_assoc]
  unfold LieGroup.adjoint
  rw [e, mfderiv_id]

def firstCoord : LieGroup.invariantForms (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
    (ℝˣ × Multiplicative ℤ) 1 :=
  ⟨MultilinearMap.ofSubsingleton ℝ (ℝ × EuclideanSpace ℝ (Fin 0)) ℝ (0 : Fin 1)
    (LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 0))), by
    refine ⟨fun σ x ↦ ?_, fun g x ↦ ?_⟩
    · rw [Subsingleton.elim σ 1]
      rfl
    · simp only [adjoint_prod_eq]
      rfl⟩

def xdy (y : ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ]
    GroupLieAlgebra (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (ℝˣ × Multiplicative ℤ) :=
  y.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((1, 0) : ℝ × EuclideanSpace ℝ (Fin 0))

theorem formInChart_xdy (x : ℝ × ℝ) :
    LieGroup.formInChart (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) 𝓘(ℝ, ℝ × ℝ) xdy x =
      fun y ↦ y.1 • ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ)
        (ℝ × EuclideanSpace ℝ (Fin 0)) (0 : Fin 1)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((1, 0) : ℝ × EuclideanSpace ℝ (Fin 0))) := by
  funext y
  refine ContinuousAlternatingMap.ext fun v ↦ Prod.ext ?_ (Subsingleton.elim _ _)
  simp [LieGroup.formInChart, xdy, chartAt_self_eq]
  change y.1 * ((v 0).2 * (1 : ℝ)) = y.1 * (v 0).2
  rw [mul_one]

theorem extDeriv_xdy (x : ℝ × ℝ) :
    extDerivWithin (LieGroup.formInChart (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
      𝓘(ℝ, ℝ × ℝ) xdy x) (Set.range 𝓘(ℝ, ℝ × ℝ)) (extChartAt 𝓘(ℝ, ℝ × ℝ) x x)
      ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 0))) := by
  rw [formInChart_xdy]
  set C := ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ)
    (ℝ × EuclideanSpace ℝ (Fin 0)) (0 : Fin 1)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((1, 0) : ℝ × EuclideanSpace ℝ (Fin 0))) with hC
  have hr : Set.range 𝓘(ℝ, ℝ × ℝ) = Set.univ := by simp
  unfold extDerivWithin
  rw [hr, fderivWithin_univ, ((hasFDerivAt_fst (p := extChartAt 𝓘(ℝ, ℝ × ℝ) x x)).smul_const
    C).fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  simp [Fin.sum_univ_two, hC]

theorem chernWeilProduct_xdy :
    LieGroup.chernWeilProduct (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) 𝓘(ℝ, ℝ × ℝ)
      firstCoord xdy (0 : ℝ × ℝ) ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] = 1 := by
  have h0 (v : ℝ × ℝ) : xdy (0 : ℝ × ℝ) v =
      (0 : GroupLieAlgebra (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
        (ℝˣ × Multiplicative ℤ)) := by
    show ((0 : ℝ × ℝ).1) • (v.2 • ((1, 0) : ℝ × EuclideanSpace ℝ (Fin 0))) = 0
    simp
  have hv : (fun j : Fin 2 ↦ ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))]
      (((Equiv.sigmaEquivProd (Fin 1) (Fin 2)).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm 1 2)))) ⟨0, j⟩)) =
      ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] := by
    funext j
    fin_cases j <;> rfl
  change LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 0))
    (@id (GroupLieAlgebra (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (ℝˣ × Multiplicative ℤ))
      ((extDerivWithin (LieGroup.formInChart (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
      𝓘(ℝ, ℝ × ℝ) xdy (0 : ℝ × ℝ)) (Set.range 𝓘(ℝ, ℝ × ℝ))
        (extChartAt 𝓘(ℝ, ℝ × ℝ) (0 : ℝ × ℝ) (0 : ℝ × ℝ)))
        (fun j : Fin 2 ↦ ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))]
          (((Equiv.sigmaEquivProd (Fin 1) (Fin 2)).trans
            (finProdFinEquiv.trans (finCongr (Nat.mul_comm 1 2)))) ⟨0, j⟩))) +
      ⁅xdy 0 (![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))]
          (((Equiv.sigmaEquivProd (Fin 1) (Fin 2)).trans
            (finProdFinEquiv.trans (finCongr (Nat.mul_comm 1 2)))) ⟨0, 0⟩)),
        xdy 0 (![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))]
          (((Equiv.sigmaEquivProd (Fin 1) (Fin 2)).trans
            (finProdFinEquiv.trans (finCongr (Nat.mul_comm 1 2)))) ⟨0, 1⟩))⁆) = 1
  have e3 (a b : ℝ × ℝ) : ⁅xdy 0 a, xdy 0 b⁆ =
      (0 : GroupLieAlgebra (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
        (ℝˣ × Multiplicative ℤ)) := by
    have : CompleteSpace (ℝ × EuclideanSpace ℝ (Fin 0)) := inferInstance
    have : LieGroup (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (minSmoothness ℝ 3)
        (ℝˣ × Multiplicative ℤ) :=
      LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
    rw [h0, h0]
    exact zero_lie _
  rw [e3, add_zero]
  change LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 0))
    ((extDerivWithin (LieGroup.formInChart (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
      𝓘(ℝ, ℝ × ℝ) xdy (0 : ℝ × ℝ)) (Set.range 𝓘(ℝ, ℝ × ℝ))
        (extChartAt 𝓘(ℝ, ℝ × ℝ) (0 : ℝ × ℝ) (0 : ℝ × ℝ)))
        (fun j : Fin 2 ↦ ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))]
          (((Equiv.sigmaEquivProd (Fin 1) (Fin 2)).trans
            (finProdFinEquiv.trans (finCongr (Nat.mul_comm 1 2)))) ⟨0, j⟩))) = 1
  rw [hv, extDeriv_xdy]
  rfl

theorem not_finite_connectedComponents_prod :
    ¬ Finite (ConnectedComponents (ℝˣ × Multiplicative ℤ)) := by
  intro hfin
  have hinj : Function.Injective
      (fun n : Multiplicative ℤ ↦ ConnectedComponents.mk ((1 : ℝˣ), n)) := by
    intro n m h
    have h' : connectedComponent ((1 : ℝˣ), n) = connectedComponent ((1 : ℝˣ), m) :=
      ConnectedComponents.coe_eq_coe.1 h
    have hm : ((1 : ℝˣ), m) ∈ connectedComponent ((1 : ℝˣ), n) := by
      rw [h']
      exact mem_connectedComponent
    have hs := (isPreconnected_connectedComponent (x := ((1 : ℝˣ), n))).image Prod.snd
      continuous_snd.continuousOn
    exact hs.subsingleton (Set.mem_image_of_mem _ mem_connectedComponent)
      (Set.mem_image_of_mem _ hm)
  have : Finite (Multiplicative ℤ) := Finite.of_injective _ hinj
  exact not_finite (Multiplicative ℤ)

end ChernSimonsFormDiscreteIntegersPair
