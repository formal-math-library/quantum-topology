/-
Closure properties of smooth convergence.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.Coordinates

/-!
# Smooth convergence and maps

Smooth convergence is kept by sums, linear maps of the values and substitution of smooth maps of
manifolds, it can be tested on components, and it implies convergence at each point.

## Main results

* `BVTheory.TendstoSmoothly.clm_comp`, `BVTheory.tendstoSmoothly_pi`: values.
* `BVTheory.TendstoSmoothly.comp`: substitution of a smooth map.
* `BVTheory.TendstoSmoothly.tendsto_clm_apply`: evaluation at a point.
* `BVTheory.tendstoSmoothly_of_tendsto`: convergent constants.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace BVTheory

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A linear map of the values is an operator of order zero. -/
theorem isDiffOpOfOrder_clm (φ : V →L[ℝ] W) :
    IsDiffOpOfOrder IX 0 fun (u : X → V) x => φ (u x) := by
  refine ⟨fun u hu => φ.contDiff.contMDiff.comp hu, fun u w _ _ => funext fun x => φ.map_add _ _,
    fun c u _ => funext fun x => φ.map_smul _ _, fun fs hlen _ u _ => ?_⟩
  obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 hlen
  funext x
  show φ (f x • u x) - f x • φ (u x) = 0
  rw [map_smul, sub_self]

namespace TendstoSmoothly

variable {u w : ℕ → X → V} {v z : X → V}

/-- A linear map of the values. -/
theorem clm_comp (h : TendstoSmoothly IX u v) (R : V →L[ℝ] V') :
    TendstoSmoothly IX (fun j x => R (u j x)) fun x => R (v x) :=
  ⟨fun j => R.contDiff.contMDiff.comp (h.1 j), R.contDiff.contMDiff.comp h.2.1,
    fun r _ hL C hC => h.2.2 r _ (hL.comp (isDiffOpOfOrder_clm R)) C hC⟩

/-- Scalar multiples. -/
theorem const_smul (h : TendstoSmoothly IX u v) (c : ℝ) :
    TendstoSmoothly IX (fun j x => c • u j x) fun x => c • v x :=
  h.clm_comp (c • ContinuousLinearMap.id ℝ V)

/-- An operator applied. -/
theorem diffOp_apply (h : TendstoSmoothly IX u v) {r : ℕ} {B : (X → V) → X → V'}
    (hB : IsDiffOpOfOrder IX r B) : TendstoSmoothly IX (fun j => B (u j)) (B v) :=
  ⟨fun j => hB.contMDiff_apply _ (h.1 j), hB.contMDiff_apply _ h.2.1,
    fun _ _ hL C hC => h.2.2 _ _ (hL.comp hB) C hC⟩

/-- Sums. -/
theorem add (hu : TendstoSmoothly IX u v) (hw : TendstoSmoothly IX w z) :
    TendstoSmoothly IX (fun j x => u j x + w j x) fun x => v x + z x := by
  refine ⟨fun j => (hu.1 j).add (hw.1 j), hu.2.1.add hw.2.1, fun r L hL C hC => ?_⟩
  have h : ∀ j, L (fun x => u j x + w j x) = L (u j) + L (w j) :=
    fun j => hL.map_add _ _ (hu.1 j) (hw.1 j)
  rw [funext h, show L (fun x => v x + z x) = L v + L z from hL.map_add _ _ hu.2.1 hw.2.1]
  exact (hu.2.2 r L hL C hC).add (hw.2.2 r L hL C hC)

/-- The linear forms on the values converge uniformly on compact sets. -/
theorem tendstoUniformlyOn_clm_apply (h : TendstoSmoothly IX u v) (φ : V →L[ℝ] ℝ) {C : Set X}
    (hC : IsCompact C) :
    TendstoUniformlyOn (fun j x => φ (u j x)) (fun x => φ (v x)) atTop C :=
  h.2.2 0 _ (isDiffOpOfOrder_clm φ) C hC

/-- Evaluation at a point. -/
theorem tendsto_clm_apply (h : TendstoSmoothly IX u v) (φ : V →L[ℝ] ℝ) (x : X) :
    Tendsto (fun j => φ (u j x)) atTop (𝓝 (φ (v x))) :=
  (h.tendstoUniformlyOn_clm_apply φ isCompact_singleton).tendsto_at (mem_singleton x)

end TendstoSmoothly

/-- A constant sequence converges smoothly. -/
theorem tendstoSmoothly_const {v : X → V} (hv : ContMDiff IX 𝓘(ℝ, V) ∞ v) :
    TendstoSmoothly IX (fun _ => v) v :=
  ⟨fun _ => hv, hv, fun _ L _ _ _ => Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
    Eventually.of_forall fun _ x _ => by rw [dist_self]; exact hε⟩

/-- Convergent numbers give smoothly convergent constant functions. -/
theorem tendstoSmoothly_of_tendsto {c : ℕ → ℝ} {c₀ : ℝ} (h : Tendsto c atTop (𝓝 c₀)) :
    TendstoSmoothly IX (fun j (_ : X) => c j) fun _ => c₀ := by
  refine ⟨fun _ => contMDiff_const, contMDiff_const, fun r L hL C hC => ?_⟩
  have hL1 : ContMDiff IX 𝓘(ℝ, ℝ) ∞ fun _ : X => (1 : ℝ) := contMDiff_const
  obtain ⟨B, hB⟩ :=
    hC.exists_bound_of_continuousOn (hL.contMDiff_apply _ hL1).continuous.continuousOn
  have e : ∀ a : ℝ, L (fun _ => a) = a • L fun _ => 1 := fun a => by
    rw [← hL.map_smul a _ hL1]
    exact congrArg L (funext fun _ => by simp)
  rw [show (fun j => L fun _ => c j) = fun j => c j • L fun _ => 1 from funext fun j => e (c j),
    e c₀]
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.1 h (ε / (|B| + 1)) (by positivity)] with j hj x hx
  rw [Real.dist_eq] at hj ⊢
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_mul, abs_mul, abs_sub_comm]
  calc |c j - c₀| * |L (fun _ => (1 : ℝ)) x| ≤ |c j - c₀| * (|B| + 1) :=
        mul_le_mul_of_nonneg_left (((hB x hx).trans (le_abs_self B)).trans (by linarith))
          (abs_nonneg _)
    _ < ε := by rwa [← lt_div_iff₀ (by positivity)]

/-- Arrays converge smoothly when their components do. -/
theorem tendstoSmoothly_pi {ι : Type*} [Fintype ι] {u : ℕ → X → ι → ℝ} {v : X → ι → ℝ}
    (h : ∀ c, TendstoSmoothly IX (fun j x => u j x c) fun x => v x c) :
    TendstoSmoothly IX u v := by
  classical
  have hu : ∀ j, ContMDiff IX 𝓘(ℝ, ι → ℝ) ∞ (u j) :=
    fun j => contMDiff_pi_space.2 fun c => (h c).1 j
  have hv : ContMDiff IX 𝓘(ℝ, ι → ℝ) ∞ v := contMDiff_pi_space.2 fun c => (h c).2.1
  refine ⟨hu, hv, fun r L hL C hC => ?_⟩
  let R : ι → ℝ →L[ℝ] ι → ℝ := fun c => ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) c
  have hsum : ∀ w : X → ι → ℝ, ContMDiff IX 𝓘(ℝ, ι → ℝ) ∞ w →
      L w = ∑ c, L fun x => R c (w x c) := fun w hw => by
    rw [← hL.map_sum Finset.univ (f := fun c x => R c (w x c)) fun c _ =>
      (R c).contDiff.contMDiff.comp (contMDiff_pi_space.1 hw c)]
    congr 1
    funext x c'
    simp [R, Finset.sum_apply, Pi.single_apply]
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [eventually_all.2 fun c => Metric.tendstoUniformlyOn_iff.1
    ((h c).2.2 r _ (hL.comp (isDiffOpOfOrder_clm (R c))) C hC) (ε / (Fintype.card ι + 1)) (by positivity)]
    with j hj x hx
  rw [hsum v hv, hsum (u j) (hu j), Finset.sum_apply, Finset.sum_apply, Real.dist_eq,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum fun c _ =>
    (show |_| ≤ ε / (Fintype.card ι + 1) from (hj c x hx).le)).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc',
    div_lt_iff₀ (by positivity)]
  nlinarith

variable [FiniteDimensional ℝ EX] [T2Space X] [IsManifold IX ∞ X]

/-- **Substitution of a smooth map.** -/
theorem TendstoSmoothly.comp {ι : Type*} [Fintype ι] {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [FiniteDimensional ℝ A] {EY : Type*} [NormedAddCommGroup EY]
    [NormedSpace ℝ EY] {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
    (hcoord : ∀ y₀ : Y, ∃ (e : Y → A) (g : A → Y) (χ : Y → ℝ), ContMDiff IY 𝓘(ℝ, A) ∞ e ∧
      ContMDiff 𝓘(ℝ, A) IY ∞ g ∧ ContMDiff IY 𝓘(ℝ, ℝ) ∞ χ ∧ χ =ᶠ[𝓝 y₀] 1 ∧
      ∀ y, χ y ≠ 0 → g (e y) = y)
    [IX.Boundaryless] {u : ℕ → Y → ι → ℝ} {v : Y → ι → ℝ} (h : TendstoSmoothly IY u v)
    {Φ : X → Y} (hΦ : ContMDiff IX IY ∞ Φ) :
    TendstoSmoothly IX (fun j x => u j (Φ x)) fun x => v (Φ x) :=
  tendstoSmoothly_pi fun c => tendstoSmoothly_of_tendstoJets
    (fun j => (contMDiff_pi_space.1 (h.1 j) c).comp hΦ)
    ((contMDiff_pi_space.1 h.2.1 c).comp hΦ)
    fun _ _ hρ => h.tendstoJets_comp hcoord
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c) (hΦ.comp hρ)

end BVTheory
