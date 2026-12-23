/-
Series of simple operators on oscillating composite fields.
-/
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm
import Canon.Lemmas.Manifold.DifferentialOperator.FiniteVolume
import Canon.Lemmas.Manifold.HodgeDecomposition.TopDensity
import Canon.Lemmas.FieldTheoryResults.BVBFV.BoundedAnalytic
import Canon.FieldTheoryResults.BVBFV.BoundedOrder
import Canon.FieldTheoryResults.BVBFV.SimpleOperator

/-!
# Simple operators on oscillating fields

Composite fields with the form `sin (s h) ^ a cos (s h) ^ b β` oscillate with the parameter `s`.
Simple operators, and series of them, map families of functionals whose values on such fields are
bounded and analytic in `s` to such families.

## Main definitions

* `FieldTheoryResults.BVBFV.IsWave`: families of forms that oscillate.
* `FieldTheoryResults.BVBFV.IsAnalyticFamily`: families of functionals with bounded analytic values on them.

## Main results

* `FieldTheoryResults.BVBFV.IsAnalyticFamily.simpleOperator`: simple operators preserve such families.
* `FieldTheoryResults.BVBFV.IsAnalyticFamily.series`: **series of simple operators** preserve them.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Manifold Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

section Values

/-- The Laurent series in `ħ` depending on a parameter whose coefficients are bounded and
analytic. -/
def analyticSeries : Submodule (LaurentSeries ℂ) (ℝ → LaurentSeries ℂ) where
  carrier := {x | ∀ e, (fun s => (x s).coeff e) ∈ boundedAnalytic}
  add_mem' hx hy e := Subalgebra.add_mem _ (hx e) (hy e)
  zero_mem' _ := Subalgebra.zero_mem _
  smul_mem' c x hx e := by
    have h : ∀ s, {i | c.coeff i * (x s).coeff (e - i) ≠ 0}.Finite ∧
        (c * x s).coeff e = ∑ᶠ i, c.coeff i * (x s).coeff (e - i) := fun s => by
      have hs : {i | c.coeff i * (x s).coeff (e - i) ≠ 0} ⊆
          Finset.Icc c.order (e - (x s).order) := fun i hi => by
        refine Finset.mem_coe.2 (Finset.mem_Icc.2
          ⟨not_lt.1 fun h => hi ?_, not_lt.1 fun h => hi ?_⟩)
        · exact mul_eq_zero_of_left (HahnSeries.coeff_eq_zero_of_lt_order h) _
        · exact mul_eq_zero_of_right _ (HahnSeries.coeff_eq_zero_of_lt_order (by linarith))
      exact ⟨(Finset.finite_toSet _).subset hs, (coeff_mul_eq_sum_Icc
        (fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi)
        (fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi) e).trans
          (finsum_eq_sum_of_support_subset _ hs).symm⟩
    refine (congrArg (· ∈ boundedAnalytic) (funext fun s => (h s).2)).mpr
      (finsum_mem_boundedAnalytic (fun i => ?_) fun s => (h s).1)
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (c.coeff i)) (hx (e - i))

/-- Sums of two. -/
theorem analyticSeries_add {x y : ℝ → LaurentSeries ℂ} (hx : x ∈ analyticSeries)
    (hy : y ∈ analyticSeries) : (fun s => x s + y s) ∈ analyticSeries :=
  Submodule.add_mem _ hx hy

/-- Multiples by bounded analytic functions. -/
theorem analyticSeries_smul {g : ℝ → ℂ} (hg : g ∈ boundedAnalytic) {x : ℝ → LaurentSeries ℂ}
    (hx : x ∈ analyticSeries) : (fun s => g s • x s) ∈ analyticSeries := fun e =>
  Subalgebra.mul_mem _ hg (hx e)

end Values

section Waves

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] (h : C(N, ℝ))

/-- The family of forms is a fixed smooth form times `sin (s h) ^ a cos (s h) ^ b`. -/
def IsWave {q : ℕ} (α : ℝ → (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∃ (a b : ℕ) (β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ), IsSmoothForm (𝓡 n) β ∧
    ∀ s, α s = fun y => wave h a b s y • β y

variable {h}

/-- Products of waves are waves. -/
theorem IsWave.wedge {p q : ℕ} {α : ℝ → (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
    {β : ℝ → (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hα : IsWave h α) (hβ : IsWave h β) :
    IsWave h fun s => wedgeForms (α s) (β s) := by
  obtain ⟨a, b, α', hα', hα⟩ := hα
  obtain ⟨c, d, β', hβ', hβ⟩ := hβ
  refine ⟨a + c, b + d, wedgeForms α' β', WedgeAlgebra.isSmoothForm_wedgeForms hα' hβ',
    fun s => funext fun y => ?_⟩
  simp only [hα, hβ]
  refine (WedgeAlgebra.wedgeAt_smul_left _ _ _).trans
    ((congrArg _ (WedgeAlgebra.wedgeAt_smul_right _ _ _)).trans ?_)
  rw [smul_smul]
  refine congrArg₂ (· • ·) ?_ rfl
  simp only [wave, ContinuousMap.coe_mk]
  ring

omit [IsManifold (𝓡 n) ∞ N] in
/-- A product of powers of sine and cosine of a smooth function is smooth. -/
theorem contMDiff_wave (hh : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ h) (a b : ℕ) (s : ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (wave h a b s) := by
  have hf : ContDiff ℝ ∞ fun t : ℝ => Real.sin (s * t) ^ a * Real.cos (s * t) ^ b := by fun_prop
  exact hf.contMDiff.comp hh

/-- **The integral of a wave** is bounded and analytic. -/
theorem IsWave.integral_mem [T2Space N] [CompactSpace N] (hn : n ≠ 0)
    (hh : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ h) (o : Manifold.Orientation (𝓡 n) N) {q : ℕ}
    {α : ℝ → (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hα : IsWave h α) :
    (fun s => ((Manifold.integral (𝓡 n) o (α s) : ℝ) : ℂ)) ∈ boundedAnalytic := by
  by_cases hq : q = n
  swap
  · have h0 : ∀ s, Manifold.integral (𝓡 n) o (α s) = 0 := fun s =>
      dif_neg (by rwa [finrank_euclideanSpace_fin])
    simp only [h0, Complex.ofReal_zero]
    exact Subalgebra.zero_mem _
  subst hq
  have : NeZero q := ⟨hn⟩
  borelize N
  obtain ⟨g⟩ := FloerAnalysis.exists_riemannianMetric (E := EuclideanSpace ℝ (Fin q)) (M := N)
  have := Riemannian.volumeMeasure_isFiniteMeasure g
  obtain ⟨a, b, β, hβ, hα⟩ := hα
  have hi : ∀ s, Manifold.integral (𝓡 q) o (α s) =
      ∫ x, wave h a b s x * topDensity g o β x ∂Riemannian.volumeMeasure g := fun s => by
    rw [hα, integral_eq_integral_topDensity (hβ.fun_smul (contMDiff_wave hh a b s))]
    rfl
  simp only [hi]
  exact integral_wave_mem_boundedAnalytic h _ ⟨_, continuous_topDensity hβ⟩ a b

end Waves

section Fields

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

variable (ι aPart) in
/-- A composite field whose form is a wave. -/
abbrev WaveField (h : C(N, ℝ)) : Type :=
  Σ c : Bool × {I : List ι // I ≠ []} × ℕ,
    {α : ℝ → sideForms n N (bif c.1 then aPart else aPartᶜ) c.2.2 // IsWave h fun s => (α s).1}

variable {h : C(N, ℝ)}

variable (ρ deg) in
/-- The composite field at a value of the parameter. -/
def WaveField.point (s : ℝ) (x : WaveField (n := n) ι aPart h) :
    (compositeSpace n N ι ρ aPart deg).Point :=
  ⟨Sum.inr x.1, x.2.1 s⟩

/-- The family `G` of functionals is **analytic** if its values on waves are. -/
def IsAnalyticFamily (h : C(N, ℝ))
    (G : ℝ → List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) : Prop :=
  ∀ L : List (WaveField (n := n) ι aPart h),
    (fun s => G s (L.map (WaveField.point ρ deg s))) ∈ analyticSeries

/-- The divisions of a list of waves do not depend on the parameter. -/
theorem exists_splits_eq (L : List (WaveField (n := n) ι aPart h)) :
    ∃ D : List (List (WaveField (n := n) ι aPart h) × List (WaveField (n := n) ι aPart h) ×
      LaurentSeries ℂ), ∀ s, splits (LaurentSeries ℂ) (L.map (WaveField.point ρ deg s)) =
        D.map fun d => (d.1.map (WaveField.point ρ deg s), d.2.1.map (WaveField.point ρ deg s),
          d.2.2) := by
  induction L with
  | nil => exact ⟨[([], [], 1)], fun s => rfl⟩
  | cons x L ih =>
    obtain ⟨D, hD⟩ := ih
    refine ⟨D.flatMap fun d => [(x :: d.1, d.2.1, d.2.2), (d.1, x :: d.2.1,
      koszulSign (LaurentSeries ℂ) ((compositeSpace n N ι ρ aPart deg).degree (Sum.inr x.1))
        ((compositeSpace n N ι ρ aPart deg).listDegree (d.1.map (WaveField.point ρ deg 0))) *
          d.2.2)], fun s => ?_⟩
    have hdeg : ∀ S : List (WaveField (n := n) ι aPart h),
        (compositeSpace n N ι ρ aPart deg).listDegree (S.map (WaveField.point ρ deg s)) =
          (compositeSpace n N ι ρ aPart deg).listDegree (S.map (WaveField.point ρ deg 0)) :=
      fun S => by simp [GradedSpace.listDegree, Function.comp_def, WaveField.point]
    simp only [List.map_cons, splits, hD, List.flatMap_map, List.map_flatMap, List.map_nil, hdeg]
    rfl

/-- Products of a wave with fields that are waves are waves. -/
theorem exists_foldl_eq {inA : Bool} (S : List (WaveField (n := n) ι aPart h)) (c : LaurentSeries ℂ)
    {k : ℕ} {α : ℝ → sideForms n N (bif inA then aPart else aPartᶜ) k}
    (hα : IsWave h fun s => (α s).1) :
    ∃ (c' : LaurentSeries ℂ) (k' : ℕ)
      (α' : ℝ → sideForms n N (bif inA then aPart else aPartᶜ) k'), IsWave h (fun s => (α' s).1) ∧
      ∀ s, (S.map (WaveField.point ρ deg s)).foldl timesField (c, ⟨k, α s⟩) = (c', ⟨k', α' s⟩) := by
  induction S generalizing c k α with
  | nil => exact ⟨c, k, α, hα, fun s => rfl⟩
  | cons x S ih =>
    exact ih (c * koszulSign _ k (compositeDegree n x.1.1 x.1.2.1.1.length - x.1.2.2))
      (α := fun s => ⟨_, wedgeForms_mem_sideForms (α s) (x.2.1 s).2.1⟩) (hα.wedge x.2.2)

variable [T2Space N] [CompactSpace N]

/-- The value of an analytic family at a wave in the first place. -/
theorem valueAtField_mem (hn : n ≠ 0) (hh : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ h)
    (oN : Manifold.Orientation (𝓡 n) N)
    {G : ℝ → List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hG : IsAnalyticFamily h G) (inA : Bool) (J : List ι) (c : LaurentSeries ℂ) {k : ℕ}
    {α : ℝ → sideForms n N (bif inA then aPart else aPartᶜ) k} (hα : IsWave h fun s => (α s).1)
    (L : List (WaveField (n := n) ι aPart h)) :
    (fun s => valueAtField oN inA J (c, ⟨k, α s⟩) (G s) (L.map (WaveField.point ρ deg s))) ∈
      analyticSeries := by
  by_cases hJ : J = []
  · simp only [valueAtField, dif_pos hJ, dif_neg hn]
    exact Submodule.smul_mem _ c (analyticSeries_smul (hα.integral_mem hn hh oN) (hG L))
  · simp only [valueAtField, dif_neg hJ]
    exact Submodule.smul_mem _ c (hG (⟨(inA, ⟨J, hJ⟩, k), α, hα⟩ :: L))

/-- Sums over a list. -/
theorem sum_mem_analyticSeries {α : Type*} {f : α → ℝ → LaurentSeries ℂ} (D : List α)
    (hf : ∀ d, f d ∈ analyticSeries) : (fun s => (D.map fun d => f d s).sum) ∈ analyticSeries := by
  induction D with
  | nil => exact Submodule.zero_mem _
  | cons d D ih => exact Submodule.add_mem _ (hf d) ih

/-- **Simple operators preserve analytic families.** -/
theorem IsAnalyticFamily.simpleOperator (hn : n ≠ 0) (hh : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ h)
    (oN : Manifold.Orientation (𝓡 n) N)
    {G : ℝ → List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hG : IsAnalyticFamily h G) (inA : Bool) (J : List ι)
    (M : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ)) :
    IsAnalyticFamily h fun s => FieldTheoryResults.BVBFV.simpleOperator oN inA J M (G s) := by
  intro L
  obtain ⟨D, hD⟩ := exists_splits_eq (ρ := ρ) (deg := deg) L
  simp only [FieldTheoryResults.BVBFV.simpleOperator, hD, List.map_map]
  refine sum_mem_analyticSeries D fun d => Submodule.smul_mem _ d.2.2 ?_
  have hv : ∀ (K : List ι) (c : LaurentSeries ℂ)
      (β : SideForm n N (bif inA then aPart else aPartᶜ)),
      (fun s => valueAtField oN inA K ((d.1.map (WaveField.point ρ deg s)).foldl timesField (c, β))
        (G s) (d.2.1.map (WaveField.point ρ deg s))) ∈ analyticSeries := fun K c β => by
    obtain ⟨c', k', α', hα', h'⟩ := exists_foldl_eq (ρ := ρ) (deg := deg) d.1 c (α := fun _ => β.2)
      ⟨0, 0, β.2.1, β.2.2.1, fun s => by simp [wave]⟩
    simp only [fun s => h' s]
    exact valueAtField_mem hn hh oN hG inA K c' hα' d.2.1
  have hw : ∀ s, (d.1.map (WaveField.point ρ deg s)).map fieldWord = d.1.map fun x => x.1.2.1.1 :=
    fun s => by simp [WaveField.point, fieldWord, Function.comp_def]
  have hp : ∀ s, (∀ x ∈ d.1.map (WaveField.point ρ deg s), ∃ c, x.1 = Sum.inr c ∧ c.1 = inA) ↔
      ∀ x ∈ d.1, x.1.1 = inA := fun s => List.forall_mem_map.trans <| forall₂_congr fun x _ =>
    ⟨fun ⟨c, hc, h⟩ => Sum.inr.inj hc ▸ h, fun h => ⟨x.1, rfl, h⟩⟩
  have hm : (fun s => multipliedValue oN inA J M (G s) (d.1.map (WaveField.point ρ deg s))
      (d.2.1.map (WaveField.point ρ deg s))) ∈ analyticSeries := by
    simp only [multipliedValue, hw]
    have h1 := hv J 1 (M (d.1.map fun x => x.1.2.1.1))
    refine analyticSeries_add h1 ?_
    by_cases hJ : J = []
    · simp only [if_pos hJ]
      exact sum_mem_analyticSeries (lettersOut (LaurentSeries ℂ) n inA (d.1.map fun x => x.1.2.1.1))
        fun d' => hv d'.2.1 d'.2.2 (M d'.1)
    · simp only [if_neg hJ]
      exact Submodule.zero_mem _
  by_cases h : ∀ x ∈ d.1, x.1.1 = inA
  · exact (congrArg (· ∈ analyticSeries) (funext fun s => if_pos ((hp s).2 h))).mpr hm
  · exact (congrArg (· ∈ analyticSeries) (funext fun s => if_neg (mt (hp s).1 h))).mpr
      (Submodule.zero_mem _)

/-- **Series of simple operators preserve analytic families.** -/
theorem IsAnalyticFamily.series (hn : n ≠ 0) (hh : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ h)
    (oN : Manifold.Orientation (𝓡 n) N)
    {G G' : ℝ → List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hG : IsAnalyticFamily h G) {α : Type*} (z : α → LaurentSeries ℂ) (inA : α → Bool)
    (J : α → List ι) (M : (a : α) → List (List ι) → SideForm n N (bif inA a then aPart else aPartᶜ))
    (hG' : ∀ s l (e : ℤ),
      let c := fun a => (z a * FieldTheoryResults.BVBFV.simpleOperator oN (inA a) (J a) (M a) (G s) l).coeff e
      {a | c a ≠ 0}.Finite ∧ (G' s l).coeff e = ∑ᶠ a, c a) :
    IsAnalyticFamily h G' := fun L e =>
  (congrArg (· ∈ boundedAnalytic) (funext fun s => (hG' s _ e).2)).mpr
    (finsum_mem_boundedAnalytic (fun a => Submodule.smul_mem _ (z a)
      (hG.simpleOperator hn hh oN (inA a) (J a) (M a) L) e) fun s => (hG' s _ e).1)

end Fields

end FieldTheoryResults.BVBFV

end
