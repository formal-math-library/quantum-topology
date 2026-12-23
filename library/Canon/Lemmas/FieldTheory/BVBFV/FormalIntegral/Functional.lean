/-
Wick contractions and changes of frame for functions with values in an algebra of functions of `ħ`.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.BVPushforward
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear operations on functions with values in an algebra over the complex numbers

Substitutions and Wick contractions are linear in the function.  So what is known of them for
complex functions holds for functions with values in any commutative algebra over the complex
numbers, because complex linear forms separate the points of such an algebra.

## Main results

* `comp_comap`, `comp_wickContraction`: linear forms pass substitutions and contractions.
* `wickContraction_iterate_comap`: contractions in new coordinates of the lines.
* `comap_lineChange_fibreInclusion`: the restriction to another frame.
-/

open Module Matrix
open BVBFV

noncomputable section

namespace Supplements.FibreIntegral

variable {K : Type*} [CommRing K] [Algebra ℂ K] {W W' : GradedSpace.{0}}

/-- Complex linear forms separate points. -/
theorem eq_of_forall_dual {x y : K} (h : ∀ φ : K →ₗ[ℂ] ℂ, φ x = φ y) : x = y :=
  sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => by
    rw [map_sub, h, sub_self]

/-- A complex linear form is linear over the real numbers. -/
theorem map_real_smul (φ : K →ₗ[ℂ] ℂ) (c : ℝ) (x : K) : φ (c • x) = c • φ x :=
  (φ.restrictScalars ℝ).map_smul c x

/-- A complex linear form passes Koszul signs. -/
theorem map_koszulSign_mul (φ : K →ₗ[ℂ] ℂ) (a b : ℤ) (x : K) :
    φ (koszulSign K a b * x) = koszulSign ℂ a b * φ x := by
  rcases Int.units_eq_one_or (a * b).negOnePow with h | h <;> simp [koszulSign, h]

/-- A complex linear form turns a formal function into one with complex values. -/
theorem comp_mem (φ : K →ₗ[ℂ] ℂ) {F : List W.Point → K} (hF : F ∈ formalFunctions W K) :
    φ ∘ F ∈ formalFunctions W ℂ :=
  ⟨fun pre post i v v' => by simp only [Function.comp_apply, hF.1, map_add],
    fun pre post i c v => by simp only [Function.comp_apply, hF.2.1, map_real_smul],
    fun pre post x y => by
      rw [Function.comp_apply, hF.2.2, map_koszulSign_mul, Function.comp_apply]⟩

/-- A complex linear form passes a substitution. -/
theorem comp_comap (φ : K →ₗ[ℂ] ℂ) (M : GradedMap W' W 0) (F : List W.Point → K) :
    φ ∘ comap M F = comap M (φ ∘ F) :=
  funext fun l => by
    rw [Function.comp_apply, comap, comap, map_list_sum, List.map_map]

variable {m m' : ℕ} {deg : Fin m → ℤ} {deg' : Fin m' → ℤ}

/-- A complex linear form passes a contraction. -/
theorem comp_wickContraction (φ : K →ₗ[ℂ] ℂ) (q : Matrix (Fin m) (Fin m) ℝ)
    (g : List (W.prod (lineSpace deg)).Point → K) :
    φ ∘ wickContraction deg q W g = contraction deg q W (φ ∘ g) :=
  funext fun l => by
    simp only [Function.comp_apply, wickContraction, contraction, map_sum, map_real_smul,
      Complex.real_smul]

/-- A complex linear form passes all contractions. -/
theorem comp_iterate_wickContraction (φ : K →ₗ[ℂ] ℂ) (q : Matrix (Fin m) (Fin m) ℝ)
    (g : List (W.prod (lineSpace deg)).Point → K) (k : ℕ) :
    φ ∘ (wickContraction deg q W)^[k] g = (contraction deg q W)^[k] (φ ∘ g) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, comp_wickContraction,
      Function.iterate_succ_apply]

/-- **All contractions in new coordinates**, with a scalar. -/
theorem wickContraction_iterate_comap {A : Matrix (Fin m) (Fin m') ℝ}
    {q : Matrix (Fin m) (Fin m) ℝ} {q' : Matrix (Fin m') (Fin m') ℝ}
    (hA : ∀ t r, A t r ≠ 0 → deg t = deg' r) (hq : A * q'⁻¹ * Aᵀ = q⁻¹) (c : ℝ)
    {f : List (W.prod (lineSpace deg)).Point → K}
    (hf : f ∈ formalFunctions (W.prod (lineSpace deg)) K) (k : ℕ) :
    (wickContraction deg' q' W)^[k] (c • comap (lineChange W deg deg' A) f) =
      c • comap (lineChange W deg deg' A) ((wickContraction deg q W)^[k] f) := by
  funext l
  refine eq_of_forall_dual fun φ => ?_
  have h (F : List (W.prod (lineSpace deg')).Point → K) : φ ∘ (c • F) = (c : ℂ) • φ ∘ F :=
    funext fun l => (map_real_smul φ c _).trans (Complex.coe_smul c _).symm
  have h1 := congrFun (comp_iterate_wickContraction φ q'
    (c • comap (lineChange W deg deg' A) f) k) l
  rw [h, comp_comap, contraction_iterate_comap hA hq _ (comp_mem φ hf),
    ← comp_iterate_wickContraction, ← comp_comap, ← h] at h1
  exact h1

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)}
  {u u' : GradedBasis V₀} {e f : Fin m → Σ g, V g} {e' f' : Fin m' → Σ g, V g}
  {v v' : GradedBasis V}

/-- **The restriction to another frame.** -/
theorem comap_lineChange_fibreInclusion (h : IsAdapted b Φ L u e f v)
    (h' : IsAdapted b Φ L u' e' f' v') (hdeg : ∀ g h, g + h ≠ -1 → b g h = 0)
    {F : List ((GradedSpace.ofDegrees V).prod B).Point → K}
    (hF : F ∈ formalFunctions ((GradedSpace.ofDegrees V).prod B) K) :
    comap (lineChange _ (fun r => (e r).1) (fun r => (e' r).1)
        (Matrix.of fun t r => b (e' r).1 (f t).1 (e' r).2 (f t).2))
        (comap (fibreInclusion (B := B) Φ e) F) =
      comap (fibreInclusion (B := B) Φ e') F := by
  funext l
  refine eq_of_forall_dual fun φ => ?_
  have h1 := congrFun (BVBFV.comap_lineChange_fibreInclusion h h' hdeg (comp_mem φ hF)) l
  rw [← comp_comap, ← comp_comap, ← comp_comap] at h1
  exact h1

end Supplements.FibreIntegral
