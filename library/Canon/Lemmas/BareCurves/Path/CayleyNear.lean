/-
Cayley's path between near almost complex structures.
-/
import Canon.Lemmas.BareCurves.Linear.EndoFields

/-!
# Cayley's path between near structures

Cayley's path leads from a tamed complex structure to all complex structures near it, through tamed
ones, also if no form is compatible with both of them.

## Main results

* `BareCurves.cayleyPath_apply_apply`: the path runs through complex structures.
* `BareCurves.cayleyPath_one_of_isUnit`: its end.
* `BareCurves.exists_forall_isWithin_pos`, `BareCurves.eventually_forall_pos`: near tamed structures
  all endomorphisms are tamed.
-/

open Bundle Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : E →L[ℝ] E} {t : ℝ}

/-- Cayley's path from a structure to itself is constant. -/
theorem cayleyPath_self (A : E →L[ℝ] E) (t : ℝ) : cayleyPath A A t = A := by
  simp [cayleyPath]

/-- Cayley's path runs through complex structures where it is defined. -/
theorem cayleyPath_apply_apply (hA : ∀ v, A (A v) = -v)
    (h : IsUnit (1 - t • (Ring.inverse (A + B) * (B - A)))) (v : E) :
    cayleyPath A B t (cayleyPath A B t v) = -v := by
  obtain ⟨M, hM⟩ := h
  have hA' : A * A = -1 := ContinuousLinearMap.ext hA
  have h1 : cayleyPath A B t * cayleyPath A B t = -1 := by
    rw [cayleyPath, ← hM, Ring.inverse_unit]
    calc _ = (M : E →L[ℝ] E) * (A * (↑M⁻¹ * ↑M) * A) * ↑M⁻¹ := by simp only [mul_assoc]
      _ = -1 := by rw [Units.inv_mul, mul_one, hA', mul_neg_one, neg_mul, Units.mul_inv]
  exact congrArg (· v) h1

/-- Cayley's path ends at `B` if it is defined. -/
theorem cayleyPath_one_of_isUnit (hA : ∀ v, A (A v) = -v) (hB : ∀ v, B (B v) = -v)
    (hu : IsUnit (A + B)) (h : IsUnit (1 - (1 : ℝ) • (Ring.inverse (A + B) * (B - A)))) :
    cayleyPath A B 1 = B := by
  have hA' : A * A = -1 := ContinuousLinearMap.ext hA
  have hB' : B * B = -1 := ContinuousLinearMap.ext hB
  obtain ⟨P, hP⟩ := hu
  obtain ⟨M, hM⟩ := h
  rw [cayleyPath, ← hM, Ring.inverse_unit, Units.mul_inv_eq_iff_eq_mul, hM, one_smul, ← hP,
    Ring.inverse_unit]
  have h1 : (P : E →L[ℝ] E) * B = A * P := by
    rw [hP, add_mul, mul_add, hA', hB', add_comm]
  have h2 : (P : E →L[ℝ] E) * ((1 - ↑P⁻¹ * (B - A)) * A) = A * A + B * B := by
    rw [← mul_assoc, mul_sub, mul_one, Units.mul_inv_cancel_left, hP, hB', ← hA']
    noncomm_ring
  have h3 : (P : E →L[ℝ] E) * (B * (1 - ↑P⁻¹ * (B - A))) = A * A + B * B := by
    rw [← mul_assoc, h1, mul_assoc, mul_sub, mul_one, Units.mul_inv_cancel_left, hP, hB', ← hA']
    noncomm_ring
  exact P.isUnit.mul_left_cancel (h2.trans h3.symm)

/-- A sum of tamed endomorphisms is invertible. -/
theorem isUnit_add_of_pos [FiniteDimensional ℝ E] {f : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hA : ∀ v, v ≠ 0 → 0 < f ![v, A v]) (hB : ∀ v, v ≠ 0 → 0 < f ![v, B v]) : IsUnit (A + B) := by
  have := FiniteDimensional.complete ℝ E
  have hi : Function.Injective ((A + B : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => by_contra fun hw0 => ?_
    have h1 : f ![w, A w + B w] = 0 := by
      rw [show A w + B w = 0 from hw]
      exact f.map_coord_zero (m := ![w, 0]) 1 rfl
    rw [apply_two_add] at h1
    linarith [hA w hw0, hB w hw0]
  exact ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hi, LinearMap.surjective_of_injective hi⟩

/-- Cayley's path is defined where it is tamed. -/
theorem isUnit_of_cayleyPath_pos {f : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ v, v ≠ 0 → 0 < f ![v, cayleyPath A B t v]) :
    IsUnit (1 - t • (Ring.inverse (A + B) * (B - A))) := by
  by_contra h1
  have h2 : cayleyPath A B t = 0 := by rw [cayleyPath, Ring.inverse_non_unit _ h1, mul_zero]
  have : Subsingleton E := subsingleton_of_forall_eq 0 fun v => by_contra fun hv => by
    have h3 := h v hv
    rw [h2] at h3
    exact h3.ne' (f.map_coord_zero (m := ![v, 0]) 1 rfl)
  exact h1 (isUnit_of_subsingleton _)

end Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **Taming is an open condition.** -/
theorem eventually_forall_pos {Q : Type*} [TopologicalSpace Q] {σ : SymplecticForm 𝓘(ℝ, E) X}
    {L : Q → EndoField E X} {q₀ : Q} {x₀ : X}
    (hL : ContinuousAt (fun q : Q × X => TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
      (L q.1 q.2)) (q₀, x₀)) (h : ∀ v, v ≠ 0 → 0 < σ.toFun x₀ ![v, L q₀ x₀ v]) :
    ∀ᶠ q : Q × X in 𝓝 (q₀, x₀), ∀ v, v ≠ 0 → 0 < σ.toFun q.2 ![v, L q.1 q.2 v] := by
  obtain ⟨S, _, A, T, hS, -, hA, hT, hnear⟩ := exists_tangentCoordinates (V := ℝ) (w := fun _ => 0)
    σ hL contMDiff_const
  obtain ⟨c, hc, _, -, hcu⟩ := exists_eventually_mul_sq_le (Y := Q × X) (f := fun q => S q.2)
    (hS.comp continuousAt_snd) hA fun u hu => by
      obtain ⟨h1, -, h3⟩ := hnear.self_of_nhds u (L q₀ x₀ u)
      have h4 : ∀ v, v = u → 0 < S x₀ ![v, A (q₀, x₀) v] → 0 < S x₀ ![u, A (q₀, x₀) u] := by
        rintro _ rfl h
        exact h
      exact h4 _ (hT u) ((h u hu).trans_eq (h1.trans (by rw [h3])))
  filter_upwards [hcu, continuousAt_snd.eventually hnear] with q hq hx v hv
  obtain ⟨h1, -, h3⟩ := hx v (L q.1 q.2 v)
  rw [h1, h3]
  refine lt_of_lt_of_le ?_ (hq _).1
  have h4 : T q.2 v ≠ 0 := fun h0 => hv (σ.nondegenerate _ v fun w => by
    rw [(hx v w).1, h0]
    exact (S q.2).map_coord_zero 0 rfl)
  positivity

variable {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- On compact sets the endomorphisms near a tamed structure are tamed. -/
theorem exists_forall_isWithin_pos (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {K : Set X}
    (hK : IsCompact K) : ∃ ε > 0, ε ≤ 1 / 2 ∧ ∀ x ∈ K,
      ∀ B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x, IsWithin σ J (4 * ε) x B (J x) →
        ∀ v, v ≠ 0 → 0 < σ.toFun x ![v, B v] := by
  obtain ⟨m, hm, hmK⟩ := exists_forall_abs_le (V := ℝ) (w := fun _ => 0) σ hJ hσ contMDiff_const hK
  refine ⟨min (1 / 2) (1 / (8 * (m + 1))), by positivity, min_le_left _ _, fun x hx B hB v hv => ?_⟩
  set ε := min (1 / 2 : ℝ) (1 / (8 * (m + 1)))
  have hε : 0 < ε := by positivity
  have hmε : m * (4 * ε) < 1 := by
    have h1 : ε * (8 * (m + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  have h1 := (abs_le.1 ((hmK x hx).1 v ((B - J x) v))).1
  have h2 : √(σ.toFun x ![(B - J x) v, J x ((B - J x) v)]) ≤ 4 * ε * √(σ.toFun x ![v, J x v]) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * ε), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hB v)
  have h3 : σ.toFun x ![v, B v] = σ.toFun x ![v, J x v] + σ.toFun x ![v, (B - J x) v] :=
    (congrArg (fun w : E => σ.toFun x ![v, w]) (add_sub_cancel (J x v) (B v)).symm).trans
      (apply_two_add (E := E) (σ.toFun x) v (J x v) ((B - J x) v))
  have h4 := hσ x v hv
  have h5 := Real.mul_self_sqrt h4.le
  have h6 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hm (Real.sqrt_nonneg (σ.toFun x ![v, J x v])))
  rw [h3]
  nlinarith

end BareCurves
