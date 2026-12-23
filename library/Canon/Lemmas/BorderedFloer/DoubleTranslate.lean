/-
A curve that runs twice along a period meets its translate by half of it.
-/
import Canon.BorderedFloer.DecoratedCurve
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Lemmas

/-!
# Curves that run twice meet themselves

A closed curve in the cylinder of circumference two that winds once meets its image under the
half turn: otherwise the sum of the two values on the square of parameters would have an odd
winding along the diagonal and the same winding along both sides.

## Main results

* `BorderedFloer.exists_meet_translate`: the curve meets an odd translate.
* `BorderedFloer.selfIntersections_nonempty_of_double`: so it has a self-intersection.
-/

open Set

noncomputable section

namespace BorderedFloer

/-- Continuous logarithms of the same function on a preconnected space differ by a constant. -/
private theorem sub_eq_sub_of_exp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, Complex.exp (f x) = Complex.exp (g x)) (x y : X) : f x - g x = f y - g y := by
  have hsub : IsPreconnected (range fun z => f z - g z) := isPreconnected_range (hf.sub hg)
  have hval : (range fun z => f z - g z) ⊆
      range fun n : ℤ => (n : ℂ) * (2 * Real.pi * Complex.I) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h z)
    exact ⟨n, by simp [hn]⟩
  exact ((countable_range _).mono hval).isTotallyDisconnected _ subset_rfl hsub
    (mem_range_self x) (mem_range_self y)

/-- A curve in the plane that moves by two along the first axis in a period meets a translate of
itself by an odd step along that axis. -/
theorem exists_meet_translate {γ : ℝ → ℝ × ℝ} (hc : Continuous γ)
    (h : ∀ t, γ (t + 1) = γ t + latticePoint (2, 0)) :
    ∃ (s t : ℝ) (k : ℤ), γ s = γ t + latticePoint (2 * k + 1, 0) := by
  by_contra hno
  push Not at hno
  let ζ : ℝ → ℂ := fun t => Real.pi * Complex.I * ((γ t).1 + (γ t).2 * Complex.I)
  have hζ : Continuous ζ := by fun_prop
  have hζ1 : ∀ t, ζ (t + 1) = ζ t + 2 * Real.pi * Complex.I := fun t => by
    simp [ζ, h, latticePoint]
    ring
  let G : ℝ × ℝ → ℂ := fun z => Complex.exp (ζ z.1) + Complex.exp (ζ z.2)
  have hG : Continuous G := by fun_prop
  have hG0 : ∀ z, G z ≠ 0 := fun z e => by
    have e' : Complex.exp (ζ z.1) = Complex.exp (ζ z.2 + Real.pi * Complex.I) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      exact eq_neg_of_add_eq_zero_left e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e'
    have hz : ((γ z.1).1 : ℂ) + (γ z.1).2 * Complex.I =
        (γ z.2).1 + (γ z.2).2 * Complex.I + (2 * n + 1) := by
      have h0 : (Real.pi : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero]
      refine mul_left_cancel₀ h0 ?_
      simp only [ζ] at hn
      rw [hn]
      ring
    refine hno z.1 z.2 n (Prod.ext ?_ ?_)
    · have := congrArg Complex.re hz
      simp at this
      simp [latticePoint, this]
    · have := congrArg Complex.im hz
      simp at this
      simp [latticePoint, this]
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨G, hG⟩ : C(ℝ × ℝ, ℂ)) (a₀ := (0, 0)) (e₀ := Complex.log (G (0, 0)))
    (Complex.exp_log (hG0 _)) fun z => hG0 z
  have hL' : ∀ z, Complex.exp (L z) = G z := fun z => congrFun hL z
  have hswap := sub_eq_sub_of_exp_eq (f := fun z : ℝ × ℝ => L z.swap) (g := L)
    (L.continuous.comp continuous_swap) L.continuous
    (fun z => by rw [hL', hL']; simp [G, add_comm])
  have hsym : ∀ z : ℝ × ℝ, L z.swap = L z := fun z =>
    sub_eq_zero.1 ((hswap z (0, 0)).trans (by simp))
  have hleft := sub_eq_sub_of_exp_eq (f := fun z : ℝ × ℝ => L (z.1 + 1, z.2)) (g := L)
    (L.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
    L.continuous (fun z => by
      rw [hL', hL']
      simp [G, hζ1, Complex.exp_add, Complex.exp_two_pi_mul_I])
  obtain ⟨a, ha⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (L ((1 : ℝ), (0 : ℝ))) = Complex.exp (L (0, 0)) by
      rw [hL', hL']
      have := hζ1 0
      rw [zero_add] at this
      simp [G, this, Complex.exp_add, Complex.exp_two_pi_mul_I])
  have hstep : ∀ z : ℝ × ℝ, L (z.1 + 1, z.2) = L z + a * (2 * Real.pi * Complex.I) := fun z => by
    have e := hleft z (0, 0)
    simp only [zero_add, ha] at e
    linear_combination e
  have htwo : ∀ t : ℝ,
      L (t + 1, t + 1) = L (t, t) + 2 * (a * (2 * Real.pi * Complex.I)) := fun t => by
    rw [hstep (t, t + 1), ← hsym (t, t + 1), Prod.swap_prod_mk, hstep (t, t)]
    ring
  have hdiag := sub_eq_sub_of_exp_eq (f := fun t : ℝ => L (t, t))
    (g := fun t => ζ t + Complex.log 2) (L.continuous.comp (continuous_id.prodMk continuous_id))
    (hζ.add continuous_const) (fun t => by
      rw [hL', Complex.exp_add, Complex.exp_log two_ne_zero]
      simp [G, mul_two]) 1 0
  have e := htwo 0
  rw [zero_add] at e
  have h1 := hζ1 0
  rw [zero_add] at h1
  rw [e, h1] at hdiag
  have hh : ((2 * a - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
    push_cast
    linear_combination hdiag
  have h0 : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero]
  have := (mul_eq_zero.1 hh).resolve_right h0
  have : (2 * a - 1 : ℤ) = 0 := by exact_mod_cast this
  omega

/-- A closed curve that moves by two along the first axis in a period meets itself at two
different parameters of one period. -/
theorem selfIntersections_nonempty_of_double {γ : ℝ → ℝ × ℝ} (hc : Continuous γ)
    (h : ∀ t, γ (t + 1) = γ t + latticePoint (2, 0)) : (selfIntersections γ).Nonempty := by
  obtain ⟨s, t, k, e⟩ := exists_meet_translate hc h
  have hper : ∀ (n : ℤ) (x : ℝ), γ (x + n) = γ x + latticePoint (2 * n, 0) := by
    intro n
    induction n using Int.induction_on with
    | zero => intro x; simp [latticePoint]
    | succ i hi =>
      intro x
      push_cast
      rw [show x + ((i : ℝ) + 1) = x + i + 1 by ring, h, ← show ((i : ℤ) : ℝ) = i by simp, hi]
      simp [latticePoint, Prod.ext_iff]
      ring
    | pred i hi =>
      intro x
      have := h (x + ((-(i : ℤ) - 1 : ℤ) : ℝ))
      push_cast at this ⊢
      rw [show x + (-(i : ℝ) - 1) + 1 = x + ((-(i : ℤ) : ℤ) : ℝ) by push_cast; ring, hi] at this
      rw [← sub_eq_iff_eq_add] at this
      rw [← this]
      simp [latticePoint, Prod.ext_iff]
      ring
  have hred : ∀ x : ℝ, γ x = γ (Int.fract x) + latticePoint (2 * ⌊x⌋, 0) := fun x => by
    rw [← hper, Int.fract_add_floor]
  rw [hred s, hred t] at e
  have e' : γ (Int.fract s) = γ (Int.fract t) +
      latticePoint (2 * (⌊t⌋ - ⌊s⌋ + k) + 1, 0) := by
    rw [← eq_sub_iff_add_eq] at e
    rw [e]
    simp [latticePoint, Prod.ext_iff]
    ring
  rcases lt_trichotomy (Int.fract s) (Int.fract t) with hlt | heq | hgt
  · exact ⟨(_, _), Int.fract_nonneg s, hlt, Int.fract_lt_one t, _, e'⟩
  · rw [heq] at e'
    have h2 := congrArg Prod.fst (left_eq_add.1 e')
    simp only [latticePoint, Prod.fst_zero, Int.cast_eq_zero] at h2
    omega
  · refine ⟨(_, _), Int.fract_nonneg t, hgt, Int.fract_lt_one s,
      (-(2 * (⌊t⌋ - ⌊s⌋ + k) + 1), 0), ?_⟩
    show γ (Int.fract t) = γ (Int.fract s) + _
    rw [e']
    simp [latticePoint, add_assoc]

end BorderedFloer
