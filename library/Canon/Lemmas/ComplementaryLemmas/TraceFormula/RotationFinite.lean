/-
Functions on GL(2, ℝ) that are finite under the rotations, and their conjugates.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Instances.Matrix

/-!
# Conjugates of rotation-finite functions

A function of compact support on `GL(2, ℝ)` is *finite* under the rotations if its translates by
them span a space of finite dimension, as is asked of the functions of the Hecke algebra.  A nonzero
continuous one has hardly any conjugate of this kind: only those by elements that normalise the
group of rotations.  So a linear form on such functions that has equal values on those conjugates
alone need not be invariant.

## Main statements

* `ComplementaryLemmas.TraceFormula.eq_zero_of_finiteDimensional_translates`: a periodic function whose
  translates span a space of finite dimension has no interval of zeros.
* `ComplementaryLemmas.TraceFormula.conj_rotation_eq_or_eq_inv`.
-/

open Set Function
open scoped Matrix

namespace ComplementaryLemmas.TraceFormula

/-- A periodic function that vanishes on an interval is zero if its translates span a space of
finite dimension. -/
theorem eq_zero_of_finiteDimensional_translates {φ : ℝ → ℂ} {p : ℝ} (hp : 0 < p)
    (hφ : Periodic φ p)
    [FiniteDimensional ℂ (Submodule.span ℂ (range fun s t : ℝ => φ (t + s)))]
    {a b : ℝ} (hab : a < b) (h0 : ∀ t ∈ Ioo a b, φ t = 0) : φ = 0 := by
  classical
  set W := Submodule.span ℂ (range fun s t : ℝ => φ (t + s)) with hW
  set n := Module.finrank ℂ W with hn
  set δ := (b - a) / (n + 1) with hδ
  have hδ0 : 0 < δ := div_pos (sub_pos.2 hab) (by positivity)
  -- the translates by `0, δ, …, n δ` are linearly dependent
  let v : Fin (n + 1) → W := fun j => ⟨fun t => φ (t + j * δ), Submodule.subset_span ⟨j * δ, rfl⟩⟩
  have hv : ¬ LinearIndependent ℂ v := fun h => by
    have := h.fintype_card_le_finrank
    simp [← hn] at this
  rw [Fintype.not_linearIndependent_iff] at hv
  obtain ⟨c, hc, i₀, hi₀⟩ := hv
  have hrel : ∀ t, ∑ j, c j * φ (t + j * δ) = 0 := fun t => by
    have := congrArg (fun w : W => (w : ℝ → ℂ) t) hc
    simpa [v, Submodule.coe_sum] using this
  -- the last translate in the relation
  obtain ⟨J, hJ, hJmax⟩ := (Finset.univ.filter fun j => c j ≠ 0).exists_max_image id
    ⟨i₀, by simpa using hi₀⟩
  have hJ' : c J ≠ 0 := (Finset.mem_filter.1 hJ).2
  have hnδ : n * δ < b - a := by
    rw [hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [sub_pos.2 hab]
  have hm : ∀ m : ℕ, ∀ t, a < t → t < b + m * δ → φ t = 0 := fun m => by
    induction m with
    | zero => exact fun t h1 h2 => h0 t ⟨h1, by simpa using h2⟩
    | succ m ih =>
      intro t h1 h2
      by_cases h3 : t < b + m * δ
      · exact ih t h1 h3
      push Not at h3
      have h := hrel (t - J * δ)
      rw [Finset.sum_eq_single J] at h
      · simpa [hJ'] using h
      · intro j _ hj
        by_cases hcj : c j = 0
        · rw [hcj, zero_mul]
        have hjJ : (j : ℕ) < J := Fin.lt_def.1
          (lt_of_le_of_ne (hJmax j (by simpa using hcj)) hj)
        have h4 : (j : ℝ) + 1 ≤ J := by exact_mod_cast hjJ
        have h5 : (J : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 J.2
        have h6 : (0 : ℝ) ≤ j := by positivity
        have h7 : (0 : ℝ) ≤ m * δ := by positivity
        rw [ih _ ?_ ?_, mul_zero]
        · nlinarith
        · push_cast at h2
          nlinarith
      · simp
  funext t
  obtain ⟨k, hk⟩ := exists_nat_gt ((a - t) / p)
  have hk' : a < t + k * p := by
    rw [div_lt_iff₀ hp] at hk
    linarith
  obtain ⟨m, hm'⟩ := exists_nat_gt ((t + k * p - b) / δ)
  rw [← hφ.nat_mul k t, Pi.zero_apply]
  exact hm m _ hk' (by rw [div_lt_iff₀ hδ0] at hm'; linarith)

open Matrix

/-- The rotation by the angle `θ` in `GL(2, ℝ)`. -/
noncomputable def rotation (θ : ℝ) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] (by
    rw [det_fin_two_of]
    nlinarith [Real.cos_sq_add_sin_sq θ])

/-- The matrix of a rotation. -/
theorem coe_rotation (θ : ℝ) : (rotation θ : Matrix (Fin 2) (Fin 2) ℝ) =
    !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := rfl

/-- Angles add up. -/
theorem rotation_add (θ η : ℝ) : rotation (θ + η) = rotation θ * rotation η := by
  refine Units.ext ?_
  rw [Units.val_mul, coe_rotation, coe_rotation, coe_rotation]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- The rotation by the angle `0` is the identity. -/
theorem rotation_zero : rotation 0 = 1 := by
  refine Units.ext ?_
  rw [coe_rotation]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The inverse rotation. -/
theorem rotation_neg (θ : ℝ) : rotation (-θ) = (rotation θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rotation_add, neg_add_cancel, rotation_zero])

/-- Rotations have the period `2 π`. -/
theorem periodic_rotation : Periodic rotation (2 * Real.pi) := fun θ => by
  refine Units.ext ?_
  simp [coe_rotation]

/-- Rotations depend continuously on the angle. -/
theorem continuous_rotation : Continuous rotation := by
  have h : Continuous fun θ : ℝ => (rotation θ : Matrix (Fin 2) (Fin 2) ℝ) :=
    continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> simp [coe_rotation] <;> fun_prop
  refine Units.continuous_iff.2 ⟨h, ?_⟩
  simp_rw [← rotation_neg]
  exact h.comp continuous_neg

/-- The sum of the squares of the entries of a matrix. -/
def entrySq (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2

/-- A quarter turn between two matrices makes up for what their product loses. -/
theorem entrySq_mul_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    entrySq (A * B) + entrySq (A * rotation (Real.pi / 2) * B) = entrySq A * entrySq B := by
  simp only [entrySq, Matrix.mul_apply, Fin.sum_univ_two, coe_rotation, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp
  ring

/-- The closed support of a continuous function that is finite under the rotations on the left is
stable under them. -/
theorem rotation_mul_mem_tsupport {f : GL (Fin 2) ℝ → ℂ}
    [FiniteDimensional ℂ (Submodule.span ℂ (range fun (θ : ℝ) x => f (rotation θ * x)))]
    (θ : ℝ) {x : GL (Fin 2) ℝ} (hx : x ∈ tsupport f) : rotation θ * x ∈ tsupport f := by
  have h : ∀ x, f x ≠ 0 → rotation θ * x ∈ tsupport f := fun x hx => by
    by_contra hθ
    let L : (GL (Fin 2) ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
      LinearMap.funLeft ℂ ℂ fun t : ℝ => rotation t * x
    have hL : Submodule.span ℂ (range fun s t : ℝ => L f (t + s)) =
        (Submodule.span ℂ (range fun (θ : ℝ) x => f (rotation θ * x))).map L := by
      rw [Submodule.map_span, ← range_comp]
      congr 2
      funext s t
      simp [L, add_comm t s, rotation_add, mul_assoc]
    have : FiniteDimensional ℂ (Submodule.span ℂ (range fun s t : ℝ => L f (t + s))) := by
      rw [hL]
      infer_instance
    have hcont : Continuous fun t => rotation t * x := continuous_rotation.mul continuous_const
    obtain ⟨a, b, hab, hI⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (hcont.continuousAt.preimage_mem_nhds ((isClosed_tsupport f).isOpen_compl.mem_nhds hθ))
    have h0 := eq_zero_of_finiteDimensional_translates (φ := L f) Real.two_pi_pos
      (fun t => by simp [L, periodic_rotation t]) (hab.1.trans hab.2) fun t ht =>
        show f (rotation t * x) = 0 from image_eq_zero_of_notMem_tsupport (hI ht)
    exact hx (by simpa [L, rotation_zero] using congrFun h0 0)
  have hc : Continuous fun x : GL (Fin 2) ℝ => rotation θ * x := continuous_const_mul _
  exact (isClosed_tsupport f).closure_subset_iff.2 (image_subset_iff.2 h)
    (image_closure_subset_closure_image hc ⟨x, hx, rfl⟩)

/-- A matrix of determinant `1` whose squared entries have sum at most `2` and whose trace is
`2 cos θ` is the rotation by `θ` or by `-θ`. -/
theorem eq_rotation_or_eq_inv {h : GL (Fin 2) ℝ} {θ : ℝ} (hdet : h.1.det = 1)
    (hsq : entrySq h.1 ≤ 2) (htr : h.1.trace = 2 * Real.cos θ) :
    h = rotation θ ∨ h = (rotation θ)⁻¹ := by
  rw [det_fin_two] at hdet
  rw [trace_fin_two] at htr
  unfold entrySq at hsq
  have h1 : h.1 0 0 = h.1 1 1 := by
    nlinarith [sq_nonneg (h.1 0 0 - h.1 1 1), sq_nonneg (h.1 0 1 + h.1 1 0)]
  have h2 : h.1 0 1 = -h.1 1 0 := by
    nlinarith [sq_nonneg (h.1 0 0 - h.1 1 1), sq_nonneg (h.1 0 1 + h.1 1 0)]
  have h3 : h.1 1 1 = Real.cos θ := by linarith
  have h4 : h.1 1 0 ^ 2 = Real.sin θ ^ 2 := by
    rw [h1, h2, h3] at hdet
    nlinarith [Real.cos_sq_add_sin_sq θ]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h5 | h5
  · left
    refine Units.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [coe_rotation, h1, h2, h3, h5]
  · right
    rw [← rotation_neg]
    refine Units.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [coe_rotation, h1, h2, h3, h5]

/-- **Rotation-finite functions have few rotation-finite conjugates.**  If a nonzero function of
compact support on `GL(2, ℝ)` and its conjugate by `y` are finite under the rotations on the left,
then `y` normalises the group of rotations: it commutes with each rotation or inverts it. -/
theorem conj_rotation_eq_or_eq_inv {f : GL (Fin 2) ℝ → ℂ} (hf : HasCompactSupport f) (h0 : f ≠ 0)
    (y : GL (Fin 2) ℝ)
    [FiniteDimensional ℂ (Submodule.span ℂ (range fun (θ : ℝ) x => f (rotation θ * x)))]
    [FiniteDimensional ℂ (Submodule.span ℂ (range fun (θ : ℝ) x =>
      f (y⁻¹ * (rotation θ * x) * y)))] (θ : ℝ) :
    y⁻¹ * rotation θ * y = rotation θ ∨ y⁻¹ * rotation θ * y = (rotation θ)⁻¹ := by
  -- the elements that carry the closed support into itself
  let B : Submonoid (GL (Fin 2) ℝ) :=
    { carrier := {h | ∀ x ∈ tsupport f, h * x ∈ tsupport f}
      one_mem' := fun x hx => by rwa [one_mul]
      mul_mem' := fun hg hh x hx => by
        rw [mul_assoc]
        exact hg _ (hh x hx) }
  have hB : ∀ t, rotation t ∈ B := fun t x hx => rotation_mul_mem_tsupport t hx
  have hBy : ∀ t, y⁻¹ * rotation t * y ∈ B := fun t x hx => by
    let g : GL (Fin 2) ℝ → ℂ := fun x => f (y⁻¹ * x * y)
    have h1 : y * x * y⁻¹ ∈ tsupport g := by
      refine tsupport_comp_subset_preimage g (f := fun x => y * x * y⁻¹) (by fun_prop) ?_
      convert hx using 2
      funext x
      simp [g, mul_assoc]
    have h2 := tsupport_comp_subset_preimage f (f := fun x => y⁻¹ * x * y) (by fun_prop)
      (rotation_mul_mem_tsupport (f := g) t h1)
    simpa [mul_assoc] using h2
  obtain ⟨s, hs⟩ : (tsupport f).Nonempty := by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 h0
    exact ⟨s, subset_tsupport f hs⟩
  have hbdd : BddAbove ((fun h : GL (Fin 2) ℝ => entrySq h.1) '' B) := by
    have hc : Continuous fun x : GL (Fin 2) ℝ => entrySq (x * s⁻¹).1 := by
      unfold entrySq
      have : Continuous fun x : GL (Fin 2) ℝ => (x * s⁻¹).1 :=
        Units.continuous_val.comp (continuous_mul_const _)
      fun_prop
    refine (hf.isCompact.bddAbove_image hc.continuousOn).mono ?_
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨h * s, hh s hs, by simp⟩
  have hle : ∀ h ∈ B, entrySq h.1 ≤ 2 := fun h hh => by
    by_contra! h2
    set M := sSup ((fun h : GL (Fin 2) ℝ => entrySq h.1) '' B)
    have hM : ∀ g ∈ B, entrySq g.1 ≤ M := fun g hg => le_csSup hbdd ⟨g, hg, rfl⟩
    have h1 : (2 : ℝ) ≤ M := by
      refine le_trans (le_of_eq ?_) (hM 1 B.one_mem)
      norm_num [entrySq]
    have h3 : M ≤ 2 * M / entrySq h.1 := by
      refine csSup_le ⟨_, 1, B.one_mem, rfl⟩ ?_
      rintro _ ⟨g, hg, rfl⟩
      rw [le_div_iff₀ (by linarith), mul_comm, ← entrySq_mul_add, two_mul]
      exact add_le_add (hM _ (B.mul_mem hh hg)) (hM _ (B.mul_mem (B.mul_mem hh (hB _)) hg))
    rw [le_div_iff₀ (by linarith)] at h3
    nlinarith
  refine eq_rotation_or_eq_inv ?_ (hle _ (hBy θ)) ?_
  · have : (y⁻¹ * rotation θ * y).1.det = (rotation θ).1.det := by
      simpa using Matrix.det_units_conj' y (rotation θ).1
    rw [this, coe_rotation, det_fin_two_of]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  · have : (y⁻¹ * rotation θ * y).1.trace = (rotation θ).1.trace := by
      simpa using Matrix.trace_units_conj' y (rotation θ).1
    rw [this, coe_rotation, trace_fin_two_of, two_mul]

end ComplementaryLemmas.TraceFormula
