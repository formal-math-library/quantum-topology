/-
Equivariant tubes along a link in symmetric position.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Lifted
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Existence of equivariant tubes

Along a component `γ` of a lifted link the first field is `(sin 2πt • a, 1 + b sin² 2πt)`.  It is
carried to itself by the reflection for every `(a, b)`; the pairs for which it is parallel to the
velocity somewhere form a set of dimension at most `2`, so some pair is good.  The second field is
the cross product of the velocity and the first.

## Main results

* `BranchedCover.LiftedLink.nonempty_tubes`.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace BranchedCover

/-- The cross product in `ℂ × ℝ` read as space. -/
def spaceCross (u v : ℂ × ℝ) : ℂ × ℝ :=
  (⟨u.1.im * v.2 - u.2 * v.1.im, u.2 * v.1.re - u.1.re * v.2⟩,
    u.1.re * v.1.im - u.1.im * v.1.re)

/-- The cross product commutes with the reflection, a rotation of space. -/
theorem spaceCross_reflectVec (u v : ℂ × ℝ) :
    spaceCross (-reflectVec u) (reflectVec v) = -reflectVec (spaceCross u v) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [spaceCross, reflectVec]
  ring

/-- A vector, a second one off its line and their cross product are independent. -/
theorem linearIndependent_spaceCross {u v : ℂ × ℝ} (hu : u ≠ 0) (hv : ∀ r : ℝ, v ≠ r • u) :
    LinearIndependent ℝ ![u, v, spaceCross u v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Prod.ext_iff, Complex.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero, Complex.zero_re, Complex.zero_im] at hc
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
  simp only [spaceCross] at h₁ h₂ h₃
  set A := u.1.im * v.2 - u.2 * v.1.im with hA
  set B := u.2 * v.1.re - u.1.re * v.2 with hB
  set C := u.1.re * v.1.im - u.1.im * v.1.re with hC
  have hN : 0 < u.1.re ^ 2 + u.1.im ^ 2 + u.2 ^ 2 := by
    by_contra h
    exact hu (Prod.ext (Complex.ext (by simp; nlinarith) (by simp; nlinarith)) (by simp; nlinarith))
  set N := u.1.re ^ 2 + u.1.im ^ 2 + u.2 ^ 2
  have hM : 0 < A ^ 2 + B ^ 2 + C ^ 2 := by
    by_contra h
    have hA0 : A = 0 := by nlinarith
    have hB0 : B = 0 := by nlinarith
    have hC0 : C = 0 := by nlinarith
    refine hv ((u.1.re * v.1.re + u.1.im * v.1.im + u.2 * v.2) / N) ?_
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
      rw [div_mul_eq_mul_div, eq_div_iff hN.ne']
    · linear_combination (-u.1.im) * hC0 + u.2 * hB0
    · linear_combination u.1.re * hC0 - u.2 * hA0
    · linear_combination -u.1.re * hB0 + u.1.im * hA0
  have h2 : c 2 = 0 := by
    have : c 2 * (A ^ 2 + B ^ 2 + C ^ 2) = 0 := by
      linear_combination A * h₁ + B * h₂ + C * h₃
    exact (mul_eq_zero.1 this).resolve_right hM.ne'
  simp only [h2, zero_mul, add_zero] at h₁ h₂ h₃
  have h1 : c 1 = 0 := by
    by_contra h
    exact hv (-c 0 / c 1) (Prod.ext (Complex.ext (by simp; field_simp; linarith)
      (by simp; field_simp; linarith)) (by simp; field_simp; linarith))
  simp only [h1, zero_mul, add_zero] at h₁ h₂ h₃
  have h0 : c 0 = 0 := by
    have : c 0 * N = 0 := by linear_combination u.1.re * h₁ + u.1.im * h₂ + u.2 * h₃
    exact (mul_eq_zero.1 this).resolve_right hN.ne'
  intro k
  fin_cases k <;> assumption

namespace LiftedLink

variable (L : LiftedLink)

/-- The velocity is smooth. -/
theorem contDiff_deriv_curve (i : Fin L.numComponents) : ContDiff ℝ ∞ (deriv (L.curve i)) :=
  (contDiff_infty_iff_deriv.1 (L.contDiff_curve i)).2

/-- The velocity has period `1`. -/
theorem periodic_deriv_curve (i : Fin L.numComponents) : Periodic (deriv (L.curve i)) 1 := by
  intro t
  rw [← deriv_comp_add_const, show (fun s => L.curve i (s + 1)) = L.curve i from
    funext (L.periodic_curve i)]

/-- The velocity at opposite parameters. -/
theorem deriv_curve_neg (i : Fin L.numComponents) (t : ℝ) :
    deriv (L.curve i) (-t) = -reflectVec (deriv (L.curve i) t) := by
  have hd := ((L.contDiff_curve i).differentiable (by simp) t).hasDerivAt
  have e : (fun s => L.curve i (-s)) =
      fun s => (2 * (reflectCentre (L.side i) : ℂ) - (L.curve i s).1, (L.curve i s).2) :=
    funext (L.curve_neg i)
  have h1 : HasDerivAt (fun s => L.curve i (-s))
      (-(deriv (L.curve i) t).1, (deriv (L.curve i) t).2) t := by
    rw [e]
    exact (((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t hd).const_sub _).prodMk
      ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t hd)
  have h2 := h1.deriv
  rw [deriv_comp_neg] at h2
  rw [← neg_eq_iff_eq_neg, h2]
  rfl

/-- The candidates for the first field. -/
def normalField (v : ℂ × ℝ) (t : ℝ) : ℂ × ℝ :=
  (Real.sin (2 * Real.pi * t) • v.1, 1 + Real.sin (2 * Real.pi * t) ^ 2 * v.2)

/-- Each candidate is carried to itself by the reflection. -/
theorem normalField_neg (v : ℂ × ℝ) (t : ℝ) :
    normalField v (-t) = reflectVec (normalField v t) := by
  refine Prod.ext ?_ ?_ <;> simp [normalField, reflectVec]

/-- Each candidate has period `1`. -/
theorem periodic_normalField (v : ℂ × ℝ) : Periodic (normalField v) 1 := by
  intro t
  simp only [normalField]
  rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- Some candidate is nowhere parallel to the velocity. -/
theorem exists_normalField (i : Fin L.numComponents) :
    ∃ v, ∀ t (r : ℝ), normalField v t ≠ r • deriv (L.curve i) t := by
  set γ' := deriv (L.curve i)
  set f : ℝ × ℝ → ℂ × ℝ := fun p => ((p.2 / Real.sin (2 * Real.pi * p.1)) • (γ' p.1).1,
    (p.2 * (γ' p.1).2 - 1) / Real.sin (2 * Real.pi * p.1) ^ 2)
  have hsin : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), 0 < Real.sin (2 * Real.pi * t) := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [ht.1, Real.pi_pos])
      (by nlinarith [ht.2, Real.pi_pos])
  have hf : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) (1 / 2) ×ˢ (univ : Set ℝ)) := by
    have h' : ContDiff ℝ 1 fun p : ℝ × ℝ => γ' p.1 :=
      ((L.contDiff_deriv_curve i).of_le (by exact_mod_cast le_top)).comp contDiff_fst
    have hs : ContDiff ℝ 1 fun p : ℝ × ℝ => Real.sin (2 * Real.pi * p.1) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
    refine ((contDiff_snd.contDiffOn.div hs.contDiffOn ?_).smul h'.fst.contDiffOn).prodMk
      (((contDiff_snd.mul h'.snd).sub contDiff_const).contDiffOn.div (hs.pow 2).contDiffOn ?_)
    · exact fun p hp => (hsin _ hp.1).ne'
    · exact fun p hp => pow_ne_zero 2 (hsin _ hp.1).ne'
  obtain ⟨v, hv⟩ : ∃ v, v ∉ f '' (Ioo (0 : ℝ) (1 / 2) ×ˢ (univ : Set ℝ)) := by
    have hd := hf.dense_compl_image_of_dimH_lt_finrank
      ((convex_Ioo (0 : ℝ) (1 / 2)).prod convex_univ) Subset.rfl ?_
    · exact hd.nonempty
    refine (dimH_mono (subset_univ _)).trans_lt ?_
    rw [Real.dimH_univ_eq_finrank, Nat.cast_lt]
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  refine ⟨v, ?_⟩
  have upper : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ r : ℝ, normalField v t ≠ r • γ' t := by
    intro t ht r hr
    have hs := (hsin t ht).ne'
    refine hv ⟨(t, r), ⟨ht, trivial⟩, ?_⟩
    have e1 : Real.sin (2 * Real.pi * t) • v.1 = r • (γ' t).1 := congrArg Prod.fst hr
    have e2 : 1 + Real.sin (2 * Real.pi * t) ^ 2 * v.2 = r * (γ' t).2 := congrArg Prod.snd hr
    refine Prod.ext ?_ ?_
    · show (r / Real.sin (2 * Real.pi * t)) • (γ' t).1 = v.1
      rw [div_eq_inv_mul, mul_smul, ← e1, inv_smul_smul₀ hs]
    · show (r * (γ' t).2 - 1) / Real.sin (2 * Real.pi * t) ^ 2 = v.2
      rw [← e2]
      field_simp
      ring
  intro t r
  set u := Int.fract t
  have hper : ∀ s : ℝ, ∀ k : ℤ, normalField v (s + k) = normalField v s ∧ γ' (s + k) = γ' s :=
    fun s k => ⟨by simpa using (periodic_normalField v).int_mul k s,
      by simpa using (L.periodic_deriv_curve i).int_mul k s⟩
  have htu : u + (⌊t⌋ : ℝ) = t := Int.fract_add_floor t
  rw [← htu, (hper u ⌊t⌋).1, (hper u ⌊t⌋).2]
  have hu0 : 0 ≤ u := Int.fract_nonneg t
  have hu1 : u < 1 := Int.fract_lt_one t
  by_cases hend : u = 0 ∨ u = 1 / 2
  · intro hr
    have hsymm : γ' (-u) = γ' u := by
      rcases hend with h | h
      · rw [h, neg_zero]
      · rw [h]
        have := (hper (-(1 / 2)) 1).2
        norm_num at this ⊢
        exact this.symm
    have hs : Real.sin (2 * Real.pi * u) = 0 := by
      rcases hend with h | h
      · simp [h]
      · rw [h, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
    rw [show γ' (-u) = -reflectVec (γ' u) from L.deriv_curve_neg i u] at hsymm
    have h2 : (γ' u).2 = 0 := by
      have := congrArg Prod.snd hsymm
      simp [reflectVec] at this
      linarith
    have := congrArg Prod.snd hr
    simp [normalField, hs, h2] at this
  push Not at hend
  rcases lt_or_gt_of_ne hend.2 with h | h
  · exact upper u ⟨hu0.lt_of_ne' hend.1, h⟩ r
  · intro hr
    have h1 := upper (1 - u) ⟨by linarith, by linarith⟩ (-r)
    have e := hper (-u) 1
    rw [show (-u + ((1 : ℤ) : ℝ)) = 1 - u by push_cast; ring] at e
    rw [e.1, e.2, normalField_neg, show γ' (-u) = -reflectVec (γ' u) from L.deriv_curve_neg i u,
      hr] at h1
    apply h1
    refine Prod.ext ?_ ?_ <;> simp [reflectVec]

/-- Every lifted link has equivariant tubes. -/
theorem nonempty_tubes : Nonempty L.Tubes := by
  choose v hv using L.exists_normalField
  have hn : ∀ i, ContDiff ℝ ∞ (normalField (v i)) := fun i => by
    have hs : ContDiff ℝ ∞ fun t : ℝ => Real.sin (2 * Real.pi * t) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    exact (hs.smul contDiff_const).prodMk (contDiff_const.add ((hs.pow 2).mul contDiff_const))
  exact ⟨{
    first := fun i => normalField (v i)
    second := fun i t => spaceCross (deriv (L.curve i) t) (normalField (v i) t)
    contDiff_first := hn
    contDiff_second := fun i => by
      have hu := L.contDiff_deriv_curve i
      have e := Complex.equivRealProdCLM.symm.contDiff (n := ∞)
      have hre := Complex.reCLM.contDiff (n := ∞)
      have him := Complex.imCLM.contDiff (n := ∞)
      exact (e.comp ((((him.comp hu.fst).mul (hn i).snd).sub
          (hu.snd.mul (him.comp (hn i).fst))).prodMk
        ((hu.snd.mul (hre.comp (hn i).fst)).sub ((hre.comp hu.fst).mul (hn i).snd)))).prodMk
          (((hre.comp hu.fst).mul (him.comp (hn i).fst)).sub
            ((him.comp hu.fst).mul (hre.comp (hn i).fst)))
    periodic_first := fun i => periodic_normalField (v i)
    periodic_second := fun i t => by
      simp only [periodic_normalField (v i) t, L.periodic_deriv_curve i t]
    first_neg := fun i => normalField_neg (v i)
    second_neg := fun i t => by
      simp only [normalField_neg, L.deriv_curve_neg, spaceCross_reflectVec]
    independent := fun i t =>
      linearIndependent_spaceCross (L.deriv_curve_ne_zero i t) (hv i t) }⟩

end LiftedLink

end BranchedCover
