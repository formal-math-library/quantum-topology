import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Separation.Lemmas

/-!
# Paths that cross in a horizontal strip

* `StripCrossing.exists_eq_of_interchanged`: two paths across the strip `ℝ × [0, 1]` whose ends
  are in opposite orders at the two heights meet.

If they did not meet, their difference would be a nowhere vanishing function on the square with
a continuous logarithm, while along the boundary of the square it turns once about the origin.
-/

open Set Complex

noncomputable section

namespace StripCrossing

/-- The difference of a continuous logarithm of `D` and the principal logarithm of a constant
multiple `c D` with values in the slit plane is constant along an interval. -/
theorem sub_log_eq {F D : ℝ → ℂ} {c : ℂ} (hF : ContinuousOn F (Icc 0 1))
    (hexp : ∀ u ∈ Icc (0 : ℝ) 1, exp (F u) = D u) (hD : ContinuousOn D (Icc 0 1))
    (hs : ∀ u ∈ Icc (0 : ℝ) 1, c * D u ∈ slitPlane) :
    F 1 - F 0 = log (c * D 1) - log (c * D 0) := by
  set g := fun u => F u - log (c * D u) with hg
  have hgc : ContinuousOn g (Icc 0 1) := hF.sub ((continuousOn_const.mul hD).clog hs)
  have hval : g '' Icc 0 1 ⊆ exp ⁻¹' {c⁻¹} := by
    rintro _ ⟨u, hu, rfl⟩
    have h0 := slitPlane_ne_zero (hs u hu)
    obtain ⟨hc, hD0⟩ := mul_ne_zero_iff.1 h0
    simp only [mem_preimage, mem_singleton_iff, hg, exp_sub, exp_log h0, hexp u hu]
    field_simp
  have hcount : (exp ⁻¹' {c⁻¹}).Countable := by
    rcases (exp ⁻¹' {c⁻¹}).eq_empty_or_nonempty with h | ⟨w, hw⟩
    · rw [h]
      exact countable_empty
    · refine Countable.mono (fun z hz => ?_) (countable_range fun n : ℤ => w + n * (2 * Real.pi * I))
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((show exp z = c⁻¹ from hz).trans hw.symm)
      exact ⟨n, hn.symm⟩
  have h := Set.Countable.isTotallyDisconnected (hcount.mono hval) _ Subset.rfl (isPreconnected_Icc.image g hgc)
  have h01 := h ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
  simp only [hg] at h01
  linear_combination h01

/-- A nowhere vanishing function on the plane whose values on the boundary of the unit square
lie in the closed lower half plane along `{0} × [0, 1]` and `[0, 1] × {1}`, in the upper along the
other two sides, is not negative at `(0, 0)` and positive at `(1, 1)`. -/
theorem not_turns_once {D : ℝ × ℝ → ℂ} (hDc : Continuous D) (hD0 : ∀ p, D p ≠ 0)
    (h1 : ∀ u ∈ Icc (0 : ℝ) 1, (D (0, u)).im ≤ 0) (h2 : ∀ u ∈ Icc (0 : ℝ) 1, (D (u, 1)).im ≤ 0)
    (h3 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (D (1, u)).im) (h4 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (D (u, 0)).im)
    {r s : ℝ} (hr : r < 0) (hs : 0 < s) (hA : D (0, 0) = r) (hB : D (1, 1) = s) : False := by
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨D, hDc⟩
    (exp_log (hD0 (0, 0))) (fun p => hD0 p)
  have hL' : ∀ p, exp (L p) = D p := fun p => congrFun hL p
  have hlo : ∀ p, (D p).im ≤ 0 → I * D p ∈ slitPlane := fun p h => by
    rw [mem_slitPlane_iff]
    rcases h.lt_or_eq with h | h
    · exact Or.inl (by simp; linarith)
    · refine Or.inr ?_
      simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
      exact fun h' => hD0 p (Complex.ext h' h)
  have hhi : ∀ p, 0 ≤ (D p).im → -I * D p ∈ slitPlane := fun p h => by
    rw [mem_slitPlane_iff]
    rcases h.lt_or_eq with h | h
    · exact Or.inl (by simp; linarith)
    · refine Or.inr ?_
      simp only [mul_im, neg_im, I_re, I_im, neg_mul, zero_mul, one_mul, zero_add]
      exact fun h' => hD0 p (Complex.ext (by simpa using h') h.symm)
  have edge : ∀ (c : ℂ) (φ : ℝ → ℝ × ℝ), Continuous φ →
      (∀ u ∈ Icc (0 : ℝ) 1, c * D (φ u) ∈ slitPlane) →
      L (φ 1) - L (φ 0) = log (c * D (φ 1)) - log (c * D (φ 0)) := fun c φ hφ h =>
    sub_log_eq (L.continuous.comp hφ).continuousOn (fun u _ => hL' _)
      (hDc.comp hφ).continuousOn h
  have e1 := edge I (fun u => (0, u)) (by fun_prop) fun u hu => hlo _ (h1 u hu)
  have e2 := edge I (fun u => (u, 1)) (by fun_prop) fun u hu => hlo _ (h2 u hu)
  have e3 := edge (-I) (fun u => (1, u)) (by fun_prop) fun u hu => hhi _ (h3 u hu)
  have e4 := edge (-I) (fun u => (u, 0)) (by fun_prop) fun u hu => hhi _ (h4 u hu)
  have key : log (I * D (1, 1)) - log (I * D (0, 0)) =
      log (-I * D (1, 1)) - log (-I * D (0, 0)) := by
    linear_combination -e1 - e2 + e3 + e4
  rw [hA, hB] at key
  have him := congrArg im key
  simp only [sub_im, log_im] at him
  rw [show I * (s : ℂ) = (s : ℂ) * I from mul_comm _ _, arg_real_mul _ hs, arg_I,
    show I * (r : ℂ) = ((-r : ℝ) : ℂ) * (-I) from by push_cast; ring,
    arg_real_mul _ (by linarith), arg_neg_I,
    show -I * (s : ℂ) = (s : ℂ) * (-I) from mul_comm _ _, arg_real_mul _ hs, arg_neg_I,
    show -I * (r : ℂ) = ((-r : ℝ) : ℂ) * I from by push_cast; ring,
    arg_real_mul _ (by linarith), arg_I] at him
  linarith [Real.pi_pos]

/-- The point of the plane as a complex number. -/
def toComplex (v : EuclideanSpace ℝ (Fin 2)) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * I

/-- Real part. -/
theorem toComplex_re (v : EuclideanSpace ℝ (Fin 2)) : (toComplex v).re = v 0 := by simp [toComplex]

/-- Imaginary part. -/
theorem toComplex_im (v : EuclideanSpace ℝ (Fin 2)) : (toComplex v).im = v 1 := by simp [toComplex]

/-- Two paths in the strip `0 ≤ y ≤ 1`, one from `(a, 0)` to `(d, 1)`, the other from `(b, 0)`
to `(c, 1)`, with `a < b` and `c < d`, have a common point. -/
theorem exists_eq_of_interchanged {γ δ : unitInterval → EuclideanSpace ℝ (Fin 2)}
    (hγ : Continuous γ) (hδ : Continuous δ) (hγs : ∀ s, γ s 1 ∈ Icc (0 : ℝ) 1)
    (hδs : ∀ t, δ t 1 ∈ Icc (0 : ℝ) 1) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hγ0 : γ 0 = !₂[a, 0]) (hγ1 : γ 1 = !₂[d, 1]) (hδ0 : δ 0 = !₂[b, 0])
    (hδ1 : δ 1 = !₂[c, 1]) : ∃ s t, γ s = δ t := by
  by_contra! hne
  have hc : Continuous toComplex :=
    (continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
      ((continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul continuous_const)
  have P0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
  have P1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
  refine not_turns_once (D := fun p => toComplex (γ (projIcc 0 1 zero_le_one p.1)) -
      toComplex (δ (projIcc 0 1 zero_le_one p.2)))
    ((hc.comp (hγ.comp (continuous_projIcc.comp continuous_fst))).sub
      (hc.comp (hδ.comp (continuous_projIcc.comp continuous_snd))))
    (fun p h => hne (projIcc 0 1 zero_le_one p.1) (projIcc 0 1 zero_le_one p.2) ?_) (fun u _ => ?_) (fun u _ => ?_) (fun u _ => ?_) (fun u _ => ?_)
    (r := a - b) (s := d - c) (by linarith) (by linarith) ?_ ?_
  · have h' := sub_eq_zero.1 h
    ext i
    fin_cases i
    · simpa [toComplex_re] using congrArg re h'
    · simpa [toComplex_im] using congrArg im h'
  · simp only [sub_im, toComplex_im, P0, hγ0]
    simpa using (hδs (projIcc 0 1 zero_le_one u)).1
  · simp only [sub_im, toComplex_im, P1, hδ1]
    simpa using (hγs (projIcc 0 1 zero_le_one u)).2
  · simp only [sub_im, toComplex_im, P1, hγ1]
    simpa using (hδs (projIcc 0 1 zero_le_one u)).2
  · simp only [sub_im, toComplex_im, P0, hδ0]
    simpa using (hγs (projIcc 0 1 zero_le_one u)).1
  · simp [toComplex, hγ0, hδ0]
  · simp [toComplex, hγ1, hδ1]

end StripCrossing
