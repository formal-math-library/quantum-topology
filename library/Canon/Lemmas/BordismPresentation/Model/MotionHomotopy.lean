/-
Homotopies of paths of separated points of the plane, by lifting some of the points upwards.
-/
import Canon.Lemmas.BordismPresentation.Model.Motion

/-!
# Motions along paths in which some points pass above the others

Let two paths of finitely many separated points with the same ends be given, and a set of upper
points, such that along both paths no upper point is below another point and, of any two points
on the same level, the same one is always the right one.  Lifting the upper points, interpolating
and lowering them again is a homotopy through separated points, so the ends of any motions along
the two paths are isotopic relative to the discs and the outside.

## Main results

* `BordismPresentation.Motion.IsMotion.exists_isotopy_of_upper`: the isotopy.
-/

open Set
open scoped ContDiff

noncomputable section

namespace BordismPresentation.Motion

/-- Adding an upward vector to a vector which does not point down makes it no shorter. -/
theorem norm_le_norm_add_mul_I {w : ℂ} {x : ℝ} (hw : 0 ≤ w.im) (hx : 0 ≤ x) :
    ‖w‖ ≤ ‖w + x * Complex.I‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith

/-- The vector from one point to another along the lifted interpolation is long: `w` and `w'` are
the vectors along the two paths, equal near the ends, `h` is the height of the lift and `t`, `l`
the weights of the interpolation and of the lift. -/
theorem two_mul_le_norm_interpolate {d h t l : ℝ} {w w' : ℂ}
    (hw : 2 * d ≤ ‖w‖) (hw' : 2 * d ≤ ‖w'‖) (hi : 0 ≤ w.im) (hi' : 0 ≤ w'.im)
    (ht : t ∈ Icc (0 : ℝ) 1) (hl : 0 ≤ l) (hh : 0 ≤ h) (hmid : w = w' ∨ 2 * d ≤ h)
    (hsched : t = 0 ∨ t = 1 ∨ l = 1) :
    2 * d ≤ ‖(1 - t : ℝ) • w + t • w' + ((l * h : ℝ) : ℂ) * Complex.I‖ := by
  have hlh : 0 ≤ l * h := mul_nonneg hl hh
  rcases eq_or_ne w w' with rfl | hne
  · rw [← add_smul, sub_add_cancel, one_smul]
    exact hw.trans (norm_le_norm_add_mul_I hi hlh)
  rcases hsched with rfl | rfl | rfl
  · simpa using hw.trans (norm_le_norm_add_mul_I hi hlh)
  · simpa using hw'.trans (norm_le_norm_add_mul_I hi' hlh)
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    have h1 := mul_nonneg (sub_nonneg.2 ht.2) hi
    have h2 := mul_nonneg ht.1 hi'
    have hd := hmid.resolve_left hne
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, one_mul, Complex.mul_I_im,
      Complex.ofReal_re]
    exact le_trans (by linarith) (le_abs_self _)

/-- A path with a standstill on the first and on the last third. -/
def settle (s : ℝ) : ℝ :=
  Real.smoothTransition (3 * s - 1)

/-- **Paths in which the upper points pass above have isotopic motions.**  For two paths with the
same ends, along both of which every point with `up` is at least as high as every point without
and two points alike in `up` keep their left-to-right order, the ends of two motions are isotopic
through diffeomorphisms which translate the discs to their final places and fix the outside. -/
theorem IsMotion.exists_isotopy_of_upper {ι : Type*} [Fintype ι] {c c' : ι → ℝ → ℂ} {a d R : ℝ}
    {F G : ℂ → ℂ} (hF : IsMotion a R c F) (hG : IsMotion a R c' G) (up : ι → Bool) (ha : 0 ≤ a)
    (hd : a < d) (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hc' : ∀ i, ContDiff ℝ ∞ (c' i))
    (hin : ∀ i s, ‖c i s‖ + 3 * d ≤ R) (hin' : ∀ i s, ‖c' i s‖ + 3 * d ≤ R)
    (h₀ : ∀ i, c' i 0 = c i 0) (h₁ : ∀ i, c' i 1 = c i 1)
    (hsep : ∀ i j, i ≠ j → ∀ s, 2 * d ≤ ‖c i s - c j s‖)
    (hsep' : ∀ i j, i ≠ j → ∀ s, 2 * d ≤ ‖c' i s - c' j s‖)
    (hup : ∀ i j, up i = true → up j = false →
      ∀ s, (c j s).im ≤ (c i s).im ∧ (c' j s).im ≤ (c' i s).im)
    (hord : ∀ i j, i ≠ j → up i = up j →
      (∀ s, 2 * d ≤ (c i s - c j s).re ∧ 2 * d ≤ (c' i s - c' j s).re) ∨
        ∀ s, 2 * d ≤ (c j s - c i s).re ∧ 2 * d ≤ (c' j s - c' i s).re) :
    ∃ K K' : ℝ × ℂ → ℂ, ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ K' ∧
      (∀ r z, K' (r, K (r, z)) = z ∧ K (r, K' (r, z)) = z) ∧
      (∀ z, K (0, z) = F z) ∧ (∀ z, K (1, z) = G z) ∧
      (∀ r z, R ≤ ‖z‖ → K (r, z) = z) ∧
      ∀ i r v, ‖v‖ ≤ a → K (r, c i 0 + v) = c i 1 + v := by
  have hd0 : 0 < d := ha.trans_lt hd
  have hst : ContDiff ℝ ∞ settle :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hst0 : ∀ s ≤ 1 / 3, settle s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hst1 : ∀ s, 2 / 3 ≤ s → settle s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have e0 : settle 0 = 0 := hst0 0 (by norm_num)
  have e1 : settle 1 = 1 := hst1 1 (by norm_num)
  let h : ℝ → ℝ := fun s =>
    2 * d * (Real.smoothTransition (3 * s) * Real.smoothTransition (3 - 3 * s))
  let t : ℝ → ℝ := fun r => Real.smoothTransition (3 * r - 1)
  let l : ℝ → ℝ := fun r =>
    Real.smoothTransition (3 * r) * Real.smoothTransition (3 - 3 * r)
  have ht : ∀ r, t r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hl : ∀ r, 0 ≤ l r ∧ l r ≤ 1 := fun r =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hh : ∀ s, 0 ≤ h s ∧ h s ≤ 2 * d := fun s => by
    have h1 := mul_le_one₀ (Real.smoothTransition.le_one (3 * s))
      (Real.smoothTransition.nonneg (3 - 3 * s)) (Real.smoothTransition.le_one _)
    have h2 := mul_nonneg (Real.smoothTransition.nonneg (3 * s))
      (Real.smoothTransition.nonneg (3 - 3 * s))
    constructor <;> simp only [h] <;> nlinarith
  have hsched : ∀ r, t r = 0 ∨ t r = 1 ∨ l r = 1 := fun r => by
    rcases le_total r (1 / 3) with hr | hr
    · exact Or.inl (Real.smoothTransition.zero_of_nonpos (by linarith))
    rcases le_total (2 / 3) r with hr' | hr'
    · exact Or.inr (Or.inl (Real.smoothTransition.one_of_one_le (by linarith)))
    refine Or.inr (Or.inr ?_)
    simp only [l, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * r by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 - 3 * r by linarith), mul_one]
  have hends : ∀ s, (∀ i, c i (settle s) = c' i (settle s)) ∨ 2 * d ≤ h s := fun s => by
    rcases le_total s (1 / 3) with hs | hs
    · exact Or.inl fun i => by rw [hst0 s hs, h₀]
    rcases le_total (2 / 3) s with hs' | hs'
    · exact Or.inl fun i => by rw [hst1 s hs', h₁]
    refine Or.inr ?_
    simp only [h, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * s by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 - 3 * s by linarith), mul_one, le_refl]
  let δ : ι → ℝ := fun i => if up i = true then 1 else 0
  let C : ι → ℝ × ℝ → ℂ := fun i q =>
    (1 - t q.2) • c i (settle q.1) + t q.2 • c' i (settle q.1) +
      ((δ i * (l q.2 * h q.1) : ℝ) : ℂ) * Complex.I
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hC : ∀ i, ContDiff ℝ ∞ (C i) := fun i => by
    have ct : ContDiff ℝ ∞ fun q : ℝ × ℝ => t q.2 :=
      hsm.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)
    have cl : ContDiff ℝ ∞ fun q : ℝ × ℝ => l q.2 :=
      (hsm.comp (contDiff_const.mul contDiff_snd)).mul
        (hsm.comp (contDiff_const.sub (contDiff_const.mul contDiff_snd)))
    have ch : ContDiff ℝ ∞ fun q : ℝ × ℝ => h q.1 :=
      contDiff_const.mul ((hsm.comp (contDiff_const.mul contDiff_fst)).mul
        (hsm.comp (contDiff_const.sub (contDiff_const.mul contDiff_fst))))
    exact (((contDiff_const.sub ct).smul ((hc i).comp (hst.comp contDiff_fst))).add
      (ct.smul ((hc' i).comp (hst.comp contDiff_fst)))).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (cl.mul ch))).mul contDiff_const)
  -- an upper point stays away from a lower one
  have key : ∀ i j, up i = true → up j = false → i ≠ j → ∀ q, 2 * d ≤ ‖C i q - C j q‖ := by
    rintro i j hi hj hij ⟨s, r⟩
    have e : C i (s, r) - C j (s, r) =
        (1 - t r) • (c i (settle s) - c j (settle s)) +
          t r • (c' i (settle s) - c' j (settle s)) + ((l r * h s : ℝ) : ℂ) * Complex.I := by
      simp only [C, δ, hi, hj, Bool.false_eq_true, if_true, if_false, smul_sub, zero_mul, one_mul,
        Complex.ofReal_zero, add_zero]
      ring
    rw [e]
    refine two_mul_le_norm_interpolate (hsep i j hij _) (hsep' i j hij _) ?_ ?_ (ht r) (hl r).1
      (hh s).1 ?_ (hsched r)
    · rw [Complex.sub_im]; linarith [(hup i j hi hj (settle s)).1]
    · rw [Complex.sub_im]; linarith [(hup i j hi hj (settle s)).2]
    · rcases hends s with h' | h'
      · exact Or.inl (by rw [h', h'])
      · exact Or.inr h'
  have hsepC : ∀ i j, i ≠ j → ∀ q, 2 * d ≤ ‖C i q - C j q‖ := by
    intro i j hij q
    rcases Bool.eq_false_or_eq_true (up i) with hi | hi <;>
      rcases Bool.eq_false_or_eq_true (up j) with hj | hj
    rotate_left
    · exact key i j hi hj hij q
    · rw [norm_sub_rev]; exact key j i hj hi (Ne.symm hij) q
    all_goals
      have e : ∀ i' j', up i' = up j' → (C i' q - C j' q).re =
          (1 - t q.2) * (c i' (settle q.1) - c j' (settle q.1)).re +
            t q.2 * (c' i' (settle q.1) - c' j' (settle q.1)).re := fun i' j' hu => by
        simp only [C, δ, hu, Complex.sub_re, Complex.add_re, Complex.smul_re, smul_eq_mul]
        ring
      have he : up i = up j := by rw [hi, hj]
      rcases hord i j hij he with ho | ho
      · refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
        rw [e i j he]
        nlinarith [ho (settle q.1), (ht q.2).1, (ht q.2).2]
      · rw [norm_sub_rev]
        refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
        rw [e j i he.symm]
        nlinarith [ho (settle q.1), (ht q.2).1, (ht q.2).2]
  have hinC : ∀ i q, ‖C i q‖ + d ≤ R := fun i q => by
    have hδ : 0 ≤ δ i ∧ δ i ≤ 1 := by simp only [δ]; split_ifs <;> norm_num
    have hx := mul_le_one₀ hδ.2 (hl q.2).1 (hl q.2).2
    have h3 : ‖((δ i * (l q.2 * h q.1) : ℝ) : ℂ) * Complex.I‖ ≤ 2 * d := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg hδ.1 (mul_nonneg (hl _).1 (hh _).1))]
      nlinarith [hh q.1, mul_nonneg hδ.1 (hl q.2).1]
    have h4 : ‖(1 - t q.2) • c i (settle q.1) + t q.2 • c' i (settle q.1)‖ ≤
        (1 - t q.2) * ‖c i (settle q.1)‖ + t q.2 * ‖c' i (settle q.1)‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (ht _).1,
        Real.norm_of_nonneg (sub_nonneg.2 (ht _).2)]
    have := norm_add_le ((1 - t q.2) • c i (settle q.1) + t q.2 • c' i (settle q.1))
      (((δ i * (l q.2 * h q.1) : ℝ) : ℂ) * Complex.I)
    simp only [C]
    nlinarith [hin i (settle q.1), hin' i (settle q.1), (ht q.2).1, (ht q.2).2]
  have t0 : t 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have t1 : t 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have l0 : l 0 = 0 := by simp [l, Real.smoothTransition.zero]
  have l1 : l 1 = 0 := by simp [l, Real.smoothTransition.zero]
  have q0 : h 0 = 0 := by simp [h, Real.smoothTransition.zero]
  have q1 : h 1 = 0 := by simp [h, Real.smoothTransition.zero]
  obtain ⟨K, K', hK, hK', hinv, k0, k1, kfix, kd⟩ :=
    (hF.reparam hst e0 e1).exists_isotopy (hG.reparam hst e0 e1) C hC ha hd hsepC hinC
      (fun i s => by simp [C, t0, l0]) (fun i s => by simp [C, t1, l1])
      (fun i r => by simp [C, e0, q0, h₀]; ring)
      fun i r => by simp [C, e1, q1, h₁]; ring
  exact ⟨K, K', hK, hK', hinv, k0, k1, kfix, fun i r v hv => by simpa [e0, e1] using kd i r v hv⟩

end BordismPresentation.Motion
