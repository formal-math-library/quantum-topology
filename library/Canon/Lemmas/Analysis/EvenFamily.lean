/-
Smooth families of even functions are smooth functions of the square.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Division

/-!
# Even functions with a parameter

## Main results

* `EvenFamily.exists_contDiff_comp_sq`: a smooth family of even functions is a smooth family of
  functions of the square (Whitney's theorem with a parameter).
* `EvenFamily.exists_contDiff_eq_add_smul`: a smooth family of functions is the sum of an even and
  an odd one, both given by smooth families of functions of the square.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace EvenFamily

variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [CompleteSpace W]

/-- The derivative of a family of even functions is the variable times a family of even
functions. -/
theorem exists_fderiv_eq_smul {f : P × ℝ → W} (hf : ContDiff ℝ ∞ f)
    (he : ∀ p x, f (p, -x) = f (p, x)) :
    ∃ h : P × ℝ → W, ContDiff ℝ ∞ h ∧ (∀ p x, h (p, -x) = h (p, x)) ∧
      ∀ q, fderiv ℝ f q (0, 1) = q.2 • h q := by
  have hd : ContDiff ℝ ∞ fun q => fderiv ℝ f q (0, 1) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hline (p : P) (x : ℝ) : HasDerivAt (fun x => f (p, x)) (fderiv ℝ f (p, x) (0, 1)) x :=
    (hf.differentiable (by simp) (p, x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x p).prodMk (hasDerivAt_id x))
  have ho (p : P) (x : ℝ) : fderiv ℝ f (p, -x) (0, 1) = -fderiv ℝ f (p, x) (0, 1) := by
    have h1 := (hline p (-x)).scomp x (hasDerivAt_neg x)
    rw [show (fun x => f (p, x)) ∘ Neg.neg = fun x => f (p, x) from funext fun x => he p x] at h1
    rw [← h1.unique (hline p x), neg_one_smul, neg_neg]
  obtain ⟨h, hh, hfh, -⟩ := QuantisationTheory.BVBFV.exists_eq_smul_of_zero_at_zero hd fun p => by
    have h1 : (2 : ℝ) • fderiv ℝ f (p, 0) (0, 1) = 0 := by
      rw [two_smul, add_eq_zero_iff_eq_neg, ← ho p 0, neg_zero]
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
  refine ⟨h, hh, fun p x => ?_, hfh⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [neg_zero]
  · have h1 := ho p x
    rw [hfh, hfh, neg_smul, neg_inj] at h1
    exact smul_right_injective W hx h1

/-- The functions of the square that belong to a family of even functions are smooth up to the
origin. -/
theorem contDiffOn_comp_sqrt (n : ℕ) : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {f : P × ℝ → W}, ContDiff ℝ ∞ f → (∀ p x, f (p, -x) = f (p, x)) →
      ContDiffOn ℝ n (fun q : P × ℝ => f (q.1, √q.2)) (univ ×ˢ Ici 0) := by
  have hs : Continuous fun q : P × ℝ => (q.1, √q.2) :=
    continuous_fst.prodMk (Real.continuous_sqrt.comp continuous_snd)
  induction n with
  | zero =>
    intro W _ _ _ f hf _
    exact contDiffOn_zero.2 (hf.continuous.comp hs).continuousOn
  | succ n ih =>
    intro W _ _ _ f hf he
    obtain ⟨h, hh, hhe, hfh⟩ := exists_fderiv_eq_smul hf he
    -- the derivative in the parameters and that in the square
    let A : P × ℝ → P →L[ℝ] W := fun q => fderiv ℝ f q ∘L .inl ℝ P ℝ
    have hA : ContDiff ℝ ∞ A := (hf.fderiv_right (by simp)).clm_comp contDiff_const
    have hAe (p : P) (x : ℝ) : A (p, -x) = A (p, x) := by
      have hx (x : ℝ) : HasFDerivAt (fun p => f (p, x)) (A (p, x)) p :=
        (hf.differentiable (by simp) (p, x)).hasFDerivAt.comp p (hasFDerivAt_prodMk_left p x)
      have h1 := hx (-x)
      simp only [he] at h1
      exact h1.unique (hx x)
    let L : P × ℝ → P × ℝ →L[ℝ] W := fun q =>
      A q ∘L .fst ℝ P ℝ + (ContinuousLinearMap.snd ℝ P ℝ).smulRight ((2⁻¹ : ℝ) • h q)
    have hL : ContDiff ℝ ∞ L := by
      refine (hA.clm_comp contDiff_const).add ?_
      exact (ContinuousLinearMap.smulRightL ℝ (P × ℝ) W (.snd ℝ P ℝ)).contDiff.comp
        (contDiff_const.smul hh)
    have hLe (p : P) (x : ℝ) : L (p, -x) = L (p, x) := by
      simp only [L, hAe, hhe]
    have hpos : ∀ q ∈ (univ : Set P) ×ˢ Ioi (0 : ℝ),
        HasFDerivAt (fun q : P × ℝ => f (q.1, √q.2)) (L (q.1, √q.2)) q := by
      rintro ⟨p, t⟩ ⟨-, ht : 0 < t⟩
      have h1 : HasFDerivAt (fun q : P × ℝ => (q.1, √q.2))
          ((ContinuousLinearMap.fst ℝ P ℝ).prod ((1 / (2 * √t)) • .snd ℝ P ℝ)) (p, t) :=
        hasFDerivAt_fst.prodMk (HasFDerivAt.sqrt (f := Prod.snd) (x := (p, t)) hasFDerivAt_snd
          ht.ne')
      refine ((hf.differentiable (by simp) (p, √t)).hasFDerivAt.comp (p, t) h1).congr_fderiv ?_
      ext v
      · simp [L, A]
      · have h2 : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
        have h3 : fderiv ℝ f (p, √t) (0, 1 / (2 * √t)) = (2⁻¹ : ℝ) • h (p, √t) := by
          rw [show ((0 : P), 1 / (2 * √t)) = (1 / (2 * √t)) • ((0 : P), (1 : ℝ)) by simp, map_smul,
            hfh, smul_smul]
          congr 1
          field_simp
        simpa [L, A, Prod.mk_zero_zero] using h3
    have hder : ∀ q ∈ (univ : Set P) ×ˢ Ici (0 : ℝ), HasFDerivWithinAt
        (fun q : P × ℝ => f (q.1, √q.2)) (L (q.1, √q.2)) (univ ×ˢ Ici 0) q := by
      intro q _
      have h1 := hasFDerivWithinAt_closure_of_tendsto_fderiv (s := univ ×ˢ Ioi (0 : ℝ)) (x := q)
        (fun q hq => (hpos q hq).differentiableAt.differentiableWithinAt)
        (convex_univ.prod (convex_Ioi 0)) (isOpen_univ.prod isOpen_Ioi)
        (fun q _ => (hf.continuous.comp hs).continuousWithinAt)
        ((((hL.continuous.comp hs).tendsto q).mono_left nhdsWithin_le_nhds).congr'
          (eventually_nhdsWithin_of_forall fun q hq => (hpos q hq).fderiv.symm))
      rwa [closure_prod_eq, closure_univ, closure_Ioi] at h1
    have hu : UniqueDiffOn ℝ ((univ : Set P) ×ˢ Ici (0 : ℝ)) :=
      uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hu]
    exact ⟨fun q hq => (hder q hq).differentiableWithinAt, fun h => absurd h (by simp),
      (ih hL hLe).congr fun q hq => (hder q hq).fderivWithin (hu q hq)⟩

/-- **Whitney's theorem on even functions, with a parameter**: a smooth family of even functions is
a smooth family of functions of the square. -/
theorem exists_contDiff_comp_sq [FiniteDimensional ℝ P] {f : P × ℝ → W} (hf : ContDiff ℝ ∞ f)
    (he : ∀ p x, f (p, -x) = f (p, x)) :
    ∃ A : P × ℝ → W, ContDiff ℝ ∞ A ∧ ∀ p x, f (p, x) = A (p, x ^ 2) := by
  obtain ⟨A, hA, hAf⟩ := SeeleyExtension.exists_contDiffOn_extension_Ici convex_univ
    (by rw [interior_univ]; exact univ_nonempty) isClosed_univ 0
    (contDiffOn_infty.2 fun n => contDiffOn_comp_sqrt n hf he)
  rw [univ_prod_univ, contDiffOn_univ] at hA
  refine ⟨A, hA, fun p x => ?_⟩
  rw [hAf p (mem_univ p) _ (sq_nonneg x), Real.sqrt_sq_eq_abs]
  rcases abs_choice x with h | h <;> rw [h]
  exact (he p x).symm

/-- A smooth family of functions is the sum of an even and an odd one, both given by smooth families
of functions of the square. -/
theorem exists_contDiff_eq_add_smul [FiniteDimensional ℝ P] {f : P × ℝ → W}
    (hf : ContDiff ℝ ∞ f) : ∃ A B : P × ℝ → W, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
      ∀ p x, f (p, x) = A (p, x ^ 2) + x • B (p, x ^ 2) := by
  have hn : ContDiff ℝ ∞ fun q : P × ℝ => f (q.1, -q.2) :=
    hf.comp (contDiff_fst.prodMk contDiff_snd.neg)
  obtain ⟨A, hA, hAf⟩ := exists_contDiff_comp_sq (f := fun q => (2⁻¹ : ℝ) • (f q + f (q.1, -q.2)))
    (contDiff_const.smul (hf.add hn)) fun p x => by rw [neg_neg, add_comm]
  -- the odd part is the variable times an even function
  obtain ⟨h, hh, hoh, -⟩ := QuantisationTheory.BVBFV.exists_eq_smul_of_zero_at_zero
    (F := fun q => (2⁻¹ : ℝ) • (f q - f (q.1, -q.2))) (contDiff_const.smul (hf.sub hn))
    fun p => by simp
  obtain ⟨B, hB, hBh⟩ := exists_contDiff_comp_sq hh fun p x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [neg_zero]
    · refine smul_right_injective W hx ?_
      have h1 := hoh (p, x)
      have h2 := hoh (p, -x)
      simp only [neg_neg] at h1 h2
      simp only
      rw [← h1, ← neg_inj, ← neg_smul, ← h2, ← smul_neg, neg_sub]
  refine ⟨A, B, hA, hB, fun p x => ?_⟩
  rw [← hAf, ← hBh, ← hoh (p, x), ← smul_add]
  simp only
  rw [add_add_sub_cancel, ← two_smul ℝ, smul_smul]
  norm_num

end EvenFamily
