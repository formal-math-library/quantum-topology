/-
Product immersions exist in every positive dimension.
-/
import Canon.Lemmas.Analysis.PuncturedTorus.Step
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Product immersions in every dimension

In dimension one the annulus immersion `(x, t) ↦ (e^{-t} sin 2πx, 1 - e^{-t} cos 2πx)` is joined
near the integers linearly to the translations; the step adds one dimension at a time.

## Main results

* `PuncturedTorus.exists_isProductImmersion`.
-/

open Filter Set
open scoped Topology ContDiff Real

noncomputable section

namespace PuncturedTorus

private def diagonal : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ)

@[simp] private theorem diagonal_apply (s : ℝ) (i : Fin 1) : diagonal s i = s := rfl

private def annulus (p : EuclideanSpace ℝ (Fin 1) × ℝ) : EuclideanSpace ℝ (Fin 1) × ℝ :=
  (diagonal (Real.exp (-p.2) * Real.sin (2 * π * p.1 0)),
    1 - Real.exp (-p.2) * Real.cos (2 * π * p.1 0))

private def flatten (τ : ℝ) (p : EuclideanSpace ℝ (Fin 1) × ℝ) : EuclideanSpace ℝ (Fin 1) × ℝ :=
  (1 - Real.smoothTransition τ) • annulus p +
    Real.smoothTransition τ • (p.1 - intVec (fun _ => round (p.1 0)), p.2)

private theorem contDiff_annulus : ContDiff ℝ ∞ annulus := by
  have hX : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 1) × ℝ => 2 * π * p.1 0 :=
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst)
  have hE : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 1) × ℝ => Real.exp (-p.2) :=
    contDiff_snd.neg.exp
  exact (diagonal.contDiff.comp (hE.mul hX.sin)).prodMk (contDiff_const.sub (hE.mul hX.cos))

/-- The derivative of a convex combination of the annulus immersion and a translation. -/
private theorem injective_fderiv_combination {σ : ℝ} (c : EuclideanSpace ℝ (Fin 1) × ℝ)
    {p : EuclideanSpace ℝ (Fin 1) × ℝ}
    (h : σ = 0 ∨ 0 < σ ∧ σ ≤ 1 ∧ 0 < Real.cos (2 * π * p.1 0)) :
    Function.Injective (fderiv ℝ (fun q => (1 - σ) • annulus q + σ • (q - c)) p) := by
  have hX : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) × ℝ => 2 * π * q.1 0)
      ((2 * π) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)) p :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)).hasFDerivAt).const_mul _
  have hE : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) × ℝ => Real.exp (-q.2)) _ p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).neg.exp
  have hF : HasFDerivAt (fun q => (1 - σ) • annulus q + σ • (q - c)) _ p :=
    ((((diagonal.hasFDerivAt).comp p (hE.mul hX.sin)).prodMk
      ((hasFDerivAt_const (1 : ℝ) p).sub (hE.mul hX.cos))).const_smul (1 - σ)).add
        (((hasFDerivAt_id p).sub_const c).const_smul σ)
  rw [hF.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set A := (1 - σ) * Real.exp (-p.2) with hAdef
  set C := Real.cos (2 * π * p.1 0)
  set S := Real.sin (2 * π * p.1 0)
  have h1 : (2 * π * A * C + σ) * v.1 0 - A * S * v.2 = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × ℝ => z.1 0) hv
    simp [C, S] at this
    simp only [hAdef, C, S]
    linear_combination this
  have h2 : (A * C + σ) * v.2 + 2 * π * A * S * v.1 0 = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × ℝ => z.2) hv
    simp [C, S] at this
    simp only [hAdef, C, S]
    linear_combination this
  have hfin : v.1 0 = 0 ∧ v.2 = 0 := by
    rcases h with rfl | ⟨hσ, hσ1, hC⟩
    · have hA : A ≠ 0 := by simp [hAdef, Real.exp_ne_zero]
      have hCS : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      have e1 : 2 * π * A * v.1 0 = 0 := by
        linear_combination C * h1 + S * h2 - 2 * π * A * v.1 0 * hCS
      have e2 : A * v.2 = 0 := by
        linear_combination -S * h1 + C * h2 - A * v.2 * hCS
      exact ⟨(mul_eq_zero.1 e1).resolve_left (by positivity),
        (mul_eq_zero.1 e2).resolve_left hA⟩
    · have hA : 0 ≤ A := mul_nonneg (by linarith) (Real.exp_nonneg _)
      have e : 2 * π * (2 * π * A * C + σ) * v.1 0 ^ 2 + (A * C + σ) * v.2 ^ 2 = 0 := by
        linear_combination 2 * π * v.1 0 * h1 + v.2 * h2
      have p1 : 0 < 2 * π * (2 * π * A * C + σ) := by positivity
      have p2 : 0 < A * C + σ := by positivity
      obtain ⟨q1, q2⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 e
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 q1).resolve_left p1.ne'),
        pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 q2).resolve_left p2.ne')⟩
  refine Prod.ext ?_ hfin.2
  ext i
  rw [Fin.eq_zero i]
  exact hfin.1

/-- A product immersion of the strip in dimension one. -/
theorem exists_isProductImmersion_one :
    ∃ g : EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1) × ℝ, ∃ r,
      IsProductImmersion g r := by
  set O : Set (EuclideanSpace ℝ (Fin 1) × ℝ) := {p | |p.1 0 - round (p.1 0)| < 1 / 8} with hOdef
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin 1) × ℝ => p.1 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_fst
  have hO : IsOpen O := isOpen_lt (continuous_abs_sub_round.comp hc) continuous_const
  have hloc : ∀ p₀ ∈ O, ∀ᶠ p in 𝓝 p₀, ∀ τ, flatten τ p = (1 - Real.smoothTransition τ) •
      annulus p + Real.smoothTransition τ • (p - (intVec (fun _ => round (p₀.1 0)), (0 : ℝ))) := by
    intro p₀ hp
    have hnear : ∀ᶠ p : EuclideanSpace ℝ (Fin 1) × ℝ in 𝓝 p₀,
        |p.1 0 - (round (p₀.1 0) : ℝ)| < 1 / 2 :=
      (isOpen_lt (hc.sub continuous_const).abs continuous_const).mem_nhds
        (show |p₀.1 0 - (round (p₀.1 0) : ℝ)| < 1 / 2 from lt_trans hp (by norm_num))
    filter_upwards [hnear] with p h τ
    have hk : round (p.1 0) = round (p₀.1 0) := by
      rw [abs_lt] at h
      rw [round_eq, Int.floor_eq_iff]
      constructor <;> linarith
    simp only [flatten, hk]
    congr 2
    ext <;> simp
  have hper : ∀ x k t, annulus (x + intVec k, t) = annulus (x, t) := fun x k t => by
    simp [annulus, mul_add, mul_comm (2 * π) (k 0 : ℝ)]
  refine exists_isProductImmersion_of_homotopy (G₀ := annulus) (H := flatten) (O := O)
    (r := 3 / 8) (η := 1) (by norm_num) (by norm_num) one_pos hper (fun x => ?_) hO ?_ ?_ ?_ ?_
    ?_ ?_
  · refine ⟨Eventually.of_forall fun _ => contDiff_annulus.contDiffAt, ?_⟩
    simpa using injective_fderiv_combination (σ := 0) 0 (p := (x, (0 : ℝ))) (Or.inl rfl)
  · intro x t hx _
    have h : (3 / 8 : ℝ) ^ 2 < puncDist x ^ 2 := pow_lt_pow_left₀ hx (by norm_num) two_ne_zero
    rw [puncDist_sq, Fin.sum_univ_one] at h
    have h' : (3 / 8 : ℝ) < |Int.fract (x 0) - 1 / 2| := by
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)]
      exact sq_lt_sq.1 h
    show |x 0 - round (x 0)| < 1 / 8
    rw [abs_sub_round_eq_min]
    rcases lt_abs.1 h' with h5 | h5
    · exact (min_le_right _ _).trans_lt (by linarith)
    · exact (min_le_left _ _).trans_lt (by linarith)
  · intro τ x k t
    have hk : (fun i : Fin 1 => k i) = fun _ => k 0 := funext fun i => by rw [Fin.eq_zero i]
    simp only [flatten, hper, PiLp.add_apply, intVec_apply, round_add_intCast]
    congr 3
    ext i
    rw [Fin.eq_zero i]
    simp
  · intro τ p hp
    refine ContDiffAt.congr_of_eventuallyEq ?_
      (((continuous_snd.tendsto (τ, p)).eventually (hloc p hp)).mono fun q hq => hq q.1)
    have hσ : ContDiffAt ℝ ∞ (fun q : ℝ × (EuclideanSpace ℝ (Fin 1) × ℝ) =>
        Real.smoothTransition q.1) (τ, p) :=
      Real.smoothTransition.contDiffAt.comp (τ, p) contDiffAt_fst
    exact ((contDiffAt_const.sub hσ).smul
      (contDiff_annulus.contDiffAt.comp (τ, p) contDiffAt_snd)).add
        (hσ.smul (contDiffAt_snd.sub contDiffAt_const))
  · intro τ p hp
    rw [EventuallyEq.fderiv_eq (f := fun q => (1 - Real.smoothTransition τ) • annulus q +
      Real.smoothTransition τ • (q - (intVec (fun _ => round (p.1 0)), (0 : ℝ))))
      ((hloc p hp).mono fun q hq => hq τ)]
    refine injective_fderiv_combination _ ?_
    rcases (Real.smoothTransition.nonneg τ).eq_or_lt with h | h
    · exact Or.inl h.symm
    refine Or.inr ⟨h, Real.smoothTransition.le_one τ, ?_⟩
    have h8 : |p.1 0 - round (p.1 0)| < 1 / 8 := hp
    rw [show 2 * π * p.1 0 = 2 * π * (p.1 0 - round (p.1 0)) + round (p.1 0) * (2 * π) by ring,
      Real.cos_add_int_mul_two_pi]
    rw [abs_lt] at h8
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
  · intro p hp
    simp [flatten, Real.smoothTransition.zero]
  · intro p hp _
    simp [flatten, Real.smoothTransition.one]

/-- **Product immersions exist** in every positive dimension. -/
theorem exists_isProductImmersion (m : ℕ) :
    ∃ g : EuclideanSpace ℝ (Fin (m + 1)) × ℝ → EuclideanSpace ℝ (Fin (m + 1)) × ℝ, ∃ r,
      IsProductImmersion g r := by
  induction m with
  | zero => exact exists_isProductImmersion_one
  | succ m ih =>
    obtain ⟨g, r, hg⟩ := ih
    exact hg.exists_succ

end PuncturedTorus

end
