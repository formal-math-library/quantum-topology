import Canon.Lemmas.CobordismLow.Plateau
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Coloured cells covering a compact set of parameters

The space of a real number and a vector of `d` coordinates is covered, near a compact set, by
finitely many boxes of given size with smooth cut-offs, one on the middle of each box. Boxes of
the same parity in every coordinate are disjoint, so there are `2 ^ (d + 1)` colours, and the
derivatives of the cut-offs in the real number are bounded by a universal constant over its size.

## Main results

* `CobordismLow.exists_cells`: the boxes and their cut-offs.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow

/-- The boxes of given sizes with a point in a bounded set are finitely many. -/
theorem finite_image_floor {d : ℕ} {K : Set (ℝ × (Fin d → ℝ))} (hK : Bornology.IsBounded K)
    {δx δp : ℝ} (hx : 0 < δx) (hp : 0 < δp) :
    ((fun z : ℝ × (Fin d → ℝ) ↦
      (Fin.cons ⌊z.1 / δx⌋ fun i ↦ ⌊z.2 i / δp⌋ : Fin (d + 1) → ℤ)) '' K).Finite := by
  obtain ⟨M, hM0, hM⟩ := hK.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge ((M / δx + 1) + (M / δp + 1))
  refine (Set.Finite.pi fun _ : Fin (d + 1) ↦ Set.finite_Icc (-(N : ℤ)) N).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have key : ∀ {t δ : ℝ}, 0 < δ → |t| ≤ M → M / δ + 1 ≤ N → ⌊t / δ⌋ ∈ Icc (-(N : ℤ)) N := by
    intro t δ hδ ht hN'
    have h : |t / δ| ≤ M / δ := by
      rw [abs_div, abs_of_pos hδ]
      exact div_le_div_of_nonneg_right ht hδ.le
    rw [abs_le] at h
    exact ⟨Int.le_floor.2 (by push_cast; linarith), Int.floor_le_iff.2 (by push_cast; linarith)⟩
  have := div_nonneg hM0.le hx.le
  have := div_nonneg hM0.le hp.le
  intro i _
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · exact key hx ((norm_fst_le z).trans (hM z hz)) (by linarith)
  · exact key hp (((norm_le_pi_norm z.2 i).trans (norm_snd_le z)).trans (hM z hz)) (by linarith)

/-- Boxes of sizes `δx` in the real number and `δp` in each coordinate, with cut-offs one on a
cover of a compact set: boxes of equal parities are disjoint, their points are near the set, and
the derivatives of the cut-offs in the real number are bounded by `C / δx`. -/
theorem exists_cells : ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℕ} {K : Set (ℝ × (Fin d → ℝ))}, IsCompact K →
    ∀ {δx δp : ℝ}, 0 < δx → 0 < δp →
      ∃ (cells : Finset (Fin (d + 1) → ℤ))
        (Q : (Fin (d + 1) → ℤ) → Set (ℝ × (Fin d → ℝ)))
        (θ : (Fin (d + 1) → ℤ) → ℝ × (Fin d → ℝ) → ℝ),
        (∀ k, IsCompact (Q k)) ∧ (∀ k, ContDiff ℝ ∞ (θ k)) ∧
        (∀ k z, θ k z ∈ Icc (0 : ℝ) 1) ∧ (∀ k z, z ∉ Q k → θ k z = 0) ∧
        (∀ z ∈ K, ∃ k ∈ cells, θ k z = 1) ∧
        (∀ k k', k ≠ k' → (∀ i, Even (k i - k' i)) → Disjoint (Q k) (Q k')) ∧
        (∀ k z z', z ∈ Q k → z' ∈ Q k → |z.1 - z'.1| ≤ 2 * δx ∧ ‖z.2 - z'.2‖ ≤ 2 * δp) ∧
        (∀ k ∈ cells, ∃ z ∈ K, z ∈ Q k) ∧
        ∀ (k : Fin (d + 1) → ℤ) (z : ℝ × (Fin d → ℝ)),
          |deriv (fun y ↦ θ k (y, z.2)) z.1| ≤ C / δx := by
  let χ : ℝ → ℝ := plateau (-(1 / 4)) 0 1 (5 / 4)
  obtain ⟨C, hC₀, hC⟩ := exists_abs_deriv_plateau_le (a := -(1 / 4 : ℝ)) (a' := 0) (b' := 1)
    (b := 5 / 4) (by norm_num) (by norm_num)
  refine ⟨C, hC₀, fun {d K} hK {δx δp} hx hp ↦ ?_⟩
  let I : ℤ → ℝ → Set ℝ := fun k δ ↦ Icc (((k : ℝ) - 1 / 4) * δ) (((k : ℝ) + 5 / 4) * δ)
  have hI : ∀ (k : ℤ) {δ t : ℝ}, 0 < δ → t ∉ I k δ → χ (t / δ - k) = 0 := fun k δ t hδ ht ↦
    plateau_eq_zero (by norm_num) (by norm_num) fun h ↦ ht ⟨by
      have := mul_le_mul_of_nonneg_right h.1.le hδ.le
      rw [sub_mul, div_mul_cancel₀ _ hδ.ne'] at this
      linarith, by
      have := mul_le_mul_of_nonneg_right h.2.le hδ.le
      rw [sub_mul, div_mul_cancel₀ _ hδ.ne'] at this
      linarith⟩
  have hIsep : ∀ {k k' : ℤ} {δ t : ℝ}, 0 < δ → Even (k - k') → t ∈ I k δ → t ∈ I k' δ →
      k = k' := fun {k k' δ t} hδ ⟨e, he⟩ ht ht' ↦ by
    have h₁ := le_of_mul_le_mul_right (ht.1.trans ht'.2) hδ
    have h₂ := le_of_mul_le_mul_right (ht'.1.trans ht.2) hδ
    have a₁ : k - k' < 2 := by exact_mod_cast (show ((k : ℝ) - k') < 2 by linarith)
    have a₂ : k' - k < 2 := by exact_mod_cast (show ((k' : ℝ) - k) < 2 by linarith)
    omega
  let Q : (Fin (d + 1) → ℤ) → Set (ℝ × (Fin d → ℝ)) := fun k ↦
    I (k 0) δx ×ˢ univ.pi fun i ↦ I (k i.succ) δp
  let θ : (Fin (d + 1) → ℤ) → ℝ × (Fin d → ℝ) → ℝ := fun k z ↦
    χ (z.1 / δx - k 0) * ∏ i, χ (z.2 i / δp - k i.succ)
  let cellOf : ℝ × (Fin d → ℝ) → Fin (d + 1) → ℤ := fun z ↦
    Fin.cons ⌊z.1 / δx⌋ fun i ↦ ⌊z.2 i / δp⌋
  have hfloor : ∀ t : ℝ, t - ⌊t⌋ ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨sub_nonneg.2 (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
  have hone : ∀ z, θ (cellOf z) z = 1 := fun z ↦ by
    simp only [θ, cellOf, Fin.cons_zero, Fin.cons_succ, χ, plateau_eq_one
      (show -(1 / 4 : ℝ) < 0 by norm_num) (show (1 : ℝ) < 5 / 4 by norm_num) (hfloor _)]
    simp
  have hzero : ∀ k z, z ∉ Q k → θ k z = 0 := fun k z hz ↦ by
    rcases not_and_or.1 hz with h | h
    · exact mul_eq_zero_of_left (hI _ hx h) _
    · obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Set (Fin d)), z.2 i ∉ I (k i.succ) δp := by
        simpa [mem_univ_pi] using h
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (hI _ hp hi))
  have hfin : (cellOf '' K).Finite := finite_image_floor hK.isBounded hx hp
  refine ⟨hfin.toFinset, Q, θ,
    fun k ↦ isCompact_Icc.prod (isCompact_univ_pi fun i ↦ isCompact_Icc),
    fun k ↦ (contDiff_plateau.comp (by fun_prop)).mul
      (contDiff_prod fun i _ ↦ contDiff_plateau.comp (by fun_prop)),
    fun k z ↦ ?_, hzero, fun z hz ↦ ⟨cellOf z, hfin.mem_toFinset.2 ⟨z, hz, rfl⟩, hone z⟩,
    fun k k' hne hpar ↦ ?_, fun k z z' hz hz' ↦ ⟨?_, ?_⟩, fun k hk ↦ ?_, fun k z ↦ ?_⟩
  · exact ⟨mul_nonneg plateau_mem_Icc.1 (Finset.prod_nonneg fun i _ ↦ plateau_mem_Icc.1),
      mul_le_one₀ plateau_mem_Icc.2 (Finset.prod_nonneg fun i _ ↦ plateau_mem_Icc.1)
        (Finset.prod_le_one (fun i _ ↦ plateau_mem_Icc.1) fun i _ ↦ plateau_mem_Icc.2)⟩
  · refine Set.disjoint_left.2 fun z hz hz' ↦ hne (funext (Fin.cases ?_ fun i ↦ ?_))
    · exact hIsep hx (hpar 0) hz.1 hz'.1
    · exact hIsep hp (hpar _) (hz.2 i trivial) (hz'.2 i trivial)
  · rw [abs_le]
    constructor <;> nlinarith [hz.1.1, hz.1.2, hz'.1.1, hz'.1.2]
  · refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i ↦ ?_
    have h := hz.2 i trivial
    have h' := hz'.2 i trivial
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [h.1, h.2, h'.1, h'.2]
  · obtain ⟨z, hz, rfl⟩ := hfin.mem_toFinset.1 hk
    exact ⟨z, hz, by_contra fun h ↦ zero_ne_one ((hzero _ z h).symm.trans (hone z))⟩
  · have hd : HasDerivAt (fun y ↦ θ k (y, z.2))
        (deriv χ (z.1 / δx - k 0) * (1 / δx) * ∏ i, χ (z.2 i / δp - k i.succ)) z.1 :=
      ((((contDiff_plateau.differentiable (by simp)).differentiableAt.hasDerivAt).comp z.1
        (((hasDerivAt_id z.1).div_const δx).sub_const (k 0 : ℝ))).mul_const
          (∏ i, χ (z.2 i / δp - k i.succ)) :)
    rw [hd.deriv, abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hx), mul_assoc]
    refine (mul_le_mul (hC _) (mul_le_of_le_one_right (one_div_pos.2 hx).le ?_) (by positivity)
      hC₀).trans_eq (by ring)
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ plateau_mem_Icc.1)]
    exact Finset.prod_le_one (fun i _ ↦ plateau_mem_Icc.1) fun i _ ↦ plateau_mem_Icc.2

end CobordismLow
