import Canon.Lemmas.CobordismLow.Plateau
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coloured cells in two groups of coordinates

A product of two spaces of tuples is covered, near a compact set, by boxes of a size `δx` in the
first coordinates and `δp` in the others, with smooth cut-offs, one on the middle of each box.
Boxes of the same parity in every coordinate are disjoint, and the derivatives of the cut-offs in
the first coordinates are bounded by a constant over `δx`, whatever `δp` is.

## Main results

* `CobordismGeneral.Engine.exists_cells`: the boxes and their cut-offs.
-/

open Set Filter Function
open CobordismLow
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Engine

variable {p d : ℕ}

/-- The box of a tuple of integers at two scales, as the integer parts of the scaled coordinates. -/
def cellOf (δx δp : ℝ) (z : (Fin p → ℝ) × (Fin d → ℝ)) : Fin p ⊕ Fin d → ℤ :=
  Sum.elim (fun i ↦ ⌊z.1 i / δx⌋) fun i ↦ ⌊z.2 i / δp⌋

/-- Finitely many boxes meet a bounded set. -/
theorem finite_image_cellOf {K : Set ((Fin p → ℝ) × (Fin d → ℝ))} (hK : Bornology.IsBounded K)
    {δx δp : ℝ} (hx : 0 < δx) (hp : 0 < δp) : (cellOf δx δp '' K).Finite := by
  obtain ⟨M, hM0, hM⟩ := hK.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge ((M / δx + 1) + (M / δp + 1))
  refine (Set.Finite.pi fun _ : Fin p ⊕ Fin d ↦ Set.finite_Icc (-(N : ℤ)) N).subset ?_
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
  rintro (i | i) _
  · exact key hx (((norm_le_pi_norm z.1 i).trans (norm_fst_le z)).trans (hM z hz)) (by linarith)
  · exact key hp (((norm_le_pi_norm z.2 i).trans (norm_snd_le z)).trans (hM z hz)) (by linarith)

/-- A product of plateaus on the space of tuples has a bounded derivative. -/
theorem exists_norm_fderiv_prod_plateau_le (p : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ u : Fin p → ℝ,
      ‖fderiv ℝ (fun v : Fin p → ℝ ↦ ∏ i, plateau (-(1 / 4)) 0 1 (5 / 4) (v i)) u‖ ≤ C := by
  let Φ : (Fin p → ℝ) → ℝ := fun v ↦ ∏ i, plateau (-(1 / 4)) 0 1 (5 / 4) (v i)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_prod fun i _ ↦ contDiff_plateau.comp (by fun_prop)
  have hs : HasCompactSupport Φ := HasCompactSupport.intro
    (isCompact_univ_pi fun _ : Fin p ↦ isCompact_Icc (a := -(1 / 4 : ℝ)) (b := 5 / 4))
    fun u hu ↦ by
      obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Set (Fin p)), u i ∉ Icc (-(1 / 4 : ℝ)) (5 / 4) := by
        simpa only [mem_univ_pi, mem_univ, true_and, not_forall] using hu
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (plateau_eq_zero (by norm_num) (by norm_num) fun h ↦ hi ⟨h.1.le, h.2.le⟩)
  obtain ⟨C, hC⟩ := (hΦ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hs.fderiv ℝ)
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- The cut-off of a cell along one coordinate vanishes off the interval of the cell. -/
theorem plateau_div_sub_eq_zero {k : ℤ} {δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∉ Icc (((k : ℝ) - 1 / 4) * δ) (((k : ℝ) + 5 / 4) * δ)) :
    plateau (-(1 / 4)) 0 1 (5 / 4) (t / δ - k) = 0 :=
  plateau_eq_zero (by norm_num) (by norm_num) fun h ↦ ht ⟨by
    have := mul_le_mul_of_nonneg_right h.1.le hδ.le
    rw [sub_mul, div_mul_cancel₀ _ hδ.ne'] at this
    linarith, by
    have := mul_le_mul_of_nonneg_right h.2.le hδ.le
    rw [sub_mul, div_mul_cancel₀ _ hδ.ne'] at this
    linarith⟩

/-- Intervals of cells along one coordinate of equal parities are disjoint. -/
theorem eq_of_even_sub_of_mem_interval {k k' : ℤ} {δ t : ℝ} (hδ : 0 < δ) (hpar : Even (k - k'))
    (ht : t ∈ Icc (((k : ℝ) - 1 / 4) * δ) (((k : ℝ) + 5 / 4) * δ))
    (ht' : t ∈ Icc (((k' : ℝ) - 1 / 4) * δ) (((k' : ℝ) + 5 / 4) * δ)) : k = k' := by
  obtain ⟨e, he⟩ := hpar
  have h₁ := le_of_mul_le_mul_right (ht.1.trans ht'.2) hδ
  have h₂ := le_of_mul_le_mul_right (ht'.1.trans ht.2) hδ
  have a₁ : k - k' < 2 := by exact_mod_cast (show ((k : ℝ) - k') < 2 by linarith)
  have a₂ : k' - k < 2 := by exact_mod_cast (show ((k' : ℝ) - k) < 2 by linarith)
  omega

/-- **Cells.** Boxes of sizes `δx` and `δp` in the two groups of coordinates, with cut-offs one on
a cover of a compact set: boxes of equal parities are disjoint, their points are near the set, and
the derivatives of the cut-offs in the first group are bounded by `C / δx`. -/
theorem exists_cells (p d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {K : Set ((Fin p → ℝ) × (Fin d → ℝ))}, IsCompact K → ∀ {δx δp : ℝ}, 0 < δx → 0 < δp →
      ∃ (cells : Finset (Fin p ⊕ Fin d → ℤ))
        (Q : (Fin p ⊕ Fin d → ℤ) → Set ((Fin p → ℝ) × (Fin d → ℝ)))
        (θ : (Fin p ⊕ Fin d → ℤ) → (Fin p → ℝ) × (Fin d → ℝ) → ℝ),
        (∀ k, IsCompact (Q k)) ∧ (∀ k, ContDiff ℝ ∞ (θ k)) ∧
        (∀ k z, θ k z ∈ Icc (0 : ℝ) 1) ∧ (∀ k z, z ∉ Q k → θ k z = 0) ∧
        (∀ z ∈ K, ∃ k ∈ cells, θ k z = 1) ∧
        (∀ k k', k ≠ k' → (∀ i, Even (k i - k' i)) → Disjoint (Q k) (Q k')) ∧
        (∀ k z z', z ∈ Q k → z' ∈ Q k → ‖z.1 - z'.1‖ ≤ 2 * δx ∧ ‖z.2 - z'.2‖ ≤ 2 * δp) ∧
        (∀ k ∈ cells, ∃ z ∈ K, z ∈ Q k) ∧
        ∀ (k : Fin p ⊕ Fin d → ℤ) (z : (Fin p → ℝ) × (Fin d → ℝ)),
          ‖fderiv ℝ (fun y ↦ θ k (y, z.2)) z.1‖ ≤ C / δx := by
  let χ : ℝ → ℝ := plateau (-(1 / 4)) 0 1 (5 / 4)
  obtain ⟨C, hC₀, hC⟩ := exists_norm_fderiv_prod_plateau_le p
  refine ⟨C, hC₀, fun {K} hK {δx δp} hx hp ↦ ?_⟩
  let I : ℤ → ℝ → Set ℝ := fun k δ ↦ Icc (((k : ℝ) - 1 / 4) * δ) (((k : ℝ) + 5 / 4) * δ)
  have hI : ∀ (k : ℤ) {δ t : ℝ}, 0 < δ → t ∉ I k δ → χ (t / δ - k) = 0 :=
    fun k _ _ hδ ht ↦ plateau_div_sub_eq_zero hδ ht
  have hIdiam : ∀ {k : ℤ} {δ t t' : ℝ}, 0 < δ → t ∈ I k δ → t' ∈ I k δ → ‖t - t'‖ ≤ 2 * δ :=
    fun {k δ t t'} hδ ht ht' ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [ht.1, ht.2, ht'.1, ht'.2]
  let Q : (Fin p ⊕ Fin d → ℤ) → Set ((Fin p → ℝ) × (Fin d → ℝ)) := fun k ↦
    (univ.pi fun i ↦ I (k (.inl i)) δx) ×ˢ univ.pi fun i ↦ I (k (.inr i)) δp
  let Φ : (Fin p → ℝ) → ℝ := fun u ↦ ∏ i, χ (u i)
  let shift : (Fin p ⊕ Fin d → ℤ) → (Fin p → ℝ) → Fin p → ℝ := fun k y ↦
    δx⁻¹ • y - fun i ↦ (k (.inl i) : ℝ)
  let θ : (Fin p ⊕ Fin d → ℤ) → (Fin p → ℝ) × (Fin d → ℝ) → ℝ := fun k z ↦
    Φ (shift k z.1) * ∏ i, χ (z.2 i / δp - k (.inr i))
  have hshift : ∀ k y i, shift k y i = y i / δx - k (.inl i) := fun k y i ↦ by
    simp [shift, div_eq_inv_mul]
  have hfloor : ∀ t : ℝ, t - ⌊t⌋ ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨sub_nonneg.2 (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
  have hone : ∀ z, θ (cellOf δx δp z) z = 1 := fun z ↦ by
    simp only [θ, Φ, hshift, cellOf, Sum.elim_inl, Sum.elim_inr, χ, plateau_eq_one
      (show -(1 / 4 : ℝ) < 0 by norm_num) (show (1 : ℝ) < 5 / 4 by norm_num) (hfloor _)]
    simp
  have hzero : ∀ k z, z ∉ Q k → θ k z = 0 := fun k z hz ↦ by
    rcases not_and_or.1 hz with h | h
    · obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Set (Fin p)), z.1 i ∉ I (k (.inl i)) δx := by
        simpa only [mem_univ_pi, mem_univ, true_and, not_forall] using h
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [hshift]; exact hI _ hx hi)) _
    · obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Set (Fin d)), z.2 i ∉ I (k (.inr i)) δp := by
        simpa only [mem_univ_pi, mem_univ, true_and, not_forall] using h
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (hI _ hp hi))
  have hprod : ∀ {ι : Type} [Fintype ι] (g : ι → ℝ), (∏ i, χ (g i)) ∈ Icc (0 : ℝ) 1 :=
    fun g ↦ ⟨Finset.prod_nonneg fun i _ ↦ plateau_mem_Icc.1,
      Finset.prod_le_one (fun i _ ↦ plateau_mem_Icc.1) fun i _ ↦ plateau_mem_Icc.2⟩
  have hfin := finite_image_cellOf hK.isBounded hx hp
  refine ⟨hfin.toFinset, Q, θ,
    fun k ↦ (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc),
    fun k ↦ ((contDiff_prod fun i _ ↦ contDiff_plateau.comp (contDiff_apply ℝ ℝ i)).comp
      (by fun_prop)).mul (contDiff_prod fun i _ ↦ contDiff_plateau.comp (by fun_prop)),
    fun k z ↦ ⟨mul_nonneg (hprod _).1 (hprod _).1,
      mul_le_one₀ (hprod _).2 (hprod _).1 (hprod _).2⟩,
    hzero, fun z hz ↦ ⟨cellOf δx δp z, hfin.mem_toFinset.2 ⟨z, hz, rfl⟩, hone z⟩,
    fun k k' hne hpar ↦ Set.disjoint_left.2 fun z hz hz' ↦ hne (funext (Sum.rec
      (fun i ↦ eq_of_even_sub_of_mem_interval hx (hpar _) (hz.1 i trivial) (hz'.1 i trivial))
      fun i ↦ eq_of_even_sub_of_mem_interval hp (hpar _) (hz.2 i trivial) (hz'.2 i trivial))),
    fun k z z' hz hz' ↦ ⟨(pi_norm_le_iff_of_nonneg (by linarith)).2 fun i ↦
        hIdiam hx (hz.1 i trivial) (hz'.1 i trivial),
      (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i ↦
        hIdiam hp (hz.2 i trivial) (hz'.2 i trivial)⟩,
    fun k hk ↦ ?_, fun k z ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hfin.mem_toFinset.1 hk
    exact ⟨z, hz, by_contra fun h ↦ zero_ne_one ((hzero _ z h).symm.trans (hone z))⟩
  · have hΦd : DifferentiableAt ℝ Φ (shift k z.1) :=
      (contDiff_prod fun i _ ↦ contDiff_plateau.comp (by fun_prop)).differentiable (by simp) _
    have hd := (hΦd.hasFDerivAt.comp z.1
      (((hasFDerivAt_id z.1).const_smul δx⁻¹).sub_const fun i ↦ (k (.inl i) : ℝ))).mul_const
        (∏ i, χ (z.2 i / δp - k (.inr i)))
    rw [show (fun y ↦ θ k (y, z.2)) = fun y ↦ (Φ ∘ fun y ↦ shift k y) y *
      ∏ i, χ (z.2 i / δp - k (.inr i)) from rfl, hd.fderiv]
    refine (norm_smul_le (α := ℝ) (β := (Fin p → ℝ) →L[ℝ] ℝ) _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hprod _).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hprod _).2).trans
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx), div_eq_mul_inv]
    exact mul_le_mul (hC _)
      (mul_le_of_le_one_right (inv_pos.2 hx).le ContinuousLinearMap.norm_id_le)
      (by positivity) hC₀

end CobordismGeneral.Engine
