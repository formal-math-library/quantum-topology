/-
Functions with several values near a closed orbit have finitely many singular points.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Jensen
import Canon.Lemmas.EmbeddedContact.SheetedEnd.SingularEnergy

/-!
# Finitely many singular points

Each point where values of a function with several values come together has a fixed amount of
energy, and the energy of the function is finite. So there are no such points at large heights.

## Main result

* `EmbeddedContact.Ends.IsSheeted.exists_forall_injective`
-/

open Filter Function MeasureTheory Metric Set Topology

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

theorem IsSheeted.separationEnergy_add_one (h : IsSheeted K s₀ y y') (R T : ℝ) (x : ℝ × ℝ) :
    separationEnergy R T y y' (x + (0, 1)) = separationEnergy R T y y' x := by
  obtain ⟨s, t⟩ := x
  simp [separationEnergy, h.map_add_one s t]

/-- The energy in two periods. -/
theorem IsSheeted.setIntegral_separationEnergy_le (h : IsSheeted K s₀ y y') {R T C s₁ : ℝ}
    (hT : 0 ≤ T) (hi : IntegrableOn (separationEnergy R T y y') (Icc s₁ T ×ˢ Icc 0 1))
    (hC : ∫ x in Icc s₁ T ×ˢ Icc 0 1, separationEnergy R T y y' x ≤ C) :
    IntegrableOn (separationEnergy R T y y') (Icc s₁ T ×ˢ Icc 0 2) ∧
      ∫ x in Icc s₁ T ×ˢ Icc 0 2, separationEnergy R T y y' x ≤ 2 * C := by
  have hm : MeasurePreserving (· + ((0, 1) : ℝ × ℝ)) := measurePreserving_add_right
    ((MeasureTheory.volume : Measure ℝ).prod MeasureTheory.volume) (0, 1)
  have he := (MeasurableEquiv.addRight ((0, 1) : ℝ × ℝ)).measurableEmbedding
  have h1 : (separationEnergy R T y y') ∘ (· + ((0, 1) : ℝ × ℝ)) = separationEnergy R T y y' :=
    funext (h.separationEnergy_add_one R T)
  have h2 : (· + ((0, 1) : ℝ × ℝ)) ⁻¹' (Icc s₁ T ×ˢ Ioc 1 2) = Icc s₁ T ×ˢ Ioc 0 1 := by
    ext ⟨s, t⟩
    simp only [mem_preimage, Prod.mk_add_mk, add_zero, mem_prod, mem_Icc, mem_Ioc]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  have h3 : Icc s₁ T ×ˢ Ioc (0 : ℝ) 1 ⊆ Icc s₁ T ×ˢ Icc 0 1 := prod_mono_right Ioc_subset_Icc_self
  have h4 : IntegrableOn (separationEnergy R T y y') (Icc s₁ T ×ˢ Ioc 1 2) := by
    rw [← hm.integrableOn_comp_preimage he, h1, h2]
    exact hi.mono_set h3
  have h5 : ∫ x in Icc s₁ T ×ˢ Ioc 1 2, separationEnergy R T y y' x ≤ C := by
    rw [← hm.setIntegral_preimage_emb he, h2]
    refine le_trans (le_of_eq ?_) ((setIntegral_mono_set hi (ae_of_all _ fun x =>
      separationEnergy_nonneg hT x) h3.eventuallyLE).trans hC)
    exact integral_congr_ae (ae_of_all _ fun x => congrFun h1 x)
  have h6 : Icc s₁ T ×ˢ Icc (0 : ℝ) 2 = Icc s₁ T ×ˢ Icc 0 1 ∪ Icc s₁ T ×ˢ Ioc 1 2 := by
    rw [← prod_union, Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)]
  rw [h6]
  refine ⟨hi.union h4, ?_⟩
  rw [setIntegral_union _ (measurableSet_Icc.prod measurableSet_Ioc) hi h4]
  · linarith
  · exact Disjoint.set_prod_right (disjoint_left.2 fun t h h' => not_lt.2 h.2 h'.1) _ _

/-- **Finitely many singular points**: the values are different at large heights. -/
theorem IsSheeted.exists_forall_injective (hK : IsFibredTube K) (hn : IsNondegenerateTube n K)
    (h : IsSheeted K s₀ y y') : ∃ S, ∀ x : ℝ × ℝ, S < x.1 → Injective (y x) := by
  obtain ⟨R, C, s₁, hs, hC⟩ := h.exists_integral_separationEnergy_le hK hn
  obtain ⟨c, hc, hE⟩ := exists_pos_le_integral_separationEnergy n
  by_contra! hS
  have h1 (S : ℝ) : ∃ x : ℝ × ℝ, S < x.1 ∧ x.2 ∈ Ico (1 / 2 : ℝ) (1 / 2 + 1) ∧
      ¬Injective (y x) := by
    obtain ⟨⟨s, t⟩, h1, h2⟩ := hS S
    obtain ⟨t', h3, h4⟩ := Function.Periodic.exists_mem_Ico (f := fun t => y (s, t))
      (fun t => (h.map_add_one s t).1) one_pos t (1 / 2)
    exact ⟨(s, t'), h1, h3, by rwa [← h4]⟩
  choose g hg1 hg2 hg3 using h1
  let x : ℕ → ℝ × ℝ := fun k => k.rec (g (s₁ + 1)) fun _ p => g (p.1 + 1)
  have hx (k : ℕ) : ∃ S, x k = g S := by
    cases k with
    | zero => exact ⟨_, rfl⟩
    | succ k => exact ⟨_, rfl⟩
  have hx1 (k : ℕ) : (x k).1 + 1 < (x (k + 1)).1 := hg1 _
  have hx2 {k l : ℕ} (hkl : k < l) : (x k).1 + 1 < (x l).1 := by
    induction l, hkl using Nat.le_induction with
    | base => exact hx1 k
    | succ l _ ih => linarith [hx1 l]
  have hx3 (k : ℕ) : s₁ + 1 < (x k).1 := by
    have h0 : s₁ + 1 < (x 0).1 := hg1 _
    cases k with
    | zero => exact h0
    | succ k => linarith [hx2 k.succ_pos]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / c)
  rw [div_lt_iff₀ hc] at hN
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.range N, ∀ᶠ T in atTop,
      c ≤ ∫ x' in ball (x k) r, separationEnergy R T y y' x' := by
    refine (Finset.eventually_all _).2 fun k _ => hE K s₀ y y' h (x k) (by linarith [hx3 k]) ?_ R
    obtain ⟨S, hS⟩ := hx k
    exact hS ▸ hg3 S
  obtain ⟨r, hr, hr0, hr1⟩ := (hr.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  obtain ⟨T, hT, hT1, hT2⟩ := (((Finset.eventually_all _).2 hr).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop ((x N).1)))).exists
  obtain ⟨h2, h3⟩ := h.setIntegral_separationEnergy_le (by linarith) (hC T hT1).1 (hC T hT1).2
  have h4 (k : ℕ) (hk : k ∈ Finset.range N) : ball (x k) r ⊆ Icc s₁ T ×ˢ Icc 0 2 := by
    intro p hp
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hp
    obtain ⟨S, hS⟩ := hx k
    have := hg2 S
    rw [← hS] at this
    have h5 := hx2 (Finset.mem_range.1 hk)
    have h6 := hx3 k
    exact ⟨⟨by linarith, by linarith⟩, by linarith [this.1], by linarith [this.2]⟩
  have h5 := setIntegral_mono_set h2 (ae_of_all _ fun x => separationEnergy_nonneg (by linarith) x)
    (iUnion₂_subset h4).eventuallyLE
  rw [integral_biUnion_finset _ (fun k _ => measurableSet_ball) ?_
    (fun k hk => h2.mono_set (h4 k hk))] at h5
  · have h6 := Finset.sum_le_sum hT
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h6
    linarith
  · intro k _ l _ hkl
    refine ball_disjoint_ball ?_
    rw [Prod.dist_eq]
    refine le_trans ?_ (le_max_left _ _)
    rw [Real.dist_eq]
    rcases hkl.lt_or_gt with hkl | hkl
    · rw [abs_sub_comm]
      exact le_trans (by linarith [hx2 hkl]) (le_abs_self _)
    · exact le_trans (by linarith [hx2 hkl]) (le_abs_self _)

end EmbeddedContact.Ends
