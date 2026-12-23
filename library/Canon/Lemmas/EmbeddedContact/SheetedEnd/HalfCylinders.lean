/-
Functions with several values near a closed orbit as half-cylinders.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Cycles
import Canon.Lemmas.EmbeddedContact.Ends.Convergence

/-!
# Half-cylinders

A function with several values near a closed orbit consists of finitely many disjoint holomorphic
half-cylinders.

## Main result

* `EmbeddedContact.Ends.IsSheeted.exists_halfCylinders`
-/

open Complex Filter Topology Function Metric Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ} {u : ℝ × ℝ → ℝ × ℝ × ℂ} {d : ℕ}

/-- The height on a half-cylinder tends to infinity. -/
theorem IsHalfCylinder.tendsto_fst (hK : IsTubeStructure K)
    (hn : Injective (loopOperator hK.isSymmetricLoop)) (hu : IsHalfCylinder K s₀ u) :
    Tendsto (fun z => (u z).1) (comap Prod.fst atTop) atTop := by
  obtain ⟨δ, hδ, a, ha⟩ := hu.exists_hasDecay hK hn
  refine tendsto_atTop.2 fun S => ?_
  filter_upwards [(ha.tendsto hδ).eventually (ball_mem_nhds _ one_pos),
    tendsto_comap.eventually (eventually_gt_atTop (S + 1 - a))] with z h2 h3
  have h4 := (norm_fst_le _).trans_lt (mem_ball_zero_iff.1 h2)
  rw [Prod.fst_sub, Real.norm_eq_abs, abs_lt] at h4
  linarith [h4.1]

/-- **A function with several values consists of half-cylinders.** -/
theorem IsSheeted.exists_halfCylinders (hK : IsFibredTube K) (hn : IsNondegenerateTube n K)
    (h : IsSheeted K s₀ y y') : ∃ (l : ℕ) (d : Fin l → ℕ) (u : Fin l → ℝ × ℝ → ℝ × ℝ × ℂ) (S : ℝ),
      (∀ c, 0 < d c ∧ IsHalfCylinder (pulledBack (d c) K) S (u c) ∧
        Tendsto (fun z => (u c z).1) (comap Prod.fst atTop) atTop ∧ ∀ z : ℝ × ℝ, S < z.1 →
          s₀ < (stretch (d c) (u c z)).1 ∧
          Injective (y ((stretch (d c) (u c z)).1, (stretch (d c) (u c z)).2.1)) ∧
          (stretch (d c) (u c z)).2.2 ∈
            range (y ((stretch (d c) (u c z)).1, (stretch (d c) (u c z)).2.1))) ∧
      (∀ (c c' : Fin l) (z z' : ℝ × ℝ) (k : ℤ), S < z.1 → S < z'.1 →
        stretch (d c) (u c z) = stretch (d c') (u c' z') + (0, (k : ℝ), 0) →
          c = c' ∧ ∃ k' : ℤ, z = z' + (0, (k' : ℝ))) ∧
      ∀ s, ∀ᶠ x in comap Prod.fst atTop, Injective (y x) ∧
        ∃ σ : ((c : Fin l) × Fin (d c)) ≃ Fin n, ∀ p, ∃ z : ℝ × ℝ, s < z.1 ∧
          stretch (d p.1) (u p.1 z) = (x.1, x.2 + ((p.2 : ℕ) : ℝ), y x (σ p)) := by
  obtain ⟨l, d, g, s₁, hd, hdn, hu, hy⟩ := h.exists_strands hK hn
  choose u hu hus hui using hu
  have hd' (c : Fin l) : (d c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hd c).ne'
  have h0 (c : Fin l) := (hu c).tendsto_fst (isFibredTube_pulledBack hK
    (Int.natCast_ne_zero.2 (hd c).ne')).toIsTubeStructure (hn _ (hd c)
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans hdn.le) _)
  have h1 (c : Fin l) : ∀ᶠ z in comap Prod.fst atTop, s₁ < z.1 ∧
      max s₀ s₁ < (stretch (d c) (u c z)).1 ∧ (u c z).2.2 = g c ((u c z).1, (u c z).2.1) ∧
      ∀ k : ℤ, g c ((u c z).1, (u c z).2.1 + k) = g c ((u c z).1, (u c z).2.1) := by
    obtain ⟨σ₀, hσ₀⟩ := (hus c).exists_periodic
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop s₁), (hus c).eventually_eq,
      (h0 c).eventually_gt_atTop (max (max s₀ s₁) 0), (h0 c).eventually_gt_atTop σ₀]
      with z hz h3 h4 h5
    refine ⟨hz, ?_, h3, fun k => ?_⟩
    · have h6 : (1 : ℝ) ≤ d c := Nat.one_le_cast.2 (hd c)
      have h7 := (le_max_right _ _).trans_lt h4
      exact ((le_max_left _ _).trans_lt h4).trans_le (le_mul_of_one_le_left h7.le h6)
    · have h6 : Function.Periodic (fun t => g c ((u c z).1, t)) 1 := fun t => hσ₀ _ t h5
      simpa using h6.int_mul k (u c z).2.1
  obtain ⟨S, hS⟩ := eventually_atTop.1 (eventually_comap.1 (eventually_all.2 h1))
  have hS' (c : Fin l) (z : ℝ × ℝ) (hz : S < z.1) := hS z.1 hz.le z rfl c
  have hS0 (c : Fin l) : s₁ < S := (hS S le_rfl (S, 0) rfl c).1
  refine ⟨l, d, u, S, fun c => ⟨hd c, (hu c).mono (hS0 c).le, h0 c, fun z hz => ?_⟩,
    fun c c' z z' k hz hz' e => ?_, fun s => ?_⟩
  · obtain ⟨h2, h3, h4, -⟩ := hS' c z hz
    have h5 : s₁ < (stretch (d c) (u c z)).1 := (le_max_right _ _).trans_lt h3
    obtain ⟨h6, σ, h7⟩ := hy ((stretch (d c) (u c z)).1, (stretch (d c) (u c z)).2.1) h5
    refine ⟨(le_max_left _ _).trans_lt h3, h6, σ ⟨c, 0, hd c⟩, ?_⟩
    rw [h7, strand]
    simp [stretch_apply, hd', h4, mul_div_cancel_left₀]
  · obtain ⟨h2, -, h4, h5⟩ := hS' c z hz
    obtain ⟨h2', h3', h4', -⟩ := hS' c' z' hz'
    have hk : (0 : ℤ) < d c := Int.natCast_pos.2 (hd c)
    have hr := Int.emod_lt_of_pos k hk
    have hr0 := Int.toNat_of_nonneg (Int.emod_nonneg k hk.ne')
    have hkr : (k : ℝ) = d c * (k / d c : ℤ) + ((k % d c).toNat : ℝ) := by
      have h7 := Int.mul_ediv_add_emod k (d c)
      rw [← hr0] at h7
      exact_mod_cast h7.symm
    obtain ⟨h6, σ, h7⟩ := hy ((stretch (d c') (u c' z')).1, (stretch (d c') (u c' z')).2.1)
      ((le_max_right _ _).trans_lt h3')
    have e1 : (d c : ℝ) * (u c z).1 = d c' * (u c' z').1 := by
      simpa [stretch_apply] using congrArg (·.1) e
    have e2 : (d c : ℝ) * (u c z).2.1 = d c' * (u c' z').2.1 + k := by
      simpa [stretch_apply] using congrArg (·.2.1) e
    have e3 : (u c z).2.2 = (u c' z').2.2 := by
      simpa [stretch_apply] using congrArg (·.2.2) e
    have h8 := σ.injective (h6 (a₁ := σ ⟨c, (k % d c).toNat, by lia⟩) (a₂ := σ ⟨c', 0, hd c'⟩) (by
      rw [h7, h7, strand, strand]
      simp only [stretch_apply, Nat.cast_zero, add_zero, mul_div_cancel_left₀ _ (hd' _)]
      rw [← h4', ← e3, h4, ← h5 (-(k / d c)), ← e1, mul_div_cancel_left₀ _ (hd' _)]
      congr 2
      rw [div_eq_iff (hd' c)]
      push_cast
      linarith))
    obtain ⟨rfl, h9⟩ := Sigma.mk.inj_iff.1 h8
    have h10 : (k % d c).toNat = 0 := congrArg Fin.val (eq_of_heq h9)
    rw [h10, Nat.cast_zero, add_zero] at hkr
    refine ⟨rfl, k / d c, hui c h2 (by simpa using h2') ?_⟩
    rw [(hu c).map_add_int _ _ h2', ← stretch_inv_stretch (hd' c) (u c z), e, map_add,
      stretch_inv_stretch (hd' c), hkr]
    simp [stretch_apply, hd' c]
  · have h2 (p : (c : Fin l) × Fin (d c)) : ∀ᶠ x : ℝ × ℝ in comap Prod.fst atTop, ∃ z : ℝ × ℝ,
        s < z.1 ∧ stretch (d p.1) (u p.1 z) =
          (x.1, x.2 + ((p.2 : ℕ) : ℝ), strand (g p.1) (d p.1) p.2 x) := by
      have h3 : Tendsto (fun x : ℝ × ℝ => (x.1 / d p.1, (x.2 + ((p.2 : ℕ) : ℝ)) / d p.1))
          (comap Prod.fst atTop) (comap Prod.fst atTop) :=
        tendsto_comap_iff.2 (tendsto_comap.atTop_div_const (Nat.cast_pos.2 (hd p.1)))
      filter_upwards [h3.eventually ((hus p.1).eventually_exists s)] with x ⟨z, hz, h4⟩
      refine ⟨z, hz, ?_⟩
      rw [h4, stretch_apply, mul_div_cancel₀ _ (hd' _), mul_div_cancel₀ _ (hd' _)]
      rfl
    filter_upwards [eventually_all.2 h2, tendsto_comap.eventually (eventually_gt_atTop s₁)]
      with x h3 hx
    obtain ⟨h4, σ, h5⟩ := hy x hx
    exact ⟨h4, σ, fun p => h5 p ▸ h3 p⟩

end EmbeddedContact.Ends
