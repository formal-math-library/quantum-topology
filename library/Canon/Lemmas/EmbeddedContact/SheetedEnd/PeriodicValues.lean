/-
The values of a holomorphic curve near a closed orbit as periodic functions.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LeadingTerm
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Cycles

/-!
# The values near a closed orbit as periodic functions

Far out the values of a holomorphic curve near a nondegenerate closed orbit are those of finitely
many functions of height and angle, which close up after several periods and decay exponentially.

## Main results

* `EmbeddedContact.Ends.HasDecay.comp_div`: decay in other units.
* `EmbeddedContact.Ends.IsSheeted.exists_periodic`: the functions.
-/

open Asymptotics Filter Function Set

noncomputable section

namespace EmbeddedContact.Ends

/-- **Exponential decay** in other units of height and angle. -/
theorem HasDecay.comp_div {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {δ c d : ℝ}
    {f : ℝ × ℝ → F} (h : HasDecay δ f) (hc : 0 < c) (hd : d ≠ 0) :
    HasDecay (δ / c) fun z => f (z.1 / c, z.2 / d) := by
  let L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := .equivOfInverse
    ((c⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (d⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (d • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun z => by ext <;> simp [hc.ne', hd]) fun z => by ext <;> simp [hc.ne', hd]
  have hL (z : ℝ × ℝ) : L z = (z.1 / c, z.2 / d) := by
    ext <;> simp [L, div_eq_inv_mul]
  have hf : (fun z : ℝ × ℝ => f (z.1 / c, z.2 / d)) = f ∘ L := funext fun z => by
    rw [comp_apply, hL]
  have h1 : Tendsto L (comap Prod.fst atTop) (comap Prod.fst atTop) := by
    refine tendsto_comap_iff.2 ((tendsto_comap.atTop_div_const hc).congr fun z => ?_)
    rw [comp_apply, hL]
  refine ⟨?_, fun n => ?_⟩
  · obtain ⟨s₀, hs₀⟩ := h.exists_contDiffOn
    refine ⟨c * s₀, hf ▸ hs₀.comp L.contDiff.contDiffOn fun z hz => ?_⟩
    rw [mem_ofPred_eq, hL]
    exact (lt_div_iff₀' hc).2 hz
  · have h2 := (h.isBigO n).comp_tendsto h1
    refine IsBigO.trans (.of_bound (∏ _i : Fin n, ‖(L : ℝ × ℝ →L[ℝ] ℝ × ℝ)‖)
      (.of_forall fun z => ?_)) (h2.congr_right fun z => ?_)
    · have h3 := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (L z)) n
      rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h3
      rw [hf, h3, mul_comm]
      exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    · rw [comp_apply, hL]
      ring_nf

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- **The values far out** are those of finitely many functions that close up after several periods
and decay exponentially. -/
theorem IsSheeted.exists_periodic (hK : IsFibredTube K) (hn : IsNondegenerateTube n K)
    (h : IsSheeted K s₀ y y') : ∃ (l : ℕ) (q : Fin l → ℕ) (ζ : Fin l → ℝ × ℝ → ℂ),
      (∀ c, 0 < q c ∧ (∃ δ > 0, HasDecay δ (ζ c)) ∧ ∀ s t, ζ c (s, t + q c) = ζ c (s, t)) ∧
      ∑ c, q c = n ∧ ∀ᶠ s in atTop, ∀ t,
        (∀ z, z ∈ range (y (s, t)) ↔ ∃ c, ∃ k : ℤ, z = ζ c (s, t + k)) ∧
        ∀ c c' (k : ℤ), ζ c (s, t) = ζ c' (s, t + k) → c = c' ∧ (q c : ℤ) ∣ k := by
  obtain ⟨l, q, g, s₁, hq, hqn, hg, hy⟩ := h.exists_strands hK hn
  choose u hu hug _ using hg
  choose σ₀ hσ₀ using fun c => (hug c).exists_periodic
  obtain ⟨S, hS⟩ := (Set.finite_range fun c => q c * σ₀ c).bddAbove
  have hq' (c : Fin l) : (0 : ℝ) < q c := Nat.cast_pos.2 (hq c)
  let ζ (c : Fin l) (x : ℝ × ℝ) : ℂ := if max s₁ S < x.1 then g c (x.1 / q c, x.2 / q c) else 0
  have hζ {c : Fin l} {s : ℝ} (hs : max s₁ S < s) (t : ℝ) : ζ c (s, t) = g c (s / q c, t / q c) :=
    if_pos hs
  have hζq (c : Fin l) (s t : ℝ) (k : ℤ) : ζ c (s, t + k * q c) = ζ c (s, t) := by
    by_cases hs : max s₁ S < s
    · have h1 : Periodic (fun τ => g c (s / q c, τ)) 1 := fun τ => hσ₀ c _ τ <|
        (lt_div_iff₀' (hq' c)).2 ((hS (mem_range_self c)).trans_lt ((le_max_right _ _).trans_lt hs))
      rw [hζ hs, hζ hs, add_div, mul_div_cancel_right₀ _ (hq' c).ne']
      simpa using h1.int_mul k (t / q c)
    · exact (if_neg hs).trans (if_neg hs).symm
  refine ⟨l, q, ζ, fun c => ⟨hq c, ?_, fun s t => by simpa using hζq c s t 1⟩, hqn, ?_⟩
  · have hc : (q c : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (hq c).ne'
    obtain ⟨g', hg', δ, hδ, h1⟩ := (hu c).exists_isSheet
      (isTubeStructure_pulledBack hK.toIsTubeStructure hc)
      (hn (q c) (hq c) ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)).trans hqn.le) _)
    refine ⟨δ / q c, div_pos hδ (hq' c), ((h1.congr ((hug c).eventuallyEq hg')).comp_div (hq' c)
      (hq' c).ne').congr ?_⟩
    filter_upwards [eventually_lt_fst (max s₁ S)] with x hx using if_pos hx
  · filter_upwards [eventually_gt_atTop (max s₁ S)] with s hs t
    obtain ⟨hi, σ, hσ⟩ := hy (s, t) ((le_max_left _ _).trans_lt hs)
    have h1 (c : Fin l) (k : ℤ) : ∃ j : Fin (q c), (j : ℤ) = k % q c ∧
        y (s, t) (σ ⟨c, j⟩) = ζ c (s, t + k) := by
      have h2 : (0 : ℤ) < q c := Nat.cast_pos.2 (hq c)
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k h2.ne')
      refine ⟨⟨j, by exact_mod_cast hj ▸ Int.emod_lt_of_pos k h2⟩, hj.symm, (hσ _).trans ?_⟩
      have h3 : (k : ℝ) = j + (k / q c : ℤ) * q c := by
        exact_mod_cast (hj ▸ (Int.emod_add_ediv_mul k (q c)).symm)
      rw [h3, ← add_assoc, hζq, hζ hs]
      rfl
    refine ⟨fun z => ⟨?_, ?_⟩, fun c c' k h2 => ?_⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨⟨c, j⟩, rfl⟩ := σ.surjective i
      exact ⟨c, j, (hσ _).trans (hζ hs _).symm⟩
    · rintro ⟨c, k, rfl⟩
      obtain ⟨j, -, hj⟩ := h1 c k
      exact ⟨_, hj⟩
    · obtain ⟨j, hj, h3⟩ := h1 c 0
      obtain ⟨j', hj', h4⟩ := h1 c' k
      simp only [Int.cast_zero, add_zero] at h3
      obtain ⟨rfl, h5⟩ := Sigma.mk.inj_iff.1 (σ.injective (hi (h3.trans (h2.trans h4.symm))))
      refine ⟨rfl, Int.dvd_of_emod_eq_zero ?_⟩
      rw [← hj', ← eq_of_heq h5, hj, Int.zero_emod]

end EmbeddedContact.Ends
