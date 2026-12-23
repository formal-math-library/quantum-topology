/-
The pyramid over the cube as a convex body.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Body

/-!
# The pyramid over the cube

The points `(u, t)` with `0 ≤ t ≤ ε * (1 - ‖u‖)` form a convex body seen from `(0, ε / 2)`; its
boundary is the base together with the graph of the upper bound.

## Main definitions and results

* `Canon.Ends.tentFunctionals`, `Canon.Ends.isBody_tent`: the pyramid.
-/

noncomputable section

open Set

namespace Canon.Ends

variable {d : ℕ}

/-- The functionals of the facets of the pyramid of height `ε`: `none` for the base, the others
for the facets over those of the cube. -/
def tentFunctional (ε : ℝ) : Option (Fin d × Bool) → ((Fin d → ℝ) × ℝ) →ᴬ[ℝ] ℝ
  | none => ContinuousAffineMap.const ℝ _ 1 -
      ((2 / ε) • ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ).toContinuousAffineMap
  | some q => ((2 / ε) • ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ +
      (2 * cond q.2 (1 : ℝ) (-1)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) q.1).comp
          (ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ)).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ _ 1

/-- The functionals of the pyramid of height `ε`. -/
def tentFunctionals (d : ℕ) (ε : ℝ) : Set (((Fin d → ℝ) × ℝ) →ᴬ[ℝ] ℝ) :=
  range (tentFunctional ε)

variable {ε : ℝ} [NeZero d]

/-- The norm of a point of a power of the line is a coordinate up to sign. -/
theorem exists_norm_eq_signed (u : Fin d → ℝ) : ∃ i b, ‖u‖ = cond b (1 : ℝ) (-1) * u i := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ |u j|) Finset.univ_nonempty
  have hn : ‖u‖ = |u i| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j ↦ hi j (Finset.mem_univ j))
    ((Real.norm_eq_abs _).ge.trans (norm_le_pi_norm u i))
  rcases abs_choice (u i) with hs | hs
  · exact ⟨i, true, by simp [hn, hs]⟩
  · exact ⟨i, false, by simp [hn, hs]⟩

omit [NeZero d] in
/-- A coordinate up to sign is at most the norm. -/
theorem signed_le_norm (u : Fin d → ℝ) (i : Fin d) (b : Bool) :
    cond b (1 : ℝ) (-1) * u i ≤ ‖u‖ := by
  have := abs_le.1 ((Real.norm_eq_abs _).ge.trans (norm_le_pi_norm u i))
  cases b <;> simp <;> linarith

/-- The pyramid is a body seen from the middle of its axis. -/
theorem isBody_tent (hε : 0 < ε) :
    IsBody ((0 : Fin d → ℝ), ε / 2) (tentFunctionals d ε) ∧
      body (tentFunctionals d ε) = {p | 0 ≤ p.2 ∧ p.2 ≤ ε * (1 - ‖p.1‖)} ∧
      bodyBoundary (tentFunctionals d ε) =
        {p | 0 ≤ p.2 ∧ p.2 ≤ ε * (1 - ‖p.1‖) ∧ (p.2 = 0 ∨ p.2 = ε * (1 - ‖p.1‖))} := by
  have hnone : ∀ p : (Fin d → ℝ) × ℝ, tentFunctional ε none p = 1 - 2 / ε * p.2 := fun p ↦ by
    simp [tentFunctional]
  have hsome : ∀ (i : Fin d) b (p : (Fin d → ℝ) × ℝ),
      tentFunctional ε (some (i, b)) p = 2 / ε * p.2 + 2 * cond b (1 : ℝ) (-1) * p.1 i - 1 :=
    fun i b p ↦ by simp [tentFunctional]
  have hdiv : ∀ x : ℝ, ε * (2 / ε * x) = 2 * x := fun x ↦ by field_simp
  have hnone_le : ∀ p : (Fin d → ℝ) × ℝ,
      (tentFunctional ε none p ≤ 1 ↔ 0 ≤ p.2) ∧ (tentFunctional ε none p = 1 ↔ p.2 = 0) := by
    intro p
    rw [hnone]
    have := hdiv p.2
    refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩⟩
    · nlinarith [this]
    · nlinarith [this]
    · nlinarith [this]
  have hsome_le : ∀ i b (p : (Fin d → ℝ) × ℝ),
      (tentFunctional ε (some (i, b)) p ≤ 1 ↔ p.2 ≤ ε * (1 - cond b (1 : ℝ) (-1) * p.1 i)) ∧
      (tentFunctional ε (some (i, b)) p = 1 ↔ p.2 = ε * (1 - cond b (1 : ℝ) (-1) * p.1 i)) := by
    intro i b p
    rw [hsome]
    have := hdiv p.2
    refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · nlinarith [this]
    · nlinarith [this]
    · nlinarith [this]
    · nlinarith [this]
  have hcoord : ∀ (p : (Fin d → ℝ) × ℝ),
      (∀ i b, p.2 ≤ ε * (1 - cond b (1 : ℝ) (-1) * p.1 i)) ↔ p.2 ≤ ε * (1 - ‖p.1‖) := fun p ↦ by
    refine ⟨fun h ↦ ?_, fun h i b ↦
      h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (signed_le_norm _ i b) _) hε.le)⟩
    obtain ⟨i, b, hib⟩ := exists_norm_eq_signed p.1
    exact hib ▸ h i b
  have hbody : body (tentFunctionals d ε) = {p | 0 ≤ p.2 ∧ p.2 ≤ ε * (1 - ‖p.1‖)} := by
    ext p
    simp only [body, tentFunctionals, forall_mem_range, Option.forall, mem_ofPred_eq,
      (hnone_le p).1, Prod.forall, (hsome_le _ _ p).1, hcoord]
  refine ⟨⟨finite_range _, ?_, ?_⟩, hbody, ?_⟩
  · rintro _ ⟨_ | ⟨i, b⟩, rfl⟩
    · rw [hnone]
      field_simp
      ring
    · rw [hsome]
      simp only [Pi.zero_apply, mul_zero, add_zero]
      field_simp
      ring
  · rw [hbody]
    refine (((isCompact_closedBall (0 : Fin d → ℝ) 1).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := ε))).of_isClosed_subset ?_ ?_)
    · exact (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd (by fun_prop))
    · rintro ⟨u, t⟩ ⟨ht, htu⟩
      have hu : ‖u‖ ≤ 1 := by nlinarith
      exact ⟨by simpa using hu, ht, htu.trans (by nlinarith [norm_nonneg u])⟩
  · ext p
    rw [bodyBoundary, hbody]
    simp only [tentFunctionals, exists_range_iff, Option.exists, (hnone_le p).2, Prod.exists,
      (hsome_le _ _ p).2, mem_ofPred_eq, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun hle ↦ or_congr_right ?_
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨i, b, h⟩
      exact le_antisymm hle
        (h ▸ mul_le_mul_of_nonneg_left (sub_le_sub_left (signed_le_norm _ i b) _) hε.le)
    · obtain ⟨i, b, hib⟩ := exists_norm_eq_signed p.1
      exact ⟨i, b, hib ▸ h⟩

end Canon.Ends
