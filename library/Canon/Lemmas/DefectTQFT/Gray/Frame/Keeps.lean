import Canon.Lemmas.DefectTQFT.Gray.Engine.Pictured
import Canon.Lemmas.DefectTQFT.Gray.Frame.Orientation

/-!
# Maps between frames keep marks

A map between frames that carries one picture to another keeps the marks, as soon as the surfaces
of the first are seen inside lanes only.

## Main results

* `DefectTQFT.keepsMarks_frameMap`.
-/

noncomputable section

open Set Function

namespace DefectTQFT

universe u

variable {L : Fin 4 → Type u} {y₁ d₁ : ℝ} {a a' B : ℝ × ℝ × ℝ → ℝ} {c : ℝ → ℝ}
  {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {n : ℕ} {b : ℕ → ℝ × ℝ → ℝ}

/-- A map between frames that carries one picture to another keeps the marks if the surfaces of
the first lie in the lanes. -/
theorem keepsMarks_frameMap (hT : IsPiecewiseAffine T) (hT' : IsPiecewiseAffine T.symm)
    (ha : Continuous a) (hma : ∀ y z, StrictMono fun x => a (x, y, z))
    (hma' : ∀ y z, StrictMono fun x => a' (x, y, z)) (hc : StrictMono c)
    (hTq : ∀ q, a' (T q 0, T q 1, T q 2) = a (q 0, q 1, q 2) ∧
      T q 1 = B (a (q 0, q 1, q 2), q 1, q 2) ∧ T q 2 = c (q 2))
    (hB₁ : ∀ u z y, y₁ ≤ y → B (u, y, z) = y + d₁)
    (hB : ∀ l ≤ n, ∀ u ∈ Icc (2 * (l : ℝ)) (2 * l + 1), ∀ y z, B (u, y, z) = b l (y, z))
    (hb : ∀ l ≤ n, ∀ z, StrictMono fun y => b l (y, z))
    {X : Set (Fin 3 → ℝ)} {μ μ' : (Fin 3 → ℝ) → Mark L} (e : ∀ q ∈ X, μ' (T q) = μ q)
    (hsurf : ∀ q ∈ X, (μ q).stratum.1 = 2 →
      ∃ l ≤ n, a (q 0, q 1, q 2) ∈ Icc (2 * (l : ℝ)) (2 * l + 1)) :
    KeepsMarks T X μ μ' where
  isPiecewiseAffine := hT
  isPiecewiseAffine_symm := hT'
  stratum_eq v hv := by rw [e v hv]
  pos := by
    intro σ k q hq h0
    rcases k with _ | k
    · simp [markVolume] at h0
    have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    simp only [markVolume, List.append_nil] at h0 ⊢
    rw [← (hq _ he).2.2, e _ (hq _ he).1]
    refine orientValue_frameMap_pos hT hma hma' hc hTq hB₁ _ q (fun w hw => (hq w hw).2.2)
      (fun x hx => ?_) h0
    obtain ⟨l, hl, hTl⟩ := exists_lane_of_hull ha hTq hB q fun w hw => by
      refine hsurf _ (hq w hw).1 ?_
      rw [(hq w hw).2.1, ← (hq _ he).2.1, hx]
      rfl
    exact ⟨b l, hb l hl, hTl⟩

end DefectTQFT

end
