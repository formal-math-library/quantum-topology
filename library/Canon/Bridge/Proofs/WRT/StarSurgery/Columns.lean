import Canon.Bridge.Proofs.WRT.StarSurgery.LeadingTerm

/-!
# The leading term in the numbers of the tubes

When each of the three chains has first column `(pᵢ, qᵢ)` up to a common sign, the leading term of
Witten's invariant of the presented manifold is the one of the numbers `pᵢ`, `qᵢ`.

## Main results

* `WRT.IsWittenValue.tendsto_sub_starLeadingTerm_of_columns`
-/

noncomputable section

open Filter Canon
open scoped Manifold ContDiff Real Topology

namespace WRT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {T : Canon.ClosedOrientedManifold 3} {Φ : M ≃ₘ^∞⟮I, 𝓡 3⟯ T.carrier}
  {L : SpatialFramedLink} {cs : Fin 3 → List ℤ}
  {e : Fin (seifertStrands (List.ofFn cs) 0) ≃ Fin L.numComponents}

/-- **The leading term of Witten's invariant of a Seifert manifold** over the sphere with three
tubes and non-zero Euler number, in the numbers of the tubes. -/
theorem IsWittenValue.tendsto_sub_starLeadingTerm_of_columns {Z : ℕ → ℂ}
    (hZ : ∀ᶠ r in atTop, IsWittenValue r M o (Z r))
    (hΦ : o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ) (hL : T.IsPresentedBy L)
    (he : L.IsSeifertModel (List.ofFn cs) 0 e)
    (ht : ∀ i t, t <:+ cs i → chainMatrix t 0 0 ≠ 0) (p : Fin 3 → ℕ) (q : Fin 3 → ℤ)
    (hcol : ∀ i, (chainMatrix (cs i) 0 0 = p i ∧ chainMatrix (cs i) 1 0 = q i) ∨
      (chainMatrix (cs i) 0 0 = -(p i : ℤ) ∧ chainMatrix (cs i) 1 0 = -q i))
    (hH : ∑ i, (q i : ℚ) / p i ≠ 0) :
    Tendsto (fun r : ℕ => Z r - Complex.I *
        ((SignType.sign (∑ i, (q i : ℚ) / p i) : SignType) : ℤ) *
          Complex.exp (π * Complex.I / 4 *
            ((SignType.sign (∑ i, (q i : ℚ) / p i) : SignType) : ℤ)) /
          ((∏ i, (p i : ℂ)) * (Real.sqrt (∏ i, p i : ℕ) : ℂ)) * starLeadingSum p q r)
      atTop (𝓝 0) := by
  have hPQ : ∀ i, (chainMatrix (cs i) 0 0).natAbs = p i ∧
      (chainMatrix (cs i) 0 0).sign * chainMatrix (cs i) 1 0 = q i := fun i => by
    have h0 := ht i _ List.suffix_rfl
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := hcol i <;> rw [h₁] at h0 <;> rw [h₁, h₂]
    · simp [Int.sign_eq_one_of_pos (show (0 : ℤ) < p i by omega)]
    · simp [Int.sign_eq_neg_one_of_neg (show -(p i : ℤ) < 0 by omega)]
  have hEuler : starEuler (List.ofFn cs) = ∑ i, (q i : ℚ) / p i := by
    rw [starEuler, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply]
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := hcol i <;> rw [h₁, h₂] <;> push_cast
    · rfl
    · rw [neg_div_neg_eq]
  have h := IsWittenValue.tendsto_sub_starLeadingTerm hZ hΦ hL he ht (hEuler ▸ hH) p q
    (funext fun i => (hPQ i).1.symm) (funext fun i => (hPQ i).2.symm)
  rwa [hEuler] at h

end WRT

end
