import Canon.Bridge.Proofs.Manifold3.SeifertPresentation.Presented
import Canon.Bridge.Proofs.WRT.StarSurgery.Columns

/-!
# The leading term on a manifold with Seifert blocks

A manifold with Seifert blocks of positive multiplicities is presented by the model link of three
chains with first columns `(β i, -α i)`, so for non-zero `∑ i, α i / β i` the leading term of
Witten's invariant is the one of these numbers.

## Main results

* `WRT.IsWittenValue.tendsto_sub_starLeadingTerm_of_seifertBlocks`
-/

noncomputable section

open Filter Canon
open scoped Manifold ContDiff Real Topology

namespace WRT

/-- **The leading term of Witten's invariant of a manifold with Seifert blocks.** -/
theorem IsWittenValue.tendsto_sub_starLeadingTerm_of_seifertBlocks {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
    (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i)
    (hE : ∑ i, (α i : ℚ) / β i ≠ 0) {Z : ℕ → ℂ}
    (hZ : ∀ᶠ r in atTop, IsWittenValue r M o (Z r)) :
    Tendsto (fun r : ℕ => Z r - Complex.I *
        ((SignType.sign (-∑ i, (α i : ℚ) / β i) : SignType) : ℤ) *
          Complex.exp (π * Complex.I / 4 *
            ((SignType.sign (-∑ i, (α i : ℚ) / β i) : SignType) : ℤ)) /
          ((∏ i, ((β i).natAbs : ℂ)) * (Real.sqrt (∏ i, (β i).natAbs : ℕ) : ℂ)) *
          starLeadingSum (fun i => (β i).natAbs) (fun i => -α i) r)
      atTop (𝓝 0) := by
  obtain ⟨T, Φ, hΦ, cs, hlen, L, e, he, hL, hcol, hsuf⟩ :=
    B.exists_diffeomorph_seifertModel_isPresentedBy hβ
  obtain ⟨c, rfl⟩ : ∃ c : Fin 3 → List ℤ, cs = List.ofFn c :=
    ⟨fun i => cs.get (Fin.cast hlen.symm i),
      List.ext_getElem (by simp [hlen]) fun n h₁ h₂ => by
        rw [List.getElem_ofFn]
        rfl⟩
  have hb : ∀ i, ((β i).natAbs : ℤ) = β i := fun i => Int.natAbs_of_nonneg (hβ i).le
  have hbQ : ∀ i, ((β i).natAbs : ℚ) = β i := fun i => by
    rw [← Int.cast_natCast, hb i]
  have hsum : ∑ i, ((-α i : ℤ) : ℚ) / ((β i).natAbs : ℕ) = -∑ i, (α i : ℚ) / β i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbQ, Int.cast_neg, neg_div]
  have hcol' : ∀ i, (chainMatrix (c i) 0 0 = (β i).natAbs ∧ chainMatrix (c i) 1 0 = -α i) ∨
      (chainMatrix (c i) 0 0 = -((β i).natAbs : ℤ) ∧ chainMatrix (c i) 1 0 = -(-α i)) := fun i => by
    rw [hb i]
    have h := hcol i
    rwa [List.get_ofFn] at h
  have h := IsWittenValue.tendsto_sub_starLeadingTerm_of_columns hZ hΦ hL he
    (fun i t ht => (hsuf (c i) (List.mem_ofFn.2 ⟨i, rfl⟩)).2 t ht) (fun i => (β i).natAbs)
    (fun i => -α i) hcol' (by rw [hsum]; exact neg_ne_zero.2 hE)
  rwa [hsum] at h

end WRT

end
