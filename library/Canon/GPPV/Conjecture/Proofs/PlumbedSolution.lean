import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.WRTValue
import Canon.GPPV.Conjecture.Proofs.Formula
import Canon.GPPV.Conjecture.Proofs.PlumbingFormula
import Canon.GPPV.Conjecture.Proofs.PlumbingLabels
import Canon.GPPV.Conjecture.Proofs.UnimodularPlumbing
import Canon.Lemmas.Plumbing.OddLimit

/-!
# The series of a plumbing satisfy the GPPV formula

Let the first homology of the plumbed manifold of a negative definite tree have odd order.  Then the
labels of the tree up to equivalence are numbered by the spinᶜ structures, and the series `Ẑ` of the
tree are a solution of the formula of Gukov, Pei, Putrov and Vafa.

## Main results

* `Supplements.GPPV.exists_labels_forall_formula`
-/

open AlgebraicTopology Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Supplements.GPPV

open ConjectureProofs.GPPV Manifold3 Plumbing

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {s : ℕ} {Γ : Graph s}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s} {T : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The value at `q = exp (2 π i z)` of the series `2 ^ (-s) q ^ Δ ∑ aₙ qⁿ`. -/
abbrev seriesValue (s : ℕ) (Δ : ℚ) (a : ℕ → ℤ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (Δ : ℂ) * z) / 2 ^ s *
    ∑' n, (a n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z) ^ n

/-- **The series of a plumbing satisfy the formula.**  Let `M` be the plumbed manifold of a negative
definite tree, with first homology of odd order, linking form `lk`, and a bijection `ι` of the spinᶜ
structures with the first homology under which conjugation becomes the sign.  There are labels `b σ`
of the tree, one of each class, such that the series `Ẑ` of `b σ` is `2 ^ (-s) q ^ Δ` times an
integral power series, the same for conjugate structures, the radial limits of these series at `1/k`
exist for infinitely many `k`, and they satisfy the formula whenever they exist. -/
theorem exists_labels_forall_formula [TopologicalSpace.MetrizableSpace M]
    (hM : IsRationalHomologySphere (𝓡 3) M) {lk : H1 M → H1 M → ℚ}
    (hlk : ∀ y z x, Manifold.IsLinkingValue o y z x ↔ x = (lk y z : AddCircle (1 : ℚ)))
    (hadd : ∀ x y z, (lk (x + y) z : AddCircle (1 : ℚ)) = lk x z + lk y z)
    (hsymm : ∀ x y, (lk x y : AddCircle (1 : ℚ)) = lk y x) {ι : Euler M ≃ H1 M}
    (hι : ∀ σ, ι σ.conj = -ι σ) (hneg : Γ.IsNegativeDefinite)
    (h : Γ.IsPlumbingPresentation T o φ) (hodd : Odd (firstHomologyOrder M)) :
    ∃ (b : Euler M → Fin s → ℤ) (Δ : Euler M → ℚ) (a : Euler M → ℕ → ℤ),
      (∀ σ, Γ.IsSpinCLabel (b σ)) ∧ (∀ x, Γ.IsSpinCLabel x → ∃! σ, Γ.SameSpinCLabel (b σ) x) ∧
      (∀ σ, (∀ n : ℕ, Γ.zhatCoeff (b σ) (Δ σ + n) = (a σ n : ℚ) / 2 ^ s) ∧
        ∀ e : ℚ, (∀ n : ℕ, e ≠ Δ σ + n) → Γ.zhatCoeff (b σ) e = 0) ∧
      (∀ σ, Δ σ.conj = Δ σ ∧ a σ.conj = a σ) ∧
      (∀ σ (q : ℂ), ‖q‖ < 1 → Summable fun n => (a σ n : ℂ) * q ^ n) ∧
      {k : ℕ | 2 ≤ k ∧ ∀ σ, ∃ r : ℂ, Tendsto (fun t : ℝ =>
        seriesValue s (Δ σ) (a σ) (1 / (k : ℂ) + t * Complex.I)) (𝓝[>] 0) (𝓝 r)}.Infinite ∧
      ∀ (k : ℕ) (R : Euler M → ℂ), 2 ≤ k →
        (∀ σ, Tendsto (fun t : ℝ => seriesValue s (Δ σ) (a σ) (1 / (k : ℂ) + t * Complex.I))
          (𝓝[>] 0) (𝓝 (R σ))) →
        ∀ u : ℂˣ, (u : ℂ) = -Complex.exp (Real.pi * Complex.I / (2 * k)) →
          ∃ τ : ℂ, (∀ x, WRT.IsValue k u M o x ↔ x = τ) ∧ Formula lk ι k τ R := by
  have hdet : Odd Γ.linkingMatrix.det := by
    have hs := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).2 ⟨φ, h.2.2⟩
    have h1 := hs.firstHomologyOrder_eq_natAbs_det
    rw [FurtherNotions.PlumbingWRT.surgeryRelationMatrix_eq h] at h1
    exact Int.natAbs_odd.1 (h1 ▸ hodd)
  obtain ⟨μ, hμ, hker, hμlk⟩ := Graph.exists_presentation_linkingForm hM h
  obtain ⟨b, hb, hbι, hbu⟩ := Graph.exists_labels_of_odd_det hdet hμ hker ι
  -- the exponent and the power series depend on the series `Ẑ` alone
  have key (z : ℚ → ℚ) : ∃ (Δ : ℚ) (a : ℕ → ℤ), (∃ x, Γ.zhatCoeff x = z) →
      (∀ n : ℕ, z (Δ + n) = (a n : ℚ) / 2 ^ s) ∧ (∀ e : ℚ, z e ≠ 0 → ∃ n : ℕ, e = Δ + n) ∧
        ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n := by
    by_cases hz : ∃ x, Γ.zhatCoeff x = z
    · obtain ⟨x, rfl⟩ := hz
      obtain ⟨Δ, a, h⟩ := Graph.exists_zhat_powerSeries hneg x
      exact ⟨Δ, a, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hz⟩
  choose D A hDA using key
  have hz (σ) := hDA (Γ.zhatCoeff (b σ)) ⟨_, rfl⟩
  -- conjugate structures have the same series
  have hconj (σ : Euler M) : Γ.zhatCoeff (b σ.conj) = Γ.zhatCoeff (b σ) := by
    have he : Γ.SameSpinCLabel (b σ.conj) (-b σ) :=
      (Graph.sameSpinCLabel_iff_of_odd_det hdet hker (hb _) fun v => by
        have := hb σ v
        simp only [Int.ModEq, Pi.neg_apply] at this ⊢
        omega).2 (by rw [map_neg, hbι, hbι, hι])
    exact funext fun q => (Graph.zhatCoeff_congr he q).symm.trans (Graph.zhatCoeff_neg Γ _ q)
  have hZ (σ : Euler M) (z : ℂ) := Graph.zhatFunction_eq_exp_mul_tsum (hz σ).1 (hz σ).2.1 z
  have : Finite (H1 M) := hM.2.2.2.2.2
  have := Fintype.ofFinite (H1 M)
  have : Fintype (Euler M) := Fintype.ofEquiv _ ι.symm
  refine ⟨b, fun σ => D (Γ.zhatCoeff (b σ)), fun σ => A (Γ.zhatCoeff (b σ)), hb, hbu,
    fun σ => ⟨(hz σ).1, fun e he => by_contra fun h => ?_⟩, fun σ => by simp only [hconj, and_self],
    fun σ => (hz σ).2.2, ?_, fun k R hk hR u hu => ?_⟩
  · obtain ⟨n, hn⟩ := (hz σ).2.1 e h
    exact he n hn
  · refine (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 4 * n + 2)
      (fun m n h => by simpa using h) fun n => ⟨by omega, fun σ => ?_⟩)
    simpa only [hZ] using
      Graph.exists_tendsto_zhatFunction_of_odd_det hneg hdet (hb σ) (k := 4 * n + 2) (by omega)
  · obtain ⟨τ, hτ, hτu⟩ := existsUnique_value hM o hk hu
    simp only [← hZ] at hR
    refine ⟨τ, fun x => ⟨hτu x, fun h => h ▸ hτ⟩, formula_of_sum_eq hadd hsymm hι (fun σ => ?_)
      (Graph.wrt_eq_sum_radialLimit h hneg hμ hker (hμlk lk hlk) hb hbu hbι hk hR hu hτ)⟩
    refine tendsto_nhds_unique (hR σ.conj) ((hR σ).congr fun t => ?_)
    simp only [Graph.zhatFunction, hconj]

end Supplements.GPPV
