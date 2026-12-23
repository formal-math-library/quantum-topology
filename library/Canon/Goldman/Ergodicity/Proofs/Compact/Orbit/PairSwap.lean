/-
Neighbouring handles of a representation are exchanged in the closure of an orbit.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CentralizerFields
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.DehnFlow
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.PairMotions

/-!
# Exchanging neighbouring handles

With fields along centralisers the Dehn twist along a curve with a regular value is the time one
map of a twist flow.  So if the five curves of two neighbouring handles of a representation have
regular values somewhere on the orbit of the pair, the closure of the orbit of the tuple of values
contains the tuple of a representation in which the two handles are exchanged, up to the rotation
`(a, b) ↦ (a b a⁻¹, a⁻¹)` and a conjugation, and the others are unchanged.

## Main results

* `Goldman.CompactErgodicity.Orbit.mem_closure_pairSwap`
-/

open Function Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ}
  (hι : Continuous ι) (hinj : Injective ι) (hunit : ∀ k, ι k ∈ Matrix.unitaryGroup (Fin N) ℂ)
  {Λ : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E}

include hι hinj hunit in
/-- **The exchanged handles.** If the five curves of a pair have values with a non-zero field
somewhere on the orbit of the pair, and there the fields give logarithms, then exchanging the two
handles, up to rotation and conjugation, gives a point in the closure of the orbit of the tuple. -/
theorem mem_closure_pairSwap {g : ℕ} (hΛa : AnalyticOnNhd ℝ Λ univ)
    (hlog : ∀ k, Λ (ι k) ≠ 0 → ∃ w, ι k = NormedSpace.exp (repDeriv ι (Λ (ι k) w)))
    (p : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1}) (y : Fin g ⊕ Fin g → G)
    (hreg : ∀ i, ∃ u : List ((Fin 5 × E) × ℝ), Λ (curve i (u.foldr
      (fun q z => twistFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 z)
      (pairValues p.1 (ι ∘ y)))) ≠ 0) :
    ι ∘ withPair p.1 y
        ![⁅y (.inl p.1.1), y (.inr p.1.1)⁆ *
            (y (.inl p.1.2) * y (.inr p.1.2) * (y (.inl p.1.2))⁻¹) *
            ⁅y (.inl p.1.1), y (.inr p.1.1)⁆⁻¹,
          ⁅y (.inl p.1.1), y (.inr p.1.1)⁆ * (y (.inl p.1.2))⁻¹ *
            ⁅y (.inl p.1.1), y (.inr p.1.1)⁆⁻¹,
          y (.inl p.1.1) * y (.inr p.1.1) * (y (.inl p.1.1))⁻¹, (y (.inl p.1.1))⁻¹] ∈
      closure (range fun w : List (({p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} ×
          (Fin 5 × E)) × ℝ) =>
        w.foldr (fun q z => pairFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 z) (ι ∘ y)) := by
  have hF : ∀ v : E, AnalyticOnNhd ℝ (fun M => Λ M v) univ := fun v M hM =>
    ((ContinuousLinearMap.apply ℝ E v).analyticAt _).comp (hΛa M hM)
  have hS : ∀ u ∈ MonoidHom.mrange ι, star u ∈ MonoidHom.mrange ι := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k⁻¹, (star_rep hunit k).symm⟩
  have hp : ∀ k, pairValues p.1 (ι ∘ y) k ∈ MonoidHom.mrange ι := by
    intro k
    fin_cases k <;> exact ⟨_, rfl⟩
  have hswap := exists_mem_closure_orbit_swap (F := fun v M => Λ M v) hF
    (star_repDeriv hι hinj hunit) (S := MonoidHom.mrange ι)
    (by rintro _ ⟨k, rfl⟩; exact hunit k) hS (exp_smul_repDeriv_mem hι hinj) hΛa
    (by
      rintro _ ⟨k, rfl⟩ hk
      obtain ⟨w, hw⟩ := hlog k hk
      exact ⟨[(w, 1)], by simp, by simpa using hw.symm⟩)
    hp hreg
  refine Eq.mp ?_ (withPair_mem_closure p hswap)
  congr 1
  refine funext fun k => ?_
  simp only [withPair, pairValues, comp_apply, update_apply, commutatorElement_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  split_ifs <;> simp [star_rep hunit, star_mul, mul_assoc]

end Goldman.CompactErgodicity.Orbit
