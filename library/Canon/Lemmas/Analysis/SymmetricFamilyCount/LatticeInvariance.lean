/-
Invariance of the signed count for a family with a lattice action.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.InvariantFields
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Invariance

/-!
# Signed counts for lattice actions

For a lattice action the admissible fields detect all vectors orthogonal to the phases, so the
signed count along a symmetric family whose zeros are compact modulo the group is invariant as
soon as the perturbed families have signs for their bordered operators.

## Main results

* `SymmetricFamilyCount.IsPhaseFamily.sum_sign_eq_of_latticeAction`: the invariance.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace SymmetricFamilyCount

variable {D H E G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [TopologicalSpace.SeparableSpace D] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Group G]
  [MulAction G D] [MulAction G H]

/-- **Invariance of the signed count for a lattice action.**  The signs `P` are asked for all
finite combinations of admissible fields; `ε` is the sign at an end. -/
theorem IsPhaseFamily.sum_sign_eq_of_latticeAction {j : D →L[ℝ] H} {J : H →L[ℝ] H}
    {JD : D →L[ℝ] D} {A : G → D ≃L[ℝ] D} {U : G → H ≃ₗᵢ[ℝ] H} {π : H →L[ℝ] E} {τ : G → E}
    {Φ : ℝ × D → H} {W : Set (ℝ × D)} (h : IsPhaseFamily j J JD A U Φ W)
    (hL : IsLatticeAction j J U π τ) (hjc : IsCompactOperator j) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hcr : ∀ z ∈ W, SpectralFlow.CompactResolvent j (spaceDeriv Φ z))
    {a b : ℝ} (hab : a < b) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρne : ∀ t ∈ Ioo a b, ρ t ≠ 0) (hρ0 : ∀ t, t = a ∨ t = b → ρ t = 0 ∧ deriv ρ t = 0)
    {K : Set (ℝ × D)} (hKW : ∀ z ∈ K, z ∈ W ∧ Φ z = 0 ∧ z.1 ∈ Icc a b) (hK : IsCompact K)
    (hcov : ∀ z ∈ W, Φ z = 0 → z.1 ∈ Icc a b → ∃ g : G, ((z.1, g • z.2) : ℝ × D) ∈ K)
    {P : ∀ F : Finset {V : D → H // IsPerturbationField j J U V}, (F → ℝ) → ℝ × D → ℝ → ℤ}
    (hP : ∀ (F : Finset {V : D → H // IsPerturbationField j J U V}) (s : F → ℝ),
      ∀ z ∈ W, perturbed Φ ρ (fun i : F => i.1.1) s z = 0 → J (j z.2) ≠ 0 →
      ∀ l, Function.Bijective (borderedAt j J (perturbed Φ ρ (fun i : F => i.1.1) s) z l) →
        P F s z l = 1 ∨ P F s z l = -1)
    (hloc : ∀ (F : Finset {V : D → H // IsPerturbationField j J U V}) (s : F → ℝ),
      ∀ z ∈ W, perturbed Φ ρ (fun i : F => i.1.1) s z = 0 → J (j z.2) ≠ 0 →
      ∀ l, Function.Bijective (borderedAt j J (perturbed Φ ρ (fun i : F => i.1.1) s) z l) →
        ∀ᶠ q in 𝓝 (z, l), P F s q.1 q.2 = P F s z l)
    (hflip : ∀ (F : Finset {V : D → H // IsPerturbationField j J U V}) (s : F → ℝ),
      ∀ z ∈ W, perturbed Φ ρ (fun i : F => i.1.1) s z = 0 → J (j z.2) ≠ 0 →
      ∀ l l₀ l', l < l₀ → l₀ < l' →
        ¬ Function.Bijective (borderedAt j J (perturbed Φ ρ (fun i : F => i.1.1) s) z l₀) →
        Function.Bijective (borderedAt j J (perturbed Φ ρ (fun i : F => i.1.1) s) z l) →
        Function.Bijective (borderedAt j J (perturbed Φ ρ (fun i : F => i.1.1) s) z l') →
          P F s z l = -P F s z l')
    (hinv : ∀ (F : Finset {V : D → H // IsPerturbationField j J U V}) (s : F → ℝ)
      (g : G), ∀ z ∈ W, perturbed Φ ρ (fun i : F => i.1.1) s z = 0 →
      J (j z.2) ≠ 0 →
      ∀ l, Function.Bijective (borderedAt j J (perturbed Φ ρ (fun i : F => i.1.1) s) z l) →
        P F s (z.1, g • z.2) l = P F s z l)
    {ε : ℝ × D → ℤ}
    (hend : ∀ z ∈ W, Φ z = 0 → z.1 = a ∨ z.1 = b →
      (∀ (w : D) (c : ℝ), spaceDeriv Φ z w + c • J (j z.2) = 0 → ⟪J (j z.2), j w⟫ = 0 →
        w = 0 ∧ c = 0) ∧
      (ε z = 1 ∨ ε z = -1) ∧
      ∀ (F : Finset {V : D → H // IsPerturbationField j J U V}) (s : F → ℝ) l₀ l,
        l₀ < l → ¬ Function.Bijective (borderedAt j J Φ z l₀) →
        Function.Bijective (borderedAt j J Φ z l) → P F s z l = ε z)
    {Ra Rb : Finset D} (hRa : ∀ r ∈ Ra, (a, r) ∈ W ∧ Φ (a, r) = 0)
    (hRb : ∀ r ∈ Rb, (b, r) ∈ W ∧ Φ (b, r) = 0)
    (hRa' : ∀ x, (a, x) ∈ W → Φ (a, x) = 0 → ∃! r, r ∈ Ra ∧ ∃ g : G, g • x = r)
    (hRb' : ∀ x, (b, x) ∈ W → Φ (b, x) = 0 → ∃! r, r ∈ Rb ∧ ∃ g : G, g • x = r) :
    ∑ r ∈ Ra, ε (a, r) = ∑ r ∈ Rb, ε (b, r) :=
  h.sum_sign_eq_of_detect (κ := {V : D → H // IsPerturbationField j J U V}) hΦ hcr hρ hρne hρ0
    (V := Subtype.val) (fun V => V.2) hKW hK hcov
    (fun z hz h0 _ _ _ hw hne =>
      have ⟨V, hV, hVw⟩ := hL.exists_isPerturbationField_inner_ne_zero hjc h.injective
        (h.moved z hz h0) hw hne
      ⟨⟨V, hV⟩, hVw⟩)
    hP hloc hflip hinv (fun z _ _ => hL.eventually_eq_phaseRot h.lift h.injective z.2)
    (hL.isClosed_orbitRel h.injective W) hab hend hRa hRb hRa' hRb'

end SymmetricFamilyCount
