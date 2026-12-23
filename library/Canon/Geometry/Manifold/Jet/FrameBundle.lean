import Canon.Geometry.Manifold.Jet.Basic
import Mathlib.Algebra.Ring.Aut
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open Set Filter TopologicalSpace MulOpposite smoothGermAt
open scoped Manifold ContDiff Topology

noncomputable section

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

/-- The truncated germ algebra `C_0^∞(ℝⁿ)/m_0^{k+1}` (the Weil algebra of `k`-jets at `0`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §1.1, unnumbered.
Catalogue: qt-def-jet-group-of-order-k. -/
abbrev TruncatedGermAlgebra (n k : ℕ) : Type :=
  smoothGermAt (𝓡 n) (0 : 𝔼 n) ⧸ maximalIdeal (𝓡 n) (0 : 𝔼 n) ^ (k + 1)

/-- The automorphism `Φ^* : [g] ↦ [g ∘ Φ]`, inverse `(Φ⁻¹)^*`, of `C_0^∞(ℝⁿ)/m_0^{k+1}`
induced by a local diffeomorphism `Φ` of `ℝⁿ` fixing `0`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §1.1, unnumbered.
Catalogue: qt-def-jet-group-of-order-k. -/
def TruncatedGermAlgebra.pullbackEquiv (k : ℕ) {n : ℕ}
    (Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (𝔼 n) (𝔼 n) ∞) (h₀ : (0 : 𝔼 n) ∈ Φ.source)
    (hΦ : Φ 0 = 0) : RingAut (TruncatedGermAlgebra n k) :=
  have ht : (0 : 𝔼 n) ∈ Φ.target := (congrArg (· ∈ Φ.target) hΦ).mp (Φ.map_source h₀)
  have hs : Φ.symm 0 = 0 :=
    (congrArg Φ.toPartialEquiv.symm hΦ).symm.trans (Φ.toPartialEquiv.left_inv h₀)
  RingEquiv.ofRingHom
    (truncatedPullback k ((Φ.open_source.eventually_mem h₀).mono fun _ hz =>
      Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hz)) hΦ)
    (truncatedPullback k ((Φ.symm.open_source.eventually_mem ht).mono fun _ hz =>
      Φ.symm.contMDiffOn.contMDiffAt (Φ.symm.open_source.mem_nhds hz)) hs)
    (RingHom.ext fun a => by
      obtain ⟨⟨_, φ, -, rfl⟩, rfl⟩ := Ideal.Quotient.mk_surjective a
      simp only [RingHom.comp_apply, RingHom.id_apply, truncatedPullback, Ideal.quotientMap_mk]
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (Germ.coe_eq.2
        ((Φ.toOpenPartialHomeomorph.eventually_left_inverse h₀).mono fun z hz => congrArg φ hz))))
    (RingHom.ext fun a => by
      obtain ⟨⟨_, φ, -, rfl⟩, rfl⟩ := Ideal.Quotient.mk_surjective a
      simp only [RingHom.comp_apply, RingHom.id_apply, truncatedPullback, Ideal.quotientMap_mk]
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (Germ.coe_eq.2
        ((Φ.toOpenPartialHomeomorph.eventually_right_inverse ht).mono fun z hz => congrArg φ hz))))

/-- The jet group `G^k_n`: `k`-jets at `0` of local diffeomorphisms of `ℝⁿ` fixing `0` under
composition, as the automorphisms `op Φ^*` they induce (`op Φ^* * op Ψ^* = op (Φ ∘ Ψ)^*`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §1.1, unnumbered.
Catalogue: qt-def-jet-group-of-order-k. -/
def jetGroup (n k : ℕ) : Subgroup (RingAut (TruncatedGermAlgebra n k))ᵐᵒᵖ where
  carrier := {g | ∃ (Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (𝔼 n) (𝔼 n) ∞)
    (h₀ : (0 : 𝔼 n) ∈ Φ.source) (hΦ : Φ 0 = 0),
    g = op (TruncatedGermAlgebra.pullbackEquiv k Φ h₀ hΦ)}
  mul_mem' := by
    rintro _ _ ⟨Φ, hΦ₀, hΦ, rfl⟩ ⟨Ψ, hΨ₀, hΨ, rfl⟩
    refine ⟨Ψ.trans Φ, ⟨hΨ₀, show Ψ 0 ∈ Φ.source by rw [hΨ]; exact hΦ₀⟩,
      show Φ (Ψ 0) = 0 by rw [hΨ, hΦ], unop_injective (RingEquiv.ext fun a => ?_)⟩
    obtain ⟨⟨_, φ, -, rfl⟩, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl
  one_mem' := ⟨(Diffeomorph.refl (𝓡 n) (𝔼 n) ∞).toPartialDiffeomorph, mem_univ _, rfl,
    unop_injective (RingEquiv.ext fun a => by
      obtain ⟨⟨_, φ, -, rfl⟩, rfl⟩ := Ideal.Quotient.mk_surjective a
      rfl)⟩
  inv_mem' := by
    rintro _ ⟨Φ, hΦ₀, hΦ, rfl⟩
    exact ⟨Φ.symm, (congrArg (· ∈ Φ.target) hΦ).mp (Φ.map_source hΦ₀),
      (congrArg Φ.toPartialEquiv.symm hΦ).symm.trans (Φ.toPartialEquiv.left_inv hΦ₀),
      unop_injective (RingEquiv.ext fun _ => rfl)⟩
