/-
Changes of compatible identifications keep the two kinds of classes.
-/
import Canon.Lemmas.FieldTheory.BVBFV.SeamChange
import Canon.Lemmas.FieldTheory.BVBFV.SeamReversal

/-!
# The two kinds of classes along the seam

The differential of the seam commutes with the sign change of the classes in `H(M, ∂₂M)`.  So a
change of one compatible identification into another commutes with it: it sends each kind of
classes to classes of that kind.

## Main results

* `BVBFV.BoundaryGluing.differential_pairReversal`
* `BVBFV.BoundaryGluing.exists_unipotent_of_compatible_kinds`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k}

/-- The sign change of a class, twice. -/
theorem classReversal_classReversal {P : PolarisedManifold n} {g : ℤ} (v : ResidualFields P g) :
    classReversal P g (classReversal P g v) = v :=
  Prod.ext rfl (neg_neg v.2)

/-- The sign change of a field of the two pieces, twice. -/
theorem pairReversal_pairReversal {g : ℤ} (v : PairResidual P₁ P₂ g) :
    pairReversal P₁ P₂ g (pairReversal P₁ P₂ g v) = v :=
  Prod.ext (classReversal_classReversal v.1) (classReversal_classReversal v.2)

/-- **The differential of the seam keeps the two kinds of classes.** -/
theorem differential_pairReversal (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂)
    (hD : IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D) (g k : ℤ)
    (v : PairResidual P₁ P₂ g) :
    D g k (pairReversal P₁ P₂ g v) = pairReversal P₁ P₂ k (D g k v) := by
  by_cases hk : k = g - 1
  swap
  · rw [hD.1 g k hk, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  subst hk
  have hQ := G.differential_apply G₁ G₂ hD
  refine sub_eq_zero.1 (IsOddSymplectic.eq_zero_of_forall
    (isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic) fun h w => ?_)
  obtain ⟨w', rfl⟩ : ∃ w', pairReversal P₁ P₂ h w' = w := ⟨_, pairReversal_pairReversal w⟩
  rw [map_sub, LinearMap.sub_apply, hQ, seamBilin_classReversal, pairForm_classReversal hb₁ hb₂,
    hQ, sub_neg_eq_add, neg_add_cancel]

/-- **Two compatible identifications differ by a change which keeps the two kinds of classes.** -/
theorem exists_unipotent_of_compatible_kinds (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hD : IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D)
    {Φ Φ' : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (hΦ' : IsCompatibleIdentification G b₁ b₂ b Φ') :
    ∃ N : ∀ g, ResidualFields P g →ₗ[ℝ] ResidualFields P g, (∀ g x, N g (N g x) = 0) ∧
      (∀ g h x y, b g h (x + N g x) (y + N h y) = b g h x y) ∧
      (∀ g x, N g (classReversal P g x) = classReversal P g (N g x)) ∧
      ∀ g x, Φ' g x - Φ g (x + N g x) ∈ LinearMap.range (D (g + 1) g) := by
  obtain ⟨N, hN, hU, hdiff⟩ := G.exists_unipotent_of_compatible G₁ G₂ hb₁ hb₂ hb hD hΦ hΦ'
  refine ⟨N, hN, hU, fun g x => ?_, hdiff⟩
  obtain ⟨y, hy⟩ := hdiff g x
  have h1 : pairReversal P₁ P₂ g (Φ' g x - Φ g (x + N g x)) ∈
      LinearMap.range (D (g + 1) g) :=
    ⟨pairReversal P₁ P₂ (g + 1) y, by rw [G.differential_pairReversal G₁ G₂ hb₁ hb₂ hD, hy]⟩
  have h2 := Submodule.sub_mem _ h1 (hdiff g (classReversal P g x))
  rw [map_sub, G.pairReversal_identification hΦ', G.pairReversal_identification hΦ] at h2
  have h3 : Φ g (N g (classReversal P g x) - classReversal P g (N g x)) ∈
      LinearMap.range (D (g + 1) g) := by
    convert h2 using 1
    simp only [map_add, map_sub]
    abel
  obtain ⟨hinj, -, hdisj, -, -⟩ := G.seam_complex G₁ G₂ hb₁ hb₂ hb hD hΦ g
  exact sub_eq_zero.1 (hinj ((Submodule.disjoint_def.1 hdisj _ ⟨_, rfl⟩ h3).trans (map_zero _).symm))

end BVBFV.BoundaryGluing
