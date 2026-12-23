/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.FreedHopkinsTeleman.Sanity
import Canon.Lemmas.KTheory.FHT.Twisting.Exists
import Canon.Lemmas.KTheory.Transgression.TransgressedTwisting
import Canon.FurtherNotions.LevelCoordinates.Sanity
import Canon.FurtherNotions.LevelTwisting
import Canon.FurtherNotions.TwistingClass.Sanity

/-!
# Tests for the twistings transgressed from levels

* Each twisting of a compact, simply connected group is transgressed from exactly one level, the
  level that its monodromies on the maximal torus give, and every level occurs.
* The model of `EG` does not matter, and the trivial twisting is transgressed from the level zero.
* On `SU(2)` a twisting whose class is the transgression of `-m c₂` has the level `m`, and the
  monodromy `2 m` along the circle of the coroot.
-/

noncomputable section

open AlgebraicTopology CategoryTheory KTheory KTheory.ConjugationTwisting LieAlgebra.IsKilling
  QuantumGroup TopGSpace
open scoped Matrix.Norms.L2Operator

namespace Supplements.LevelTwistingSanity

section General

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type} [Fintype J]
  {I : J → Type} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}
  {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
  (hC : IsFactorDecomposition H b C e)
  (hT : ∀ x, (2 * Real.pi * Complex.I : ℂ) •
    φ ((rootSystem H).coroot (e x : H.root) : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G))
include hG hC hT

/-- **The level that the maximal torus gives** is the one from which a twisting is transgressed. -/
theorem isTransgressedTwisting_iff (τ : CompactOperatorBundle G (Conjugation G) K P) (k : J → ℤ) :
    IsTransgressedTwisting φ H C e τ k ↔ HasLevel φ H C e τ k :=
  isTransgressedTwisting_iff_hasLevel hG hC hT

/-- **Some twisting is transgressed from each level.** -/
theorem exists_isTransgressedTwisting (k : J → ℤ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : Nontrivial K) (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
      (τ : CompactOperatorBundle G (Conjugation G) K P), IsTransgressedTwisting φ H C e τ k := by
  classical
  obtain ⟨K, i₁, i₂, i₃, i₄, P, i₅, i₆, τ, -, -, hτ⟩ := exists_twisting_hasLevel ⟨hC, hT⟩ hG k
  exact ⟨K, i₁, i₂, i₃, i₄, P, i₅, i₆, τ, (isTransgressedTwisting_iff hG hC hT τ k).2 hτ⟩

/-- A twisting has one level on every model of the universal space. -/
theorem exists_level (τ : CompactOperatorBundle G (Conjugation G) K P) {EG : TopGSpace G}
    (hEG : IsUniversalFree G EG) : ∃ k lam, HasLevelCoordinates φ H C e EG lam k ∧
      HasTwistingClass τ EG (transgression EG hEG 3 lam) := by
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  obtain ⟨c, hc⟩ := exists_hasTwistingClass τ hEG
  obtain ⟨lam, rfl⟩ := exists_transgression_eq hEG
    (fun k hk => fillsBoundary_of_isSimplyConnectedCompactForm G φ hG k (Nat.le_of_lt_succ hk)) c
  obtain ⟨k, hk⟩ := exists_hasLevelCoordinates hG hC hT hEG lam
  exact ⟨k, lam, hk, hc⟩

/-- **Each twisting is transgressed from exactly one level.** -/
theorem existsUnique_isTransgressedTwisting (τ : CompactOperatorBundle G (Conjugation G) K P) :
    ∃! k, IsTransgressedTwisting φ H C e τ k := by
  obtain ⟨EG, hEG⟩ := exists_isUniversalFree G
  obtain ⟨k, lam, hk, hτ⟩ := exists_level hG hC hT τ hEG
  have h₀ : IsTransgressedTwisting φ H C e τ k := ⟨EG, hEG, lam, hk, hτ⟩
  exact ⟨k, h₀, fun k' h' => hasLevel_unique ((isTransgressedTwisting_iff hG hC hT τ k').1 h')
    ((isTransgressedTwisting_iff hG hC hT τ k).1 h₀)⟩

/-- **The model of the universal space does not matter.** -/
theorem isTransgressedTwisting_iff_model (τ : CompactOperatorBundle G (Conjugation G) K P)
    (k : J → ℤ) {EG : TopGSpace G} (hEG : IsUniversalFree G EG) :
    IsTransgressedTwisting φ H C e τ k ↔ ∃ lam, HasLevelCoordinates φ H C e EG lam k ∧
      HasTwistingClass τ EG (transgression EG hEG 3 lam) := by
  refine ⟨fun hk => ?_, fun ⟨lam, hk, hτ⟩ => ⟨EG, hEG, lam, hk, hτ⟩⟩
  obtain ⟨k', lam, hk', hτ⟩ := exists_level hG hC hT τ hEG
  obtain rfl := (existsUnique_isTransgressedTwisting hG hC hT τ).unique hk ⟨EG, hEG, lam, hk', hτ⟩
  exact ⟨lam, hk', hτ⟩

/-- The trivial twisting is transgressed from the level zero and no other. -/
theorem isTransgressedTwisting_trivialTwisting_iff (k : J → ℤ) :
    IsTransgressedTwisting φ H C e (trivialTwisting G (Conjugation G) K) k ↔ k = 0 := by
  obtain ⟨EG, hEG⟩ := exists_isUniversalFree G
  obtain ⟨l, hl⟩ := exists_hasLevelCoordinates hG hC hT hEG 0
  have hl₂ := LevelCoordinatesSanity.hasLevelCoordinates_add hl hl
  rw [add_zero] at hl₂
  obtain rfl : l = 0 := by
    simpa using LevelCoordinatesSanity.hasLevelCoordinates_unique hl₂ hl
  have h₀ : IsTransgressedTwisting φ H C e (trivialTwisting G (Conjugation G) K) 0 :=
    ⟨EG, hEG, 0, hl, by
      rw [map_zero]
      exact (TwistingClassSanity.hasTwistingClass_trivialTwisting_iff hEG 0).2 rfl⟩
  exact ⟨fun hk => (existsUnique_isTransgressedTwisting hG hC hT _).unique hk h₀, fun hk => hk ▸ h₀⟩

end General

section SpecialUnitary

open LieAlgebra.Sl2Chevalley LevelSanity QuantumGroup.CartanDatum SU2Torus

variable {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction su P] [CompactSpace su]

/-- **The twistings of `SU(2)`**: when the class of a twisting is the transgression of `m` times the
class `-c₂` of the standard representation, it is transgressed from the level `m`. -/
theorem isTransgressedTwisting_su (τ : CompactOperatorBundle su (Conjugation su) K P)
    {EG : TopGSpace su} (hEG : IsUniversalFree su EG)
    {lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4}
    (h : LevelCoordinatesSanity.IsNegChernTwo EG lam) (m : ℤ)
    (hτ : HasTwistingClass τ EG (transgression EG hEG 3 (m • lam))) :
    IsTransgressedTwisting incl (cartan ℂ) (fun _ : Fin 1 => typeA 1) numbering τ fun _ => m :=
  ⟨EG, hEG, _, (LevelCoordinatesSanity.hasLevelCoordinates_su hEG).2 lam h m, hτ⟩

/-- **The normalisation on `SU(2)`**: a twisting is transgressed from the level `k` exactly when its
monodromy along the loop of the diagonal torus is `y ↦ 2 k y`. -/
theorem isTransgressedTwisting_su_iff (τ : CompactOperatorBundle su (Conjugation su) K P)
    (k : Fin 1 → ℤ) :
    IsTransgressedTwisting incl (cartan ℂ) (fun _ : Fin 1 => typeA 1) numbering τ k ↔
      ∃ a : ((Σ _ : Fin 1, Fin 1) → ℝ) → su,
        (∀ y, toMatrix su (a y) = Matrix.diagonal
          ![Complex.exp (2 * Real.pi * Complex.I * y ⟨0, 0⟩),
            Complex.exp (-(2 * Real.pi * Complex.I * y ⟨0, 0⟩))]) ∧
        τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single ⟨0, 0⟩ s)))
          (fun _ => 2 * (k 0 : ℝ)) :=
  (isTransgressedTwisting_iff isSimplyConnectedCompactForm_su isFactorDecomposition_su
    coroot_mem_su τ k).trans (hasLevel_iff_monodromy τ k)

end SpecialUnitary

end Supplements.LevelTwistingSanity

end
