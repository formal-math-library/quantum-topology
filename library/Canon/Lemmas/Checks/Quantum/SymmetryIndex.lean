/-
The index of a symmetric split state by its irreducible representations.
-/
import Canon.Lemmas.Quantum.Lattice.ProjectiveImplementers
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv

/-!
# The quadruples of a symmetric split state

For a pure split state that is invariant under a symmetry, the algebra of a region has an
irreducible representation quasi-equivalent to the GNS representation of the restricted state, and
on each such representation the symmetry is implemented by a projective unitary representation.  Two
of these pairs are carried into one another by a unitary and phases, so all of them have one class,
the index.

* `Checks.Quantum.implements_iff`: implementing the restriction of the symmetry to the region.
* `Checks.Quantum.exists_quadruple`: the representations and their implementers.
* `Checks.Quantum.exists_unitary_circle`: the unitary and the phases between two pairs.
* `Checks.Quantum.isSymmetryIndex_iff_hasProjectiveClass`: the index from any one pair.
-/

open Quantum.Lattice Quantum.Lattice.IsQuasiLocalAlgebra groupCohomology
open scoped CStarAlgebra

universe u v

namespace Checks.Quantum

variable {V : Type v} [DecidableEq V] {A : Type u} [CStarAlgebra A] {d : V → ℕ}
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι} {Γ : Set V}
  {G : Type} [Group G] {β : G → A ≃⋆ₐ[ℂ] A} {ω : A →ₗ[ℂ] ℂ}
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : hι.regionAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
  {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ρ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)}
  {K' : Type u} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  {ρ' : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K' →L[ℂ] K')}

omit [Group G] in
/-- Unitaries implement a symmetry when they do so for its restriction to the region. -/
theorem implements_iff {τ : G → hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ}
    (hτ : ∀ g (a : hι.regionAlgebra Γ), β g a = τ g a) {w : G → unitary (K →L[ℂ] K)} :
    hι.Implements Γ β ρ w ↔
      ∀ g a, ρ (τ g a) = (w g : K →L[ℂ] K) * ρ a * star (w g : K →L[ℂ] K) :=
  ⟨fun h g a => h g a _ (hτ g a).symm, fun h g a b hab => by
    rw [show b = τ g a from Subtype.ext (hab.trans (hτ g a)), h]⟩

variable (hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ)
  (hgrp : ∀ g h, ∀ a ∈ hι.regionAlgebra Γ, β g (β h a) = β (g * h) a)

include hβ hgrp in
/-- **Quadruples exist.** The restriction of a pure invariant split state has an irreducible
representation quasi-equivalent to its GNS representation, and on each such representation the
symmetry is implemented by a projective unitary representation. -/
theorem exists_quadruple (hω : CStarAlgebra.IsPureState ω) (hinv : ∀ g a, ω (β g a) = ω a)
    (hs : hι.IsSplit Γ ω) (hπ : π.IsGNSTriple (hι.restrictRegion Γ ω) Ω) :
    (∃ (L : Type u) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L)
      (σ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (L →L[ℂ] L)),
        σ.IsIrreducibleRep ∧ σ.IsQuasiEquivalent π) ∧
      (ρ.IsIrreducibleRep → ρ.IsQuasiEquivalent π → ∃ w κ, hι.Implements Γ β ρ w ∧
        Representation.HasProjectiveClass w κ) := by
  refine ⟨hs.exists_isIrreducibleRep hω hπ, fun hρ he => ?_⟩
  obtain ⟨w, hw⟩ := exists_implements hβ hinv hπ hρ he
  have := hρ.1
  obtain ⟨κ, hκ⟩ := Representation.HasProjectiveClass.exists_class w
    (Implements.exists_circle_smul_mul hβ hgrp hρ hw)
  exact ⟨w, κ, hw, hκ⟩

omit [Group G] in
include hβ in
/-- **Quadruples are unique.** Two irreducible representations that are quasi-equivalent to one
representation, as to the GNS representation of the restricted state, are carried into one another
by a unitary, and it takes the implementers to the others times phases. -/
theorem exists_unitary_circle (hρ : ρ.IsIrreducibleRep) (he : ρ.IsQuasiEquivalent π)
    {w : G → unitary (K →L[ℂ] K)} (hw : hι.Implements Γ β ρ w) (hρ' : ρ'.IsIrreducibleRep)
    (he' : ρ'.IsQuasiEquivalent π) {w' : G → unitary (K' →L[ℂ] K')}
    (hw' : hι.Implements Γ β ρ' w') :
    ∃ (W : K ≃ₗᵢ[ℂ] K') (c : G → Circle), (∀ a x, W (ρ a x) = ρ' a (W x)) ∧
      ∀ g x, (w' g : K' →L[ℂ] K') (W x) = (c g : ℂ) • W ((w g : K →L[ℂ] K) x) := by
  have : IsClosed (hι.regionAlgebra Γ : Set A) := hι.isClosed_regionAlgebra Γ
  let _ : CStarAlgebra (hι.regionAlgebra Γ) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra Γ)
  obtain ⟨F, hF⟩ := hρ.exists_starAlgEquiv hρ' (he.trans he'.symm)
  obtain ⟨W, rfl⟩ := F.eq_linearIsometryEquivConjStarAlgEquiv (map_continuous F)
  have hW : ∀ (T : K →L[ℂ] K) x, W.conjStarAlgEquiv T (W x) = W (T x) := fun T x => by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, W.symm_apply_apply]
  let w₁ : G → unitary (K' →L[ℂ] K') := fun g =>
    ⟨W.conjStarAlgEquiv (w g : K →L[ℂ] K), Unitary.map_mem W.conjStarAlgEquiv (w g).2⟩
  have hw₁ : hι.Implements Γ β ρ' w₁ := fun g a b hab => by
    show ρ' b = W.conjStarAlgEquiv (w g : K →L[ℂ] K) * ρ' a *
      star (W.conjStarAlgEquiv (w g : K →L[ℂ] K))
    rw [← hF, ← hF, hw g a b hab, map_mul, map_mul, map_star]
  choose c hc using Implements.exists_circle_smul hβ hρ' hw₁ hw'
  refine ⟨W, c, fun a x => by rw [← hF, hW], fun g x => ?_⟩
  rw [hc, smul_apply, ← hW]

include hβ hgrp in
/-- **The index is the class of any quadruple.** For an irreducible representation that is
quasi-equivalent to a GNS representation of the restricted state, and unitaries that implement the
symmetry in it, a class is the index of the state exactly when it is the class of these
unitaries. -/
theorem isSymmetryIndex_iff_hasProjectiveClass (hπ : π.IsGNSTriple (hι.restrictRegion Γ ω) Ω)
    (hρ : ρ.IsIrreducibleRep) (he : ρ.IsQuasiEquivalent π) {w : G → unitary (K →L[ℂ] K)}
    (hw : hι.Implements Γ β ρ w) {κ : H2 (Rep.trivial ℤ G (Additive Circle))} :
    hι.IsSymmetryIndex Γ β ω κ ↔ Representation.HasProjectiveClass w κ := by
  refine ⟨?_, fun hκ => ⟨H, inferInstance, inferInstance, inferInstance, π, Ω, K, inferInstance,
    inferInstance, inferInstance, ρ, w, hπ, hρ, he, hw, hκ⟩⟩
  rintro ⟨H', _, _, _, π', Ω', L, _, _, _, σ, w', hπ', hσ, hσπ, hw', hκ⟩
  have := hρ.1
  obtain ⟨κ', hκ'⟩ := Representation.HasProjectiveClass.exists_class w
    (Implements.exists_circle_smul_mul hβ hgrp hρ hw)
  rwa [eq_of_hasProjectiveClass hβ hπ' hσ hσπ hw' hκ hπ hρ he hw hκ']

end Checks.Quantum
