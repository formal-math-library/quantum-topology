/-
Turaev's correspondence of combinatorial and smooth Euler structures is a bijection.
-/
import Canon.Bridge.Proofs.EulerStructure.TorsionIndependence.HalfSpace
import Canon.Lemmas.EulerStructure.Correspondence.Unique
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.TorsorHalfSpace
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.Intrinsic

/-!
# The canonical correspondence is a bijection

For every `C¹` triangulation of a closed connected oriented three-manifold, the canonical
correspondence of combinatorial and smooth Euler structures is the graph of a bijection.  It
commutes with the actions of first homology, and the torsion of a smooth structure is the torsion
of the complex with the corresponding combinatorial one.

Turaev, *Torsion invariants of Spin^c-structures on 3-manifolds*, section 2.

## Main results

* `SmoothEulerStructure.exists_equiv_isCanonical_iff`: the bijection and the actions.
* `SmoothEulerStructure.exists_equiv_isMaximalAbelianTorsion_iff`: the bijection and the torsions.
-/

universe u

open Set AlgebraicTopology
open Topology Topology.CWComplex
open scoped Manifold ContDiff

noncomputable section

namespace SmoothEulerStructure

/-- If every smooth structure `σ` corresponds to the translate of `e₀` by `δ σ`, for a bijection
`δ` with first homology, then the correspondence is the graph of a bijection. -/
theorem exists_equiv_of_isCanonical_vadd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {ℓ : E →L[ℝ] ℝ}
    (hI : range I = {y | 0 ≤ ℓ y}) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : TriangulationB M} [CWComplex (univ : Set M)]
    [CWComplex.Finite (univ : Set M)] {e₀ : EulerStructure M}
    (δ : SmoothEulerStructure I M ≃ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (hδ : ∀ σ, IsCanonical I T (δ σ +ᵥ e₀) σ) :
    ∃ Θ : EulerStructure M ≃ SmoothEulerStructure I M, (∀ e σ, IsCanonical I T e σ ↔ Θ e = σ) ∧
      ∀ h e, δ (Θ (h +ᵥ e)) = h + δ (Θ e) := by
  have hbij : Function.Bijective fun σ => δ σ +ᵥ e₀ :=
    ⟨fun σ σ' hσ => δ.injective ((EulerStructure.existsUnique_vadd_eq e₀ _).unique rfl hσ.symm),
      fun e => (EulerStructure.exists_vadd_eq e₀ e).imp' δ.symm fun h hh => by simpa using hh⟩
  let Θ := (Equiv.ofBijective _ hbij).symm
  have hΘ : ∀ e, δ (Θ e) +ᵥ e₀ = e := (Equiv.ofBijective _ hbij).apply_symm_apply
  refine ⟨Θ, fun e σ => ⟨fun h => ?_, ?_⟩, fun h e => ?_⟩
  · exact (Equiv.ofBijective _ hbij).symm_apply_eq.2 (h.eq_left hI (hδ σ))
  · rintro rfl
    simpa only [hΘ] using hδ (Θ e)
  · refine (EulerStructure.existsUnique_vadd_eq e₀ _).unique (hΘ _) ?_
    rw [add_vadd, hΘ]

/-- **Turaev's correspondence.**  For every `C¹` triangulation `T` of a closed connected oriented
three-manifold, the canonical correspondence is the graph of a bijection `Θ` from the combinatorial
Euler structures of `T` to the smooth ones, and `Θ` commutes with the actions of first homology. -/
theorem exists_equiv_isCanonical_iff {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {T : TriangulationB M} (hT : T.IsOfClass (𝓡 3) 1)
    [cw : CWComplex (univ : Set M)] [CWComplex.Finite (univ : Set M)] (hcw : cw = T.cwComplex) :
    ∃ Θ : EulerStructure M ≃ SmoothEulerStructure (𝓡 3) M,
      (∀ e σ, IsCanonical (𝓡 3) T e σ ↔ Θ e = σ) ∧
        ∀ h e σ, IsTranslate h (Θ e) σ ↔ Θ (h +ᵥ e) = σ := by
  subst hcw
  let := T.cwComplex
  obtain ⟨e₀, δ, hδ⟩ := exists_isCanonical_vadd o hT
  obtain ⟨Θ, hΘ, hadd⟩ := exists_equiv_of_isCanonical_vadd (ℓ := 0) (by simp) δ hδ
  refine ⟨Θ, hΘ, fun h e σ => ?_⟩
  rw [← FurtherTheory.ChargeChern.homologyAction_iff_isTranslate o,
    FurtherTheory.ChargeChern.homologyAction_iff o hδ, sub_eq_iff_eq_add, ← hadd,
    δ.apply_eq_iff_eq, eq_comm]

/-- **The torsion of a smooth Euler structure is that of a triangulation.**  For every `C¹`
triangulation `T` of a closed connected oriented three-manifold, the canonical correspondence is
the graph of a bijection `Θ`, and the maximal abelian torsion of the manifold with the smooth Euler
structure `Θ e` is that of the finite complex `T` with `e`. -/
theorem exists_equiv_isMaximalAbelianTorsion_iff {M : Type u} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M]
    (o : Manifold.Orientation (𝓡∂ 3) M) {T : TriangulationB M} (hT : T.IsOfClass (𝓡∂ 3) 1)
    [cw : CWComplex (univ : Set M)] [CWComplex.Finite (univ : Set M)] (hcw : cw = T.cwComplex) :
    ∃ Θ : EulerStructure M ≃ SmoothEulerStructure (𝓡∂ 3) M,
      (∀ e σ, IsCanonical (𝓡∂ 3) T e σ ↔ Θ e = σ) ∧
        ∀ e w q, IsMaximalAbelianTorsion (𝓡∂ 3) (Θ e) w q ↔
          Topology.CWComplex.IsMaximalAbelianTorsion e w q := by
  subst hcw
  let := T.cwComplex
  obtain ⟨e₀, δ, hδ⟩ := exists_isCanonical_vadd_halfSpace o hT
  obtain ⟨Θ, hΘ, -⟩ := exists_equiv_of_isCanonical_vadd (ℓ := EuclideanSpace.proj 0)
    (range_modelWithCornersEuclideanHalfSpace 3) δ hδ
  refine ⟨Θ, hΘ, fun e w q => ⟨fun h => h.2 T _ _ e ((hΘ e _).2 rfl), fun h => ?_⟩⟩
  obtain ⟨q', hq', -⟩ := existsUnique_isMaximalAbelianTorsion_halfSpace o (Θ e) w
  rwa [(Topology.CWComplex.IsMaximalAbelianTorsion.existsUnique_of_connectedSpace e w).unique h
    (hq'.2 T _ _ e ((hΘ e _).2 rfl))]

end SmoothEulerStructure
