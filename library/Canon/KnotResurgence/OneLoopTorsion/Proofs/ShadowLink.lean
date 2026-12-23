/-
The one-loop invariant of a fundamental shadow link is the adjoint torsion.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.KeptEdges
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.ShadowLinkStructure
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Identity
import Canon.KnotResurgence.OneLoopTorsion.Statements
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Meridian
import Canon.Lemmas.SpineCalculus.OneLoop.LoopEssential

/-!
# The one-loop invariant of a fundamental shadow link is the adjoint torsion

The case of complements of fundamental shadow links, from the identity for all ideal
triangulations with torus cusps.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra
open scoped MatrixGroups Manifold

namespace TuraevViro.GluedTetrahedra

open SpineCalculus SpineCalculus.OneLoop

open Classical in
/-- **Pandey and Wong**: complements of fundamental shadow links.

Route: the structure is built from the regular octahedra of the splitting, as in the source
(`exists_structure_of_isOctahedralSplitting`); the homeomorphism with the complement of the link is
not used, the geometry coming from the splitting alone. The published proof compares explicit values
of the two invariants: the torsion is given by Gram matrices, a theorem of Wong and Yang, both
change by the same factor with the curves, and by Dimofte and Garoufalidis the one-loop invariant
does not depend on the choices in its definition. None of these facts is used here. In their place
stands the identity `SpineCalculus.OneLoop.oneLoop_eq_torsion` for every ideal triangulation with
torus cusps, all peripheral curves and all choices, with the steps named at the fibred case in
`TuraevViro.GluedTetrahedra.oneLoopInvariant_eq_adjointTorsion_of_fibred_proved`. The Jacobian is
invertible by Choi's argument (`det_gluingJacobian_ne_zero_of_im_pos`), the curves have dual
functionals (`Peripheral.exists_dual_loopClass`), and the edges given up have incidence determinant
two with the cusps (`det_cuspIncidence_omitted`) because the blocks are connected. -/
theorem oneLoopInvariant_eq_adjointTorsion_of_fundamentalShadowLink_proved {g : ℕ}
    (D : FundamentalShadowLink g) {M : Type} [TopologicalSpace M] (T : GluedTetrahedra M)
    (hT : T.IsTorusCusped) (_hM : Nonempty (↥(⋃ h, T.cuspTorus h)ᶜ ≃ₜ ↥D.linkᶜ))
    (z : T.Tet → ℂ) (hD : D.IsOctahedralSplitting T z) :
    (T.IsCompleteShape z ∧
      ∃ (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) (x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ)
        (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
        S.volume < ⊤ ∧
        S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) ∧
        T.HasDevelopingHolonomy z ρ) ∧
    ∀ (x₀ : M) (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      T.HasDevelopingHolonomy z ρ →
    ∀ (n : ℕ) (c : Fin n ≃ T.Cusp) (μ : Fin n → C(Circle, M)),
      (∀ i, Function.Injective (μ i) ∧ (∀ θ, μ i θ ∈ T.cuspTorus (c i)) ∧
        ¬∃ b, (μ i).HomotopicWith (ContinuousMap.const Circle b)
          fun l => ∀ θ, l θ ∈ T.cuspTorus (c i)) →
    ∀ (L : Fin n → T.CuspLoop), (∀ i, (L i).Represents (μ i)) →
    ∀ (e : T.Tet ≃ T.Edge) (r : Fin n ↪ T.Tet),
      T.IsBasicEdges (fun _ => 1) ((Finset.univ \ Finset.univ.map r).map e.toEmbedding) →
      (∃ f, ∀ i, T.IsCombinatorialFlattening (L i) f) ∧
        (∃ τ, TriangulationB.IsAdjointTorsion ρ (fun i => T.cuspTorus (c i)) μ τ) ∧
        ∀ f, (∀ i, T.IsCombinatorialFlattening (L i) f) →
          ∀ τ, TriangulationB.IsAdjointTorsion ρ (fun i => T.cuspTorus (c i)) μ τ →
            T.oneLoopInvariant e r L z f = τ ∨ T.oneLoopInvariant e r L z f = -τ := by
  refine ⟨exists_structure_of_isOctahedralSplitting D hD, ?_⟩
  intro x₀ ρ hdev n c μ hμ L hL e r hB
  obtain ⟨hz, S, -⟩ := exists_structure_of_isOctahedralSplitting D hD
  have him := im_pos_of_isOctahedralSplitting hD
  obtain ⟨γ, V, hV, hVρ⟩ := exists_vertexLift hz hdev
  have hdual : ∀ i, ∃ φ : T.PeripheralHomology →+ ℤ,
      ∀ j, φ (loopClass (L j)) = @ite ℤ (i = j) (instDecidableEqFin n i j) 1 0 := fun i => by
    convert Peripheral.exists_dual_loopClass hT c c.injective L μ (fun i => (hμ i).1)
      (fun i => (hμ i).2.1) (fun i => (hμ i).2.2) hL i
  have hne : ∀ i, loopClass (L i) ≠ 0 := fun i => loopClass_ne_zero_of_dual (hdual i)
  have hJ := det_gluingJacobian_ne_zero_of_im_pos hT him c.injective
    (fun k => Truncated.cuspAt_step_of_represents (L k) hT.1.1 (hL k) (hμ k).2.1) hne e r
    (linearIndependent_keptEdges hB)
  exact oneLoop_eq_torsion hT S hz hdev hV hVρ c L μ (fun i => (hμ i).2.1) hL hdual
    (fun i => V.translation_ne_zero_of_im_pos hT hV him (L i) (hne i)) e r
    (det_cuspIncidence_omitted hD c hB) hJ

end TuraevViro.GluedTetrahedra

end
