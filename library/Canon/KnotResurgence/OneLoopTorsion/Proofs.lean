/-
The one-loop invariant equals the adjoint torsion.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.KeptEdges
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.ShadowLinkStructure
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Identity
import Canon.KnotResurgence.OneLoopTorsion.Statements
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Meridian
import Canon.Lemmas.SpineCalculus.OneLoop.LoopEssential

/-!
# The one-loop invariant equals the adjoint torsion

The one-loop conjecture as stated, from one identity for all ideal triangulations with torus
cusps.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra
open scoped MatrixGroups Manifold

namespace TuraevViro.GluedTetrahedra

open SpineCalculus SpineCalculus.OneLoop

/-- **The one-loop conjecture**, as stated.

Route: the source leaves it open, so there is no published proof to follow and the whole route is
a departure. It is `SpineCalculus.OneLoop.oneLoop_oneCusped`, from
`SpineCalculus.OneLoop.oneLoop_eq_torsion`: the value of the torsion on the truncated
triangulation (`Truncated.exists_isAdjointTorsion`), its uniqueness
(`eq_or_eq_neg_of_isAdjointTorsion`) and infinitesimal rigidity for the Jacobian
(`Truncated.det_gluingJacobian_ne_zero_of_completeStructure`), with the steps named at the fibred
case in `TuraevViro.GluedTetrahedra.oneLoopInvariant_eq_adjointTorsion_of_fibred_proved`. -/
theorem oneLoopInvariant_eq_adjointTorsion_proved {M : Type} [TopologicalSpace M]
    (T : GluedTetrahedra M) (hT : T.IsOneCusped)
    (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) (hvol : S.volume < ⊤)
    (x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ)
    (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)))
    (μ : C(Circle, M)) (hμ : Function.Injective μ) (hμT : ∀ θ, ∃ h, μ θ ∈ T.cuspTorus h)
    (hess : ¬∃ b, μ.HomotopicWith (ContinuousMap.const Circle b)
      fun l => ∀ θ, ∃ h, l θ ∈ T.cuspTorus h)
    (L : T.CuspLoop) (hL : L.Represents μ)
    (z : T.Tet → ℂ) (hz : T.IsCompleteShape z) (hdev : T.HasDevelopingHolonomy z ρ)
    (e : T.Tet ≃ T.Edge) (r : Fin 1 ↪ T.Tet) :
    (∃ f, T.IsCombinatorialFlattening L f) ∧
      (∃ τ, TriangulationB.IsAdjointTorsion ρ (fun _ : Fin 1 => ⋃ h, T.cuspTorus h)
        (fun _ => μ) τ) ∧
      ∀ f, T.IsCombinatorialFlattening L f →
        ∀ τ, TriangulationB.IsAdjointTorsion ρ (fun _ : Fin 1 => ⋃ h, T.cuspTorus h)
            (fun _ => μ) τ →
          T.oneLoopInvariant e r (fun _ => L) z f = τ ∨
            T.oneLoopInvariant e r (fun _ => L) z f = -τ := by
  obtain ⟨hf, hτ, h⟩ := oneLoop_oneCusped hT S hvol x₀ hρ hμ hμT hess hL hz hdev e r
  exact ⟨hf, hτ, fun f hf => (h f hf).2.2⟩

end TuraevViro.GluedTetrahedra

end
