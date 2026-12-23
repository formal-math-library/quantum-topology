/-
The one-loop invariant of a fibred manifold is the adjoint torsion.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.KeptEdges
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.ShadowLinkStructure
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Identity
import Canon.KnotResurgence.OneLoopTorsion.Statements
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Meridian
import Canon.Lemmas.SpineCalculus.OneLoop.LoopEssential

/-!
# The one-loop invariant of a fibred manifold is the adjoint torsion

The case of the complements of one cusp that fibre over the circle, from the identity for all
ideal triangulations with torus cusps.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra
open scoped MatrixGroups Manifold

namespace TuraevViro.GluedTetrahedra

open SpineCalculus SpineCalculus.OneLoop

/-- **Dunfield, Garoufalidis and Yoon**: the fibred case.

Route: departs from the published proof, which compares the one-loop polynomial of a layered
triangulation of the fibration with the torsion polynomial and uses invariance under moves; neither
polynomial is needed. One identity, `SpineCalculus.OneLoop.oneLoop_eq_torsion`, is proved for
every ideal triangulation with torus cusps. The spine complex of the triangulation maps to the
twisted complex of the subdivided truncated tetrahedra with a sign as torsion of the cone
(`Truncated.exists_sign_matTorsion_coneMat_inclMatrix`) and has as torsion the Jacobian of the
gluing equations times the monomial of a flattening (`VertexLift.exists_spine_torsion`). So the
torsion exists with that value (`Truncated.exists_isAdjointTorsion`), and it is unique up to sign
(`eq_or_eq_neg_of_isAdjointTorsion`): two triangulations are compared on the double along the
cusp tori (`exists_coneTorsion_eq_sign`), by invariance under subdivision
(`coneTorsion_eq_trivial_of_subdivision`) and the Hauptvermutung in dimension three
(`exists_common_subdivision_homotopic`). Essential curves translate
(`Truncated.translation_ne_zero_of_essential`) and have dual functionals
(`Peripheral.exists_dual_loopClass`), which give flattenings
(`SpineCalculus.exists_isCombinatorialFlattening`); independence of the flattening, cited in the
source, is `oneLoopInvariant_eq_or_eq_neg_of_flattenings`. The Jacobian is invertible
(`Truncated.det_gluingJacobian_ne_zero_of_completeStructure`), so the invariant does not vanish
(`oneLoopInvariant_ne_zero_of_det_gluingJacobian`), by infinitesimal rigidity of structures of
finite volume (`Peripheral.exists_eq_sub_of_traceForm`, resting on Matsushima's positivity
through `InfinitesimalRigidity.exists_eq_sub_of_cuspSystem`). The fibration is not used. -/
theorem oneLoopInvariant_eq_adjointTorsion_of_fibred_proved {M : Type} [TopologicalSpace M]
    (T : GluedTetrahedra M) (hT : T.IsOneCusped)
    (_hfib : Manifold3.IsPuncturedSurfaceBundle ↥(⋃ h, T.cuspTorus h)ᶜ)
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
        T.oneLoopInvariant e r (fun _ => L) z f ≠ 0 ∧
        (∀ f', T.IsCombinatorialFlattening L f' →
          T.oneLoopInvariant e r (fun _ => L) z f' = T.oneLoopInvariant e r (fun _ => L) z f ∨
            T.oneLoopInvariant e r (fun _ => L) z f' =
              -T.oneLoopInvariant e r (fun _ => L) z f) ∧
        ∀ τ, TriangulationB.IsAdjointTorsion ρ (fun _ : Fin 1 => ⋃ h, T.cuspTorus h)
            (fun _ => μ) τ →
          T.oneLoopInvariant e r (fun _ => L) z f = τ ∨
            T.oneLoopInvariant e r (fun _ => L) z f = -τ :=
  oneLoop_oneCusped hT S hvol x₀ hρ hμ hμT hess hL hz hdev e r

end TuraevViro.GluedTetrahedra

end
