/-
The one-loop invariant of a two-bridge knot is the adjoint torsion.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.KeptEdges
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.ShadowLinkStructure
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Identity
import Canon.KnotResurgence.OneLoopTorsion.Statements
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Meridian
import Canon.Lemmas.SpineCalculus.OneLoop.LoopEssential

/-!
# The one-loop invariant of a two-bridge knot is the adjoint torsion

The case of hyperbolic two-bridge knots, from the identity for all ideal triangulations with
torus cusps.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra
open scoped MatrixGroups Manifold

namespace TuraevViro.GluedTetrahedra

open SpineCalculus SpineCalculus.OneLoop

/-- **Garoufalidis and Yoon**: hyperbolic two-bridge knots.

Route: departs from the published proof, which collapses the octahedral decomposition of a diagram,
reduces the Jacobian there to the invariant of Ohtsuki and Takata, cites their theorem for
two-bridge knots, and reaches other triangulations by the invariance under 2–3 and 0–2 moves, which
connect them (Kalelkar, Schleimer and Segerman). In the place of all this stands the identity
`SpineCalculus.OneLoop.oneLoop_eq_torsion` of the fibred case, for the given triangulation. The
source writes down one flattening and cites that the others give the same value; here flattenings
exist by `SpineCalculus.exists_isCombinatorialFlattening`, and the identity holds for each. A
meridian loop has a primitive class (`Peripheral.exists_functional_meridian`), and positive
imaginary parts make the Jacobian invertible by Choi's argument
(`det_gluingJacobian_ne_zero_of_im_pos`). The bridge number, the hyperbolicity of the knot, the
finite volume and the holonomy of the structure are not used. -/
theorem oneLoopInvariant_eq_adjointTorsion_of_isTwoBridge_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (_hK : K.IsHyperbolic) {p : ℕ} {m : ℤ} (_hpm : Knot.IsTwoBridge p m K)
    (N : Knot.Tube K) (T : GluedTetrahedra ↥N.exterior) (hT : T.IsOneCusped)
    (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) (_hvol : S.volume < ⊤)
    (x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ)
    (ρ : FundamentalGroup ↥N.exterior x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (_hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)))
    (L : T.CuspLoop) (hmer : N.IsMeridianLoop T L)
    (μ : C(Circle, ↥N.exterior)) (hL : L.Represents μ)
    (z : T.Tet → ℂ) (him : ∀ t, 0 < (z t).im) (hz : T.IsCompleteShape z)
    (hdev : T.HasDevelopingHolonomy z ρ)
    (e : T.Tet ≃ T.Edge) (r : Fin 1 ↪ T.Tet) :
    (∃ f, T.IsCombinatorialFlattening L f) ∧
      (∃ τ, TriangulationB.IsAdjointTorsion ρ (fun _ : Fin 1 => ⋃ h, T.cuspTorus h)
        (fun _ => μ) τ) ∧
      ∀ f, T.IsCombinatorialFlattening L f →
        ∀ τ, TriangulationB.IsAdjointTorsion ρ (fun _ : Fin 1 => ⋃ h, T.cuspTorus h)
            (fun _ => μ) τ →
          T.oneLoopInvariant e r (fun _ => L) z f = τ ∨
            T.oneLoopInvariant e r (fun _ => L) z f = -τ := by
  classical
  obtain ⟨hTc, h1⟩ := isTorusCusped_of_isOneCusped hT
  have hμT : ∀ θ, ∃ h, μ θ ∈ T.cuspTorus h := fun θ => by
    obtain ⟨x, ζ, l, -, -, ⟨H⟩⟩ := exists_realization_of_represents hL
    have := H.prop 1 θ
    simpa using this
  obtain ⟨h₀, -⟩ := hμT 1
  rw [show (fun _ : Fin 1 => ⋃ h, T.cuspTorus h) = fun i => T.cuspTorus (cuspEquiv h1 h₀ i) from
    funext fun _ => iUnion_cuspTorus_eq h1]
  have hmem : ∀ θ, μ θ ∈ T.cuspTorus h₀ := fun θ => by
    obtain ⟨h, hh⟩ := hμT θ
    exact h1 h h₀ ▸ hh
  have hdual : ∀ i : Fin 1, ∃ φ : T.PeripheralHomology →+ ℤ,
      ∀ j : Fin 1, φ (loopClass L) = if i = j then 1 else 0 := fun i => by
    obtain ⟨φ, hφ | hφ⟩ := Peripheral.exists_functional_meridian N hTc hmer hL
    · exact ⟨φ, fun j => by rw [Subsingleton.elim i j, if_pos rfl, hφ]⟩
    · exact ⟨-φ, fun j => by
        rw [Subsingleton.elim i j, if_pos rfl, AddMonoidHom.neg_apply, hφ, neg_neg]⟩
  have hne : loopClass L ≠ 0 := loopClass_ne_zero_of_dual (L := fun _ : Fin 1 => L) (hdual 0)
  obtain ⟨γ, V, hV, hVρ⟩ := exists_vertexLift hz hdev
  let c : Fin 1 ≃ T.Cusp := cuspEquiv h1 h₀
  have hstep := Truncated.cuspAt_step_of_represents L hTc.1.1 hL hmem
  have hJ := det_gluingJacobian_ne_zero_of_im_pos hTc him c.injective (L := fun _ => L)
    (fun _ => hstep) (fun _ => hne) e r
    (linearIndependent_keptEdges_of_isOneCusped e r hT)
  obtain ⟨⟨f₀, hf₀⟩, ⟨τ, hτ'⟩, heq⟩ := oneLoop_eq_torsion hTc S hz hdev hV hVρ c (fun _ => L)
    (fun _ => μ) (fun _ => hmem) (fun _ => hL) hdual
    (fun _ => V.translation_ne_zero_of_im_pos hTc hV him L hne) e r
    (det_cuspIncidence_of_isOneCusped hT e r c) hJ
  exact ⟨⟨f₀, hf₀ 0⟩, ⟨τ, hτ'⟩, fun f hf τ h => heq f (fun _ => hf) τ h⟩

end TuraevViro.GluedTetrahedra

end
