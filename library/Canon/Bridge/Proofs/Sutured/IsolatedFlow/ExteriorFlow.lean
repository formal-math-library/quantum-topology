/-
The flow of the exterior of a knot with two meridional sutures.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FirstPiece
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.MeridianRim
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Step.Parent

/-!
# The flow of the meridian exterior, with the piece it is built on

When a flow along a sheet with vanishing pattern gives a property `R` of the straight parent of
thin cuts with flows, and `R` gives a flow, the flows climb the hierarchy of the cut exterior of a
knot, and the step once more gives one of the exterior with two meridians as sutures, together
with a piece that has the property.

## Main results

* `Canon.Sutured.IsSurfaceExterior.exists_exteriorFlow`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.IsSurfaceExterior

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {o : Manifold.Orientation (𝓡 3) SphereThree}

/-- Given sheet flows with vanishing pattern after fingers and
a property `R` of their pieces that thin cuts with flows imply and that gives a flow, the exterior
with two meridians as sutures has a flow and a piece with `R` at the end of a finger family. -/
theorem exists_exteriorFlow (hX : IsSurfaceExterior F τ E φ) {g : ℕ}
    (hg : K.1.HasSeifertGenus g) (hF : F.HasGenus g)
    {R : Piece SphereThree → (SphereThree → ℂ) → Prop}
    (hR : ∀ Q ψ, R Q ψ → HasIsolatedFlow o Q.height Q.sign)
    (hsaddle : ∀ {P : Piece SphereThree} {ψ : SphereThree → ℂ}, P.IsSheet ψ → P.MeetsEdge ψ →
      P.HasReachingRim ψ → P.filled = ∅ →
        ∃ S, P.IsFingerFamily ψ S ∧ S 0 = P.sign ∧ P.IsCrossingSign ψ (S 1) ∧
          ∃ G : SheetFlow o P.height (S 1) ψ, G.HasVanishingPattern)
    (hslab : ∀ {Q : Piece SphereThree} {ψ : SphereThree → ℂ}
      {v : SphereThree → EuclideanSpace ℝ (Fin 3)}, Q.IsSheet ψ → Q.MeetsEdge ψ → Q.filled = ∅ →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) SphereThree)) →
      (∀ᶠ x in 𝓝ˢ (Q.sheet ψ), ψ x ∈ Complex.slitPlane ∧
        rateAlong v (fun y => (ψ y).arg) x = 1) →
      (∀ᶠ x in 𝓝ˢ (Q.rim ψ), rateAlong v Q.height x = 0 ∧ rateAlong v Q.sign x = 0) →
      ∀ G : SheetFlow o Q.height Q.sign ψ, G.HasVanishingPattern →
        ∃ e > 0, ∀ δ ∈ Ioc 0 e, Q.IsAdmissibleWidth ψ δ →
          HasIsolatedFlow o (Q.cutHeight ψ δ) (Q.cutSign ψ) → R Q ψ) :
    ∃ E₁ Q : Piece SphereThree, E₁.height = E.height ∧ E₁.filled = ∅ ∧ E₁.IsSheet φ ∧
      (∀ z, ∀ w : ℂ, ‖w‖ < 2 → E₁.sign (toSphereThree (τ (z, w))) = -2 * (z : ℂ).re) ∧
      Q.height = E.height ∧ R Q φ ∧
      (∃ T, E₁.IsFingerFamily φ T ∧ T 0 = E₁.sign ∧ T 1 = Q.sign) ∧
      HasIsolatedFlow o E₁.height E₁.sign := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨E₁, hh, hf, hsign, hbd, hsheet⟩ := hX.exists_meridianExterior
  obtain ⟨ε, hε, hflow⟩ := (hX.eventually_hasIsolatedFlow_cut hg hF
    (fun _ hf hg hr hε H =>
      Piece.hasIsolatedFlow_of_slabPiece  hsaddle hslab hR hg.1 hg.2.1 hr hf hε H)
    hh hsign hbd).exists
  obtain ⟨Q, hQh, hRQ, hT, hback⟩ := Piece.exists_slabPiece hsaddle hslab hsheet
    (hX.meetsEdge_of_height_eq hh) (hX.hasReachingRim hh hsign) hf hε hflow
  exact ⟨E₁, Q, hh, hf, hsheet, hsign, hQh.trans hh, hRQ, hT, hback (hR Q φ hRQ)⟩

end Canon.Sutured.IsSurfaceExterior

end
