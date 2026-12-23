/-
The isolated flow of the exterior of a knot cut along a surface of least genus.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.Induction
import Canon.Bridge.Proofs.Sutured.Hierarchy.KnotStart
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Ball
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Family
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Meridian

/-!
# Where the isolated flow of a knot comes from

The exterior of a knot cut along a surface of least genus is a taut piece, so a property of pieces
that holds of balls and passes backwards along the hierarchy holds of it.  For isolated flows the
same cut may be taken from the exterior with two meridians as sutures, as the signs between the two
stay transverse on the cut.

## Main results

* `Canon.Sutured.IsSurfaceExterior.eventually_hasIsolatedFlow_cut`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.IsSurfaceExterior

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {o : Manifold.Orientation (𝓡 3) SphereThree}

/-- If isolated flows pass from the children of a good sheet to the parent, then for small widths
the exterior with two meridians as sutures, cut along the sheet of a surface of least genus, has
one. -/
theorem eventually_hasIsolatedFlow_cut (hX : IsSurfaceExterior F τ E φ) {g : ℕ}
    (hg : K.1.HasSeifertGenus g) (hF : F.HasGenus g)
    (hstep : ∀ {P : Piece SphereThree} {ψ : SphereThree → ℂ} {ε : ℝ}, P.IsTaut → P.filled = ∅ →
      IsGoodSheet P ψ → P.HasReachingRim ψ → P.IsAdmissibleWidth ψ ε →
        (∀ P', P.IsChildOfWidth ψ ε P' → HasIsolatedFlow o P'.height P'.sign) →
          HasIsolatedFlow o P.height P.sign)
    {E₁ : Piece SphereThree} (hh : E₁.height = E.height)
    (hsign : ∀ z, ∀ w : ℂ, ‖w‖ < 2 → E₁.sign (toSphereThree (τ (z, w))) = -2 * (z : ℂ).re)
    (hbd : ∀ x, |E₁.sign x| ≤ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), E₁.IsAdmissibleWidth φ ε ∧
      HasIsolatedFlow o (E₁.cutHeight φ ε) (E₁.cutSign φ) := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  filter_upwards [hX.eventually_exists_taut_unfilled hg hF,
    hX.eventually_exists_signFamily hh hsign hbd] with ε hP hS
  obtain ⟨P₀, hadm, hheight, hsgn, -, ht, hE, hs, hf⟩ := hP
  obtain ⟨hadm₁, -, S, hSs, hS0, hS1, hSt⟩ := hS
  have hflow : HasIsolatedFlow o P₀.height P₀.sign :=
    property_of_hierarchy (C := fun P => HasIsolatedFlow o P.height P.sign) ht hE hs hf
      (fun _ _ _ hP htP hg hr hε H => hstep htP (hP.filled_eq_empty hf) hg hr hε H)
      fun P _ htP he hc => P.hasIsolatedFlow_of_ball htP he hc
  have hcut : E₁.cutHeight φ ε = E.cutHeight φ ε := by
    funext x
    simp [Piece.cutHeight, hh]
  have hside := (hadm.2 ε ⟨hadm.1, le_rfl⟩).1
  have hflow' : HasIsolatedFlow o (E.cutHeight φ ε) (E.cutSign φ) :=
    HasIsolatedFlow.congr_edge P₀.isCompactSide hside (by rw [hheight])
      (fun x hx => hsgn x hx) P₀.contMDiff_sign (Piece.contMDiff_cutSign hX.isSheet.contMDiff)
      (fun x hx hs => P₀.transverse x hx (by simp [hs])) (hadm.2 ε ⟨hadm.1, le_rfl⟩).2 hflow
  refine ⟨hadm₁, ?_⟩
  have := HasIsolatedFlow.of_family (H := fun _ => E₁.cutHeight φ ε) (S := S)
    ((Piece.contMDiff_cutHeight hX.isSheet.contMDiff ε).comp contMDiff_snd) hSs
    (fun _ _ => (hadm₁.2 ε ⟨hadm₁.1, le_rfl⟩).1) hSt (by rw [hS0, hcut]; exact hflow')
  rwa [hS1] at this

end Canon.Sutured.IsSurfaceExterior

end
