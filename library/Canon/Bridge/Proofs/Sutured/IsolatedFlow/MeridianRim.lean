/-
The rim of the surface on the exterior with two meridional sutures.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FingerFamily
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Meridian

/-!
# The rim on the meridian exterior

On the exterior with two meridians as sutures the rim of the surface is the longitude of the tube,
one circle, which crosses both sutures.

## Main results

* `Canon.Sutured.IsSurfaceExterior.rim_eq`
* `Canon.Sutured.IsSurfaceExterior.exists_rim_suture`
* `Canon.Sutured.IsSurfaceExterior.hasReachingRim`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

namespace IsSurfaceExterior

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E E₁ : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The rim of the surface is the longitude of the tube at `1`. -/
theorem rim_eq (hX : IsSurfaceExterior F τ E φ) (hh : E₁.height = E.height) :
    E₁.rim φ = range fun z => toSphereThree (τ (z, 1)) := by
  ext x
  constructor
  · rintro ⟨h0, h1⟩
    rw [hh] at h0
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hX.edge_eq.le (show x ∈ E.edge from h0)
    rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨z, ?_⟩
    rw [show φ ((toSphereThree ∘ τ) (z, w)) = _ from
      hX.angle_tube z w (by linarith) (by linarith), hw, Complex.ofReal_one, div_one] at h1
    subst h1
    rfl
  · rintro ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hh, hX.height_tube z 1 (by norm_num)]
      norm_num
    · rw [hX.angle_tube z 1 (by norm_num) (by norm_num)]
      simp

/-- The surface meets the edge of the exterior with meridional sutures as it meets that of the
exterior. -/
theorem meetsEdge_of_height_eq (hX : IsSurfaceExterior F τ E φ) (hh : E₁.height = E.height) :
    E₁.MeetsEdge φ := by
  have hsheet : E₁.sheet φ = E.sheet φ := by simp [Piece.sheet, hh]
  have hedge : E₁.edge = E.edge := by simp [Piece.edge, hh]
  intro x hx
  rw [hsheet] at hx ⊢
  rw [hedge]
  exact hX.meetsEdge x hx

/-- The rim crosses both sutures at the places `± i`. -/
theorem exists_rim_suture (hX : IsSurfaceExterior F τ E φ) (hh : E₁.height = E.height)
    (hsign : ∀ z, ∀ w : ℂ, ‖w‖ < 2 → E₁.sign (toSphereThree (τ (z, w))) = -2 * (z : ℂ).re) :
    ∃ x ∈ E₁.rim φ, E₁.sign x = 0 :=
  ⟨_, (hX.rim_eq hh).ge ⟨Circle.exp (Real.pi / 2), rfl⟩, by
    rw [hsign _ _ (by norm_num), Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two,
      mul_zero]⟩

/-- The rim, one circle with a suture on it, reaches the sutures. -/
theorem hasReachingRim (hX : IsSurfaceExterior F τ E φ) (hh : E₁.height = E.height)
    (hsign : ∀ z, ∀ w : ℂ, ‖w‖ < 2 → E₁.sign (toSphereThree (τ (z, w))) = -2 * (z : ℂ).re) :
    E₁.HasReachingRim φ := by
  intro a _ W ⟨hWr, hW, hW'⟩ hne hpos
  have hconn : IsPreconnected (E₁.rim φ) := by
    rw [hX.rim_eq hh]
    exact isPreconnected_range (continuous_toSphereThree.comp
      (hX.isOpenEmbedding.continuous.comp (by fun_prop)))
  obtain ⟨x, hx, hs⟩ := hX.exists_rim_suture hh hsign
  have hxW : x ∈ W := by
    by_contra hxW
    obtain ⟨y, -, h1, h2⟩ := isPreconnected_closed_iff.1 hconn W (E₁.rim φ \ W) hW hW'
      (fun y hy => (em (y ∈ W)).imp id fun h => ⟨hy, h⟩)
      (hne.imp fun y hy => ⟨hWr hy, hy⟩) ⟨x, hx, hx, hxW⟩
    exact h2.2 h1
  exact absurd (hpos x hxW) (by rw [hs, mul_zero]; exact lt_irrefl 0)

end IsSurfaceExterior

end Canon.Sutured

end
