/-
The unit ball read backwards: a decorated cobordism from the sphere to the empty surface.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.CGP.UnitBall.Tube

/-!
# Turning the cube upside down

* `CGP.UnitBall.flipHeight`: the map `(x, y, z) ↦ (x, y, 1 - z)`, which turns the cube upside down.
* `CGP.UnitBall.contDiff_flipHeight`: turning the cube is smooth.
* `CGP.UnitBall.fderiv_flipHeight`: the differential of turning the cube changes the sign of the
  height.
* `CGP.UnitBall.flipHeight_mem_openCube`: turning the cube keeps the open cube.
* `CGP.UnitBall.preservesAt_neg_flipHeight`: turning the cube reverses the orientation of space.
* `CGP.IsProductEnd.flipHeight`: an end on the top face gives, upside down, an end on the bottom
  face over the same marked point.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set Filter

noncomputable section

namespace CGP

namespace UnitBall

/-! ### The cube upside down -/

/-- The map `(x, y, z) ↦ (x, y, 1 - z)`, which turns the cube upside down. -/
def flipHeight (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, 1 - p.2.2)

/-- Turning the cube twice gives the cube. -/
theorem flipHeight_flipHeight (p : ℝ × ℝ × ℝ) : flipHeight (flipHeight p) = p := by
  simp [flipHeight]

/-- Turning the cube is smooth. -/
theorem contDiff_flipHeight : ContDiff ℝ ∞ flipHeight :=
  contDiff_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_const.sub (contDiff_snd.comp contDiff_snd)))

/-- The differential of turning the cube changes the sign of the height. -/
theorem fderiv_flipHeight (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ flipHeight p v = (v.1, v.2.1, -v.2.2) := by
  have h : HasFDerivAt flipHeight
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))) p :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk
      ((hasFDerivAt_snd.comp p hasFDerivAt_snd).const_sub 1))
  rw [h.fderiv]
  rfl

/-- Turning the cube keeps the open cube. -/
theorem flipHeight_mem_openCube {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) :
    flipHeight p ∈ openCube := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1, ?_, ?_⟩
  · show 0 < (1 : ℝ) - p.2.2
    exact sub_pos.2 h3
  · show (1 : ℝ) - p.2.2 < 1
    exact sub_lt_self _ h2

/-- Turning the cube reverses the orientation of space. -/
theorem preservesAt_neg_flipHeight (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (-(Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)) flipHeight p := by
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 3) finrank_space finrank_space
    (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) flipHeight p
      ((Module.Basis.ofEquivFun spaceCoord) i)) =
      fun i => fderiv ℝ flipHeight p ((Module.Basis.ofEquivFun spaceCoord) i) := by
    funext i
    rw [mfderiv_eq_fderiv]
    rfl
  have h' := det_spaceCoord_eq_det3 fun i =>
    fderiv ℝ flipHeight p ((Module.Basis.ofEquivFun spaceCoord) i)
  rw [ofEquivFun_spaceCoord_apply.1, ofEquivFun_spaceCoord_apply.2.1,
    ofEquivFun_spaceCoord_apply.2.2, fderiv_flipHeight, fderiv_flipHeight, fderiv_flipHeight]
    at h'
  refine lt_of_eq_of_lt ((congrArg (Module.Basis.ofEquivFun spaceCoord).det hfun).trans h') ?_
  norm_num [det3]

/-! ### The arc upside down -/

variable (r : ℕ) [NeZero r]

variable {r}

omit [NeZero r] in
/-- An end on the top face gives, upside down, an end on the bottom face over the same marked
point. -/
theorem _root_.CGP.IsProductEnd.flipHeight {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F}
    (h : IsProductEnd c N φ true a p) :
    IsProductEnd c (UnitBall.flipHeight ⁻¹' N) (φ ∘ UnitBall.flipHeight) false a p := by
  obtain ⟨hc, hd, g, k, U, δ, hU, ha, hδ, hk, hmem, hlim, hg, hgv, hφ⟩ := h
  refine ⟨hc, hd, g, fun u => 1 - k u, U, δ, hU, ha, hδ, continuousOn_const.sub hk,
    fun u hu => ⟨by linarith [(hmem u hu).2], sub_lt_self _ (hmem u hu).1⟩, ?_, hg, hgv,
    fun q hq u hu => ?_⟩
  · have := hlim.const_sub (1 : ℝ)
    simpa [level] using this
  · simpa [UnitBall.flipHeight] using hφ q hq u hu

end UnitBall

end CGP
