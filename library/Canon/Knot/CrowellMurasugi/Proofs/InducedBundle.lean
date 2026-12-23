/-
From a bundle of the exterior to a fibred link.
-/
import Canon.Bridge.Proofs.Knot.LinkExteriorAtlas
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.Bundle
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.MeridianTurns
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.PositiveTube
import Canon.Lemmas.Knot.ExteriorRetraction

/-!
# A bundle of the exterior of a link makes it fibred

A smooth surface bundle of the exterior in the 3-sphere of a tube with positive frames that
induces the total linking class gives a binding function of the link
(`Knot.CrowellMurasugi.exists_isBindingFunction_of_bundle_inducing`), so the link is fibred
(`Knot.CrowellMurasugi.isFibred_of_bundle_inducing`).
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Knot.CrowellMurasugi

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The exterior in the 3-sphere of a tube of a link of space is path-connected. -/
theorem pathConnectedSpace_exterior_toSphere (T : Tube L) :
    PathConnectedSpace ↥T.toSphere.exterior := by
  have hC : IsCompact L.carrier := isCompact_iUnion fun i =>
    (L.periodic i).compact_of_continuous Real.two_pi_pos.ne' (L.contMDiff i).continuous
  have : PathConnectedSpace ↥L.toSphere.complement := by
    refine isPathConnected_iff_pathConnectedSpace.1 ?_
    show IsPathConnected (L.toSphere.carrier)ᶜ
    rw [L.carrier_toSphere]
    exact isPathConnected_compl_image_stereoInv hC L.isPathConnected_carrier_compl
  exact Function.Surjective.pathConnectedSpace
    (fun y => ⟨T.toSphere.exteriorInclusion y,
      T.toSphere.exteriorRetraction_exteriorInclusion y⟩)
    T.toSphere.exteriorRetraction.continuous

variable (hn : 0 < n) (T : Tube L) (hT : ∀ i, 0 < T.coreFrameDet i)
  [ChartedSpace (EuclideanHalfSpace 3) ↥T.toSphere.exterior]
  [IsManifold (𝓡∂ 3) ∞ ↥T.toSphere.exterior]
  (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞
    (Subtype.val : ↥T.toSphere.exterior → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  (hret : ∀ r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ↥T.toSphere.exterior,
    (∀ x : ↥T.toSphere.exterior, r x = x) → ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r T.toSphere.exterior)
  (p : C(↥T.toSphere.exterior, Circle)) (hp : Manifold3.IsSmoothSurfaceBundle p)
  (x : ↥T.toSphere.exterior) (φ : FundamentalGroup ↥T.toSphere.exterior x →* Multiplicative ℤ)
  (e : FundamentalGroup Circle (p x) ≃* Multiplicative ℤ)
  (he : ∀ g, e (FundamentalGroup.map p x g) = φ g)
  (hmer : ∀ (i : Fin n) (y : ↥T.toSphere.exterior) (γ : Path y y),
    (∀ s : unitInterval, (γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T.toSphere i (0, Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I))) →
    ∀ δ : Path y x, φ (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = Multiplicative.ofAdd 1)

include hn hT hval hret hp he hmer

/-- **A bundle of the exterior inducing the class of the meridians gives a binding function.** -/
theorem exists_isBindingFunction_of_bundle_inducing : ∃ Φ, L.toSphere.IsBindingFunction Φ := by
  have := pathConnectedSpace_exterior_toSphere T
  have hmem : ∀ i (s : ℝ), T.toSphere i (0, Complex.exp (s * Complex.I)) ∈ T.toSphere.exterior :=
    fun i s => T.toSphere.boundaryTorus_subset_exterior i
      (T.toSphere.apply_mem_boundaryTorus_iff.2 ⟨rfl, Complex.norm_exp_ofReal_mul_I s⟩)
  obtain ⟨d, hd, hθ⟩ := Circle.exists_common_turn p x φ e he
    (fun i s => (⟨_, hmem i s⟩ : T.toSphere.exterior))
    (fun i => ((T.toSphere.continuous i).comp (by fun_prop)).subtype_mk _)
    (fun i s => by
      simp only [Subtype.mk.injEq]
      congr 2
      push_cast
      rw [add_mul, Complex.exp_periodic])
    fun i y γ hγ => hmer i y γ fun s => congrArg Subtype.val (hγ s)
  exact Link.exists_isBindingFunction_of_isSmoothSurfaceBundle hn T.toSphere hval hret hp hd
    (fun i => (hθ i).imp fun θ h => ⟨h.1, h.2.1, fun s _ => h.2.2 s⟩)
    fun i j => mul_pos (T.frameDet_toSphere_pos (hT i)) (T.frameDet_toSphere_pos (hT j))

/-- **A bundle of the exterior inducing the class of the meridians fibres the link.** -/
theorem isFibred_of_bundle_inducing : L.toSphere.IsFibred := by
  obtain ⟨Φ, hΦ⟩ :=
    exists_isBindingFunction_of_bundle_inducing hn T hT hval hret p hp x φ e he hmer
  obtain ⟨q, -, hq⟩ := hΦ.exists_fibration hn
  exact ⟨q, hq⟩

end Knot.CrowellMurasugi
