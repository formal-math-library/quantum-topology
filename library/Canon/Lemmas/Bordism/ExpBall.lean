/-
The ball with the collar `exp (-t) • z` as a bounding 3-manifold of the sphere.
-/
import Canon.Lemmas.Bordism.SignatureBall
import Canon.Lemmas.Bordism.SphereMirror
import Canon.Lemmas.CGP.Pants.Bordism
import Canon.Lemmas.CGP.UnitBall.Model.Core

/-!
# The ball with an exponential collar

The radial collar of the unit ball is reparametrised by `t ↦ 1 - exp (-t)`, so that the inversion
in the unit sphere becomes the change of sign of the collar coordinate.

## Main results

* `BordismB.exists_expBall`: the ball as a bordism with corners from the empty surface to the
  sphere, a smooth domain of `ℝ × ℝ × ℝ` with the collar `exp (-t) • z`.
-/

open scoped Manifold ContDiff
open Set Function BordismB.HalfBall BordismB.SphereMirror

noncomputable section

namespace BordismB

open ClosedOrientedManifold (empty)

/-- **The ball with an exponential collar.** -/
theorem exists_expBall :
    ∃ (V : TwoBordism (emptyBordism (empty 1) (empty 1)) (sphere 1))
      (ι : V.carrier → ℝ × ℝ × ℝ),
      Manifold.IsSmoothDomain ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ι ∧ range ι = ball ∧
      V.orientation.Preserves
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation) ι ∧
      ConnectedSpace V.carrier ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ (u : EuclideanHalfSpace 1) (s : (sphere 1).carrier), u.1 0 < ε →
        ι (V.targetCollar (u, s)) = Real.exp (-(u.1 0)) • crd s := by
  obtain ⟨B⟩ := CGP.UnitBall.nonempty_model
  obtain ⟨hsm, hinj, hrange, hor⟩ := B.isSpaceModel
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := Manifold.exists_contDiff_squeeze (c := 1 / 8) (by norm_num)
  set ψ : ℝ → ℝ := fun t => 1 - Real.exp (-κ t) with hψdef
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.sub (Real.contDiff_exp.comp hκ.neg)
  have hψd : ∀ t, 0 < deriv ψ t := fun t => by
    have h : HasDerivAt ψ (-(Real.exp (-κ t) * -deriv κ t)) t :=
      (((hκ.differentiable (by simp)) t).hasDerivAt.neg.exp).const_sub 1
    rw [h.deriv]
    nlinarith [Real.exp_pos (-κ t), hκd t]
  have hψ0 : ψ 0 = 0 := by simp [hψdef, hκid 0 (by norm_num)]
  have hψlt : ∀ t, ψ t < 1 / 8 := fun t => by
    have := Real.add_one_le_exp (-κ t)
    simp only [hψdef]
    linarith [hκlt t]
  have hψnn : ∀ t, 0 ≤ t → 0 ≤ ψ t := fun t ht =>
    hψ0 ▸ (strictMono_of_deriv_pos hψd).monotone ht
  set W := B.W.reparamOut hψ hψd hψ0
  -- smoothness is detected in space
  have hle : ∀ w, (B.ι w).1 ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2 ≤ 1 := fun w => by
    have h : B.ι w ∈ range B.ι := mem_range_self w
    rw [hrange] at h
    exact h
  have hdom : Manifold.IsSmoothDomain (𝓡∂ (2 + 1)) B.ι := by
    refine ⟨hinj, hsm, fun {E _ _ H _} J {X _ _} f x hf => ?_⟩
    by_cases hx : (B.ι (f x)).1 ^ 2 + (B.ι (f x)).2.1 ^ 2 + (B.ι (f x)).2.2 ^ 2 < 1
    · have hσ := B.contMDiffOn_σ.contMDiffAt
        (CGP.UnitBall.Model.isOpen_openBall.mem_nhds hx)
      exact (hσ.comp x hf).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => (B.σ_ι (f y)).symm)
    · have heq := le_antisymm (hle (f x)) (not_lt.1 hx)
      have hinj' : Injective fun w => Skein.ofCoords3 (B.ι w) :=
        fun a b h => hinj (by simpa using congrArg Knot.coords3 h)
      refine Manifold.contMDiffAt_of_radial_collar (c := B.W.outCollar)
        (ι := fun w => Skein.ofCoords3 (B.ι w))
        B.W.isLocalDiffeomorph_outCollar.contMDiff hinj' (a := 0) (R := 1) (s := -1)
        (ε := 1 / 8) one_pos (by norm_num) (by norm_num) ?_ ?_ J f x ?_
        ((Skein.ofCoords3.contMDiff (n := ∞)).contMDiffAt.comp x hf)
      · intro u z hu
        refine (congrArg Skein.ofCoords3 (B.ι_outCollar u hu z)).trans ?_
        rw [Skein.ofCoords3_mul, zero_add]
        congr 1
        simp only [Manifold.halfLineCoord]
        ring
      · intro w
        have h1 : ‖Skein.ofCoords3 (B.ι w)‖ ≤ 1 := by
          nlinarith [norm_nonneg (Skein.ofCoords3 (B.ι w)), Skein.norm_sq_ofCoords3 (B.ι w), hle w]
        rw [sub_zero]
        exact div_nonneg_of_nonpos (by linarith) (by norm_num)
      · rw [sub_zero]
        nlinarith [norm_nonneg (Skein.ofCoords3 (B.ι (f x))),
          Skein.norm_sq_ofCoords3 (B.ι (f x))]
  set d := SignatureBall.carrierDiffeomorph W
  let ι : W.carrier → ℝ × ℝ × ℝ := B.ι
  have hdomW : Manifold.IsSmoothDomain (𝓡∂ (2 + 1)) ι := hdom
  have horW : W.orientation.Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation) ι := hor
  have hrangeW : range ι = ball := hrange
  have hballrange : range (ι ∘ d.symm) = ball := by
    rw [EquivLike.range_comp ι d.symm]
    exact hrangeW
  have hdd : Manifold.IsSmoothDomain ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (ι ∘ d.symm) :=
    hdomW.comp_diffeomorph d.symm
  have hod : (SignatureBall.carrierOrientation W).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation)
      (ι ∘ d.symm) := fun w =>
    Manifold.Orientation.PreservesAt.comp (horW _)
      (Manifold.ModelChange.preserves_equiv_symm _ _ _ w)
      (hdomW.contMDiff.mdifferentiableAt (by simp)) (d.symm.mdifferentiable (by simp) _)
  refine ⟨SignatureBall.toTwoBordism W, ι ∘ d.symm, hdd, hballrange, hod, ?_, 1 / 32,
    by norm_num, ?_⟩
  · have : ConnectedSpace W.carrier := by
      have hind : Topology.IsInducing ι :=
        (hdomW.contMDiff.continuous.isClosedEmbedding hdomW.injective).isInducing
      refine { toPreconnectedSpace := ⟨?_⟩, toNonempty := ⟨B.σ 0⟩ }
      rw [← hind.isPreconnected_image, image_univ, hrangeW]
      exact CGP.UnitBall.Model.convex_closedBall.isPreconnected
    exact d.toHomeomorph.surjective.connectedSpace d.continuous
  · intro u s hu
    show ι (d.symm (d (W.outCollar (SignatureBall.sideDiffeomorph _ (u, s))))) = _
    rw [d.symm_apply_apply]
    let z : (ClosedOrientedManifold.sphere 2).carrier := chg.symm s
    show B.ι (B.W.outCollar (Manifold.halfLineMap ψ u, z)) = _
    have hc : (Manifold.halfLineMap ψ u).1 0 = ψ (u.1 0) :=
      Manifold.halfLineCoord_map (hψnn _ (Manifold.halfLineCoord_nonneg u))
    rw [B.ι_outCollar _ (by rw [hc]; exact hψlt _), hc]
    simp only [hψdef, hκid (u.1 0) (by linarith), sub_sub_cancel]
    rfl

end BordismB
