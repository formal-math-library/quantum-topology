/-
The open solid torus about the axis circle of space, and spheres in it that avoid an essential set.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.Knot.ExpTube
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSphere
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic

/-!
# The solid torus about the round circle of space

The exponential tube of the unknot read on `S¹ × ℂ` fills the complement of the `z`-axis.

Route: a smooth sphere of space bounds a ball by Alexander's theorem; the outside of an open solid
torus about the round circle reaches to infinity, so the ball lies in the solid torus, and it
holds no set that goes round.

## Main results

* `Canon.CoreStraightening.axisTube`
* `Canon.CoreStraightening.spheresBoundBalls_axisTube_diff`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.CoreStraightening

open Chartwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The exponential tube of the unknot. -/
def unknotTube : Knot.Tube Knot.unknot where
  toFun _ := Knot.ExpTube.tubeFun
  contMDiff' _ := Knot.ExpTube.contMDiff_tubeFun
  periodic' _ t w := Knot.ExpTube.tubeFun_add_two_pi t w
  mfderiv_injective' _ p := Knot.ExpTube.mfderiv_tubeFun_injective p
  injective' _ _ _ _ _ _ h := ⟨Subsingleton.elim _ _, Knot.ExpTube.tubeFun_injective h⟩
  core' _ t := Knot.ExpTube.tubeFun_zero t

/-- The solid torus about the round circle, `(z, w) ↦ (e ^ Re w • z, Im w)`. -/
def axisTube : Circle × ℂ → E3 := unknotTube.circleTube 0

/-- It is an open embedding. -/
theorem isOpenEmbedding_axisTube : IsOpenEmbedding axisTube :=
  unknotTube.isOpenEmbedding_circleTube 0

/-- It is a local diffeomorphism. -/
theorem isLocalDiffeomorph_axisTube :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ axisTube :=
  unknotTube.isLocalDiffeomorph_circleTube 0

/-- It is continuous. -/
theorem continuous_axisTube : Continuous axisTube := isOpenEmbedding_axisTube.continuous

/-- Its height is the imaginary part of the disc coordinate. -/
theorem axisTube_apply_two (p : Circle × ℂ) : axisTube p 2 = p.2.im := rfl

/-- Its distance from the axis is the exponential of the real part of the disc coordinate. -/
theorem axisTube_sq_add_sq (p : Circle × ℂ) :
    axisTube p 0 ^ 2 + axisTube p 1 ^ 2 = Real.exp p.2.re ^ 2 :=
  Knot.ExpTube.tubeFun_sq_add_sq _

/-- It reaches every point off the axis. -/
theorem exists_axisTube_eq {x : E3} (hx : 0 < x 0 ^ 2 + x 1 ^ 2) : ∃ p, axisTube p = x := by
  obtain ⟨q, -, hq⟩ := (Knot.ExpTube.tubeFun_image univ).ge ⟨hx, mem_univ _⟩
  exact ⟨(Circle.exp q.1, q.2), (unknotTube.circleTube_exp 0 q.1 q.2).trans hq⟩

/-- The closed ball of a chart onto space meets no connected unbounded set that avoids its
sphere. -/
theorem disjoint_ball_of_unbounded {Φ : OpenPartialHomeomorph E3 E3} (ht : Φ.target = univ)
    {Y : Set E3} (hY : IsPreconnected Y) (hd : Disjoint Y (Φ.symm '' sphere 0 1))
    (hu : ∀ R : ℝ, ∃ y ∈ Y, R < ‖y‖) : Disjoint (Φ.symm '' closedBall 0 1) Y := by
  rcases subset_ball_or_compl_closedBall ht hY hd with h | h
  · obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : E3) 1).image_of_continuousOn
      (Φ.continuousOn_symm.mono (by simp [ht]))).isBounded.exists_norm_le
    obtain ⟨y, hy, hyR⟩ := hu R
    exact absurd (hR y (image_mono ball_subset_closedBall (h hy))) (not_le.2 hyR)
  · exact disjoint_left.2 fun y hy hy' => h hy' hy

/-- **Spheres round an essential set.**  In the open solid torus of radius `r` about the round
circle, less a connected part that holds a loop going once round, smooth spheres bound balls. -/
theorem spheresBoundBalls_axisTube_diff {r : ℝ} {B : Set E3} (hB : IsPreconnected B)
    {c : C(Circle, Circle × ℂ)}
    (hc : (ContinuousMap.fst.comp c).Homotopic (ContinuousMap.id Circle))
    (hcB : ∀ z, axisTube (c z) ∈ B) :
    SpheresBoundBalls (axisTube '' (univ ×ˢ ball 0 r) \ B) := by
  intro U f hU hf hreg hsub hsphere
  have hZ : IsLevelSphere {y | y ∈ U ∧ f y = 0} := ⟨hsphere, U, f, hU, hf, hreg, rfl⟩
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := hZ.exists_chart (φ := OpenPartialHomeomorph.refl E3)
    (by simpa using contMDiff_id.contMDiffOn) (by simpa using contMDiff_id.contMDiffOn) rfl
    (subset_univ _)
  have hoff : Φ.symm '' sphere 0 1 ⊆ axisTube '' (univ ×ˢ ball 0 r) \ B := h5 ▸ hsub
  set K := Φ.symm '' closedBall (0 : E3) 1
  -- the axis
  have haxis : Disjoint K {x : E3 | x 0 = 0 ∧ x 1 = 0} := by
    refine disjoint_ball_of_unbounded h3 ?_ (disjoint_left.2 fun x hx hxS => ?_) fun R => ?_
    · have : {x : E3 | x 0 = 0 ∧ x 1 = 0} = range fun z : ℝ => !₂[0, 0, z] := by
        ext x
        refine ⟨fun h => ⟨x 2, ?_⟩, ?_⟩
        · ext i; fin_cases i <;> simp [h.1, h.2]
        · rintro ⟨z, rfl⟩; simp
      rw [this]
      exact isPreconnected_range ((PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp
        (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
    · obtain ⟨p, -, rfl⟩ := (hoff hxS).1
      have := axisTube_sq_add_sq p
      rw [hx.1, hx.2] at this
      nlinarith [Real.exp_pos p.2.re]
    · refine ⟨!₂[0, 0, |R| + 1], by simp, lt_of_lt_of_le ?_ (PiLp.norm_apply_le _ 2)⟩
      simp only [Matrix.cons_val, Real.norm_eq_abs]
      rw [abs_of_nonneg (show (0 : ℝ) ≤ |R| + 1 by positivity)]
      linarith [le_abs_self R]
  -- the part outside the radius
  have hout : Disjoint K (axisTube '' (univ ×ˢ (ball 0 r)ᶜ)) := by
    refine disjoint_ball_of_unbounded h3 ?_ (disjoint_left.2 fun x hx hxS => ?_) fun R => ?_
    · have : ConnectedSpace Circle :=
        Circle.exp_surjective.connectedSpace Circle.exp.continuous
      have : PreconnectedSpace Circle := inferInstance
      refine (isPreconnected_univ.prod ?_).image _ continuous_axisTube.continuousOn
      rcases le_or_gt r 0 with hr | hr
      · simpa [ball_eq_empty.2 hr] using isPreconnected_univ
      · have hcompl : (ball (0 : ℂ) r)ᶜ =
            (fun q : Circle × ℝ => q.2 • (q.1 : ℂ)) '' (univ ×ˢ Ici r) := by
          ext w
          rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
          refine ⟨fun hw => ?_, ?_⟩
          · have hw0 : w ≠ 0 := norm_pos_iff.1 (hr.trans_le hw)
            refine ⟨(⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw0)⟩, ‖w‖),
              ⟨mem_univ _, hw⟩, smul_inv_smul₀ (norm_ne_zero_iff.2 hw0) w⟩
          · rintro ⟨⟨z, t⟩, ⟨-, ht : r ≤ t⟩, rfl⟩
            rwa [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (hr.le.trans ht)]
        rw [hcompl]
        have hpc := (isPreconnected_univ (α := Circle)).prod (isPreconnected_Ici (a := r))
        exact hpc.image _
          (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).continuousOn
    · obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, hqp⟩ := (hoff hxS).1
      exact hp.2 (isOpenEmbedding_axisTube.injective hqp ▸ hq.2)
    · refine ⟨_, mem_image_of_mem _ (show ((1 : Circle), (⟨0, |R| + |r| + 1⟩ : ℂ)) ∈ _ from
        ⟨mem_univ _, ?_⟩), lt_of_lt_of_le ?_ (PiLp.norm_apply_le _ 2)⟩
      · rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        rw [abs_of_nonneg (show (0 : ℝ) ≤ |R| + |r| + 1 by positivity)]
        linarith [le_abs_self r, abs_nonneg R]
      · rw [axisTube_apply_two, Real.norm_eq_abs,
          abs_of_nonneg (show (0 : ℝ) ≤ |R| + |r| + 1 by positivity)]
        linarith [le_abs_self R, abs_nonneg r]
  have hKin : K ⊆ axisTube '' (univ ×ˢ ball 0 r) := fun x hx => by
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra h
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact disjoint_left.1 haxis hx ⟨h0, h1⟩
    obtain ⟨p, rfl⟩ := exists_axisTube_eq hpos
    refine ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩
    by_contra hp
    exact disjoint_left.1 hout hx ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
  -- the essential part
  have hBK : Disjoint K B := by
    rcases subset_ball_or_compl_closedBall h3 hB
      (disjoint_left.2 fun x hx hxS => (hoff hxS).2 hx) with h | h
    · exfalso
      have hin : ∀ z, axisTube (c z) ∈ K := fun z =>
        image_mono ball_subset_closedBall (h (hcB z))
      let e := isOpenEmbedding_axisTube.isEmbedding.toHomeomorph
      let G : C(closedBall (0 : E3) 1, Circle) :=
        ⟨fun x => (e.symm ⟨Φ.symm x, image_subset_range _ _
            (hKin (mem_image_of_mem _ x.2))⟩).1,
          (e.symm.continuous.comp (((Φ.continuousOn_symm.mono (by simp [h3])).comp_continuous
            continuous_subtype_val fun x => x.2).subtype_mk _)).fst⟩
      have hmem : ∀ z, Φ (axisTube (c z)) ∈ closedBall (0 : E3) 1 := fun z => by
        obtain ⟨p, hp, e⟩ := hin z
        rw [← e, Φ.right_inv (h3 ▸ mem_univ p)]
        exact hp
      let L : C(Circle, closedBall (0 : E3) 1) :=
        ⟨fun z => ⟨Φ (axisTube (c z)), hmem z⟩, ((Φ.continuousOn.comp_continuous
          (continuous_axisTube.comp c.continuous) fun z => h4 ▸ mem_univ _).subtype_mk _)⟩
      have hGL : G.comp L = ContinuousMap.fst.comp c := ContinuousMap.ext fun z => by
        refine congrArg Prod.fst (e.symm_apply_eq.2 (Subtype.ext ?_))
        exact Φ.left_inv (h4 ▸ mem_univ _)
      have : ContractibleSpace (closedBall (0 : E3) 1) :=
        (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
      obtain ⟨y, hy⟩ := ((id_nullhomotopic (closedBall (0 : E3) 1)).comp_right G).comp_left L
      rw [ContinuousMap.comp_id, hGL] at hy
      exact Circle.not_nullhomotopic_of_odd (ContinuousMap.id Circle) (fun _ => rfl)
        ⟨y, hc.symm.trans hy⟩
    · exact disjoint_left.2 fun x hx hx' => h hx' hx
  exact ⟨Φ, h1, h2, h3, h5, fun x hx => ⟨hKin hx, disjoint_left.1 hBK hx⟩⟩

end Canon.CoreStraightening

end
