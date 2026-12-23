/-
The exteriors of the two balls of a cut cylinder over the sphere.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.CouponBall
import Canon.DGGPR.Proofs.Spanning.Neck.SphereCut
import Canon.DGGPR.Proofs.Spanning.Neck.CylinderCut.Height
import Canon.Lemmas.CGP.CylinderPoint
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Skein.CubeChart

/-!
# The exterior of a ball in a cut cylinder

A model of the unit ball less the closed ball with the square `1/2` of the radius covers the part
of the cylinder over the sphere above the height `1/5`, and read backwards the part below `4/5`:
a point goes to the height given by its radius, over its direction.

## Main definitions

* `DGGPR.Spanning.eCut`: the covering, and `DGGPR.Spanning.ballShell` the exterior.

## Main results

* `DGGPR.Spanning.isLocalDiffeomorphAt_eCut`, `DGGPR.Spanning.preservesAt_eCut`: it is a positive
  local diffeomorphism.
* `DGGPR.Spanning.eCut_injOn`, `DGGPR.Spanning.image_eCut`: it is injective, and its image.
* `DGGPR.Spanning.eCut_outCollar`: it keeps the collar of the sphere.
-/

open scoped Manifold ContDiff Topology
open BordismB Set Filter Manifold

noncomputable section

namespace DGGPR.Spanning

/-- The sphere on which the rows lie. -/
abbrev twoSphere : ClosedOrientedManifold 2 := ClosedOrientedManifold.sphere 2

variable (M : CGP.UnitBall.Model)

/-- The square of the distance from the centre in a model of the ball. -/
def ballRho (w : M.W.carrier) : ℝ := sqRadius (M.ι w)

/-- The direction from the centre in a model of the ball. -/
def ballDir (w : M.W.carrier) : twoSphere.carrier :=
  Schoenflies.sphereRetraction 2 (Skein.ofCoords3 (M.ι w))

/-- The exterior of the closed ball. -/
def ballShell : Set M.W.carrier := {w | 1 / 2 < ballRho M w}

/-- The covering of a part of the cylinder by the exterior, at the side `out`. -/
def eCut (out : Bool) (w : M.W.carrier) : (BordismB.cylinder twoSphere).carrier :=
  CGP.cylinderPoint twoSphere (sideHeight out √(ballRho M w)) (ballDir M w)

theorem norm_ofCoords3 (p : ℝ × ℝ × ℝ) : ‖Skein.ofCoords3 p‖ = √(sqRadius p) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Skein.ofCoords3_apply]
  simp [sqRadius]

theorem ofCoords3_spacePoint (x : twoSphere.carrier) : Skein.ofCoords3 (spacePoint x) = x.1 := by
  rw [Skein.ofCoords3_apply]
  ext i
  fin_cases i <;> rfl

theorem sqRadius_smul (s : ℝ) (p : ℝ × ℝ × ℝ) : sqRadius (s • p) = s ^ 2 * sqRadius p := by
  simp only [sqRadius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem sqRadius_smul_spacePoint (s : ℝ) (x : twoSphere.carrier) :
    sqRadius (s • spacePoint x) = s ^ 2 := by
  rw [sqRadius_smul, show sqRadius (spacePoint x) = 1 from sqSum_spacePoint x, mul_one]

theorem ballRho_le_one (w : M.W.carrier) : ballRho M w ≤ 1 := by
  have h : M.ι w ∈ range M.ι := mem_range_self w
  rwa [M.isSpaceModel.2.2.1] at h

theorem contMDiff_ι : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ M.ι := M.isSpaceModel.1

theorem continuous_ballRho : Continuous (ballRho M) :=
  (by unfold sqRadius; fun_prop : Continuous sqRadius).comp (contMDiff_ι M).continuous

theorem isOpen_ballShell : IsOpen (ballShell M) :=
  isOpen_lt continuous_const (continuous_ballRho M)

variable {M}

/-- The map `ι` undoes `σ` on the closed ball. -/
private theorem ι_σ_eq {p : ℝ × ℝ × ℝ} (hp : sqRadius p ≤ 1) : M.ι (M.σ p) = p := by
  have hp' : p ∈ range M.ι := by
    rw [M.isSpaceModel.2.2.1]
    exact hp
  obtain ⟨w, rfl⟩ := hp'
  exact congrArg M.ι (M.σ_ι w)

theorem sqrt_ballRho_mem {w : M.W.carrier} (hw : w ∈ ballShell M) :
    √(ballRho M w) ∈ Ioc √(1 / 2) 1 :=
  ⟨Real.sqrt_lt_sqrt (by norm_num) hw, Real.sqrt_le_one.2 (ballRho_le_one M w)⟩

theorem sqrt_ballRho_pos {w : M.W.carrier} (hw : w ∈ ballShell M) : 0 < √(ballRho M w) :=
  (Real.sqrt_nonneg _).trans_lt (sqrt_ballRho_mem hw).1

theorem ι_eq_smul {w : M.W.carrier} (hw : w ∈ ballShell M) :
    M.ι w = √(ballRho M w) • spacePoint (ballDir M w) := by
  have hne : Skein.ofCoords3 (M.ι w) ≠ 0 := norm_ne_zero_iff.1 (by
    rw [norm_ofCoords3]; exact (sqrt_ballRho_pos hw).ne')
  have h := Schoenflies.coe_sphereRetraction hne
  rw [norm_ofCoords3, Skein.ofCoords3_apply] at h
  have hp : spacePoint (ballDir M w) = (√(ballRho M w))⁻¹ • M.ι w := by
    have e0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
    have e1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h
    have e2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
    simp at e0 e1 e2
    simp only [spacePoint, ballDir, Skein.ofCoords3_apply]
    exact Prod.ext e0 (Prod.ext e1 e2)
  rw [hp, smul_smul, mul_inv_cancel₀ (sqrt_ballRho_pos hw).ne', one_smul]

theorem ballRho_of_eq {w : M.W.carrier} {s : ℝ} {x : twoSphere.carrier}
    (h : M.ι w = s • spacePoint x) : ballRho M w = s ^ 2 := by
  rw [ballRho, h, sqRadius_smul_spacePoint]

theorem ballDir_of_eq {w : M.W.carrier} {s : ℝ} {x : twoSphere.carrier} (hs : 0 < s)
    (h : M.ι w = s • spacePoint x) : ballDir M w = x := by
  have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hn : ‖s • x.1‖ = s := by rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos hs]
  have hne : s • x.1 ≠ 0 := norm_ne_zero_iff.1 (hn.trans_ne hs.ne')
  rw [ballDir, h, ContinuousLinearMap.map_smul, ofCoords3_spacePoint]
  refine Subtype.ext ?_
  rw [Schoenflies.coe_sphereRetraction hne, hn, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

theorem eCut_of_eq (out : Bool) {w : M.W.carrier} {s : ℝ} {x : twoSphere.carrier} (hs : 0 < s)
    (h : M.ι w = s • spacePoint x) :
    eCut M out w = CGP.cylinderPoint twoSphere (sideHeight out s) x := by
  rw [eCut, ballRho_of_eq h, Real.sqrt_sq hs.le, ballDir_of_eq hs h]

theorem ι_outCollar_eq {q : EuclideanHalfSpace 1 × twoSphere.carrier} (hq : q.1.1 0 < 1 / 8) :
    M.ι (M.W.outCollar q) = (1 - q.1.1 0) • spacePoint q.2 := by
  rw [M.ι_outCollar q.1 hq]
  rfl

/-- The collar of the cylinder at the side `out`. -/
def sideCollar (out : Bool) :
    EuclideanHalfSpace 1 × twoSphere.carrier → (BordismB.cylinder twoSphere).carrier :=
  if out then (BordismB.cylinder twoSphere).outCollar else (BordismB.cylinder twoSphere).inCollar

/-- The covering keeps the collar of the sphere. -/
theorem eCut_outCollar (out : Bool) {q : EuclideanHalfSpace 1 × twoSphere.carrier}
    (hq : q.1.1 0 ≤ 1 / 100) : eCut M out (M.W.outCollar q) = sideCollar out q := by
  have h0 : 0 ≤ q.1.1 0 := q.1.2
  rw [eCut_of_eq out (by linarith) (ι_outCollar_eq (by linarith))]
  have hm : halfLineMk (q.1.1 0) = q.1 := halfLineMk_coord q.1
  cases out
  · have h := CGP.cylinder_inCollar_eq twoSphere h0 q.2
    rw [hm] at h
    simp only [sideCollar, Bool.false_eq_true, if_false, sideHeight, cutHeight_rim h0 hq,
      sub_sub_cancel]
    exact h.symm
  · have h := CGP.cylinder_outCollar_eq twoSphere h0 q.2
    rw [hm] at h
    simp only [sideCollar, if_true, sideHeight, cutHeight_rim h0 hq]
    exact h.symm

theorem ballRho_outCollar {q : EuclideanHalfSpace 1 × twoSphere.carrier} (hq : q.1.1 0 < 1 / 8) :
    ballRho M (M.W.outCollar q) = (1 - q.1.1 0) ^ 2 :=
  ballRho_of_eq (ι_outCollar_eq hq)

theorem outCollar_mem_ballShell {q : EuclideanHalfSpace 1 × twoSphere.carrier}
    (hq : q.1.1 0 < 1 / 8) : M.W.outCollar q ∈ ballShell M := by
  show 1 / 2 < ballRho M _
  rw [ballRho_outCollar hq]
  nlinarith [q.1.2]

theorem exists_outEnd_eq {w : M.W.carrier} (hw : ballRho M w = 1) : ∃ x, M.W.outEnd x = w := by
  have hs : w ∈ ballShell M := by show 1 / 2 < ballRho M w; rw [hw]; norm_num
  refine ⟨ballDir M w, M.isSpaceModel.2.1 ?_⟩
  have h0 : (halfLineMk 0).1 0 = 0 := by norm_num [halfLineMk]
  have h := ι_outCollar_eq (M := M) (q := (halfLineMk 0, ballDir M w))
    (by norm_num [halfLineMk])
  rw [ι_eq_smul hs, hw, Real.sqrt_one, one_smul]
  refine h.trans ?_
  show (1 - (halfLineMk 0).1 0) • spacePoint (ballDir M w) = _
  rw [h0, sub_zero, one_smul]

theorem isInteriorPoint_of_ballRho_lt {w : M.W.carrier} (hw : ballRho M w < 1) :
    (𝓡∂ (2 + 1)).IsInteriorPoint w := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hmem : w ∈ (𝓡∂ (2 + 1)).boundary M.W.carrier := hb
  rw [M.W.boundary_eq] at hmem
  rcases hmem with ⟨q, -, rfl⟩ | ⟨q, hq, rfl⟩
  · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) q.2
  · have h0 : q.1.1 0 = 0 := hq
    rw [ballRho_outCollar (by rw [h0]; norm_num), h0] at hw
    norm_num at hw

theorem contMDiffAt_ballDir {w : M.W.carrier} (hw : w ∈ ballShell M) :
    ContMDiffAt (𝓡∂ (2 + 1)) (𝓡 2) ∞ (ballDir M) w := by
  have hne : Skein.ofCoords3 (M.ι w) ≠ 0 := norm_ne_zero_iff.1 (by
    rw [norm_ofCoords3]; exact (sqrt_ballRho_pos hw).ne')
  exact (Manifold.contMDiffAt_sphereRetraction hne).comp w
    (Skein.ofCoords3.contDiff.contMDiff.comp (contMDiff_ι M)).contMDiffAt

theorem contMDiffAt_sqrt_ballRho {w : M.W.carrier} (hw : w ∈ ballShell M) :
    ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ (fun w => √(ballRho M w)) w := by
  have h : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => √(sqRadius p)) (M.ι w) :=
    (by unfold sqRadius; fun_prop : ContDiff ℝ ∞ sqRadius).contDiffAt.sqrt
      (lt_trans one_half_pos hw).ne'
  exact h.contMDiffAt.comp w (contMDiff_ι M).contMDiffAt

theorem contMDiffAt_eCut (out : Bool) {w : M.W.carrier} (hw : w ∈ ballShell M)
    (h1 : ballRho M w < 1) :
    ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (eCut M out) w := by
  have hs : √(ballRho M w) ∈ Ioo √(1 / 2) 1 :=
    ⟨(sqrt_ballRho_mem hw).1, (Real.sqrt_lt' one_pos).2 (by rwa [one_pow])⟩
  have hh : ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ (fun w => sideHeight out √(ballRho M w)) w :=
    (contDiffAt_sideHeight out ⟨Real.sqrt_nonneg _, hs.2.le⟩).contMDiffAt.comp w
      (contMDiffAt_sqrt_ballRho hw)
  exact ((CGP.contMDiffOn_cylinderPoint twoSphere).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    ⟨sideHeight_mem_Ioo out hs, mem_univ (ballDir M w)⟩)).comp w
    (hh.prodMk (contMDiffAt_ballDir hw))

theorem ballShell_diff_mem_nhds {w : M.W.carrier} (hw : w ∈ ballShell M) (h1 : ballRho M w < 1) :
    ∀ᶠ z in 𝓝 w, z ∈ ballShell M ∧ ballRho M z < 1 :=
  ((isOpen_ballShell M).eventually_mem hw).and
    ((isOpen_lt (continuous_ballRho M) continuous_const).eventually_mem h1)

/-- Inside the ball the derivative of the covering is injective. -/
theorem injective_mfderiv_eCut (out : Bool) {w : M.W.carrier} (hw : w ∈ ballShell M)
    (h1 : ballRho M w < 1) :
    Function.Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (eCut M out) w) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set r : M.W.carrier → ℝ := fun w => √(ballRho M w) with hrdef
  have hr := (contMDiffAt_sqrt_ballRho hw).mdifferentiableAt (by simp)
  have hd := (contMDiffAt_ballDir hw).mdifferentiableAt (by simp)
  have he := (contMDiffAt_eCut out hw h1).mdifferentiableAt (by simp)
  -- the direction does not move
  have hprojS : ContMDiff (𝓡∂ (2 + 1)) (𝓡 2) ∞ (CGP.cylinderProj twoSphere) :=
    contMDiff_snd.comp (cylinderDiffeomorph twoSphere).contMDiff
  have hv2 : mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (ballDir M) w v = 0 := by
    have hfun : CGP.cylinderProj twoSphere ∘ eCut M out = ballDir M :=
      funext fun z => CGP.cylinderProj_cylinderPoint _ _ _
    rw [← hfun, mfderiv_comp w (hprojS.mdifferentiable (by simp) _) he]
    show mfderiv _ _ (CGP.cylinderProj twoSphere) _ (mfderiv _ _ (eCut M out) w v) = 0
    rw [hv, map_zero]
  -- the radius does not move
  set h : (BordismB.cylinder twoSphere).carrier → ℝ := fun z =>
    ((cylinderDiffeomorph twoSphere z).1 : ℝ)
  have hhS : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ h :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp (cylinderDiffeomorph twoSphere).contMDiff)
  have hv1 : mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) r w v = 0 := by
    obtain ⟨d, hd0, hder⟩ := exists_hasDerivAt_sideHeight out
      (show r w ∈ Ioc (0 : ℝ) 1 from ⟨sqrt_ballRho_pos hw, (sqrt_ballRho_mem hw).2⟩)
    have hfun : h ∘ eCut M out =ᶠ[𝓝 w] sideHeight out ∘ r := by
      filter_upwards [(isOpen_ballShell M).eventually_mem hw] with z hz
      show ((cylinderDiffeomorph twoSphere (eCut M out z)).1 : ℝ) = _
      rw [eCut, CGP.cylinderDiffeomorph_cylinderPoint]
      exact congrArg Subtype.val
        (projIcc_of_mem zero_le_one (sideHeight_mem_Icc out (sqrt_ballRho_mem hz)))
    have hsd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (sideHeight out) (r w) :=
      hder.differentiableAt.mdifferentiableAt
    have e := congrArg (fun L => L v) (hfun.mfderiv_eq (I := 𝓡∂ (2 + 1)) (I' := 𝓘(ℝ, ℝ)))
    rw [mfderiv_comp w (hhS.mdifferentiable (by simp) _) he, mfderiv_comp w hsd hr] at e
    have e' : mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h (eCut M out w)
          (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (eCut M out) w v) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (sideHeight out) (r w)
          (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) r w v) := e
    rw [hv, map_zero, mfderiv_eq_fderiv, hder.hasFDerivAt.fderiv] at e'
    have e'' : (show ℝ from mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) r w v) * d = 0 := e'.symm
    exact (mul_eq_zero.1 e'').resolve_right hd0
  -- so the point does not move
  set μ : ℝ × twoSphere.carrier → ℝ × ℝ × ℝ := fun q => q.1 • spacePoint q.2 with hμdef
  have hsp : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ spacePoint :=
    ((EuclideanSpace.proj (0 : Fin 3)).prod ((EuclideanSpace.proj (1 : Fin 3)).prod
      (EuclideanSpace.proj (2 : Fin 3)))).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hμ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ μ :=
    contMDiff_fst.smul (hsp.comp contMDiff_snd)
  have hι : M.ι =ᶠ[𝓝 w] μ ∘ fun z => (r z, ballDir M z) := by
    filter_upwards [(isOpen_ballShell M).eventually_mem hw] with z hz
    exact ι_eq_smul hz
  have hpair : mfderiv (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun z => (r z, ballDir M z)) w v =
      0 := by
    rw [mfderiv_prodMk hr hd]
    exact Prod.ext hv1 hv2
  have hιv : mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) M.ι w v = 0 := by
    rw [hι.mfderiv_eq, mfderiv_comp w (hμ.mdifferentiable (by simp) _) (hr.prodMk hd)]
    show mfderiv _ _ μ _ (mfderiv _ _ (fun z => (r z, ballDir M z)) w v) = 0
    rw [hpair]
    exact map_zero _
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) M.σ (M.ι w) :=
    (M.contMDiffOn_σ.contMDiffAt (hopen.mem_nhds h1)).mdifferentiableAt (by simp)
  have hid : M.σ ∘ M.ι = id := funext M.σ_ι
  have e := mfderiv_comp w hσ ((contMDiff_ι M).mdifferentiable (by simp) w)
  rw [hid, mfderiv_id] at e
  refine (congrArg (fun L => L v) e).trans ?_
  show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) M.σ (M.ι w)
    (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) M.ι w v) = 0
  rw [hιv]
  exact map_zero _

/-- On the exterior the covering is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_eCut (out : Bool) {w : M.W.carrier} (hw : w ∈ ballShell M) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (eCut M out) w := by
  rcases (ballRho_le_one M w).lt_or_eq with h1 | h1
  · refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (isInteriorPoint_of_ballRho_lt h1)
      ?_ ⟨injective_mfderiv_eCut out hw h1, ?_⟩
    · filter_upwards [ballShell_diff_mem_nhds hw h1] with z hz
      exact contMDiffAt_eCut out hz.1 hz.2
    · exact (LinearMap.injective_iff_surjective
        (f := (show EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) from
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (eCut M out) w).toLinearMap)).1
        (injective_mfderiv_eCut out hw h1)
  · obtain ⟨x, rfl⟩ := exists_outEnd_eq h1
    have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (sideCollar out) := by
      cases out
      · exact (BordismB.cylinder twoSphere).isLocalDiffeomorph_inCollar
      · exact (BordismB.cylinder twoSphere).isLocalDiffeomorph_outCollar
    refine isLocalDiffeomorphAt_of_eventually_comp_eq (j := M.W.outCollar)
      (w := (halfLineMk 0, x)) (M.W.isLocalDiffeomorph_outCollar _) (hc _) ?_
    have hq : ∀ᶠ q in 𝓝 (halfLineMk 0, x), q.1.1 0 < (1 / 100 : ℝ) :=
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).eventually_mem
        (by simp [halfLineMk, halfLineCoord])
    filter_upwards [hq] with q hq
    exact eCut_outCollar out hq.le

theorem eCut_injOn (out : Bool) : InjOn (eCut M out) (ballShell M) := by
  intro w hw z hz h
  obtain ⟨h1, h2⟩ := CGP.cylinderPoint_inj twoSphere (sideHeight_mem_Icc out (sqrt_ballRho_mem hw))
    (sideHeight_mem_Icc out (sqrt_ballRho_mem hz)) h
  apply M.isSpaceModel.2.1
  rw [ι_eq_smul hw, ι_eq_smul hz, sideHeight_injOn out (sqrt_ballRho_mem hw)
    (sqrt_ballRho_mem hz) h1, h2]

theorem exists_ι_eq {s : ℝ} (hs : s ∈ Ioc √(1 / 2) 1) (x : twoSphere.carrier) :
    ∃ w ∈ ballShell M, M.ι w = s • spacePoint x := by
  have h0 : 0 < s := (Real.sqrt_nonneg _).trans_lt hs.1
  have hι : M.ι (M.σ (s • spacePoint x)) = s • spacePoint x :=
    ι_σ_eq (show sqRadius (s • spacePoint x) ≤ 1 by
      rw [sqRadius_smul_spacePoint]; exact pow_le_one₀ h0.le hs.2)
  refine ⟨_, ?_, hι⟩
  show 1 / 2 < ballRho M _
  rw [ballRho_of_eq hι]
  exact (Real.sqrt_lt (by norm_num) h0.le).1 hs.1

/-- The image of the exterior at the side `out`. -/
theorem image_eCut (out : Bool) {t : ℝ} (x : twoSphere.carrier)
    (ht : if out then t ∈ Ioc (1 / 5 : ℝ) 1 else t ∈ Ico (0 : ℝ) (4 / 5)) :
    CGP.cylinderPoint twoSphere t x ∈ eCut M out '' ballShell M := by
  cases out
  · obtain ⟨s, hs, hst⟩ := surjOn_cutHeight
      (show 1 - t ∈ Ioc (1 / 5 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    obtain ⟨w, hw, hι⟩ := exists_ι_eq (M := M) hs x
    refine ⟨w, hw, ?_⟩
    rw [eCut_of_eq false ((Real.sqrt_nonneg _).trans_lt hs.1) hι, sideHeight]
    simp [hst]
  · obtain ⟨s, hs, hst⟩ := surjOn_cutHeight ht
    obtain ⟨w, hw, hι⟩ := exists_ι_eq (M := M) hs x
    refine ⟨w, hw, ?_⟩
    rw [eCut_of_eq true ((Real.sqrt_nonneg _).trans_lt hs.1) hι, sideHeight]
    simp [hst]

/-- At the collar of the sphere the covering is positive. -/
theorem preservesAt_eCut_outCollar (out : Bool) {q : EuclideanHalfSpace 1 × twoSphere.carrier}
    (hq : q.1.1 0 < 1 / 100) :
    (if out then M.W.orientation else M.W.reverse.orientation).PreservesAt
      (BordismB.cylinder twoSphere).orientation (eCut M out) (M.W.outCollar q) := by
  have heq : sideCollar out =ᶠ[𝓝 q] eCut M out ∘ M.W.outCollar := by
    have hq' : ∀ᶠ p in 𝓝 q, p.1.1 0 < (1 / 100 : ℝ) :=
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).eventually_mem hq
    filter_upwards [hq'] with p hp
    exact (eCut_outCollar out hp.le).symm
  have hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) M.W.outCollar q :=
    (M.W.isLocalDiffeomorph_outCollar q).mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (eCut M out) (M.W.outCollar q) :=
    (isLocalDiffeomorphAt_eCut out
      (outCollar_mem_ballShell (by linarith))).mdifferentiableAt (by simp)
  have hj := M.W.reverses_outCollar q
  cases out
  · exact hj.of_comp_right
      (((BordismB.cylinder twoSphere).preserves_inCollar q).congr_of_eventuallyEq heq) hψ hd
  · exact Manifold.Orientation.preservesAt_neg_neg_iff.1 (hj.of_comp_right
      (((BordismB.cylinder twoSphere).reverses_outCollar q).congr_of_eventuallyEq heq) hψ hd)

/-- The open exterior is preconnected. -/
theorem isPreconnected_openShell :
    IsPreconnected {w | w ∈ ballShell M ∧ ballRho M w < 1} := by
  have : ConnectedSpace twoSphere.carrier := Manifold.connectedSpace_sphere 2
  have himage : {w | w ∈ ballShell M ∧ ballRho M w < 1} =
      (fun q : ℝ × twoSphere.carrier => M.σ (q.1 • spacePoint q.2)) ''
        (Ioo √(1 / 2) 1 ×ˢ univ) := by
    ext w
    constructor
    · rintro ⟨hw, h1⟩
      refine ⟨(√(ballRho M w), ballDir M w), ⟨⟨(sqrt_ballRho_mem hw).1,
        (Real.sqrt_lt' one_pos).2 (by rwa [one_pow])⟩, mem_univ _⟩, ?_⟩
      show M.σ (√(ballRho M w) • spacePoint (ballDir M w)) = w
      rw [← ι_eq_smul hw, M.σ_ι]
    · rintro ⟨⟨s, x⟩, ⟨hs, -⟩, rfl⟩
      have h0 : 0 < s := (Real.sqrt_nonneg _).trans_lt hs.1
      have hι : M.ι (M.σ (s • spacePoint x)) = s • spacePoint x :=
        ι_σ_eq (show sqRadius (s • spacePoint x) ≤ 1 by
          rw [sqRadius_smul_spacePoint]; exact pow_le_one₀ h0.le hs.2.le)
      have hρ : ballRho M (M.σ (s • spacePoint x)) = s ^ 2 := ballRho_of_eq hι
      refine ⟨show 1 / 2 < ballRho M (M.σ (s • spacePoint x)) by
        rw [hρ]
        exact (Real.sqrt_lt (by norm_num) h0.le).1 hs.1, ?_⟩
      rw [hρ]
      exact pow_lt_one₀ h0.le hs.2 two_ne_zero
  rw [himage]
  have hsp : Continuous spacePoint := by
    unfold spacePoint
    fun_prop
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ ?_
  refine M.contMDiffOn_σ.continuousOn.comp
    (continuous_fst.smul (hsp.comp continuous_snd)).continuousOn
    fun q hq => ?_
  show sqRadius (q.1 • spacePoint q.2) < 1
  rw [sqRadius_smul_spacePoint]
  exact pow_lt_one₀ ((Real.sqrt_nonneg _).trans hq.1.1.le) hq.1.2 two_ne_zero

/-- On the exterior the covering is positive, at the side `out = false` for the ball read
backwards. -/
theorem preservesAt_eCut (out : Bool) {w : M.W.carrier} (hw : w ∈ ballShell M) :
    (if out then M.W.orientation else M.W.reverse.orientation).PreservesAt
      (BordismB.cylinder twoSphere).orientation (eCut M out) w := by
  rcases (ballRho_le_one M w).lt_or_eq with h1 | h1
  · have hu : (halfLineMk (1 / 200)).1 0 = 1 / 200 := by norm_num [halfLineMk]
    set q₀ : EuclideanHalfSpace 1 × twoSphere.carrier := (halfLineMk (1 / 200), ballDir M w)
    have hq₀ : ballRho M (M.W.outCollar q₀) = (1 - 1 / 200) ^ 2 := by
      rw [ballRho_outCollar (q := q₀) (by rw [show q₀.1.1 0 = 1 / 200 from hu]; norm_num),
        show q₀.1.1 0 = 1 / 200 from hu]
    exact (preservesAt_eCut_outCollar out (q := q₀)
        (by rw [show q₀.1.1 0 = 1 / 200 from hu]; norm_num)
        ).of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) isPreconnected_openShell
      (fun z hz => isLocalDiffeomorphAt_eCut out hz.1)
      ⟨outCollar_mem_ballShell (by rw [show q₀.1.1 0 = 1 / 200 from hu]; norm_num),
        by rw [hq₀]; norm_num⟩ ⟨hw, h1⟩
  · obtain ⟨x, rfl⟩ := exists_outEnd_eq h1
    exact preservesAt_eCut_outCollar out (q := (halfLineMk 0, x)) (by norm_num [halfLineMk])

end DGGPR.Spanning

end
