/-
The pinched sweep in a pane and its value with a dot.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Balls
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Equations
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Sandwich
import Canon.Lemmas.Lasagna.Twist.Proofs.Neck.Composite
import Canon.Lemmas.Lasagna.Twist.Proofs.Neck.SphereValue
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two

/-!
# The pinched sweep

In coordinates about the angle `π` of a pane, with a third of the angle, the place and the height
as the first three coordinates, the pinched sweep of the round circle is a long barrel shrunk into
the unit ball.  So it is a sphere, connected and off the edges of the pane, and a picture with it
and one dot on it has in `KhR₂` the map of the picture without it.

## Main results

* `FoamCat.KirbyColour.isPreconnected_pinched`, `pinched_subset`: the pinched sweep.
* `FoamCat.KirbyColour.pinched_subset_interior`: its points are interior points.
* `FoamCat.KirbyColour.dotMap_pinched`: with one dot it may be taken out.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Metric Function

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna.LevelSheet (Slice lift)
open Lasagna.TubeNeck (Space barrel profile flat flat_apply norm_flat exists_flat_eq)

/-- The half length of the barrel of the pinched sweep. -/
def sphereLength : ℝ := Real.pi - 4 / 5

theorem sphereLength_nonneg : 0 ≤ sphereLength := by
  rw [sphereLength]; linarith [Real.pi_gt_three]

theorem sphereLength_small :
    (1 / 3 : ℝ) ^ 2 * ((sphereLength + 1 / 2) ^ 2 + 9 / 25) < 1 := by
  have h := Real.pi_lt_d4
  have h3 := Real.pi_gt_three
  rw [sphereLength]
  nlinarith

/-- Off the middle the drop of the discs is the profile of the long barrel. -/
theorem pinch_eq_profile_iff {a s : ℝ} (hs : |s| ≤ Real.pi) (ha : |a| = Real.pi - |s|) {c : ℝ}
    (hc : 0 ≤ c) : c = 9 / 25 * (1 - discDrop a) ↔ c = profile sphereLength s := by
  have hl := sphereLength_nonneg
  rcases le_or_gt (1 / 5) |a| with h | h
  · rw [discDrop, smoothAbs_eq (by nlinarith [sq_abs a]),
      Lasagna.TubeNeck.profile_eq_abs hl, ha, sphereLength,
      show |s| - (Real.pi - 4 / 5) = 4 / 5 - (Real.pi - |s|) by ring]
    constructor <;> intro e <;> linarith
  · refine iff_of_false (fun e => ?_) fun e => ?_
    · linarith [one_lt_discDrop (h.trans (by norm_num))]
    · have := Lasagna.TubeNeck.abs_le_of_profile_nonneg hl (hc.trans e.le)
      rw [sphereLength] at this
      linarith

/-- The angles about `π` and about `0`. -/
theorem abs_arg_eq_pi_sub {w : ℂ} (hw : w ≠ 0) :
    |Complex.arg w| = Real.pi - |Complex.arg (-w)| := by
  have h : ∀ z : ℂ, z ≠ 0 → |Complex.arg z| = Real.arccos (z.re / ‖z‖) := fun z hz => by
    rw [← Complex.cos_arg hz, ← Real.cos_abs,
      Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi z)]
  rw [h w hw, h (-w) (neg_ne_zero.2 hw), Complex.neg_re, norm_neg, neg_div, Real.arccos_neg]
  ring

/-- The zeros of the pinched sweep, in the angle about `π`. -/
theorem pinchedFn_eq_zero_iff {v u : ℝ} {w : ℂ} (hw : 1 ≤ ‖w‖) :
    pinchedFn v u w = 0 ↔ u ^ 2 + v ^ 2 = profile sphereLength (Complex.arg (-w)) := by
  rw [pinchedFn, pinchRadius, paneInner_eq_zero hw, sub_zero, one_mul, sub_eq_zero]
  exact pinch_eq_profile_iff (Complex.abs_arg_le_pi _)
    (abs_arg_eq_pi_sub (norm_pos_iff.1 (lt_of_lt_of_le one_pos hw))) (by positivity)

/-! ### The chart -/

/-- The coordinates about the angle `π`. -/
def sphereCoord (j : ℕ) (p : Space) : ℂ × ℂ :=
  (paneBase (1 + p 2 / 2) (Real.pi + 3 * p 0),
    ((pairMiddle j + pairHalf j * p 1 / 2 : ℝ) : ℂ) + (p 3 : ℂ) * Complex.I)

/-- A third of the angle about `π`, of the place and of the height, and the imaginary place. -/
def sphereInv (j : ℕ) (q : ℂ × ℂ) : Space :=
  !₂[Complex.arg (-q.1) / 3, 2 * (q.2.re - pairMiddle j) / pairHalf j,
    2 * (paneLevel q.1 - 1), q.2.im]

/-- The domain of the coordinates. -/
def sphereDomain : Set Space := ball 0 (26 / 25)

theorem closedBall_subset_sphereDomain : closedBall (0 : Space) 1 ⊆ sphereDomain :=
  closedBall_subset_ball (by norm_num)

theorem abs_lt_of_mem_sphereDomain {p : Space} (hp : p ∈ sphereDomain) (m : Fin 4) :
    |p m| < 26 / 25 :=
  (Real.norm_eq_abs (p m) ▸ PiLp.norm_apply_le p m).trans_lt (mem_ball_zero_iff.1 hp)

theorem neg_paneBase_pi_add (l t : ℝ) : -paneBase l (Real.pi + t) = paneBase l t := by
  rw [paneBase, paneBase, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem level_mem_of_mem_sphereDomain {p : Space} (hp : p ∈ sphereDomain) :
    1 + p 2 / 2 ∈ Icc (0 : ℝ) 2 ∧ 3 * p 0 ∈ Ioo (-Real.pi) Real.pi := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_lt_of_mem_sphereDomain hp 2)
  obtain ⟨h3, h4⟩ := abs_lt.1 (abs_lt_of_mem_sphereDomain hp 0)
  exact ⟨⟨by linarith, by linarith⟩, by linarith [Real.pi_gt_d4], by linarith [Real.pi_gt_d4]⟩

theorem sphereInv_sphereCoord (j : ℕ) {p : Space} (hp : p ∈ sphereDomain) :
    sphereInv j (sphereCoord j p) = p := by
  obtain ⟨hl, ht⟩ := level_mem_of_mem_sphereDomain hp
  have h := (pairHalf_pos j).ne'
  have e₁ : ((↑(pairMiddle j + pairHalf j * p 1 / 2) : ℂ) + (p 3 : ℂ) * Complex.I).re =
      pairMiddle j + pairHalf j * p 1 / 2 := by simp
  have e₂ : ((↑(pairMiddle j + pairHalf j * p 1 / 2) : ℂ) + (p 3 : ℂ) * Complex.I).im = p 3 := by
    simp
  ext m
  fin_cases m <;> simp [sphereInv, sphereCoord, neg_paneBase_pi_add,
    arg_paneBase hl ⟨ht.1, ht.2.le⟩, paneLevel_paneBase hl]
  · field_simp
  · ring

theorem sphereCoord_sphereInv {j : ℕ} {q : Slice} (hq : 0 ≤ paneWindow q) :
    sphereCoord j (sphereInv j (lift q)) = lift q := by
  obtain ⟨h1, h2⟩ := paneWindow_nonneg_iff.1 hq
  have hh := (pairHalf_pos j).ne'
  have e : -paneBase (paneLevel q.1) (Complex.arg (-q.1)) = q.1 := by
    rw [paneBase, levelRadius_paneLevel (by linarith) (by linarith), sub_sub_cancel, ← norm_neg,
      Complex.norm_mul_exp_arg_mul_I, neg_neg]
  refine Prod.ext ?_ ?_
  · show paneBase (1 + 2 * (paneLevel (lift q).1 - 1) / 2)
      (Real.pi + 3 * (Complex.arg (-(lift q).1) / 3)) = (lift q).1
    rw [show (lift q).1 = q.1 from rfl,
      show 1 + 2 * (paneLevel q.1 - 1) / 2 = paneLevel q.1 by ring,
      mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), ← neg_neg (paneBase _ _),
      neg_paneBase_pi_add]
    exact e
  · apply Complex.ext <;> simp [sphereCoord, sphereInv, Lasagna.LevelSheet.lift_apply]
    field_simp
    ring

theorem sphereCoord_mem (j : ℕ) {p : Space} (hp : p ∈ sphereDomain) :
    sphereCoord j p ∈ paneBox j (21 / 4) := by
  have hv : |3 * p 2| < 21 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [abs_lt_of_mem_sphereDomain hp 2]
  have hu : |3 * p 1| < 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [abs_lt_of_mem_sphereDomain hp 1]
  have h6 : |3 * p 2| ≤ 6 := hv.le.trans (by norm_num)
  have e : paneHeight (sphereCoord j p).1 = 3 * p 2 := by
    rw [sphereCoord, show 1 + p 2 / 2 = 1 + 3 * p 2 / 6 by ring, paneHeight_paneBase h6]
  refine ⟨norm_mem_Ioo_of_abs_paneHeight_lt (by rw [e]; linarith), by rwa [e], ?_⟩
  rwa [show (sphereCoord j p).2.re = pairMiddle j + pairHalf j * (3 * p 1) / 6 by
    simp [sphereCoord]; ring, pairPlace_middle_add]

theorem injOn_sphereCoord (j : ℕ) : InjOn (sphereCoord j) sphereDomain := fun p hp q hq e => by
  rw [← sphereInv_sphereCoord j hp, e, sphereInv_sphereCoord j hq]

theorem contDiff_sphereCoord (j : ℕ) : ContDiff ℝ ∞ (sphereCoord j) := by
  unfold sphereCoord paneBase levelRadius
  simp only [← Complex.ofRealCLM_apply]
  fun_prop

theorem differentiableAt_sphereInv (j : ℕ) {p : Space} (hp : p ∈ sphereDomain) :
    DifferentiableAt ℝ (sphereInv j) (sphereCoord j p) := by
  obtain ⟨hl, ht⟩ := level_mem_of_mem_sphereDomain hp
  obtain ⟨hr, hr'⟩ := levelRadius_mem hl
  have hs : -(sphereCoord j p).1 ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩
    · rw [sphereCoord, neg_paneBase_pi_add, arg_paneBase hl ⟨ht.1, ht.2.le⟩]
      exact ht.2.ne
    · rw [sphereCoord, neg_paneBase_pi_add, ← norm_ne_zero_iff,
        norm_paneBase (by linarith)]
      linarith
  have harg : DifferentiableAt ℝ (fun q : ℂ × ℂ => Complex.arg (-q.1)) (sphereCoord j p) := by
    have h1 : DifferentiableAt ℝ Complex.arg (-(sphereCoord j p).1) := by
      have := (Complex.imCLM.contDiff.contDiffAt.comp _
        ((Complex.contDiffAt_log (n := ∞) hs).restrict_scalars ℝ))
      exact (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
        simp [Complex.log_im])).differentiableAt (by simp)
    exact h1.comp (f := fun q : ℂ × ℂ => -q.1) _ (by fun_prop)
  refine differentiableAt_euclidean.2 fun m => ?_
  have hlev : DifferentiableAt ℝ (fun q : ℂ × ℂ => paneLevel q.1) (sphereCoord j p) :=
    ((contDiff_paneLevel.comp contDiff_fst).differentiable (by simp) _)
  have hre : DifferentiableAt ℝ (fun q : ℂ × ℂ => q.2.re) (sphereCoord j p) :=
    (Complex.reCLM.differentiable.comp differentiable_snd) _
  have him : DifferentiableAt ℝ (fun q : ℂ × ℂ => q.2.im) (sphereCoord j p) :=
    (Complex.imCLM.differentiable.comp differentiable_snd) _
  fin_cases m <;> simp [sphereInv] <;> fun_prop

theorem injective_fderiv_sphereCoord (j : ℕ) {p : Space} (hp : p ∈ sphereDomain) :
    Injective (fderiv ℝ (sphereCoord j) p) := by
  have hC := ((contDiff_sphereCoord j).differentiable (by simp) p).hasFDerivAt
  have h := ((differentiableAt_sphereInv j hp).hasFDerivAt.comp p hC).congr_of_eventuallyEq
    (show id =ᶠ[𝓝 p] sphereInv j ∘ sphereCoord j from Filter.eventually_of_mem
      (isOpen_ball.mem_nhds hp) fun z hz => (sphereInv_sphereCoord j hz).symm)
  refine LeftInverse.injective (g := fderiv ℝ (sphereInv j) (sphereCoord j p)) fun v => ?_
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_id p)) v

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L) (i : Fin n)

theorem contDiffAt_sphereMap (j : ℕ) {p : Space} (hp : p ∈ sphereDomain) :
    ContDiffAt ℝ ∞ (paneMap T i ∘ sphereCoord j) p :=
  (contDiffAt_paneMap (mem_radialDomain_of_mem_paneBox (sphereCoord_mem j hp))).comp p
    (contDiff_sphereCoord j).contDiffAt

theorem det_fderiv_sphereMap_ne_zero (j : ℕ) {p : Space} (hp : p ∈ sphereDomain) :
    (fderiv ℝ (paneMap T i ∘ sphereCoord j) p).det ≠ 0 := by
  have hd := mem_radialDomain_of_mem_paneBox (sphereCoord_mem j hp)
  intro h0
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
  refine hv0 (injective_fderiv_sphereCoord j hp
    ((bijective_fderiv_paneMap (T := T) (i := i) hd).1 ?_))
  rw [map_zero, map_zero]
  have h := LinearMap.mem_ker.1 hv
  rw [ContinuousLinearMap.coe_coe, fderiv_comp p
    ((contDiffAt_paneMap hd).differentiableAt (by simp))
    ((contDiff_sphereCoord j).differentiable (by simp) p)] at h
  exact h

/-- **The ball of the pinched sweep**: with the last coordinate kept or turned it is positive. -/
theorem exists_sphereBall (j : ℕ) :
    ∃ b : Lasagna.Ball (Manifold.Orientation.euclidean 4),
      (∀ p : Space, p 3 = 0 → b.toFun p = paneMap T i (sphereCoord j p)) ∧
        b.image ⊆ paneMap T i '' paneBox j (21 / 4) ∧ InjOn b.toFun (closedBall 0 1) := by
  obtain ⟨e, hfix, h0⟩ : ∃ e : Space ≃ₗᵢ[ℝ] Space, (∀ p : Space, p 3 = 0 → e p = p) ∧
      0 < (fderiv ℝ ((paneMap T i ∘ sphereCoord j) ∘ e.toContinuousLinearEquiv) 0).det := by
    have hdet : ∀ e : Space ≃ₗᵢ[ℝ] Space,
        (fderiv ℝ ((paneMap T i ∘ sphereCoord j) ∘ e.toContinuousLinearEquiv) 0).det =
          (fderiv ℝ (paneMap T i ∘ sphereCoord j) 0).det *
            LinearMap.det (e.toLinearEquiv : Space →ₗ[ℝ] Space) := fun e => by
      rw [ContinuousLinearEquiv.comp_right_fderiv, map_zero, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      rfl
    rcases (det_fderiv_sphereMap_ne_zero T i j
        (show (0 : Space) ∈ sphereDomain from mem_ball_self (by norm_num))).lt_or_gt with hn | hp
    · refine ⟨flipHeight, fun p hp => ?_, ?_⟩
      · rw [flipHeight_apply, hp, neg_zero]
        ext m; fin_cases m <;> simp [hp]
      · rw [hdet, det_flipHeight, mul_neg_one, neg_pos]
        exact hn
    · exact ⟨LinearIsometryEquiv.refl ℝ Space, fun p _ => rfl, by
        rw [hdet]; simpa using hp⟩
  set φ := (paneMap T i ∘ sphereCoord j) ∘ e.toContinuousLinearEquiv with hφ
  have hmem : ∀ {p : Space}, p ∈ sphereDomain → e p ∈ sphereDomain := fun {p} hp => by
    simpa [sphereDomain] using hp
  have hcd : ∀ p ∈ sphereDomain, ContDiffAt ℝ ∞ φ p := fun p hp =>
    (contDiffAt_sphereMap T i j (hmem hp)).comp p e.toContinuousLinearEquiv.contDiff.contDiffAt
  have hne : ∀ p ∈ sphereDomain, (fderiv ℝ φ p).det ≠ 0 := fun p hp => by
    rw [hφ, ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_ne_zero (det_fderiv_sphereMap_ne_zero T i j (hmem hp))
      e.toLinearEquiv.isUnit_det'.ne_zero
  have hinj : InjOn φ sphereDomain := fun p hp q hq h => e.injective (injOn_sphereCoord j
    (hmem hp) (hmem hq) (injOn_paneMap
      (mem_radialDomain_of_mem_paneBox (sphereCoord_mem j (hmem hp)))
      (mem_radialDomain_of_mem_paneBox (sphereCoord_mem j (hmem hq))) h))
  refine ⟨⟨φ, sphereDomain, isOpen_ball, closedBall_subset_sphereDomain,
    fun p hp => (contMDiffAt_iff_contDiffAt.2 (hcd p hp)).contMDiffWithinAt, hinj,
    fun p hp => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_,
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩,
    fun p hp => congrArg (paneMap T i ∘ sphereCoord j) (hfix p hp), ?_,
    hinj.mono closedBall_subset_sphereDomain⟩
  · by_contra hneg
    obtain ⟨z, hz, hz0⟩ := (convex_ball (0 : Space) (26 / 25)).isPreconnected.intermediate_value
      hp (mem_ball_self (by norm_num)) (ContinuousLinearMap.continuous_det.comp_continuousOn
        (ContDiffOn.continuousOn_fderiv_of_isOpen (fun x hx => (hcd x hx).contDiffWithinAt)
          isOpen_ball (by simp)))
      ⟨not_lt.1 hneg, h0.le⟩
    exact hne z hz hz0
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, sphereCoord_mem j (hmem (closedBall_subset_sphereDomain hp)), rfl⟩

/-! ### The sphere -/

/-- The shrunk barrel of the pinched sweep. -/
def sphereSet : Set Space := (fun x : Space => (1 / 3 : ℝ) • x) '' barrel sphereLength

theorem sphereSet_flat {p : Space} (hp : p ∈ sphereSet) : p ∈ ball (0 : Space) 1 ∧ p 3 = 0 := by
  obtain ⟨x, hx, rfl⟩ := hp
  refine ⟨?_, by simp [hx.1]⟩
  have h := Lasagna.TubeNeck.norm_sq_le_of_mem_hyperBarrel sphereLength_nonneg
    ((Lasagna.TubeNeck.barrel_eq _).subset hx).1
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine (pow_lt_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_lt sphereLength_small

/-- **The pinched sweep is a barrel** in the coordinates about the angle `π`. -/
theorem paneCarrier_pinched (j : ℕ) :
    paneCarrier T i (paneFn j pinchedFn) = (paneMap T i ∘ sphereCoord j) '' sphereSet := by
  refine Eq.trans ?_ (image_comp _ _ _).symm
  refine congrArg (paneMap T i '' ·) ?_
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨sphereInv j (lift q), ⟨(3 : ℝ) • sphereInv j (lift q), ⟨?_, ?_⟩, ?_⟩,
      sphereCoord_sphereInv hq.2⟩
    · simp [sphereInv, Lasagna.LevelSheet.lift_apply]
    · have h := paneFn_eq_zero_iff.1 hq.1
      rw [pinchedFn_eq_zero_iff (paneWindow_nonneg_iff.1 hq.2).1] at h
      rw [show ((3 : ℝ) • sphereInv j (lift q)) 0 = Complex.arg (-q.1) by
        simp [sphereInv, Lasagna.LevelSheet.lift_apply]; ring, ← h]
      simp [sphereInv, Lasagna.LevelSheet.lift_apply, pairPlace, paneHeight]
      ring
    · show (1 / 3 : ℝ) • ((3 : ℝ) • sphereInv j (lift q)) = _
      rw [smul_smul]; norm_num
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hb, h3⟩ := sphereSet_flat hp
    have hd := closedBall_subset_sphereDomain (ball_subset_closedBall hb)
    obtain ⟨hn, hv, -⟩ := sphereCoord_mem j hd
    have hl : lift ((sphereCoord j p).1, (sphereCoord j p).2.re) = sphereCoord j p := by
      simp [sphereCoord, Lasagna.LevelSheet.lift_apply, h3]
    refine ⟨_, ⟨?_, paneWindow_nonneg_iff.2 (Ioo_subset_Icc_self hn)⟩, hl⟩
    obtain ⟨x, ⟨hx3, hx⟩, rfl⟩ := hp
    have e := sphereInv_sphereCoord j hd
    set y := sphereCoord j ((1 / 3 : ℝ) • x) with hy
    have e0 := congrArg (fun v : Space => v 0) e
    have e1 := congrArg (fun v : Space => v 1) e
    have e2 := congrArg (fun v : Space => v 2) e
    simp [sphereInv] at e0 e1 e2
    rw [paneFn_eq_zero_iff, pinchedFn_eq_zero_iff (by simpa using hn.1.le)]
    simp only
    rw [show Complex.arg (-y.1) = x 0 by linarith,
      show pairPlace j y.2.re = x 1 by
        rw [pairPlace, mul_div_assoc]; rw [mul_div_assoc] at e1; linarith,
      show paneHeight y.1 = x 2 by rw [paneHeight]; linarith]
    exact hx

theorem pinched_subset (j : ℕ) :
    paneCarrier T i (paneFn j pinchedFn) ⊆ paneMap T i '' paneBox j (21 / 4) := by
  rw [paneCarrier_pinched]
  rintro _ ⟨p, hp, rfl⟩
  exact mem_image_of_mem _ (sphereCoord_mem j
    (closedBall_subset_sphereDomain (ball_subset_closedBall (sphereSet_flat hp).1)))

/-- **The pinched sweep is connected.** -/
theorem isPreconnected_pinched (j : ℕ) :
    IsPreconnected (paneCarrier T i (paneFn j pinchedFn)) := by
  obtain ⟨F, -, -, -, hFS⟩ := Lasagna.TubeNeck.exists_round_barrel sphereLength_nonneg
    (s := 1 / 3) (by norm_num) sphereLength_small
  have hround : {x : Space | ‖x‖ = 1 / 2 ∧ x 3 = 0} = flat '' sphere 0 (1 / 2) := by
    ext x
    constructor
    · rintro ⟨hx, h3⟩
      obtain ⟨y, rfl⟩ := exists_flat_eq h3
      exact ⟨y, by rwa [mem_sphere_zero_iff_norm, ← norm_flat], rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by rwa [norm_flat, ← mem_sphere_zero_iff_norm], (flat_apply y).2.2.2⟩
  have hS : sphereSet = F.symm '' (flat '' sphere 0 (1 / 2)) := by
    rw [← hround, ← hFS, sphereSet, image_image]
    simp
  rw [paneCarrier_pinched]
  refine IsPreconnected.image ?_ _ fun p hp =>
    (contDiffAt_sphereMap T i j (closedBall_subset_sphereDomain
      (ball_subset_closedBall (sphereSet_flat hp).1))).continuousAt.continuousWithinAt
  rw [hS, image_image]
  exact (isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 _).image _
    (F.symm.continuous.comp flat.continuous).continuousOn

/-! ### The dot -/

variable {K K' : Lasagna.SphereLink}

/-- The points of the pinched sweep of a diagram with a pane are interior points. -/
theorem pinched_subset_interior (j : ℕ) {D₀ : Lasagna.Diagram (fun _ : Unit => K) K'} {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) (1 / 4))
    (hb : ∀ q ∈ closedBall (0 : Space) 1, (D₀.ball ()).toFun q = r • q) {R : Lasagna.Shape n}
    {N : Slice → ℂ × ℂ} (hD : HasPane T i D₀.surface R (paneFn j pinchedFn) N) :
    paneCarrier T i (paneFn j pinchedFn) ⊆ D₀.surface.carrier \ D₀.surface.boundary := by
  intro x hx
  refine ⟨hD.carrier_eq.superset (.inr hx), fun hbd => ?_⟩
  obtain ⟨p, ⟨⟨h1, h2⟩, -, -⟩, e⟩ := pinched_subset T i j hx
  have hn : ‖x‖ = 2 - ‖p.1‖ := by rw [← e, norm_paneMap (by linarith)]
  rw [D₀.boundary_eq'] at hbd
  rcases hbd with ⟨q, -, e'⟩ | hbd
  · rw [← e', show ‖Lasagna.Ball.standard.sphereMap q‖ = 1 from norm_eq_of_mem_sphere q] at hn
    linarith
  · obtain ⟨⟨⟩, q, -, e'⟩ := mem_iUnion.1 hbd
    rw [← e', show (D₀.ball ()).sphereMap q = r • (q : Space) from
      hb q (sphere_subset_closedBall q.2), norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg hr.1.le] at hn
    linarith [hr.2]

attribute [local instance] Lasagna.optionOrder

variable {k : Type} [Field k] [CharZero k] {A : Lasagna.Theory.{0} k 2}

/-- **The pinched sweep with one dot may be taken out.** -/
theorem dotMap_pinched (hA : A.IsKhRTwo)
    {x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x) (j : ℕ)
    {D₀ : Lasagna.Diagram (fun _ : Unit => K) K'} {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 4))
    (hb : ∀ q ∈ closedBall (0 : Space) 1, (D₀.ball ()).toFun q = r • q) {R : Lasagna.Shape n}
    {N : Slice → ℂ × ℂ} (hD : HasPane T i D₀.surface R (paneFn j pinchedFn) N)
    (hdisj : Disjoint (Lasagna.Shape.carrier T.toSphere R) (paneMap T i '' paneBox j (21 / 4)))
    {DR : Lasagna.Diagram (fun _ : Unit => K) K'}
    (hbR : ∀ q ∈ closedBall (0 : Space) 1, (DR.ball ()).toFun q = r • q)
    (hR : DR.surface.HasShape T.toSphere R)
    {G : Lasagna.Diagram (fun b : Option Unit => b.elim Lasagna.roundUnknot fun _ => K) K'}
    (hG : D₀.IsDottedOn G)
    (hc : (G.ball none).toFun 0 ∈ paneCarrier T i (paneFn j pinchedFn)) :
    A.dotMap G x = A.totalMap DR := by
  obtain ⟨b, hbflat, hbbox, hbinj⟩ := exists_sphereBall T i j
  set Z := paneCarrier T i (paneFn j pinchedFn) with hZ
  set B := b.toFun '' ball 0 1 with hB
  have hBb : B ⊆ b.image := image_mono ball_subset_closedBall
  have hZb : Z = b.toFun '' sphereSet := by
    rw [hZ, paneCarrier_pinched]
    exact image_congr fun p hp => (hbflat p (sphereSet_flat hp).2).symm
  have hZB : Z ⊆ B := hZb.trans_subset (image_mono fun p hp => (sphereSet_flat hp).1)
  have hoff : Disjoint (Lasagna.Shape.carrier T.toSphere R) b.image := hdisj.mono_right hbbox
  -- slide the dot into the ball
  have hint := pinched_subset_interior T i j hr hb hD
  obtain ⟨G', hG', hGB, hG0, -⟩ :=
    D₀.exists_isDottedOn (hint hc).1 (hint hc).2 b.isOpen_image_ball (hZB hc)
  rw [A.dotMap_eq_of_slide hG' hG (isPreconnected_pinched T i j) hint (hG0.symm ▸ hc) hc x]
  -- cut along the sphere of the ball
  let e : Unit ⊕ Unit ≃ Option Unit :=
    { toFun := Sum.elim (fun _ => none) some
      invFun := fun o => o.elim (.inl ()) .inr
      left_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl
      right_inv := by rintro (_ | ⟨⟩) <;> rfl }
  obtain ⟨D, hDb, hDS⟩ := G'.exists_rename
    (L' := Sum.elim (fun _ : Unit => Lasagna.roundUnknot) fun _ : Unit => K) e
    (by rintro (⟨⟩ | ⟨⟩) <;> rfl)
  have hbim : b.image ⊆ ball (0 : Space) 1 ∧ ∀ y ∈ b.image, 1 / 4 < ‖y‖ := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;>
      obtain ⟨p, ⟨⟨h1, h2⟩, -, -⟩, rfl⟩ := hbbox hy
    · rw [mem_ball_zero_iff, norm_paneMap (by linarith)]; linarith
    · rw [norm_paneMap (by linarith)]; linarith
  have hin : ∀ u, (D.ball (.inl u)).image ⊆ B := fun u => by rw [hDb]; exact hGB
  have hout : ∀ u, Disjoint (D.ball (.inr u)).image b.image := fun u => disjoint_left.2
    fun y ⟨p, hp, hy⟩ hyb => by
      rw [hDb, show e (.inr u) = some u from rfl, hG'.ball_eq u hp, hb p hp] at hy
      have h := hbim.2 y hyb
      rw [← hy, norm_smul, Real.norm_of_nonneg hr.1.le] at h
      nlinarith [mem_closedBall_zero_iff.1 hp, hr.2, norm_nonneg p]
  have hcar : D.surface.carrier =
      (Lasagna.Shape.carrier T.toSphere R ∪ Z) \ (G'.ball none).toFun '' ball 0 1 := by
    rw [hDS, hG'.carrier, hD.carrier_eq]
  have hsph : ∀ p, b.sphereMap p ∉ D.surface.carrier := fun p hp => by
    have hpb : b.sphereMap p ∈ b.image := mem_image_of_mem _ (sphere_subset_closedBall p.2)
    rcases (hcar.subset hp).1 with h | h
    · exact disjoint_left.1 hoff h hpb
    · obtain ⟨q, hq, he⟩ := hZB h
      rw [hbinj (ball_subset_closedBall hq) (sphere_subset_closedBall p.2) he,
        mem_ball_zero_iff, norm_eq_of_mem_sphere] at hq
      exact lt_irrefl _ hq
  have hcross : D.surface.Crosses b Lasagna.emptySphereLink := by
    refine ⟨?_, fun v hv => hv.elim, by simp [Lasagna.OrientedFramedLink.empty]⟩
    rw [show Lasagna.emptySphereLink.carrier = ∅ by
      simp [Lasagna.OrientedFramedLink.empty, Lasagna.OrientedFramedLink.carrier], image_empty]
    exact eq_empty_of_forall_notMem fun y ⟨hy, p, hp⟩ => hsph p (hp ▸ hy)
  obtain ⟨D₁, D₂, hins, hnone, hsome, hc₂, hf₂, hn₂, hc₁, -, -⟩ :=
    D.exists_insertion_of_crosses b Lasagna.emptySphereLink hbim.1 hin hout hcross
  obtain ⟨D₃, hb₃, hS₃, hins₃⟩ := D₂.exists_forget
  have hdotB : (G'.ball none).toFun '' ball 0 1 ⊆ B := (image_mono ball_subset_closedBall).trans hGB
  have hRB : ∀ {y : Space}, y ∈ Lasagna.Shape.carrier T.toSphere R → y ∉ B := fun hy hyB =>
    disjoint_left.1 hoff hy (hBb hyB)
  -- outside the ball there is only the shape
  have hsame : D₃.surface.carrier = DR.surface.carrier ∧ D₃.surface.frames = DR.surface.frames ∧
      D₃.surface.normal = DR.surface.normal := by
    rw [hS₃, hc₂, hf₂, hn₂, hR.carrier_eq, hR.frames_eq, hR.normal_eq, hDS, hG'.frames,
      hG'.normal, hG'.carrier, hD.carrier_eq, hD.frames_eq, hD.normal_eq]
    refine ⟨?_, ?_, ?_⟩
    · refine Subset.antisymm (fun y hy => hy.1.1.resolve_right fun h => hy.2 (hZB h))
        fun y hy => ⟨⟨.inl hy, fun h => hRB hy (hdotB h)⟩, hRB hy⟩
    · refine Subset.antisymm (fun q hq => hq.1.1.resolve_right ?_)
        fun q hq => ⟨⟨.inl hq, fun h => ?_⟩, fun h => ?_⟩
      · rintro ⟨_, ⟨w, u, v, hw, -, -, -, -, rfl⟩, rfl⟩
        exact hq.2 (hZB ⟨_, mem_image_of_mem _ hw, rfl⟩)
      · obtain ⟨a, p, v, hm, t, _, _, _, _, -, rfl⟩ := hq
        exact hRB ⟨a, p, v, hm, t, rfl⟩ (hdotB h)
      · obtain ⟨a, p, v, hm, t, _, _, _, _, -, rfl⟩ := hq
        exact hRB ⟨a, p, v, hm, t, rfl⟩ h
    · refine Subset.antisymm (fun q hq => hq.1.1.resolve_right ?_)
        fun q hq => ⟨⟨.inl hq, fun h => ?_⟩, fun h => ?_⟩
      · rintro ⟨w, hw, rfl⟩
        exact hq.2 (hZB ⟨_, mem_image_of_mem _ hw, rfl⟩)
      · obtain ⟨a, p, v, hm, t, rfl⟩ := hq
        exact hRB ⟨a, p, v, hm, t, rfl⟩ (hdotB h)
      · obtain ⟨a, p, v, hm, t, rfl⟩ := hq
        exact hRB ⟨a, p, v, hm, t, rfl⟩ h
  -- inside it the dotted barrel
  set φ := (D₁.ball ()).toFun with hφ
  have hφsub : φ '' closedBall 0 1 ⊆ closedBall (0 : Space) 1 :=
    (D₁.image_subset' ()).trans ball_subset_closedBall
  have hdot : ∀ s ⊆ closedBall (0 : Space) 1,
      b.toFun '' (φ '' s) = (G'.ball none).toFun '' s := fun s hs => by
    have hb0 : ∀ q ∈ closedBall (0 : Space) 1,
        (D.ball (.inl ())).toFun q = b.toFun (φ q) := fun q hq => by
      rw [hins.1 () q hq, hnone]
    rw [image_image]
    exact image_congr fun q hq => by rw [← hb0 q (hs hq), hDb]; rfl
  have hSsub : sphereSet ⊆ closedBall (0 : Space) 1 := fun p hp =>
    ball_subset_closedBall (sphereSet_flat hp).1
  have hinter : φ '' closedBall 0 1 ∩ sphereSet = φ '' Lasagna.flatDisc := by
    refine (hbinj.image_eq_image_iff (inter_subset_left.trans hφsub) ((image_mono fun q hq =>
      mem_closedBall_zero_iff.2 hq.1).trans hφsub)).1 ?_
    rw [hbinj.image_inter hφsub hSsub, hdot _ subset_rfl,
      hdot _ fun q hq => mem_closedBall_zero_iff.2 hq.1, ← hZb, ← hG'.inter, hD.carrier_eq,
      inter_union_distrib_left]
    refine (empty_union _).symm.trans (congrArg (· ∪ _) (Eq.symm ?_))
    exact eq_empty_of_forall_notMem fun y hy => hRB hy.2 (hGB hy.1)
  have hc₁' : D₁.surface.carrier = sphereSet \ φ '' ball 0 1 := by
    refine (hbinj.image_eq_image_iff D₁.carrier_subset' (sdiff_subset.trans hSsub)).1 ?_
    rw [hc₁, hcar, Set.InjOn.image_sdiff (hbinj.mono hSsub),
      hbinj.image_inter hSsub ((image_mono ball_subset_closedBall).trans hφsub),
      hdot _ ball_subset_closedBall, ← hZb, sdiff_self_inter]
    refine Subset.antisymm (fun y ⟨⟨hy, hyn⟩, hyb⟩ =>
      ⟨hy.resolve_left fun h => disjoint_left.1 hoff h hyb, hyn⟩)
      fun y hy => ⟨⟨.inr hy.1, hy.2⟩, hBb (hZB hy.1)⟩
  have hval := Lasagna.Theory.evaluate_dotted_barrel hA.hasUnlinkValues sphereLength_nonneg
    (s := 1 / 3) (by norm_num) sphereLength_small (E := D₁) hinter hc₁' hx
  -- the maps
  refine DirectSum.linearMap_ext k fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Lasagna.Theory.dotMap_of,
    Lasagna.Theory.totalMap_of]
  let := Lasagna.sumOrder Unit Unit
  let w : ∀ o : Unit ⊕ Unit,
      A.space (Sum.elim (fun _ : Unit => Lasagna.roundUnknot) (fun _ : Unit => K) o)
        (Sum.elim (fun _ : Unit => ((0 : ℤ), ((2 : ℕ) : ℤ) - 1)) (fun _ : Unit => d) o) :=
    fun o => match o with
      | .inl () => x
      | .inr () => v
  have h₁ := A.feed_value D₁ D₂ D hins (fun _ => (0, ((2 : ℕ) : ℤ) - 1)) (fun _ => d) w
  rw [show (fun u => w (.inl u)) = (fun _ : Unit => x) from rfl, hval,
    show A.unitClass = DirectSum.of (fun q => A.space Lasagna.emptySphereLink q)
      (Lasagna.Diagram.noBalls.surface.degree 2 fun e : Empty => e.elim)
      (A.evaluate Lasagna.Diagram.noBalls (fun e : Empty => e.elim) fun e => e.elim) from rfl,
    ← A.feed_value_outer Lasagna.Diagram.noBalls D₂ D₃ hins₃ (fun _ : Unit => d)
      fun u => w (.inr u)] at h₁
  have hmono : @StrictMono _ _ (Lasagna.sumOrder Unit Unit).toPreorder _ e := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
    · exact absurd h (@lt_irrefl _ (Lasagna.sumOrder Unit Unit).toPreorder _)
    · exact Lasagna.DotSlide.optionOrder_none_lt _
    · exact absurd (Lasagna.DotSlide.sumOrder_lt_iff.1 h) Sum.lex_inr_inl
    · exact absurd h (@lt_irrefl _ (Lasagna.sumOrder Unit Unit).toPreorder _)
  refine Eq.trans (Eq.trans ?_ h₁) ?_
  · refine (A.of_evaluate_eq_of_renamed (v := w) D G' e (fun o y _ => by rw [hDb])
      ⟨by rw [hDS], by rw [hDS], by rw [hDS]⟩ (by rintro (⟨⟩ | ⟨⟩) <;> rfl)
      (by rintro (⟨⟩ | ⟨⟩) <;> rfl) (by rintro (⟨⟩ | ⟨⟩) <;> exact HEq.rfl)).trans ?_
    rw [Lasagna.koszulSign_of_strictMono hmono, Units.val_one, one_smul]
  · refine ((A.of_evaluate_eq_of_renamed D₃ DR (Equiv.refl Unit) (fun u y hy => ?_)
      ⟨hsame.1.symm, hsame.2.1.symm, hsame.2.2.symm⟩ (fun _ => rfl) (fun _ => rfl)
      fun _ => HEq.rfl).trans ?_).symm
    · rw [Equiv.refl_apply, hb₃, hsome, hDb]
      exact (hbR y hy).trans ((hG'.ball_eq u hy).trans (hb y hy)).symm
    · rw [Lasagna.koszulSign_of_subsingleton, Units.val_one, one_smul]

end FoamCat.KirbyColour

end
