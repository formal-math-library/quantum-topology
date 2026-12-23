/-
The ball with two bands that start at one base of a coupon.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.OutwardArcBalls
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# A ball with two bands from one base of a coupon

The cube is swept about an axis of space, with its height as the distance from the origin.  In the
unit ball, vertical bands of the cube thus run outwards to the sphere, and a coupon below two of
them becomes a sector about the origin.

## Main definitions

* `FurtherNotions.SurfaceGluing.sweep`: the cube, swept about the second axis.
* `FurtherNotions.SurfaceGluing.forkDiagram c e`: two vertical bands on the top base of a coupon.
* `FurtherNotions.SurfaceGluing.forkInBall M c e`: their image in the ball.

## Main results

* `FurtherNotions.SurfaceGluing.ribbons_forkInBall`, `FurtherNotions.SurfaceGluing.coupon_forkInBall`: the
  figure of the image.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter
open DefectTQFT.FRS CGP.UnitBall DefectTQFT DefectTQFT.ArcBall DefectTQFT.RoundSphere
open FurtherTheory.FRSGluing
open scoped Manifold ContDiff Topology Real

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

/-! ### The sweep -/

/-- The unit vector of latitude `x - 1/2` and longitude `2πy` about the second axis. -/
def direction (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(Real.cos (q.1 - 1 / 2) * Real.sin (2 * π * q.2)), Real.sin (q.1 - 1 / 2),
    Real.cos (q.1 - 1 / 2) * Real.cos (2 * π * q.2))

/-- The cube, swept once about the second axis: its height is the distance from the origin. -/
def sweep (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  p.2.2 • direction (p.1, p.2.1)

theorem sqLength_direction (q : ℝ × ℝ) : sqLength (direction q) = 1 := by
  simp only [sqLength, direction]
  linear_combination Real.cos (q.1 - 1 / 2) ^ 2 * Real.sin_sq_add_cos_sq (2 * π * q.2) +
    Real.sin_sq_add_cos_sq (q.1 - 1 / 2)

theorem sqLength_sweep (p : ℝ × ℝ × ℝ) : sqLength (sweep p) = p.2.2 ^ 2 := by
  have h := sqLength_direction (p.1, p.2.1)
  simp only [sqLength] at h
  simp only [sqLength, sweep, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination p.2.2 ^ 2 * h

theorem contDiff_direction : ContDiff ℝ ∞ direction := by
  unfold direction
  fun_prop

theorem contDiff_sweep : ContDiff ℝ ∞ sweep := by
  unfold sweep direction
  fun_prop

theorem fderiv_direction (q v : ℝ × ℝ) :
    fderiv ℝ direction q v =
      v.1 • ((Real.sin (q.1 - 1 / 2) * Real.sin (2 * π * q.2), Real.cos (q.1 - 1 / 2),
        -(Real.sin (q.1 - 1 / 2) * Real.cos (2 * π * q.2))) : ℝ × ℝ × ℝ) -
      (v.2 * (2 * π)) • ((Real.cos (q.1 - 1 / 2) * Real.cos (2 * π * q.2), 0,
        Real.cos (q.1 - 1 / 2) * Real.sin (2 * π * q.2)) : ℝ × ℝ × ℝ) := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ => q.1 - 1 / 2) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst.sub_const _
  have hy : HasFDerivAt (fun q : ℝ × ℝ => 2 * π * q.2)
      ((2 * π) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd.const_mul _
  have h := (hx.cos.mul hy.sin).neg.prodMk (hx.sin.prodMk (hx.cos.mul hy.cos))
  refine (congrArg (· v) (show HasFDerivAt direction _ q from h).fderiv).trans ?_
  ext <;> simp <;> ring

theorem fderiv_sweep (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ sweep p v =
      p.2.2 • fderiv ℝ direction (p.1, p.2.1) (v.1, v.2.1) + v.2.2 • direction (p.1, p.2.1) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp p hasFDerivAt_snd)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := hasFDerivAt_snd.comp p hasFDerivAt_snd
  have h3 := ((contDiff_direction.differentiable (by simp)) (p.1, p.2.1)).hasFDerivAt.comp p h1
  refine (congrArg (· v) (show HasFDerivAt sweep _ p from h2.smul h3).fderiv).trans ?_
  simp

/-- Latitudes of the open square are small. -/
theorem cos_latitude_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < Real.cos (x - 1 / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_gt_three], by linarith [hx.2,
    Real.pi_gt_three]⟩

theorem injOn_direction : InjOn direction openSquare := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩ h
  have hπ := Real.pi_gt_three
  simp only [direction, Prod.mk.injEq, neg_inj] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain rfl : x = x' := by
    have := Real.injOn_sin ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ h2
    linarith
  have hc := (cos_latitude_pos hx).ne'
  have h4 : Real.cos (2 * π * y - 2 * π * y') = 1 := by
    rw [Real.cos_sub, mul_left_cancel₀ hc h1, mul_left_cancel₀ hc h3, ← sq, ← sq,
      Real.cos_sq_add_sin_sq]
  have h5 := (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith [hy.1, hy'.2])
    (by nlinarith [hy.2, hy'.1])).1 h4
  exact Prod.ext rfl (mul_left_cancel₀ (mul_pos two_pos Real.pi_pos).ne' (sub_eq_zero.1 h5))

theorem injOn_sweep : InjOn sweep openCube := by
  rintro p ⟨hp, hp0, -⟩ q ⟨hq, hq0, -⟩ h
  have h1 : p.2.2 = q.2.2 := by
    have := congrArg sqLength h
    rw [sqLength_sweep, sqLength_sweep] at this
    exact (sq_eq_sq₀ hp0.le hq0.le).1 this
  have h2 : (p.1, p.2.1) = (q.1, q.2.1) := injOn_direction hp hq
    (smul_right_injective _ hp0.ne' (h.trans (by rw [sweep, ← h1])))
  exact Prod.ext (congrArg Prod.fst h2 :) (Prod.ext (congrArg Prod.snd h2 :) h1)

theorem preservesAt_sweep {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) sweep p := by
  refine preservesAt_space_of_det3_pos ?_
  have h1 := Real.sin_sq_add_cos_sq (2 * π * p.2.1)
  have h2 := Real.sin_sq_add_cos_sq (p.1 - 1 / 2)
  have h : 0 < p.2.2 ^ 2 * (2 * π) * Real.cos (p.1 - 1 / 2) := mul_pos (mul_pos
    (pow_pos hp.2.1 2) (mul_pos two_pos Real.pi_pos)) (cos_latitude_pos hp.1.1)
  refine h.trans_eq ?_
  simp only [fderiv_sweep, fderiv_direction, direction, det3]
  generalize Real.sin (2 * π * p.2.1) = a at h1 ⊢
  generalize Real.cos (2 * π * p.2.1) = b at h1 ⊢
  generalize Real.sin (p.1 - 1 / 2) = c at h2 ⊢
  generalize Real.cos (p.1 - 1 / 2) = d at h2 ⊢
  simp
  linear_combination (-(p.2.2 ^ 2 * (2 * π) * d)) * ((c ^ 2 + d ^ 2) * h1 + h2)

/-! ### The ball -/

variable (M : CGP.UnitBall.Model)

/-- The sweep of the open cube as a map into the ball. -/
def forkChart (p : ℝ × ℝ × ℝ) : M.W.carrier :=
  M.σ (sweep p)

theorem sweep_mem_ball {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) :
    (sweep p).1 ^ 2 + (sweep p).2.1 ^ 2 + (sweep p).2.2 ^ 2 < 1 :=
  (sqLength_sweep p).trans_lt (pow_lt_one₀ hp.2.1.le hp.2.2 two_ne_zero)

theorem ι_forkChart {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) : M.ι (forkChart M p) = sweep p :=
  M.ι_σ (sweep_mem_ball hp).le

theorem contMDiffOn_forkChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (forkChart M) openCube :=
  M.contMDiffOn_σ.comp contDiff_sweep.contMDiff.contMDiffOn fun _ hp => sweep_mem_ball hp

theorem injOn_forkChart : InjOn (forkChart M) openCube := fun p hp q hq h =>
  injOn_sweep hp hq (by rw [← ι_forkChart M hp, h, ι_forkChart M hq])

theorem preservesAt_forkChart {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      M.W.orientation (forkChart M) p :=
  (M.preservesAt_σ _ (sweep_mem_ball hp)).comp (preservesAt_sweep hp)
    ((M.contMDiffOn_σ.contMDiffAt
      (CGP.UnitBall.Model.isOpen_openBall.mem_nhds (sweep_mem_ball hp))).mdifferentiableAt
        (by simp))
    (contDiff_sweep.differentiable (by simp) p).mdifferentiableAt

theorem isOpen_openCube : IsOpen openCube :=
  ((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
    (isOpen_Ioo.preimage continuous_snd.snd)

/-- In the coordinates of the ball the differential is that of the sweep. -/
theorem mfderiv_ballPoint_forkChart {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) (v : ℝ × ℝ × ℝ) :
    (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) (forkChart M p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (forkChart M) p v) : ℝ × ℝ × ℝ) =
      ArcBall.rotation (fderiv ℝ sweep p v) := by
  refine (mfderiv_ballPoint M _ _).trans (congrArg ArcBall.rotation ?_)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (forkChart M) p :=
    ((contMDiffOn_forkChart M).contMDiffAt (isOpen_openCube.mem_nhds hp)).mdifferentiableAt
      (by simp)
  refine (mfderiv_comp_apply p (M.isSpaceModel.1.mdifferentiable (by simp) _) hc v).symm.trans ?_
  have he : M.ι ∘ forkChart M =ᶠ[𝓝 p] sweep :=
    (isOpen_openCube.eventually_mem hp).mono fun r hr => ι_forkChart M hr
  rw [he.mfderiv_eq, mfderiv_eq_fderiv]
  rfl

variable {C : Type u}

/-- The end of a band on the top face: the first band on the right, the second on the left. -/
def forkPoint (c : Fin 2 → C) (r : Fin 2) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  ((1 / 2, 1 / 2 + ribbonSign r / 4), (1, 0), c r, true)

/-- The two ends on the top face. -/
def forkPoints (c : Fin 2 → C) : Boundary C where
  pts := range (forkPoint c)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨r, rfl⟩
    rcases ribbonSign_cases r with h | h <;>
      simp only [forkPoint, h, openSquare, mem_prod, mem_Ioo] <;> norm_num
  framing_ne_zero := by
    rintro _ ⟨r, rfl⟩
    simp [forkPoint]
  position_injective := by
    rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩ h
    simp [forkPoint] at h
    rw [ribbonSign_injective (a₁ := r) (a₂ := r') (by linarith)]

/-- The vertical segment under an end runs out to an end of the first axis. -/
theorem direction_end (r : Fin 2) : direction (1 / 2, 1 / 2 + ribbonSign r / 4) =
    (ribbonSign r, 0, 0) := by
  rcases ribbonSign_cases r with h | h
  · rw [h, direction, show 2 * π * (1 / 2 + 1 / 4) = π / 2 + π by ring]
    simp [Real.sin_add_pi, Real.cos_add_pi]
  · rw [h, direction, show 2 * π * (1 / 2 + -1 / 4) = π / 2 by ring]
    simp

theorem isProductEnd_forkPoint (c : Fin 2 → C) (r : Fin 2) :
    DGGPR.IsProductEnd M.W.outCollar openCube (forkChart M) true (forkPoint c r)
      (outwardMark c r) := by
  have hg : ∀ q, ((ofSpace (direction q)).1 : EuclideanSpace ℝ (Fin 3)) = toE3 (direction q) :=
    fun q => val_ofSpace_of_sqLength (sqLength_direction q)
  have hp : ofSpace (direction (forkPoint c r).1) = endPoint r := by
    refine Subtype.ext ((hg _).trans ?_)
    rw [coe_endPoint, forkPoint, direction_end]
    ext i
    fin_cases i <;> simp [toE3_apply]
  refine ⟨rfl, rfl, fun q => ofSpace (direction q), fun d => 1 - d, openSquare, 1 / 8,
    isOpen_Ioo.prod isOpen_Ioo, (forkPoints c).mem_openSquare _ (mem_range_self r),
    by norm_num, by fun_prop, fun d hd => ⟨by linarith [hd.2], by linarith [hd.1]⟩, ?_, hp, ?_, ?_⟩
  · have h : Tendsto (fun d : ℝ => 1 - d) (𝓝 0) (𝓝 (1 - 0)) :=
      (continuous_const.sub continuous_id).tendsto 0
    rw [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => ofSpace (direction q))
        (forkPoint c r).1 :=
      ((contMDiffAt_ofSpace (by rw [sqLength_direction]; exact one_pos)).comp _
        contDiff_direction.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    have key := CGP.UnitBall.Model.spaceVector_mfderiv hd (1, 0)
    rw [hp] at key
    refine CGP.spaceVector_injective (endPoint r) (key.trans ?_)
    refine Eq.trans ?_ (CGP.spaceVector_sphereTangent _ _
      (CGP.inner_single_one (endPoint_one r))).symm
    rw [show (fun q => ((ofSpace (direction q)).1 : EuclideanSpace ℝ (Fin 3))) = toE3 ∘ direction
      from funext hg, (toE3.hasFDerivAt.comp _ ((contDiff_direction.differentiable (by simp))
        _).hasFDerivAt).fderiv]
    refine (congrArg toE3 (fderiv_direction _ _)).trans ?_
    ext i
    fin_cases i <;> simp [toE3_apply, forkPoint]
  · rintro q hq d ⟨hd0, hd1⟩
    have hmem : ((q.1, q.2, 1 - d) : ℝ × ℝ × ℝ) ∈ openCube :=
      ⟨hq, by show 0 < 1 - d; linarith, by show 1 - d < 1; linarith⟩
    refine ⟨hmem, M.isSpaceModel.2.1 ((ι_forkChart M hmem).trans ?_)⟩
    have hcoord : (Manifold.halfLineMk d).1 0 = d :=
      Manifold.halfLineCoord_mk_of_nonneg hd0.le
    refine Eq.trans ?_ (M.ι_outCollar _ (by rw [hcoord]; exact hd1) _).symm
    rw [hcoord, hg]
    simp only [sweep, toE3_apply]
    rfl

/-! ### The drawing -/

/-- The graph of two bands on the top base of one coupon, the second on the left, both directed away
from it. -/
abbrev forkGraph : RibbonGraphB where
  ribbons := 2
  coupons := 1
  dir _ := true
  annular _ := false
  legs _ top := if top then [((1 : Fin 2), false), ((0 : Fin 2), false)] else []
  legs_nodup _ top := by cases top <;> simp
  legs_disjoint c top c' top' h := by
    cases top <;> cases top' <;> simp_all [Subsingleton.elim c c']
  annular_not_leg r e c top h := absurd h (by simp)

theorem isFree_forkGraph (b : Fin forkGraph.ribbons × Bool) :
    forkGraph.IsFree b ↔ b.2 = true := by
  obtain ⟨r, e⟩ := b
  constructor
  · rintro ⟨-, h⟩
    cases e
    · refine absurd ?_ (h (0 : Fin 1) true)
      revert r
      show ∀ r : Fin 2, _
      intro r
      fin_cases r <;> simp [forkGraph]
    · rfl
  · rintro rfl
    exact ⟨rfl, fun c top h => by cases top <;> simp at h⟩

/-- A vertical band, from the coupon to the top face. -/
def prong (r : Fin 2) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2 + ribbonSign r / 4, 1 / 4 + 3 / 4 * s)

/-- The coupon. -/
def plate (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 8 + 3 / 4 * q.1, (3 + q.2) / 16)

theorem prong_one (r : Fin 2) : prong r 1 = (1 / 2, 1 / 2 + ribbonSign r / 4, 1) := by
  norm_num [prong]

theorem hasDerivAt_prong (r : Fin 2) (s : ℝ) : HasDerivAt (prong r) (0, 0, 3 / 4) s := by
  have h : HasDerivAt (fun s : ℝ => 1 / 4 + 3 / 4 * s) (3 / 4) s := by
    simpa using ((hasDerivAt_id s).const_mul (3 / 4 : ℝ)).const_add (1 / 4)
  exact (hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk h)

theorem fderiv_plate (q v : ℝ × ℝ) : fderiv ℝ plate q v = (0, 3 / 4 * v.1, v.2 / 16) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => 1 / 8 + 3 / 4 * q.1)
      ((3 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasFDerivAt_fst.const_mul _).const_add _
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => (3 + q.2) / 16)
      ((16 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasFDerivAt_snd.const_add 3).mul_const _
  have h := (hasFDerivAt_const (1 / 2 : ℝ) q).prodMk (h1.prodMk h2)
  refine (congrArg (· v) (show HasFDerivAt plate _ q from h).fderiv).trans ?_
  simp [div_eq_inv_mul]

theorem prong_mem_openCube (r : Fin 2) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    prong r s ∈ openCube :=
  ⟨(forkPoints fun _ => ()).mem_openSquare _ (mem_range_self r), by
    show 0 < 1 / 4 + 3 / 4 * s; linarith [hs.1], by
    show 1 / 4 + 3 / 4 * s < 1; linarith [hs.2]⟩

theorem plate_mem_openCube {q : ℝ × ℝ} (hq : q ∈ unitSquare) : plate q ∈ openCube := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [plate] <;> linarith

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The drawing: the bands coloured by `c 0` and `c 1`, the coupon by `e`. -/
def forkDiagram (c : Fin 2 → C) (e : 𝟙_ C ⟶ c 1 ⊗ c 0) :
    Diagram (Boundary.empty : Boundary C) (forkPoints c) where
  graph := forkGraph
  colouring := ⟨c, fun _ => e⟩
  strand := prong
  framing _ _ := (1, 0, 0)
  plaque _ := plate
  boundary_covered top a ha := by
    cases top
    · simp [Boundary.empty] at ha
    · obtain ⟨r, rfl⟩ := ha
      exact ⟨(r, true), (isFree_forkGraph _).2 rfl, prong_one r⟩
  plaque_upward _ q _ := by simp [fderiv_plate]
  strand_contDiff r := by unfold prong; fun_prop
  framing_contDiff _ := contDiff_const
  plaque_contDiff _ := by unfold plate; fun_prop
  framing_independent r s hs := by
    rw [(hasDerivAt_prong r s).deriv, LinearIndependent.pair_iff]
    intro a b h
    simp [Prod.ext_iff] at h
    exact h.symm
  plaque_immersion _ q hq v w h := by
    simp only [fderiv_plate, Prod.mk.injEq] at h
    exact Prod.ext (by linarith [h.2.1]) (by linarith [h.2.2])
  annular_periodic r hr := absurd hr (by simp)
  strand_injective r r' s s' hs hs' h := by
    simp only [prong, Prod.mk.injEq] at h
    exact ⟨ribbonSign_injective (by linarith [h.2.1]), Or.inl (by linarith [h.2.2])⟩
  plaque_injective c' c'' q q' hq hq' h := by
    simp only [plate, Prod.mk.injEq] at h
    exact ⟨Subsingleton.elim (α := Fin 1) c' c'', Prod.ext (by linarith [h.2.1])
      (by linarith [h.2.2])⟩
  strand_plaque r c' s q hs hq h := by
    simp only [prong, plate, Prod.mk.injEq] at h
    have hs0 : s = 0 := by linarith [h.2.2, hs.1, hq.2.2]
    have hq1 : q.2 = 1 := by linarith [h.2.2, hs.1, hq.2.2]
    refine ⟨false, true, ?_, by simpa [level] using hs0, by simpa [level] using hq1⟩
    clear h
    revert r
    show ∀ r : Fin 2, _
    intro r
    fin_cases r <;> simp [forkGraph]
  legs_attached c' top := by
    cases top
    · exact ⟨[], List.Pairwise.nil.sortedLT, by simp, .nil⟩
    have key : ∀ (r : Fin 2) (x : ℝ), 1 / 2 + ribbonSign r / 4 = 1 / 8 + 3 / 4 * x →
        IsLegAt (prong r) (fun _ => (1, 0, 0)) plate false true x := by
      intro r x hx
      refine ⟨?_, ⟨0, 12, by norm_num, ?_⟩, ?_⟩
      · norm_num [prong, plate, level, hx]
      · rw [(hasDerivAt_prong r _).deriv, fderiv_plate, fderiv_plate]
        norm_num [outward]
      · norm_num [fderiv_plate, det3]
    exact ⟨[1 / 6, 5 / 6], List.Pairwise.sortedLT (by norm_num), by norm_num,
      .cons (key 1 _ (by norm_num [ribbonSign])) (.cons (key 0 _ (by norm_num [ribbonSign])) .nil)⟩
  strand_mem_openCube r s hs h :=
    prong_mem_openCube r ⟨hs.1, lt_of_le_of_ne hs.2 (h true ((isFree_forkGraph (r, true)).2 rfl))⟩
  plaque_mem_openCube _ q hq := plate_mem_openCube hq
  free_end b hb := by
    obtain ⟨r, e'⟩ := b
    obtain rfl : e' = true := (isFree_forkGraph _).1 hb
    exact ⟨true, forkPoint c r, mem_range_self (f := forkPoint c) r, rfl, rfl, prong_one r,
      rfl, Eventually.of_forall fun s => ⟨rfl, rfl, rfl⟩⟩

/-- The image of the drawing in the ball. -/
def forkInBall (c : Fin 2 → C) (e : 𝟙_ C ⟶ c 1 ⊗ c 0) :
    DGGPR.CobordismGraph (S := DecoratedSurface.empty) (S' := outwardSphere c) M.W where
  bottom := Boundary.empty
  top := forkPoints c
  diagram := forkDiagram c e
  nhd := openCube
  chart _ := forkChart M
  isOpen_nhd := isOpen_openCube
  support_subset_nhd := inter_subset_right
  contMDiffOn_chart _ := contMDiffOn_forkChart M
  injOn_chart _ := injOn_forkChart M
  preservesAt_chart _ _ hp := preservesAt_forkChart M hp
  bottom_end a ha := (Set.notMem_empty a ha).elim
  marks_bottom p hp := (Set.notMem_empty p hp).elim
  top_end := by
    rintro _ ⟨r, rfl⟩
    exact ⟨outwardMark c r, mem_range_self r, ⟨_, prong_mem_openCube r ⟨le_rfl, one_pos⟩⟩,
      isProductEnd_forkPoint M c r⟩
  marks_top := by
    rintro _ ⟨r, rfl⟩
    exact ⟨forkPoint c r, mem_range_self r, ⟨_, prong_mem_openCube r ⟨le_rfl, one_pos⟩⟩,
      isProductEnd_forkPoint M c r⟩

/-! ### The figure -/

/-- The bands run out along the third axis. -/
theorem ballPoint_prong (r : Fin 2) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ballPoint M (forkChart M (prong r s)) = (0, 0, param r s) := by
  rw [ballPoint, ι_forkChart M (prong_mem_openCube r hs), sweep,
    show direction ((prong r s).1, (prong r s).2.1) = _ from direction_end r,
    ArcBall.rotation_apply]
  simp [prong, param, mul_comm]

theorem mfderiv_ballPoint_prong (r : Fin 2) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (a b : ℝ) :
    (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) (forkChart M (prong r s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (forkChart M) (prong r s)
          (a • deriv (prong r) s + b • ((1, 0, 0) : ℝ × ℝ × ℝ))) : ℝ × ℝ × ℝ) =
      (0, b * (1 / 4 + 3 / 4 * s), a * (ribbonSign r * (3 / 4))) := by
  rw [mfderiv_ballPoint_forkChart M (prong_mem_openCube r hs), (hasDerivAt_prong r s).deriv,
    fderiv_sweep, show direction ((prong r s).1, (prong r s).2.1) = _ from direction_end r,
    fderiv_direction, ArcBall.rotation_apply]
  simp only [prong]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The ribbons of the graph, read in space. -/
theorem ribbons_forkInBall (c : Bool → C) (e : 𝟙_ C ⟶ c false ⊗ c true) :
    (forkInBall M ![c true, c false] e).figure.1 =
      {z | ∃ b : Bool, ∃ r ∈ Ico (1 / 4 : ℝ) 1, ∃ a > (0 : ℝ), ∃ d > (0 : ℝ), ∃ x : ℝ,
        ballPoint M z.1 = (0, 0, side b * r) ∧ z.2.2.2 = c b ∧
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) z.1 z.2.1 =
            ((0 : ℝ), (0 : ℝ), a * side b) ∧
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint M) z.1 z.2.2.1 = ((0 : ℝ), d, x)} := by
  have hcol : ∀ r : Fin 2, (![c true, c false] : Fin 2 → C) r = c (decide (r = 0)) := fun r => by
    fin_cases r <;> rfl
  ext z
  refine (CobordismGraph.mem_figure_fst_iff (forkInBall M ![c true, c false] e) z).trans
    ⟨?_, ?_⟩
  · rintro ⟨-, _, ⟨r, s, hs, a, ha, b, hb, x, rfl⟩, hin, rfl⟩
    change Fin 2 at r
    have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 fun h => by
      have h1 : (prong r s).2.2 < 1 := hin.2.2
      rw [h, prong_one] at h1
      exact lt_irrefl _ h1⟩
    have h1 := mfderiv_ballPoint_prong M r hs' (a * outward true) 0
    have h2 := mfderiv_ballPoint_prong M r hs' x b
    rw [zero_smul, add_zero] at h1
    rw [add_comm (x • deriv (prong r) s)] at h2
    refine ⟨decide (r = 0), 1 / 4 + 3 / 4 * s, ⟨by linarith [hs'.1], by linarith [hs'.2]⟩,
      a * (3 / 4), by positivity, b * (1 / 4 + 3 / 4 * s), mul_pos hb (by linarith [hs'.1]),
      x * (ribbonSign r * (3 / 4)), (ballPoint_prong M r hs').trans (by rw [side_decide, param]),
      hcol r, h1.trans ?_, h2⟩
    rw [side_decide]
    exact Prod.ext rfl (Prod.ext (zero_mul _) (by simp [outward]; ring))
  · obtain ⟨w, τ, n, X⟩ := z
    rintro ⟨t, ρ, hρ, a, ha, d, hd, x, hpos, hX, hτ, hn⟩
    dsimp only at hpos hX hτ hn
    obtain ⟨r, rfl⟩ : ∃ r : Fin 2, decide (r = 0) = t := by
      cases t
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    subst hX
    rw [side_decide] at hτ
    set s := (ρ - 1 / 4) * (4 / 3) with hsdef
    have hs : s ∈ Ico (0 : ℝ) 1 := ⟨by rw [hsdef]; linarith [hρ.1], by rw [hsdef]; linarith [hρ.2]⟩
    have hρs : 1 / 4 + 3 / 4 * s = ρ := by rw [hsdef]; ring
    have hρ0 : 0 < ρ := by linarith [hρ.1]
    obtain rfl : forkChart M (prong r s) = w := by
      refine ballPoint_injective M ((ballPoint_prong M r hs).trans (Eq.trans ?_ hpos.symm))
      rw [side_decide, param, hρs]
    have h1 := mfderiv_ballPoint_prong M r hs (a * (4 / 3) * outward true) 0
    have h2 := mfderiv_ballPoint_prong M r hs (x * (ribbonSign r * (4 / 3))) (d / ρ)
    rw [zero_smul, add_zero] at h1
    rw [add_comm (_ • deriv (prong r) s)] at h2
    refine ⟨⟨_, prong_mem_openCube r hs⟩, (prong r s,
      (a * (4 / 3) * outward true) • deriv (prong r) s,
      (d / ρ) • ((1, 0, 0) : ℝ × ℝ × ℝ) + (x * (ribbonSign r * (4 / 3))) • deriv (prong r) s,
        c (decide (r = 0))),
      ⟨r, s, ⟨hs.1, hs.2.le⟩, a * (4 / 3), by positivity, d / ρ, div_pos hd hρ0,
        x * (ribbonSign r * (4 / 3)), Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (hcol r).symm))⟩,
      prong_mem_openCube r hs, ?_⟩
    refine figurePoint_ext rfl (mfderiv_ballPoint_injective M _ (h1.trans (Eq.trans ?_ hτ.symm)))
      (mfderiv_ballPoint_injective M _ (h2.trans (Eq.trans ?_ hn.symm))) _
    · exact Prod.ext rfl (Prod.ext (zero_mul _) (by simp [outward]; ring))
    · refine Prod.ext rfl (Prod.ext (by rw [hρs, div_mul_cancel₀ _ hρ0.ne']) ?_)
      rcases ribbonSign_cases r with h | h <;> simp [h] <;> ring

/-- The coupon in space. -/
def sector (q : unitSquare) : ℝ × ℝ × ℝ :=
  ArcBall.rotation (sweep (plate q))

/-- The coupon is a sector about the origin. -/
theorem sector_eq (q : unitSquare) :
    sector q = ((3 + (q : ℝ × ℝ).2) / 16 * Real.cos (3 * π / 2 * ((q : ℝ × ℝ).1 - 1 / 2)), 0,
      (3 + (q : ℝ × ℝ).2) / 16 * Real.sin (3 * π / 2 * ((q : ℝ × ℝ).1 - 1 / 2))) := by
  have h : 3 * π / 2 * ((q : ℝ × ℝ).1 - 1 / 2) = 2 * π * (1 / 8 + 3 / 4 * (q : ℝ × ℝ).1) - π := by
    ring
  rw [sector, sweep, ArcBall.rotation_apply]
  simp only [direction, plate, h, Real.cos_sub_pi, Real.sin_sub_pi]
  simp

/-- Outside the inner quarter, the axis of the ball meets the coupon in two points of the top base
only. -/
theorem sector_eq_iff {q : unitSquare} {b : Bool} {r : ℝ} (hr : 1 / 4 ≤ r) :
    sector q = (0, 0, side b * r) ↔
      r = 1 / 4 ∧ (q : ℝ × ℝ) = (1 / 2 + side b / 3, 1) := by
  obtain ⟨⟨x, y⟩, ⟨hx0, hx1⟩, hy0, hy1⟩ := q
  dsimp only at hx0 hx1 hy0 hy1
  have hπ := Real.pi_pos
  have hs : side b * side b = 1 := by cases b <;> norm_num [side]
  constructor
  · intro h
    simp only [sector_eq, Prod.mk.injEq, true_and] at h ⊢
    obtain ⟨h1, h2⟩ := h
    set α := 3 * π / 2 * (x - 1 / 2) with hα
    have hc : Real.cos α = 0 := (mul_eq_zero.1 h1).resolve_left (by positivity)
    have hry : r = (3 + y) / 16 := by
      refine (sq_eq_sq₀ (by linarith) (by linarith)).1 ?_
      linear_combination (-r ^ 2) * hs - ((3 + y) / 16 * Real.sin α + side b * r) * h2 +
        ((3 + y) / 16) ^ 2 * (Real.sin_sq_add_cos_sq α) - ((3 + y) / 16) ^ 2 * Real.cos α * hc
    have hr4 : r = 1 / 4 := le_antisymm (by linarith) hr
    refine ⟨hr4, ?_, by linarith⟩
    have h3 : Real.cos (α - side b * (π / 2)) = 1 := by
      have h4 : Real.sin α = side b := by
        rw [← hry, hr4] at h2
        linarith
      rw [Real.cos_sub, hc, zero_mul, zero_add, h4]
      cases b <;> simp [side]
    have h4 : α - side b * (π / 2) = 0 := by
      refine (Real.cos_eq_one_iff_of_lt_of_lt ?_ ?_).1 h3 <;> cases b <;> simp only [side, hα] <;>
        norm_num <;> nlinarith
    have h5 : 3 * π / 2 * (x - 1 / 2 - side b / 3) = 0 := by
      linear_combination h4 - hα
    linarith [(mul_eq_zero.1 h5).resolve_left (by positivity)]
  · rintro ⟨rfl, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h : 3 * π / 2 * (1 / 2 + side b / 3 - 1 / 2) = side b * (π / 2) := by ring
    simp only [sector_eq, h]
    cases b <;> norm_num [side]

/-- The coupon of the graph, read in space. -/
theorem coupon_forkInBall (c : Fin 2 → C) (e : 𝟙_ C ⟶ c 1 ⊗ c 0) :
    (forkInBall M c e).figure.2 = {w | w.2 = Arrow.mk e ∧
      IsSameCoupon sector (ballPoint M ∘ w.1)} := by
  have hsq : ballPoint M ∘ (forkChart M ∘ unitSquare.domRestrict plate) = sector :=
    funext fun q => congrArg ArcBall.rotation (ι_forkChart M (plate_mem_openCube q.2))
  ext w
  refine (CobordismGraph.mem_figure_snd_iff (forkInBall M c e) w).trans ⟨?_, ?_⟩
  · rintro ⟨_, _, ⟨c', rfl⟩, hw, hs⟩
    exact ⟨hw, hsq ▸ hs.comp_left _⟩
  · rintro ⟨hw, ρ, hρ, h⟩
    exact ⟨⟨_, prong_mem_openCube 0 ⟨le_rfl, one_pos⟩⟩, _, ⟨(0 : Fin 1), rfl⟩, hw, ρ,
      fun q => ballPoint_injective M ((hρ q).trans (congrFun hsq (ρ q)).symm), h⟩

end FurtherNotions.SurfaceGluing

end
