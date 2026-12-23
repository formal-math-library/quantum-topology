/-
The round ball with an arc and a coupon as a filling of the sphere with two points.
-/
import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Diagram
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# A ball with one arc

The sphere with two negative points at the ends of a diameter, filled by the unit ball with two
bands along that diameter that end at one coupon, is one arc ball.

## Main definitions

* `DefectTQFT.ArcBall.arcInBall B c e`: the graph in the ball.

## Main results

* `DefectTQFT.ArcBall.ribbon_figure`, `DefectTQFT.ArcBall.coupon_figure`: its figure.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter
open DefectTQFT.FRS CGP.UnitBall
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.ArcBall

/-- The rotation of space that carries the first axis to the third and fixes the second. -/
def rotation : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))

theorem rotation_apply (p : ℝ × ℝ × ℝ) : rotation p = (-p.2.2, p.2.1, p.1) := rfl

theorem rotation_injective : Function.Injective rotation := fun p q h => by
  simp [rotation_apply, Prod.ext_iff] at h
  exact Prod.ext h.2.2 (Prod.ext h.2.1 h.1)

theorem preservesAt_rotation (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) rotation p := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space finrank_space
    (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_
  have hfun : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) rotation p
      ((Module.Basis.ofEquivFun spaceCoord) i)) =
      fun i => rotation ((Module.Basis.ofEquivFun spaceCoord) i) := by
    funext i
    rw [mfderiv_eq_fderiv, rotation.fderiv]
    rfl
  have h := det_spaceCoord_eq_det3 fun i => rotation ((Module.Basis.ofEquivFun spaceCoord) i)
  rw [ofEquivFun_spaceCoord_apply.1, ofEquivFun_spaceCoord_apply.2.1,
    ofEquivFun_spaceCoord_apply.2.2] at h
  have hd : (0 : ℝ) < det3 (rotation (1, 0, 0)) (rotation (0, 1, 0)) (rotation (0, 0, 1)) := by
    simp [rotation_apply, det3]
  exact lt_of_lt_of_eq hd (h.symm.trans (congrArg
    (Module.Basis.ofEquivFun spaceCoord).det hfun.symm))

variable (B : CGP.UnitBall.Model)

/-- The map `ι` undoes `σ` on the closed ball. -/
private theorem ι_σ {p : ℝ × ℝ × ℝ} (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1) :
    B.ι (B.σ p) = p := by
  obtain ⟨-, -, hrange, -⟩ := B.isSpaceModel
  have hp' : p ∈ range B.ι := by
    rw [hrange]
    exact hp
  obtain ⟨w, rfl⟩ := hp'
  rw [B.σ_ι]

/-- The open unit ball of space is open. -/
private theorem isOpen_openBall :
    IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} :=
  isOpen_lt (by fun_prop) continuous_const

/-- The rotated model of the ball. -/
def ballPoint (w : B.W.carrier) : ℝ × ℝ × ℝ :=
  rotation (B.ι w)

theorem contMDiff_ballPoint : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ballPoint B) :=
  rotation.contMDiff.comp B.isSpaceModel.1

theorem mfderiv_ballPoint (w : B.W.carrier) (v : TangentSpace (𝓡∂ (2 + 1)) w) :
    (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint B) w v : ℝ × ℝ × ℝ) =
      rotation (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι w v : ℝ × ℝ × ℝ) := by
  refine (mfderiv_comp_apply w rotation.differentiableAt.mdifferentiableAt
    (B.isSpaceModel.1.mdifferentiable (by simp) w) v).trans ?_
  rw [mfderiv_eq_fderiv, rotation.fderiv]
  rfl

theorem preserves_ballPoint : B.W.orientation.Preserves
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (ballPoint B) := fun w =>
  Manifold.Orientation.PreservesAt.comp (preservesAt_rotation (B.ι w)) (B.isSpaceModel.2.2.2 w)
    rotation.differentiableAt.mdifferentiableAt (B.isSpaceModel.1.mdifferentiable (by simp) w)

theorem mfderiv_ballPoint_injective (w : B.W.carrier) :
    Function.Injective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint B) w) := by
  obtain ⟨L, hL, -⟩ := preserves_ballPoint B w
  intro u v h
  exact L.injective ((hL u).trans (h.trans (hL v).symm))

theorem ballPoint_injective : Function.Injective (ballPoint B) :=
  rotation_injective.comp B.isSpaceModel.2.1

/-- The embedding of the tube into the ball. -/
def ballChart (q : ℝ × ℝ × ℝ) : B.W.carrier :=
  B.σ (transfer q)

theorem ι_ballChart {q : ℝ × ℝ × ℝ} (hq : q ∈ tubeNhd) : B.ι (ballChart B q) = transfer q :=
  ι_σ B (transfer_mem_ball hq).le

theorem contMDiffOn_ballChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (ballChart B) tubeNhd :=
  B.contMDiffOn_σ.comp (contMDiffOn_iff_contDiffOn.2 contDiffOn_transfer)
    fun _ hq => transfer_mem_ball hq

theorem injOn_ballChart : InjOn (ballChart B) tubeNhd := by
  intro p hp q hq h
  have h' := congrArg B.ι h
  rw [ι_ballChart B hp, ι_ballChart B hq] at h'
  exact injOn_transfer hp hq h'

theorem preservesAt_ballChart {q : ℝ × ℝ × ℝ} (hq : q ∈ tubeNhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.W.orientation (ballChart B) q := by
  have hball := transfer_mem_ball hq
  exact Manifold.Orientation.PreservesAt.comp (B.preservesAt_σ (transfer q) hball)
    (preservesAt_transfer hq)
    ((B.contMDiffOn_σ.contMDiffAt
      (isOpen_openBall.mem_nhds hball)).mdifferentiableAt (by simp))
    ((contDiffOn_transfer.contDiffAt (isOpen_tubeNhd.mem_nhds hq)).differentiableAt
      (by simp)).mdifferentiableAt

theorem mfderiv_ballPoint_ballChart {q : ℝ × ℝ × ℝ} (hq : q ∈ tubeNhd) (v : ℝ × ℝ × ℝ) :
    (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint B) (ballChart B q)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) q v) : ℝ × ℝ × ℝ) =
      rotation (fderiv ℝ transfer q v) := by
  refine (mfderiv_ballPoint B _ _).trans (congrArg rotation ?_)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) q :=
    ((contMDiffOn_ballChart B).contMDiffAt (isOpen_tubeNhd.mem_nhds hq)).mdifferentiableAt (by simp)
  refine (mfderiv_comp_apply q (B.isSpaceModel.1.mdifferentiable (by simp) _) hc v).symm.trans ?_
  have he : B.ι ∘ ballChart B =ᶠ[𝓝 q] transfer :=
    (isOpen_tubeNhd.eventually_mem hq).mono fun r hr => ι_ballChart B hr
  rw [he.mfderiv_eq, mfderiv_eq_fderiv]
  rfl

variable {C : Type u}

/-- The end of a ribbon on the sphere. -/
def endPoint (r : Fin 2) : (ClosedOrientedManifold.sphere 2).carrier :=
  if r = 0 then CGP.rightPole else CGP.leftPole

theorem endPoint_injective : Function.Injective endPoint := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | simp [endPoint] at h
  · exact absurd h CGP.rightPole_ne_leftPole
  · exact absurd h.symm CGP.rightPole_ne_leftPole

theorem coe_endPoint (r : Fin 2) :
    ((endPoint r).1 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 0 (ribbonSign r) := by
  fin_cases r <;> simp [endPoint, ribbonSign, CGP.rightPole, CGP.leftPole]

theorem endPoint_one (r : Fin 2) : ((endPoint r).1 : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
  rw [coe_endPoint]
  simp

/-- The negative point at an end, framed by the second axis. -/
def endMark (c : Fin 2 → C) (r : Fin 2) : MarkedPoint C (ClosedOrientedManifold.sphere 2) where
  pt := endPoint r
  positive := false
  vec := CGP.sphereTangent (endPoint r) (EuclideanSpace.single 1 1)
    (CGP.inner_single_one (endPoint_one r))
  vec_ne_zero := CGP.sphereTangent_ne_zero _ _ (by simp)
  colour := c r

/-- The sphere with two negative points at the ends of a diameter. -/
def arcSphere (c : Fin 2 → C) : DecoratedSurface C where
  toExtendedSurface := CGP.extendedSphere
  marks := range (endMark c)
  finite_marks := finite_range _
  injOn_pt := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [endPoint_injective h]

theorem isProductEnd_endMark (c : Fin 2 → C) (r : Fin 2) :
    DGGPR.IsProductEnd B.W.outCollar tubeNhd (ballChart B) true (topPoint c r) (endMark c r) := by
  obtain ⟨ε, hεr⟩ : ∃ ε, ribbonSign r = ε := ⟨_, rfl⟩
  have hε : ε = 1 ∨ ε = -1 := hεr ▸ ribbonSign_cases r
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  set x₀ : ℝ := 1 / 2 - ε / 4 with hx
  have hU : IsOpen {q : ℝ × ℝ | (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 < (1 / 8) ^ 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have ha : (topPoint c r).1 = (x₀, 1 / 2) := by simp [topPoint, hεr, hx]
  have haU : ((x₀, 1 / 2) : ℝ × ℝ) ∈
      {q : ℝ × ℝ | (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 < (1 / 8) ^ 2} := by
    simp
  have hga : CGP.UnitBall.Model.endMap ε x₀ (x₀, 1 / 2) = endPoint r := by
    apply Subtype.ext
    rw [CGP.UnitBall.Model.coe_endMap hε2 (by simp), coe_endPoint, hεr]
    ext i
    fin_cases i <;> simp [CGP.UnitBall.Model.endVector]
  refine ⟨rfl, rfl, CGP.UnitBall.Model.endMap ε x₀,
    fun d => 1 / 2 + shift (ε * (1 - d)) ^ 2 / 2,
    {q | (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 < (1 / 8) ^ 2}, 1 / 10, hU, ha ▸ haU, by norm_num,
    (((continuous_const.add (((contDiff_shift.continuous.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).pow 2).div_const
        2)))).continuousOn,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro d ⟨h0, h1⟩
    have hd : |ε * (1 - d)| < 1 := by
      rcases hε with rfl | rfl <;> simp <;> rw [abs_lt] <;> constructor <;> linarith
    obtain ⟨a1, a2⟩ := abs_lt.1 (abs_shift_lt hd)
    constructor <;> nlinarith
  · have hk : ContinuousAt (fun d : ℝ => 1 / 2 + shift (ε * (1 - d)) ^ 2 / 2) 0 :=
      (continuous_const.add (((contDiff_shift.continuous.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).pow 2).div_const
          2)).continuousAt
    have hk' := hk.tendsto
    have h1 : (1 : ℝ) / 2 + shift (ε * (1 - 0)) ^ 2 / 2 = level true := by
      rcases hε with rfl | rfl <;> norm_num [shift, level]
    rw [h1] at hk'
    exact tendsto_nhdsWithin_of_tendsto_nhds hk'
  · rw [ha]
    exact hga
  · rw [ha]
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (CGP.UnitBall.Model.endMap ε x₀) (x₀, 1 / 2) :=
      CGP.UnitBall.Model.mdifferentiableAt_endMap hε2 (by simp)
    have key := CGP.UnitBall.Model.spaceVector_mfderiv hg (0, 1)
    rw [hga] at key
    have hev : (fun q => ((CGP.UnitBall.Model.endMap ε x₀ q).1 : EuclideanSpace ℝ (Fin 3)))
        =ᶠ[𝓝 (x₀, 1 / 2)] CGP.UnitBall.Model.endVector ε x₀ := by
      filter_upwards [hU.mem_nhds haU] with q hq
      exact CGP.UnitBall.Model.coe_endMap hε2 (le_of_lt (lt_trans hq (by norm_num)))
    have hd : fderiv ℝ (CGP.UnitBall.Model.endVector ε x₀) (x₀, 1 / 2) (0, 1) =
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      rw [show ((0, 1) : ℝ × ℝ) = -((0, -1) : ℝ × ℝ) by simp, map_neg,
        CGP.UnitBall.Model.fderiv_endVector, neg_neg]
    rw [hev.fderiv_eq, hd] at key
    apply CGP.spaceVector_injective (endPoint r)
    refine Eq.trans ?_ (CGP.spaceVector_sphereTangent _ _ (CGP.inner_single_one
      (endPoint_one r))).symm
    exact key
  · rintro q hq d ⟨hd0, hd1⟩
    have hq' : (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 < (1 / 8) ^ 2 := hq
    have h1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    have habs : |ε * (1 - d)| = 1 - d := by rw [abs_mul, h1, one_mul, abs_of_pos]; linarith
    have hdom : ((ε * (1 - d), q.2 - 1 / 2, ε * (x₀ - q.1)) : ℝ × ℝ × ℝ) ∈ tubeDomain := by
      refine ⟨?_, ?_⟩
      · show |ε * (1 - d)| < 1
        rw [habs]
        linarith
      · show (q.2 - 1 / 2) ^ 2 + (ε * (x₀ - q.1)) ^ 2 < (1 / 8) ^ 2
        rw [mul_pow, hε2, one_mul]
        exact hq'
    obtain ⟨hs1, hs2⟩ := le_abs_shift (u := ε * (1 - d)) (by rw [habs]; linarith)
      (by rw [habs]; linarith)
    have hside : bendSide (shift (ε * (1 - d))) = ε := by
      rcases hε with rfl | rfl
      · have hp := hs2.2 (by linarith)
        rw [bendSide_of_ge (by rwa [abs_of_pos hp] at hs1)]
      · have hn : ¬ 0 < shift (-1 * (1 - d)) := fun hc => by linarith [hs2.1 hc]
        rw [bendSide_of_le (by rw [abs_of_nonpos (not_lt.1 hn)] at hs1; linarith)]
    have hcube : cupTube (ε * (1 - d), q.2 - 1 / 2, ε * (x₀ - q.1)) =
        (q.1, q.2, 1 / 2 + shift (ε * (1 - d)) ^ 2 / 2) := by
      simp only [cupTube, cubeTube, hside, bendCap_of_le_abs hs1, Prod.mk.injEq]
      refine ⟨?_, by ring, by ring⟩
      rcases hε with rfl | rfl <;> simp [hx] <;> ring
    refine ⟨image_cupTube ▸ ⟨_, hdom, hcube⟩, ?_⟩
    have hcoord : (Manifold.halfLineMk d).1 0 = d :=
      Manifold.halfLineCoord_mk_of_nonneg hd0.le
    have hball : lineTube (ε * (1 - d), q.2 - 1 / 2, ε * (x₀ - q.1)) =
        B.ι (B.W.outCollar (Manifold.halfLineMk d, CGP.UnitBall.Model.endMap ε x₀ q)) := by
      have hee : ε * (ε * (1 - d)) = 1 - d := by rw [← mul_assoc, ← sq, hε2, one_mul]
      rw [lineTube_of_le_abs hε (by show 3 / 4 ≤ ε * (ε * (1 - d)); rw [hee]; linarith)]
      show (ε * (ε * (1 - d))) • _ = _
      rw [hee]
      refine Eq.trans ?_ (B.ι_outCollar _ (by rw [hcoord]; linarith) _).symm
      rw [hcoord, CGP.UnitBall.Model.coe_endMap hε2 (le_of_lt (lt_trans hq' (by norm_num)))]
      have e2 : (ε * (x₀ - q.1)) ^ 2 = (x₀ - q.1) ^ 2 := by rw [mul_pow, hε2, one_mul]
      simp [CGP.UnitBall.Model.endVector, e2]
    change B.σ (transfer (q.1, q.2, 1 / 2 + shift (ε * (1 - d)) ^ 2 / 2)) = _
    rw [← hcube, transfer_cupTube hdom, hball, B.σ_ι]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph of the arc in the ball. -/
def arcInBall (c : Fin 2 → C) (e : c 0 ⟶ (c 1)ᘁ) :
    DGGPR.CobordismGraph (S := DecoratedSurface.empty) (S' := arcSphere c) B.W where
  bottom := Boundary.empty
  top := topPoints c
  diagram := arcDiagram c e
  nhd := tubeNhd
  chart _ := ballChart B
  isOpen_nhd := isOpen_tubeNhd
  support_subset_nhd := by
    rintro p ⟨hp, hcube⟩
    rcases hp with hp | hp
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
      change Fin 2 at r
      refine band_mem_tubeNhd r ⟨hs.1, lt_of_le_of_ne hs.2 ?_⟩
      rintro rfl
      have h1 : (band r 1).2.2 < 1 := hcube.2.2
      rw [band_one] at h1
      exact lt_irrefl _ h1
    · obtain ⟨_, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact square_mem_tubeNhd hq
  contMDiffOn_chart _ := contMDiffOn_ballChart B
  injOn_chart _ := injOn_ballChart B
  preservesAt_chart _ _ hp := preservesAt_ballChart B hp
  bottom_end a ha := (Set.notMem_empty a ha).elim
  marks_bottom p hp := (Set.notMem_empty p hp).elim
  top_end := by
    rintro _ ⟨r, rfl⟩
    exact ⟨endMark c r, mem_range_self r, ⟨_, band_mem_tubeNhd r ⟨le_rfl, one_pos⟩⟩,
      isProductEnd_endMark B c r⟩
  marks_top := by
    rintro _ ⟨r, rfl⟩
    exact ⟨topPoint c r, mem_range_self r, ⟨_, band_mem_tubeNhd r ⟨le_rfl, one_pos⟩⟩,
      isProductEnd_endMark B c r⟩

theorem ballPoint_band (r : Fin 2) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ballPoint B (ballChart B (band r s)) = (0, 0, param r s) := by
  rw [ballPoint, ι_ballChart B (band_mem_tubeNhd r hs), band, transfer_cupTube (param_mem r hs),
    lineTube_axis, rotation_apply]
  simp

theorem mfderiv_ballPoint_band (r : Fin 2) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (a b : ℝ) :
    (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint B) (ballChart B (band r s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) (band r s)
          (a • deriv (band r) s + b • ((0, 1, 0) : ℝ × ℝ × ℝ))) : ℝ × ℝ × ℝ) =
      (0, b * (3 * ballScale (param r s / 3)), a * (ribbonSign r * (3 / 4))) := by
  rw [mfderiv_ballPoint_ballChart B (band_mem_tubeNhd r hs), map_add, map_smul, map_smul,
    (hasDerivAt_band r s).deriv, map_smul]
  have h2 : fderiv ℝ transfer (band r s) (0, 1, 0) = (0, 3 * ballScale (param r s / 3), 0) := by
    rw [← fderiv_cupTube_two (param r s, 0, 0)]
    exact (fderiv_transfer_comp (param_mem r hs) _).trans (fderiv_lineTube_axis _).2
  have h1 : fderiv ℝ transfer (band r s) (fderiv ℝ cupTube (param r s, 0, 0) (1, 0, 0)) =
      (1, 0, 0) :=
    (fderiv_transfer_comp (param_mem r hs) _).trans (fderiv_lineTube_axis _).1
  rw [h1, h2]
  simp [rotation_apply]
  rfl

theorem side_decide (r : Fin 2) : side (decide (r = 0)) = ribbonSign r := by
  fin_cases r <;> simp [side, ribbonSign]

theorem ribbon_figure (c : Bool → C) (e : c true ⟶ (c false)ᘁ) :
    (arcInBall B ![c true, c false] e).figure.1 =
      {z | ∃ (_i : Fin 1) (b : Bool), ∃ r ∈ Ico (1 / 4 : ℝ) 1, ∃ a > (0 : ℝ), ∃ d > (0 : ℝ),
        ∃ x : ℝ, (((0 : Fin 1), ballPoint B z.1) : Fin 1 × (ℝ × ℝ × ℝ)) =
            (_i, (0, 0, side b * r)) ∧ z.2.2.2 = c b ∧
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint B) z.1 z.2.1 =
            ((0 : ℝ), (0 : ℝ), -(a * side b)) ∧
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint B) z.1 z.2.2.1 = ((0 : ℝ), d, x)} := by
  have hne : tubeNhd.Nonempty := ⟨_, band_mem_tubeNhd 0 ⟨le_rfl, one_pos⟩⟩
  have hcol : ∀ r : Fin 2, (![c true, c false] : Fin 2 → C) r = c (decide (r = 0)) := fun r => by
    fin_cases r <;> simp
  have hfig : (arcInBall B ![c true, c false] e).figure.1 =
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (⟨ballChart B z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) z.1 z.2.1,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) z.1 z.2.2.1, z.2.2.2⟩ :
          Σ w : B.W.carrier, TangentSpace (𝓡∂ (2 + 1)) w × TangentSpace (𝓡∂ (2 + 1)) w × C)) ''
        {z ∈ (arcDiagram ![c true, c false] e).figure.1 | z.1 ∈ openCube} := by
    exact congrArg Prod.fst (iSup_pos hne)
  rw [hfig]
  ext z
  constructor
  · rintro ⟨_, ⟨⟨r, s, hs, a, ha, b, hb, x, rfl⟩, hin⟩, rfl⟩
    change Fin 2 at r
    have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 fun h => by
      have h1 : (band r s).2.2 < 1 := hin.2.2
      rw [h, band_one] at h1
      exact lt_irrefl _ h1⟩
    refine ⟨0, decide (r = 0), 1 / 4 + 3 / 4 * s, ⟨by linarith [hs'.1], by linarith [hs'.2]⟩,
      a * (3 / 4), by positivity, b * (3 * ballScale (param r s / 3)),
      mul_pos hb (mul_pos three_pos (ballScale_pos _)), x * (ribbonSign r * (3 / 4)), ?_, hcol r,
      ?_, ?_⟩
    · refine Prod.ext rfl ((ballPoint_band B r hs').trans ?_)
      rw [side_decide, param]
    · refine Eq.trans ?_ ((mfderiv_ballPoint_band B r hs' (a * outward false) 0).trans ?_)
      · show mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint B) (ballChart B (band r s))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) (band r s)
            ((a * outward false) • deriv (band r) s)) = _
        congr 2
        show (a * outward false) • deriv (band r) s =
          (a * outward false) • deriv (band r) s + (0 : ℝ) • ((0, 1, 0) : ℝ × ℝ × ℝ)
        simp
      · rw [side_decide]
        show ((0, 0 * (3 * ballScale (param r s / 3)), a * outward false *
          (ribbonSign r * (3 / 4))) :
          ℝ × ℝ × ℝ) = _
        simp [outward]
        ring
    · refine Eq.trans ?_ ((mfderiv_ballPoint_band B r hs' x b).trans rfl)
      show mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint B) (ballChart B (band r s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) (band r s)
          (b • ((0, 1, 0) : ℝ × ℝ × ℝ) + x • deriv (band r) s)) = _
      congr 2
      exact add_comm _ _
  · obtain ⟨w, τ, n, X⟩ := z
    rintro ⟨_, t, ρ, hρ, a, ha, d, hd, x, hpos, hX, hτ, hn⟩
    dsimp only at hpos hX hτ hn
    obtain ⟨r, rfl⟩ : ∃ r : Fin 2, decide (r = 0) = t := by
      cases t
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    rw [side_decide] at hτ
    set s := (ρ - 1 / 4) * (4 / 3) with hsdef
    have hs : s ∈ Ico (0 : ℝ) 1 := ⟨by rw [hsdef]; linarith [hρ.1], by rw [hsdef]; linarith [hρ.2]⟩
    have hw : ballChart B (band r s) = w := by
      refine ballPoint_injective B ((ballPoint_band B r hs).trans ?_)
      refine Eq.trans ?_ (congrArg Prod.snd hpos).symm
      show ((0, 0, param r s) : ℝ × ℝ × ℝ) = (0, 0, side (decide (r = 0)) * ρ)
      rw [side_decide, param, hsdef]
      ring_nf
    subst hw
    have hB := mul_pos three_pos (ballScale_pos (param r s / 3))
    refine ⟨(band r s, (a * (4 / 3) * outward false) • deriv (band r) s,
      (d / (3 * ballScale (param r s / 3))) • ((0, 1, 0) : ℝ × ℝ × ℝ) +
        (x * (ribbonSign r * (4 / 3))) • deriv (band r) s, c (decide (r = 0))),
      ⟨⟨r, s, ⟨hs.1, hs.2.le⟩, a * (4 / 3), by positivity,
        d / (3 * ballScale (param r s / 3)), div_pos hd hB, x * (ribbonSign r * (4 / 3)), ?_⟩,
        band_mem_openCube r hs⟩, ?_⟩
    · exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (hcol r).symm))
    · refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ hX.symm)))
      · refine mfderiv_ballPoint_injective B _ (Eq.trans ?_ hτ.symm)
        refine Eq.trans ?_ ((mfderiv_ballPoint_band B r hs (a * (4 / 3) * outward false)
          0).trans ?_)
        · congr 2
          simp
        · show ((0, 0 * (3 * ballScale (param r s / 3)),
            a * (4 / 3) * outward false * (ribbonSign r * (3 / 4))) : ℝ × ℝ × ℝ) =
              (0, 0, -(a * ribbonSign r))
          simp [outward]
          ring
      · refine mfderiv_ballPoint_injective B _ (Eq.trans ?_ hn.symm)
        refine Eq.trans ?_ ((mfderiv_ballPoint_band B r hs (x * (ribbonSign r * (4 / 3)))
          (d / (3 * ballScale (param r s / 3)))).trans ?_)
        · show mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint B) (ballChart B (band r s))
            (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart B) (band r s)
              ((d / (3 * ballScale (param r s / 3))) • ((0, 1, 0) : ℝ × ℝ × ℝ) +
                (x * (ribbonSign r * (4 / 3))) • deriv (band r) s)) = _
          congr 2
          exact add_comm _ _
        · show ((0, d / (3 * ballScale (param r s / 3)) * (3 * ballScale (param r s / 3)),
            x * (ribbonSign r * (4 / 3)) * (ribbonSign r * (3 / 4))) : ℝ × ℝ × ℝ) = (0, d, x)
          rw [div_mul_cancel₀ _ hB.ne']
          rcases ribbonSign_cases r with h | h <;> simp [h] <;> ring

theorem ballPoint_square {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ballPoint B (ballChart B (square q)) =
      (1 / 16 * (q.1 - 1 / 2), 0, 1 / 4 * (1 - 2 * q.2)) := by
  obtain ⟨-, hu, hf⟩ := square_bounds hq
  rw [ballPoint, ι_ballChart B (square_mem_tubeNhd hq), square, transfer_cupTube (square_mem hq),
    lineTube_of_abs_le (hu.trans (by norm_num)), rotation_apply]
  have e : along q * Real.sqrt (1 - across q ^ 2) = 1 / 4 * (1 - 2 * q.2) := by
    rw [along, mul_assoc, hf, mul_one]
  simp only [mul_zero, zero_pow two_ne_zero, sub_zero, e]
  simp [across]
  ring

theorem coupon_figure (c : Fin 2 → C) (e : c 0 ⟶ (c 1)ᘁ) :
    (arcInBall B c e).figure.2 =
      {w | ∃ _i : Fin 1, w.2 = Arrow.mk e ∧ IsSameCoupon
        (fun q : unitSquare => ((_i, ((1 / 16 : ℝ) * ((q : ℝ × ℝ).1 - 1 / 2), (0 : ℝ),
          (1 / 4) * (1 - 2 * (q : ℝ × ℝ).2))) : Fin 1 × (ℝ × ℝ × ℝ)))
        ((fun x => ((0 : Fin 1), ballPoint B x)) ∘ w.1)} := by
  have hne : tubeNhd.Nonempty := ⟨_, band_mem_tubeNhd 0 ⟨le_rfl, one_pos⟩⟩
  have hfig : (arcInBall B c e).figure.2 = {w | ∃ w₀ ∈ (arcDiagram c e).figure.2, w.2 = w₀.2 ∧
      IsSameCoupon (ballChart B ∘ w₀.1) w.1} := by
    exact congrArg Prod.snd (iSup_pos hne)
  have hsq : (fun x => ((0 : Fin 1), ballPoint B x)) ∘
      (ballChart B ∘ unitSquare.domRestrict square) =
      fun q : unitSquare => ((0 : Fin 1), ((1 / 16 : ℝ) * ((q : ℝ × ℝ).1 - 1 / 2), (0 : ℝ),
        (1 / 4) * (1 - 2 * (q : ℝ × ℝ).2))) :=
    funext fun q => Prod.ext rfl (ballPoint_square B q.2)
  rw [hfig]
  ext w
  constructor
  · rintro ⟨_, ⟨c', rfl⟩, hw, hs⟩
    exact ⟨0, hw, hsq ▸ hs.comp_left _⟩
  · rintro ⟨i, hw, ρ, hρ, h1, h2⟩
    refine ⟨_, ⟨(0 : Fin 1), rfl⟩, hw, ρ, fun q => ?_, h1, h2⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have h := (hρ q).trans (congrFun hsq (ρ q)).symm
    exact ballPoint_injective B (congrArg Prod.snd h :)

/-- The rotated model fills one closed unit ball. -/
theorem range_arcPoint :
    range (fun x => ((0 : Fin 1), ballPoint B x)) =
      univ ×ˢ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} := by
  ext ⟨i, p⟩
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨trivial, ?_⟩
    have hp : rotation (B.ι x) = p := congrArg Prod.snd hx
    have hb : B.ι x ∈ range B.ι := mem_range_self x
    rw [B.isSpaceModel.2.2.1] at hb
    have hb' : (B.ι x).1 ^ 2 + (B.ι x).2.1 ^ 2 + (B.ι x).2.2 ^ 2 ≤ 1 := hb
    rw [← hp, rotation_apply]
    show (-(B.ι x).2.2) ^ 2 + (B.ι x).2.1 ^ 2 + (B.ι x).1 ^ 2 ≤ 1
    linarith [neg_sq (B.ι x).2.2]
  · rintro ⟨-, hp⟩
    have hp' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 := hp
    obtain ⟨x, hx⟩ : ((p.2.2, p.2.1, -p.1) : ℝ × ℝ × ℝ) ∈ range B.ι := by
      rw [B.isSpaceModel.2.2.1]
      show p.2.2 ^ 2 + p.2.1 ^ 2 + (-p.1) ^ 2 ≤ 1
      linarith [neg_sq p.1]
    refine ⟨x, Prod.ext (Subsingleton.elim _ _) ?_⟩
    show rotation (B.ι x) = p
    rw [hx, rotation_apply]
    simp

end DefectTQFT.ArcBall

end
