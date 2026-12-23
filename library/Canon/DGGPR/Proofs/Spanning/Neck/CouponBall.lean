/-
The balls with a coupon at the two ends of a sphere with a row of points.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.CouponFigure
import Canon.DGGPR.Proofs.Spanning.Neck.RowSphere
import Canon.Lemmas.CGP.UnitBall.Model

/-!
# Balls with a coupon

In a model of the unit ball the cone over the plane of the row carries the drawing of a coupon with
vertical legs to radial ribbons.  The ball is a filling of the sphere with the row, and read
backwards a cobordism of it to the empty surface; both are admissible, the first when the row has a
projective colour.

## Main definitions

* `DGGPR.Spanning.ballCone`, `DGGPR.Spanning.ballChart`: the cone into the ball.
* `DGGPR.Spanning.cupBall`: the ball as a filling of the sphere with the row.
* `DGGPR.Spanning.capBall`: the ball read backwards.

## Main results

* `DGGPR.Spanning.isAdmissible_cupBall`, `DGGPR.Spanning.isAdmissible_capBall`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter

noncomputable section

universe v u

namespace DGGPR.Spanning

/-- The point of the plane `y = -1` over a point of the square. -/
def planeOfSquare (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 - 1 / 2, q.2 - 1 / 2)

/-- The inverse of the length of the point of the plane. -/
def planeScale (p : ℝ × ℝ × ℝ) : ℝ :=
  (√(1 + (p.1 - 1 / 2) ^ 2 + (p.2.1 - 1 / 2) ^ 2))⁻¹

theorem planeScale_pos (p : ℝ × ℝ × ℝ) : 0 < planeScale p :=
  inv_pos.2 (Real.sqrt_pos.2 (planeNormSq_pos (planeOfSquare (p.1, p.2.1))))

theorem contDiff_planeScale : ContDiff ℝ ∞ planeScale := by
  have h : ∀ p : ℝ × ℝ × ℝ,
      0 < 1 + (p.1 - 1 / 2) ^ 2 + (p.2.1 - 1 / 2) ^ 2 := fun p => by positivity
  exact ((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
    1 + (p.1 - 1 / 2) ^ 2 + (p.2.1 - 1 / 2) ^ 2).sqrt fun p => (h p).ne').inv
    fun p => (Real.sqrt_pos.2 (h p)).ne'

/-- The cone that carries the cube into the ball, the face `out` to the boundary sphere. -/
def ballCone (out : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (coneTime out p.2.2 * planeScale p) •
    (p.1 - 1 / 2, -1, p.2.1 - 1 / 2)

/-- A point of the sphere, as a point of space. -/
def spacePoint (x : (ClosedOrientedManifold.sphere 2).carrier) : ℝ × ℝ × ℝ :=
  (x.1 0, x.1 1, x.1 2)

theorem ballCone_eq (out : Bool) (p : ℝ × ℝ × ℝ) :
    ballCone out p =
      coneTime out p.2.2 • spacePoint (planePoint (planeOfSquare (p.1, p.2.1))) := by
  simp [ballCone, spacePoint, coe_planePoint, planeOfSquare, planeScale, div_eq_mul_inv]
  refine ⟨?_, ?_⟩ <;> ring

theorem sqSum_spacePoint (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (spacePoint x).1 ^ 2 + (spacePoint x).2.1 ^ 2 + (spacePoint x).2.2 ^ 2 = 1 := by
  have h : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three] at h
  simpa [spacePoint] using h

theorem injective_spacePoint : Function.Injective spacePoint := fun x y h => Subtype.ext <| by
  simp only [spacePoint, Prod.mk.injEq] at h
  ext i
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]

theorem sqSum_ballCone (out : Bool) (p : ℝ × ℝ × ℝ) :
    (ballCone out p).1 ^ 2 + (ballCone out p).2.1 ^ 2 + (ballCone out p).2.2 ^ 2 =
      coneTime out p.2.2 ^ 2 := by
  have h := sqSum_spacePoint (planePoint (planeOfSquare (p.1, p.2.1)))
  rw [ballCone_eq]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]
  linear_combination coneTime out p.2.2 ^ 2 * h

/-- The open slab under the cone. -/
def coneSlab : Set (ℝ × ℝ × ℝ) := {p | p.2.2 ∈ Ioo (0 : ℝ) 1}

theorem isOpen_coneSlab : IsOpen coneSlab := isOpen_Ioo.preimage (by fun_prop)

theorem coneTime_mem_Ioo {out : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    coneTime out p.2.2 ∈ Ioo (0 : ℝ) 1 := by
  cases out
  · exact ⟨by simp [coneTime]; linarith [hp.2], by simp [coneTime]; linarith [hp.1]⟩
  · exact hp

theorem ballCone_mem_ball {out : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    (ballCone out p).1 ^ 2 + (ballCone out p).2.1 ^ 2 + (ballCone out p).2.2 ^ 2 < 1 := by
  rw [sqSum_ballCone]
  obtain ⟨h0, h1⟩ := coneTime_mem_Ioo (out := out) hp
  nlinarith

theorem planeOfSquare_injective : Function.Injective (planeOfSquare) := fun q q' h => by
  simp only [planeOfSquare, Prod.mk.injEq, sub_left_inj] at h
  exact Prod.ext h.1 h.2

theorem injOn_ballCone (out : Bool) : InjOn (ballCone out) coneSlab := by
  intro p hp q hq h
  obtain ⟨ht, -⟩ := coneTime_mem_Ioo (out := out) hp
  obtain ⟨ht', -⟩ := coneTime_mem_Ioo (out := out) hq
  have hn := sqSum_ballCone out p
  rw [h, sqSum_ballCone] at hn
  have e : coneTime out q.2.2 = coneTime out p.2.2 :=
    (pow_left_inj₀ ht'.le ht.le two_ne_zero).1 hn
  rw [ballCone_eq, ballCone_eq, e] at h
  have h' := planeOfSquare_injective (injective_planePoint (injective_spacePoint
    (smul_right_injective _ ht.ne' h)))
  simp only [Prod.mk.injEq] at h'
  refine Prod.ext h'.1 (Prod.ext h'.2 ?_)
  cases out <;> simp [coneTime] at e <;> linarith

theorem contDiff_coneTime (out : Bool) : ContDiff ℝ ∞ (coneTime out) := by
  cases out
  · exact contDiff_const.sub contDiff_id
  · exact contDiff_id

theorem hasDerivAt_coneTime (out : Bool) (t : ℝ) :
    HasDerivAt (coneTime out) (outward out) t := by
  cases out
  · exact (hasDerivAt_id t).const_sub (1 : ℝ)
  · exact hasDerivAt_id t

theorem contDiff_ballCone (out : Bool) : ContDiff ℝ ∞ (ballCone out) :=
  (((contDiff_coneTime out).comp contDiff_snd.snd).mul (contDiff_planeScale)).smul
    (by fun_prop)

/-- The determinant of the cone. -/
theorem det3_fderiv_ballCone (out : Bool) (p : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (ballCone out) p (1, 0, 0)) (fderiv ℝ (ballCone out) p (0, 1, 0))
      (fderiv ℝ (ballCone out) p (0, 0, 1)) =
      (coneTime out p.2.2 * planeScale p) ^ 2 *
        (outward out * planeScale p) := by
  have hπ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p (hasFDerivAt_snd (𝕜 := ℝ))
  have hG := ((contDiff_planeScale).differentiable (by simp) p).hasFDerivAt
  have hA := ((hasDerivAt_coneTime out p.2.2).comp_hasFDerivAt p hπ).mul hG
  have hP : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1 - 1 / 2, (-1 : ℝ), x.2.1 - 1 / 2))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    (hasFDerivAt_fst.sub_const _).prodMk ((hasFDerivAt_const _ _).prodMk
      ((hasFDerivAt_fst.comp p (hasFDerivAt_snd (𝕜 := ℝ))).sub_const _))
  -- the scale does not depend on the height
  have hG' : fderiv ℝ planeScale p (0, 0, 1) = 0 := by
    refine (((contDiff_planeScale).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt
      p.2.2 (f := fun s : ℝ => (p.1, p.2.1, s)) ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id p.2.2)))).unique ?_
    exact hasDerivAt_const p.2.2 (planeScale p)
  have hB : HasFDerivAt (ballCone out) _ p := hA.smul hP
  rw [hB.fderiv]
  simp [det3, hG']
  ring

/-- The cone preserves the orientation of space at the face `out = true` and reverses it
otherwise. -/
theorem preservesAt_ballCone {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (ballCone true) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (-(Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)) (ballCone false) p := by
  have hpos : ∀ out, 0 <
      (coneTime out p.2.2 * planeScale p) ^ 2 * planeScale p := fun out => by
    have := (coneTime_mem_Ioo (out := out) hp).1
    have := planeScale_pos p
    positivity
  have hfun : ∀ f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      (Module.Basis.ofEquivFun spaceCoord).det (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ)
        𝓘(ℝ, ℝ × ℝ × ℝ) f p ((Module.Basis.ofEquivFun spaceCoord) i)) =
      det3 (fderiv ℝ f p (1, 0, 0)) (fderiv ℝ f p (0, 1, 0)) (fderiv ℝ f p (0, 0, 1)) := fun f => by
    rw [mfderiv_eq_fderiv]
    refine (CGP.UnitBall.det_spaceCoord_eq_det3 _).trans ?_
    rw [CGP.UnitBall.ofEquivFun_spaceCoord_apply.1, CGP.UnitBall.ofEquivFun_spaceCoord_apply.2.1,
      CGP.UnitBall.ofEquivFun_spaceCoord_apply.2.2]
    rfl
  refine ⟨Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space finrank_space
    (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_,
    Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 3) finrank_space finrank_space
    (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_⟩
  · refine lt_of_lt_of_eq ?_ (hfun (ballCone true)).symm
    rw [det3_fderiv_ballCone]
    simpa [outward] using hpos true
  · refine lt_of_eq_of_lt (hfun (ballCone false)) ?_
    rw [det3_fderiv_ballCone]
    simpa [outward] using hpos false

/-- The open unit ball of space is open. -/
private theorem isOpen_openBall :
    IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} :=
  isOpen_lt (by fun_prop) continuous_const

/-- The closed unit ball of space is convex. -/
private theorem convex_closedBall :
    Convex ℝ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} := by
  intro x hx y hy a b ha hb hab
  have hx' : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 ≤ 1 := hx
  have hy' : y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ 1 := hy
  obtain rfl : b = 1 - a := by linarith
  change (a • x + (1 - a) • y).1 ^ 2 + (a • x + (1 - a) • y).2.1 ^ 2 +
    (a • x + (1 - a) • y).2.2 ^ 2 ≤ 1
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.1 - y.1)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2.1 - y.2.1)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2.2 - y.2.2)),
    mul_nonneg ha (sub_nonneg.2 hx'), mul_nonneg hb (sub_nonneg.2 hy')]

variable (M : CGP.UnitBall.Model)

/-- The map `ι` undoes `σ` on the closed ball. -/
private theorem model_ι_σ {p : ℝ × ℝ × ℝ} (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1) :
    M.ι (M.σ p) = p := by
  obtain ⟨-, -, hrange, -⟩ := M.isSpaceModel
  have hp' : p ∈ Set.range M.ι := by
    rw [hrange]
    exact hp
  obtain ⟨w, rfl⟩ := hp'
  rw [M.σ_ι]

/-- The manifold of a model of the ball is connected. -/
private theorem model_connectedSpace : ConnectedSpace M.W.carrier := by
  obtain ⟨hsmooth, hinj, hrange, -⟩ := M.isSpaceModel
  have hemb : Topology.IsClosedEmbedding M.ι := hsmooth.continuous.isClosedEmbedding hinj
  have hpre : IsPreconnected (Set.univ : Set M.W.carrier) := by
    rw [← hemb.isInducing.isPreconnected_image, Set.image_univ, hrange]
    exact convex_closedBall.isPreconnected
  exact { isPreconnected_univ := hpre, toNonempty := ⟨M.σ 0⟩ }

/-- The cone into a model of the ball. -/
def ballChart (out : Bool) (p : ℝ × ℝ × ℝ) : M.W.carrier :=
  M.σ (ballCone out p)

theorem ι_ballChart {out : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    M.ι (ballChart M out p) = ballCone out p :=
  model_ι_σ M (ballCone_mem_ball hp).le

theorem contMDiffOn_ballChart (out : Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (ballChart M out) coneSlab :=
  M.contMDiffOn_σ.comp (contDiff_ballCone out).contMDiff.contMDiffOn
    fun _ hp => ballCone_mem_ball hp

theorem injOn_ballChart (out : Bool) : InjOn (ballChart M out) coneSlab :=
  fun _ hp _ hq h => injOn_ballCone out hp hq
    ((ι_ballChart M hp).symm.trans ((congrArg M.ι h).trans (ι_ballChart M hq)))

theorem preservesAt_ballChart {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        M.W.orientation (ballChart M true) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        M.W.reverse.orientation (ballChart M false) p := by
  have hσ : ∀ out, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) M.σ (ballCone out p) :=
    fun out => (M.contMDiffOn_σ.contMDiffAt
      (isOpen_openBall.mem_nhds (ballCone_mem_ball hp))).mdifferentiableAt
      (by simp)
  have hc : ∀ out, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballCone out) p :=
    fun out => ((contDiff_ballCone out).differentiable (by simp) p).mdifferentiableAt
  exact ⟨(M.preservesAt_σ _ (ballCone_mem_ball hp)).comp (preservesAt_ballCone hp).1
      (hσ true) (hc true),
    ((M.preservesAt_σ _ (ballCone_mem_ball hp)).neg).comp (preservesAt_ballCone hp).2
      (hσ false) (hc false)⟩

/-- The map of the square to the sphere under the cone. -/
def squarePoint (q : ℝ × ℝ) : (ClosedOrientedManifold.sphere 2).carrier :=
  planePoint (planeOfSquare q)

theorem planeOfSquare_mk_half (x : ℝ) : planeOfSquare (x, 1 / 2) = (x - 1 / 2, 0) := by
  simp [planeOfSquare]

theorem mfderiv_squarePoint {C : Type u} (row : List (C × Bool)) (j : Fin row.length) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (squarePoint) (legPlace row.length j, 1 / 2)
      ((0, -1) : ℝ × ℝ) = (rowPoint row j).vec := by
  have key {q p : ℝ × ℝ} (h : planeOfSquare q = p) (v : ℝ × ℝ) :
      Eq (α := EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) squarePoint q v)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) planePoint p v) := by
    subst h
    have hA : HasFDerivAt planeOfSquare
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      (hasFDerivAt_fst.sub_const _).prodMk (hasFDerivAt_snd.sub_const _)
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
      ((contMDiff_planePoint.mdifferentiable (by simp) _).hasMFDerivAt.comp q
        hA.hasMFDerivAt).mfderiv
  exact key (planeOfSquare_mk_half _) _

variable {C : Type u}

/-- Where a leg meets the face it runs along the collar of the ball. -/
theorem isProductEnd_ballChart (row : List (C × Bool)) (j : Fin row.length) (out : Bool) :
    IsProductEnd M.W.outCollar coneSlab (ballChart M out) out
      ((legPlace row.length j, 1 / 2), ((0, -1) : ℝ × ℝ), (row.get j).1, (row.get j).2)
      (rowPoint row j) := by
  refine ⟨rfl, rfl, squarePoint, coneTime out ∘ (fun u => 1 - u), univ, 1 / 16,
    isOpen_univ, mem_univ _, by norm_num, ?_, ?_, ?_, ?_, mfderiv_squarePoint row j, ?_⟩
  · exact ((contDiff_coneTime out).continuous.comp
      (continuous_const.sub continuous_id)).continuousOn
  · intro u hu
    cases out <;> simp [coneTime] <;> constructor <;> linarith [hu.1, hu.2]
  · have h : Tendsto (coneTime out ∘ fun u : ℝ => 1 - u) (𝓝 0) (𝓝 (level out)) := by
      have := ((contDiff_coneTime out).continuous.comp
        (continuous_const.sub continuous_id (f := fun _ : ℝ => (1 : ℝ)))).tendsto 0
      cases out <;> simpa [coneTime, level, Function.comp_def] using this
    exact h.mono_left nhdsWithin_le_nhds
  · show planePoint (planeOfSquare (legPlace row.length j, 1 / 2)) = _
    rw [planeOfSquare_mk_half]
    rfl
  · intro q _ u hu
    have hmem : ((q.1, q.2, (coneTime out ∘ fun u => 1 - u) u) : ℝ × ℝ × ℝ) ∈ coneSlab := by
      cases out <;> simp [coneSlab, coneTime] <;> constructor <;> linarith [hu.1, hu.2]
    refine ⟨hmem, M.isSpaceModel.2.1 ?_⟩
    have hc : (Manifold.halfLineMk u).1 0 = u := by
      simp [Manifold.halfLineMk, hu.1.le]
    rw [ι_ballChart M hmem, M.ι_outCollar _ (by rw [hc]; linarith [hu.2]), hc, ballCone_eq]
    have ht : coneTime out ((coneTime out ∘ fun u => 1 - u) u) = 1 - u := by
      cases out <;> simp [coneTime]
    simp only [Function.comp_apply] at ht ⊢
    rw [ht]
    simp [spacePoint, squarePoint]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (row : List (C × Bool)) (hrow : row ≠ [])

/-- The coupon with radial legs in the ball. -/
def cupGraph (g : 𝟙_ C ⟶ rowObj row) :
    CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := rowSphere row)
      M.W where
  bottom := faceBoundary row true false
  top := faceBoundary row true true
  diagram := legDrawing row hrow true g
  nhd := coneSlab
  chart _ := ballChart M true
  isOpen_nhd := isOpen_coneSlab
  support_subset_nhd _ hp := hp.2.2
  contMDiffOn_chart _ := contMDiffOn_ballChart M _
  injOn_chart _ := injOn_ballChart M _
  preservesAt_chart _ _ hp := (preservesAt_ballChart M hp).1
  bottom_end a ha := ha.elim
  marks_bottom p hp := hp.elim
  top_end := by
    rintro _ ⟨j, rfl⟩
    exact ⟨rowPoint row j, ⟨j, rfl⟩, ⟨(0, 0, 1 / 2), by norm_num [coneSlab]⟩,
      isProductEnd_ballChart M row j true⟩
  marks_top := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, ⟨(0, 0, 1 / 2), by norm_num [coneSlab]⟩,
      isProductEnd_ballChart M row j true⟩

/-- The coupon with radial legs in the ball read backwards. -/
def capGraph (f : rowObj row ⟶ 𝟙_ C) :
    CobordismGraph (S := rowSphere row) (S' := (DecoratedSurface.empty : DecoratedSurface C))
      M.W.reverse where
  bottom := faceBoundary row false false
  top := faceBoundary row false true
  diagram := legDrawing row hrow false f
  nhd := coneSlab
  chart _ := ballChart M false
  isOpen_nhd := isOpen_coneSlab
  support_subset_nhd _ hp := hp.2.2
  contMDiffOn_chart _ := contMDiffOn_ballChart M _
  injOn_chart _ := injOn_ballChart M _
  preservesAt_chart _ _ hp := (preservesAt_ballChart M hp).2
  bottom_end := by
    rintro _ ⟨j, rfl⟩
    exact ⟨rowPoint row j, ⟨j, rfl⟩, ⟨(0, 0, 1 / 2), by norm_num [coneSlab]⟩,
      isProductEnd_ballChart M row j false⟩
  marks_bottom := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, ⟨(0, 0, 1 / 2), by norm_num [coneSlab]⟩,
      isProductEnd_ballChart M row j false⟩
  top_end a ha := ha.elim
  marks_top p hp := hp.elim

/-- The ball with a coupon as a filling of the sphere with the row. -/
def cupBall (g : 𝟙_ C ⟶ rowObj row) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) (rowSphere row) :=
  ⟨M.W, cupGraph M row hrow g, 0⟩

/-- The ball with a coupon read backwards. -/
def capBall (f : rowObj row ⟶ 𝟙_ C) :
    DecoratedCobordism (rowSphere row) (DecoratedSurface.empty : DecoratedSurface C) :=
  ⟨M.W.reverse, capGraph M row hrow f, 0⟩

/-- The filling is admissible when the row has a projective colour. -/
theorem isAdmissible_cupBall (hP : ∃ a ∈ row, Projective a.1) (g : 𝟙_ C ⟶ rowObj row) :
    (cupBall M row hrow g).IsAdmissible := by
  intro x _
  obtain ⟨a, ha, hPa⟩ := hP
  obtain ⟨j, rfl⟩ := List.get_of_mem ha
  refine ⟨⟨(0, 0, 1 / 2), show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num⟩, j, 1 / 2, by norm_num, ?_,
    hPa⟩
  have : PreconnectedSpace (cupBall M row hrow g).toBordismB.carrier :=
    (model_connectedSpace M).toPreconnectedSpace
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact mem_univ _

/-- The ball read backwards is admissible. -/
theorem isAdmissible_capBall (f : rowObj row ⟶ 𝟙_ C) : (capBall M row hrow f).IsAdmissible := by
  intro x hx
  have : PreconnectedSpace (capBall M row hrow f).toBordismB.carrier :=
    (model_connectedSpace M).toPreconnectedSpace
  rw [PreconnectedSpace.connectedComponent_eq_univ x, Set.univ_disjoint] at hx
  have : Nonempty (rowSphere row).surface.carrier :=
    inferInstanceAs (Nonempty (ClosedOrientedManifold.sphere 2).carrier)
  exact absurd hx (range_nonempty _).ne_empty

end DGGPR.Spanning

end
