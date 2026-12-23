/-
A finger move adds two self crossings of opposite signs, or none.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Sheets
import Canon.Lemmas.SimplyConnectedFour.Position.FingerShift

/-!
# The signed number of self crossings under a finger move

The two crossings made by the finger join the disc of the first plane to the disc of the pushed
plane.  The graph meets the first plane with slopes `±1` over `w = ±2`, so their signs are
opposite.

## Main definitions and results

* `DiscEmbedding.PlumbedDiscs.selfCount`: positive minus negative self pairs of a disc.
* `DiscEmbedding.PlumbedDiscs.selfCount_eq_of_finger`: a finger move keeps it.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff
open SimplyConnectedFour.Finger (plane pt setX fingerProfile fingerProfile_near
  fingerProfile_eq_zero)

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

open Classical in
/-- The number of positive minus the number of negative pairs of the disc `i` with itself. -/
def selfCount (D : PlumbedDiscs J M ι) (i : ι) : ℤ :=
  ∑ z ∈ D.pairs, if z.1.1 = i ∧ z.2.1 = i then (if D.sign z then 1 else -1) else 0

/-- Two pairs with the same two preimages are equal. -/
theorem pairs_eq_of_preimages (D : PlumbedDiscs J M ι) {z z' : (ι × ℂ) × (ι × ℂ)}
    (hz : z ∈ D.pairs) (hz' : z' ∈ D.pairs)
    (h : z.1 = z'.1 ∧ z.2 = z'.2 ∨ z.1 = z'.2 ∧ z.2 = z'.1) : z = z' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact Prod.ext h1 h2
  · have h3 := (D.separated z hz z' hz').2.2 (congrArg Prod.fst h1)
    rw [congrArg Prod.snd h1, sub_self, norm_zero] at h3
    linarith [D.radius_pos]

/-- The linear map of the crossing over `w = 2s`: the first plane and the graph. -/
def graphLine (s : ℝ) : ℂ →L[ℝ] ℂ × ℂ :=
  (s • Complex.ofRealCLM.comp Complex.imCLM +
      Complex.I • Complex.ofRealCLM.comp Complex.reCLM).prod
    (Complex.I • Complex.ofRealCLM.comp Complex.imCLM)

theorem graphLine_apply (s : ℝ) (q : ℂ) :
    graphLine s q = (⟨s * q.im, q.re⟩, ⟨0, q.im⟩) := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [graphLine]

/-- The change of coordinates at a double point, as a linear map. -/
def flipMap (σ : Bool) : ℂ →L[ℝ] ℂ :=
  if σ then ContinuousLinearMap.id ℝ ℂ else (Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem flipMap_apply (σ : Bool) (v : ℂ) : flipMap σ v = sheetFlip σ v := by
  cases σ <;> simp [flipMap, sheetFlip]

theorem det_flipMap_ne_zero (σ : Bool) : (flipMap σ).det ≠ 0 := by
  cases σ
  · show LinearMap.det (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ≠ 0
    rw [Complex.det_conjLIE]
    norm_num
  · show LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) ≠ 0
    simp

/-- The sum of the first plane and the graph at the crossing over `w = 2s`. -/
def crossMap (s : ℝ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.inr ℝ ℂ ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    (graphLine s).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

/-- The two crossings differ by the reflection in `x`. -/
theorem det_crossMap_neg_one : (crossMap (-1)).det = -(crossMap 1).det := by
  let G : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (-(Complex.conjCLE : ℂ →L[ℝ] ℂ)).prodMap (ContinuousLinearMap.id ℝ ℂ)
  have hΛ : crossMap (-1) = G.comp (crossMap 1) := by
    refine ContinuousLinearMap.ext fun p => ?_
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp [crossMap, G, graphLine_apply]
  have hG : G.det = -1 := by
    show LinearMap.det (LinearMap.prodMap (-(Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ))
      (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) = -1
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one, ← neg_one_smul ℝ
      (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ), LinearMap.det_smul,
      Complex.finrank_real_complex, Complex.det_conjLIE]
    norm_num
  show LinearMap.det (crossMap (-1) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = _
  rw [hΛ, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    show LinearMap.det (G : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = -1 from hG, neg_one_mul]

/-- **The determinant at a crossing.**  Two plumbed sheets, one along the first plane and one along
the graph, read with coordinates `φ` and `ψ`. -/
theorem det_crossing {G₁ G₂ : ℂ × ℂ → ℂ × ℂ} {A B : ℂ × ℂ →L[ℝ] ℂ × ℂ} {φ ψ : ℂ → ℂ}
    {φ' ψ' : ℂ →L[ℝ] ℂ} {x y : ℂ} {σ : Bool} {s : ℝ} {d : ℂ × ℂ}
    (hG₁ : HasFDerivAt G₁ A (x, 0)) (hG₂ : HasFDerivAt G₂ B (y, 0))
    (hφ : HasFDerivAt φ φ' x) (hψ : HasFDerivAt ψ ψ' y)
    (hgerm : ∀ᶠ p in 𝓝 (x, (0 : ℂ)),
      G₁ p = G₂ (y + sheetFlip σ p.2, sheetFlip σ (p.1 - x)))
    (h₁ : ∀ᶠ u in 𝓝 x, G₁ (u, 0) = (0, φ u))
    (h₂ : ∀ᶠ u in 𝓝 y, G₂ (u, 0) = d + graphLine s (ψ u)) :
    A.det * (flipMap σ).det = (crossMap s).det * (φ'.det * ψ'.det) := by
  have hA0 : ∀ u, A (u, 0) = (0, φ' u) := fun u => by
    have e1 := hG₁.comp x (f := fun u : ℂ => (u, (0 : ℂ))) (hasFDerivAt_prodMk_left x 0)
    have e2 := ((hasFDerivAt_const (0 : ℂ) x).prodMk hφ).congr_of_eventuallyEq
      (f₁ := fun u : ℂ => G₁ (u, 0)) h₁
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => L u) (e1.unique e2)
  have hB0 : ∀ v, B (v, 0) = graphLine s (ψ' v) := fun v => by
    have e1 := hG₂.comp y (f := fun u : ℂ => (u, (0 : ℂ))) (hasFDerivAt_prodMk_left y 0)
    have e2 := (((graphLine s).hasFDerivAt.comp y hψ).const_add d).congr_of_eventuallyEq
      (f₁ := fun u : ℂ => G₂ (u, 0)) h₂
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => L v) (e1.unique e2)
  let R : ℂ × ℂ →L[ℝ] ℂ × ℂ := ((flipMap σ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
    ((flipMap σ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
  have hAB : A = B.comp R := by
    have hS : HasFDerivAt (fun p : ℂ × ℂ => (y, (0 : ℂ)) + R (p - (x, 0))) R (x, 0) :=
      (R.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)).const_add _
    have hB' : HasFDerivAt G₂ B ((y, (0 : ℂ)) + R ((x, (0 : ℂ)) - (x, 0))) := by
      rwa [sub_self, map_zero, add_zero]
    refine hG₁.unique ((hB'.comp (x, (0 : ℂ)) hS).congr_of_eventuallyEq ?_)
    filter_upwards [hgerm] with p hp
    simp [R, flipMap_apply, hp]
  have hA1 : ∀ v, A (0, flipMap σ v) = graphLine s (ψ' v) := fun v => by
    rw [hAB]
    simp [R, flipMap_apply, sheetFlip_sheetFlip, sheetFlip_zero, hB0]
  have hmaps : A.comp ((ContinuousLinearMap.id ℝ ℂ).prodMap (flipMap σ)) =
      (crossMap s).comp (φ'.prodMap ψ') := by
    refine ContinuousLinearMap.ext fun p => ?_
    show A (p.1, flipMap σ p.2) = (0, φ' p.1) + graphLine s (ψ' p.2)
    rw [← hA0, ← hA1, ← map_add]
    simp
  have hdet := congrArg
    (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => LinearMap.det (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)) hmaps
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap,
    ContinuousLinearMap.coe_id, LinearMap.det_id, one_mul] at hdet
  exact hdet

/-- The coordinates of the plane `x = 1, z = 0`. -/
def sideParam (p : ℂ) : ℂ × ℂ := (1, 0) + graphLine 0 p

theorem sideParam_eq (p : ℂ) : sideParam p = pt 1 p.re 0 p.im := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [sideParam, graphLine_apply, pt]

theorem sideParam_mem (p : ℂ) : sideParam p ∈ plane := by
  rw [sideParam_eq]
  exact ⟨rfl, rfl⟩

/-- The projection to the coordinates `(y, w)`. -/
def sideProj : ℂ × ℂ →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp Complex.imCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    (Complex.I • Complex.ofRealCLM.comp Complex.imCLM).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem sideProj_sideParam (p : ℂ) : sideProj (sideParam p) = p := by
  rw [sideParam_eq]
  apply Complex.ext <;> simp [sideProj, pt]

theorem differentiable_sideParam : Differentiable ℝ sideParam :=
  (differentiable_const _).add (graphLine 0).differentiable

/-- The centre of the crossing over `w = 2s` in the coordinates of either plane. -/
def crossPoint (s : ℝ) : ℂ := ⟨0, 2 * s⟩

/-- The pushed plane passes through the first one at the crossings. -/
theorem setX_sideParam_crossPoint {s : ℝ} (hs : s = 1 ∨ s = -1) :
    setX (sideParam (crossPoint s))
        (fingerProfile (sideParam (crossPoint s)).1.im (sideParam (crossPoint s)).2.im) =
      (0, crossPoint s) := by
  rw [sideParam_eq]
  show setX _ (fingerProfile 0 (2 * s)) = _
  rw [fingerProfile_near (by norm_num) hs (by rcases hs with rfl | rfl <;> norm_num)]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    rcases hs with rfl | rfl <;> norm_num [setX, pt, crossPoint]

/-- In the chart `e` the discs `D'` are `D` with the plane `x = 1, z = 0` pushed onto the graph. -/
def IsFingerPushed (D D' : PlumbedDiscs J M ι) (e : ℂ × ℂ → M) : Prop :=
  ∀ a : ι × ℂ, ‖a.2‖ ≤ 1 →
    (∃ w ∈ plane, D.toFun a.1 (a.2, 0) = e w ∧
      D'.toFun a.1 (a.2, 0) = e (setX w (fingerProfile w.1.im w.2.im))) ∨
    (D'.toFun a.1 (a.2, 0) = D.toFun a.1 (a.2, 0) ∧
      ∀ z, D.toFun a.1 (a.2, 0) = e z → z.1 = 0)

variable {D D' : PlumbedDiscs J M ι} {W T : Set M} {e : ℂ × ℂ → M}

/-- The two planes are disjoint. -/
theorem notMem_plane_of_fst_eq_zero {z : ℂ × ℂ} (h : z.1 = 0) : z ∉ plane := fun hp => by
  simpa [h] using hp.2

/-- The first plane stays. -/
theorem IsFingerPushed.eq_of_fst_eq_zero (h : IsFingerPushed D D' e) (hinj : Function.Injective e)
    {i : ι} {x : ℂ} (hx : ‖x‖ ≤ 1) {q : ℂ × ℂ} (hq : D.toFun i (x, 0) = e q) (h0 : q.1 = 0) :
    D'.toFun i (x, 0) = e q := by
  rcases h (i, x) hx with ⟨w, hw, hwo, -⟩ | ⟨h', -⟩
  · exact absurd (hinj (hq.symm.trans hwo) ▸ hw) (notMem_plane_of_fst_eq_zero h0)
  · exact h'.trans hq

/-- The other plane goes onto the graph. -/
theorem IsFingerPushed.eq_of_mem_plane (h : IsFingerPushed D D' e) (hinj : Function.Injective e)
    {i : ι} {x : ℂ} (hx : ‖x‖ ≤ 1) {w : ℂ × ℂ} (hwa : D.toFun i (x, 0) = e w) (hw : w ∈ plane) :
    D'.toFun i (x, 0) = e (setX w (fingerProfile w.1.im w.2.im)) := by
  rcases h (i, x) hx with ⟨w', -, hwo, hwn⟩ | ⟨-, h'⟩
  · obtain rfl := hinj (hwa.symm.trans hwo)
    exact hwn
  · exact absurd hw (notMem_plane_of_fst_eq_zero (h' w hwa))

/-- Near a point of the first plane the discs lie in it. -/
theorem eventually_mem_range_fst (hsupp : ∀ z, e z ∈ D.support ↔ z.1 = 0 ∨ z ∈ plane) (p : ℂ) :
    ∀ᶠ q in 𝓝 ((0 : ℂ), p), e q ∈ D.support → q ∈ range fun p : ℂ => ((0 : ℂ), p) := by
  filter_upwards [((Complex.continuous_re.comp continuous_fst).tendsto ((0 : ℂ), p)).eventually
    (gt_mem_nhds (show (((0 : ℂ), p) : ℂ × ℂ).1.re < 1 / 2 by simp))] with q hq hs
  rcases (hsupp q).1 hs with h | h
  · exact ⟨q.2, Prod.ext h.symm rfl⟩
  · rw [Function.comp_apply, h.2] at hq
    norm_num at hq

/-- Near a point of the other plane the discs lie in it. -/
theorem eventually_mem_range_side (hsupp : ∀ z, e z ∈ D.support ↔ z.1 = 0 ∨ z ∈ plane) (p : ℂ) :
    ∀ᶠ q in 𝓝 (sideParam p), e q ∈ D.support → q ∈ range sideParam := by
  filter_upwards [((Complex.continuous_re.comp continuous_fst).tendsto (sideParam p)).eventually
    (lt_mem_nhds (show 1 / 2 < (sideParam p).1.re by rw [sideParam_eq]; norm_num [pt]))]
    with q hq hs
  rcases (hsupp q).1 hs with h | h
  · rw [Function.comp_apply, h] at hq
    norm_num at hq
  · refine ⟨⟨q.1.im, q.2.im⟩, ?_⟩
    rw [sideParam_eq]
    exact Prod.ext (Complex.ext h.2.symm rfl) (Complex.ext h.1.symm rfl)

variable [FiniteDimensional ℝ EM] [IsManifold J 1 M]

/-- **The sign of a new crossing.**  Its determinant is that of the model crossing times those of
the coordinates of the two planes. -/
theorem det_newCrossing (he : D.IsChartMissing W T e)
    (hsupp : ∀ z, e z ∈ D.support ↔ z.1 = 0 ∨ z ∈ plane) (hcore : IsFingerPushed D D' e)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {k l : ι} {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxe : D.toFun k (x, 0) = e (0, crossPoint s))
    (hye : D.toFun l (y, 0) = e (sideParam (crossPoint s)))
    {z : (ι × ℂ) × (ι × ℂ)} (hz : z ∈ D'.pairs)
    (hzab : z.1 = (k, x) ∧ z.2 = (l, y) ∨ z.1 = (l, y) ∧ z.2 = (k, x)) :
    (fderiv ℝ (fun p => Function.invFunOn e univ (D'.toFun k p)) (x, 0)).det *
        (flipMap (D'.sign z)).det =
      (crossMap s).det *
        ((fderiv ℝ (fun u : ℂ => ContinuousLinearMap.snd ℝ ℂ ℂ
            (Function.invFunOn e univ (D.toFun k (u, 0)))) x).det *
          (fderiv ℝ (fun u : ℂ => sideProj
            (Function.invFunOn e univ (D.toFun l (u, 0)))) y).det) := by
  have hg : ∀ q, Function.invFunOn e univ (e q) = q := fun q =>
    he.injective.injOn.leftInvOn_invFunOn (mem_univ q)
  have hxn := hcore.eq_of_fst_eq_zero he.injective hx hxe rfl
  have hyn := hcore.eq_of_mem_plane he.injective hy hye (sideParam_mem _)
  have hdom : ∀ {x : ℂ}, ‖x‖ ≤ 1 → (x, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D'.radius :=
    fun hx => ⟨mem_ball_zero_iff.2 (hx.trans_lt one_lt_two), mem_ball_self D'.radius_pos⟩
  obtain ⟨hAd, -, -⟩ := reading_deriv he.isLocalDiffeomorph he.injective (hdom hx) hxn
  obtain ⟨hBd, -, -⟩ := reading_deriv he.isLocalDiffeomorph he.injective (hdom hy) hyn
  obtain ⟨hline₁, -, -, hφd, -, -⟩ := sheet_local he (P := fun p : ℂ => ((0 : ℂ), p))
    ((differentiable_const 0).prodMk differentiable_id) (ContinuousLinearMap.snd ℝ ℂ ℂ)
    (fun p => rfl) hx hxe (eventually_mem_range_fst hsupp _)
  obtain ⟨hline₂, hψy, hψc, hψd, -, -⟩ := sheet_local he differentiable_sideParam sideProj
    sideProj_sideParam hy hye (eventually_mem_range_side hsupp _)
  refine det_crossing (d := ((-2 : ℂ), (0 : ℂ))) (hAd.differentiableAt (by simp)).hasFDerivAt
    (hBd.differentiableAt (by simp)).hasFDerivAt hφd hψd ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds (x, (0 : ℂ)) D'.radius_pos] with p hp
    rw [mem_ball_iff_norm, Prod.norm_def, max_lt_iff, Prod.fst_sub, Prod.snd_sub, sub_zero] at hp
    refine congrArg (Function.invFunOn e univ) ?_
    rcases hzab with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have h := D'.plumbed z hz (p.1 - x) p.2 hp.1 hp.2
      rw [e1, e2, add_sub_cancel] at h
      exact h
    · have h := D'.plumbed z hz (sheetFlip (D'.sign z) p.2) (sheetFlip (D'.sign z) (p.1 - x))
        (by rw [norm_sheetFlip]; exact hp.2) (by rw [norm_sheetFlip]; exact hp.1)
      rw [e1, e2, sheetFlip_sheetFlip, sheetFlip_sheetFlip, add_sub_cancel] at h
      exact h.symm
  · filter_upwards [hline₁] with u hu
    exact (congrArg (Function.invFunOn e univ)
      (hcore.eq_of_fst_eq_zero he.injective hu.1 hu.2 rfl)).trans (hg _)
  · set ψ : ℂ → ℂ := fun u => sideProj (Function.invFunOn e univ (D.toFun l (u, 0)))
    have hreg : ∀ᶠ u in 𝓝 y, |(ψ u).re| < 1 ∧ |s * (ψ u).im - 2| < 1 / 2 := by
      refine hψc.continuousAt.eventually (((isOpen_lt (Complex.continuous_re.abs)
        continuous_const).inter (isOpen_lt (((continuous_const.mul Complex.continuous_im).sub
          continuous_const).abs) continuous_const)).mem_nhds ?_)
      rw [show ψ y = crossPoint s from hψy]
      rcases hs with rfl | rfl <;> norm_num [crossPoint]
    filter_upwards [hline₂, hreg] with u hu hu'
    refine ((congrArg (Function.invFunOn e univ)
      (hcore.eq_of_mem_plane he.injective hu.1 hu.2 (sideParam_mem _))).trans (hg _)).trans ?_
    change setX (sideParam (ψ u)) _ = _ + graphLine s (ψ u)
    generalize ψ u = v at hu' ⊢
    rw [sideParam_eq]
    show setX _ (fingerProfile v.re v.im) = _
    rw [fingerProfile_near hu'.1.le hs ⟨by linarith [(abs_lt.1 hu'.2).1],
      by linarith [(abs_lt.1 hu'.2).2]⟩, graphLine_apply]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [setX, pt] <;> ring

omit [FiniteDimensional ℝ EM] [IsManifold J 1 M] in
/-- A pair of the moved discs which is not an old one lies at one of the two crossings. -/
theorem exists_crossPoint_of_newPair (he : D.IsChartMissing W T e)
    (hcore : IsFingerPushed D D' e) {z : (ι × ℂ) × (ι × ℂ)} (hz : z ∈ D'.pairs)
    (hz₁ : D.toFun z.1.1 (z.1.2, 0) ∈ range e) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (D.toFun z.1.1 (z.1.2, 0) = e (0, crossPoint s) ∧
          D.toFun z.2.1 (z.2.2, 0) = e (sideParam (crossPoint s)) ∨
        D.toFun z.2.1 (z.2.2, 0) = e (0, crossPoint s) ∧
          D.toFun z.1.1 (z.1.2, 0) = e (sideParam (crossPoint s))) := by
  obtain ⟨hn₁, hn₂⟩ := D'.norm_pairs z hz
  have hr := D'.radius_pos
  have h1 : ‖z.1.2‖ ≤ 1 := by linarith
  have h2 : ‖z.2.2‖ ≤ 1 := by linarith
  have hne : z.1 ≠ z.2 := fun h => by
    have h3 := (D'.separated z hz z hz).2.2 (congrArg Prod.fst h)
    rw [congrArg Prod.snd h, sub_self, norm_zero] at h3
    linarith
  have heq : D'.toFun z.1.1 (z.1.2, 0) = D'.toFun z.2.1 (z.2.2, 0) := by
    simpa [sheetFlip_zero] using D'.plumbed z hz 0 0 (by simpa using hr) (by simpa using hr)
  obtain ⟨q₁, hq₁⟩ := hz₁
  have key : ∀ (u v : ι × ℂ), D'.toFun u.1 (u.2, 0) = D'.toFun v.1 (v.2, 0) →
      ∀ w ∈ plane, D.toFun u.1 (u.2, 0) = e w →
      D'.toFun u.1 (u.2, 0) = e (setX w (fingerProfile w.1.im w.2.im)) →
      D'.toFun v.1 (v.2, 0) = D.toFun v.1 (v.2, 0) →
      (∀ q, D.toFun v.1 (v.2, 0) = e q → q.1 = 0) →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ D.toFun v.1 (v.2, 0) = e (0, crossPoint s) ∧
        D.toFun u.1 (u.2, 0) = e (sideParam (crossPoint s)) :=
    fun u v huv w hw hwu hwn hvn hv0 => by
    have hvq : D.toFun v.1 (v.2, 0) = e (setX w (fingerProfile w.1.im w.2.im)) :=
      hvn.symm.trans (huv.symm.trans hwn)
    have h0 := hv0 _ hvq
    have hy : w.1.im = 0 := congrArg Complex.im h0
    have hk : fingerProfile 0 w.2.im = 0 := by
      have := congrArg Complex.re h0
      rwa [hy] at this
    obtain ⟨s, hs, hws⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ w.2.im = 2 * s :=
      (fingerProfile_eq_zero hk).elim (fun h => ⟨1, Or.inl rfl, by linarith⟩)
        fun h => ⟨-1, Or.inr rfl, by linarith⟩
    have hwP : w = sideParam (crossPoint s) := by
      rw [sideParam_eq]
      exact Prod.ext (Complex.ext hw.2 hy) (Complex.ext hw.1 hws)
    subst hwP
    rw [setX_sideParam_crossPoint hs] at hvq
    exact ⟨s, hs, hvq, hwu⟩
  rcases hcore z.1 h1 with ⟨w, hw, hwo, hwn⟩ | ⟨hn, h0⟩ <;>
    rcases hcore z.2 h2 with ⟨w', hw', hwo', hwn'⟩ | ⟨hn', h0'⟩
  · have h := he.injective (hwn.symm.trans (heq.trans hwn'))
    obtain rfl : w = w' := by
      refine Prod.ext (Complex.ext (hw.2.trans hw'.2.symm) ?_) ?_
      · exact (congrArg (fun q : ℂ × ℂ => q.1.im) h :)
      · exact (congrArg Prod.snd h :)
    exact absurd (he.preimage_unique h2 h1 hwo' hwo) hne
  · obtain ⟨s, hs, hv, hu⟩ := key z.1 z.2 heq w hw hwo hwn hn' h0'
    exact ⟨s, hs, Or.inr ⟨hv, hu⟩⟩
  · obtain ⟨s, hs, hv, hu⟩ := key z.2 z.1 heq.symm w' hw' hwo' hwn' hn h0
    exact ⟨s, hs, Or.inl ⟨hv, hu⟩⟩
  · exact absurd (he.preimage_unique h2 h1
      ((hn'.symm.trans (heq.symm.trans hn)).trans hq₁.symm) hq₁.symm) hne

/-- **The self count under a finger move.**  If outside the chart the pairs are the old ones and
in it one plane stays and the other is pushed onto the graph, the self counts are the old ones. -/
theorem selfCount_eq_of_finger
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
    {o : Manifold.Orientation J M} (hD' : D'.PreservesOrientation ν o)
    (he : D.IsChartMissing W T e) (hsupp : ∀ z, e z ∈ D.support ↔ z.1 = 0 ∨ z ∈ plane)
    (hold : ∀ z ∈ D.pairs, z ∈ D'.pairs ∧ D'.sign z = D.sign z)
    (hnew : ∀ z ∈ D'.pairs, z ∈ D.pairs ∨ D.toFun z.1.1 (z.1.2, 0) ∈ range e)
    (hcore : IsFingerPushed D D' e) (i : ι) : D'.selfCount i = D.selfCount i := by
  classical
  have hpre : ∀ q, e q ∈ D.support → ∃ a : ι × ℂ, ‖a.2‖ ≤ 1 ∧ D.toFun a.1 (a.2, 0) = e q :=
    fun q h => by
      obtain ⟨k, x, hx, hxq⟩ := mem_iUnion.1 h
      exact ⟨(k, x), mem_closedBall_zero_iff.1 hx, hxq⟩
  choose a ha hae using fun s => hpre (0, crossPoint s) ((hsupp _).2 (Or.inl rfl))
  choose b hb hbe using fun s => hpre (sideParam (crossPoint s))
    ((hsupp _).2 (Or.inr (sideParam_mem _)))
  obtain ⟨i₁, t₁, h₁⟩ := exists_sheet_index he (P := fun p : ℂ => ((0 : ℂ), p))
    ((differentiable_const 0).prodMk differentiable_id) (ContinuousLinearMap.snd ℝ ℂ ℂ)
    (fun p => rfl) (fun p => (hsupp _).2 (Or.inl rfl)) (eventually_mem_range_fst hsupp)
  obtain ⟨i₂, t₂, h₂⟩ := exists_sheet_index he differentiable_sideParam sideProj sideProj_sideParam
    (fun p => (hsupp _).2 (Or.inr (sideParam_mem p))) (eventually_mem_range_side hsupp)
  obtain ⟨t, ht⟩ := exists_det_reading_pos hD' he.isLocalDiffeomorph he.injective
  have hab : ∀ s, a s ≠ b s := fun s h =>
    notMem_plane_of_fst_eq_zero (z := ((0 : ℂ), crossPoint s)) rfl
      (he.injective ((hae s).symm.trans (h ▸ hbe s)) ▸ sideParam_mem (crossPoint s))
  -- a new pair at each crossing
  have hex : ∀ s, s = 1 ∨ s = -1 → ∃ z ∈ D'.pairs, z ∉ D.pairs ∧
      (z.1 = a s ∧ z.2 = b s ∨ z.1 = b s ∧ z.2 = a s) := fun s hs => by
    have hn : D'.toFun (a s).1 ((a s).2, 0) = D'.toFun (b s).1 ((b s).2, 0) :=
      (hcore.eq_of_fst_eq_zero he.injective (ha s) (hae s) rfl).trans
        ((hcore.eq_of_mem_plane he.injective (hb s) (hbe s) (sideParam_mem _)).trans
          (congrArg e (setX_sideParam_crossPoint hs))).symm
    rcases D'.eq_cases (mem_closedBall_zero_iff.2 (ha s)) (mem_closedBall_zero_iff.2 (hb s))
        (v := 0) (w := 0) (by simpa using D'.radius_pos) (by simpa using D'.radius_pos) hn with
      ⟨h1, h2, -⟩ | ⟨z, hz, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
    · exact absurd (Prod.ext h1 h2) (hab s)
    all_goals rw [sheetFlip_zero, add_zero] at h3 h4
    · refine ⟨z, hz, fun hzD => ?_, Or.inl ⟨Prod.ext h1 h3.symm, Prod.ext h2 h4.symm⟩⟩
      refine (he.notMem_range_of_mem_pairs hzD).2.2.2.2 ?_
      rw [show z.1 = a s from Prod.ext h1 h3.symm]
      exact ⟨_, (hae s).symm⟩
    · refine ⟨z, hz, fun hzD => ?_, Or.inr ⟨Prod.ext h2 h3.symm, Prod.ext h1 h4.symm⟩⟩
      refine (he.notMem_range_of_mem_pairs hzD).2.2.2.2 ?_
      rw [show z.1 = b s from Prod.ext h2 h3.symm]
      exact ⟨_, (hbe s).symm⟩
  obtain ⟨zp, hzp, hzpD, hzpab⟩ := hex 1 (Or.inl rfl)
  obtain ⟨zm, hzm, hzmD, hzmab⟩ := hex (-1) (Or.inr rfl)
  -- opposite signs
  have hsigns : D'.sign zp ≠ D'.sign zm := fun h => by
    have hdom : ∀ {x : ℂ}, ‖x‖ ≤ 1 → (x, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D'.radius :=
      fun hx => ⟨mem_ball_zero_iff.2 (hx.trans_lt one_lt_two), mem_ball_self D'.radius_pos⟩
    have hα := ht _ _ (hdom (ha 1)) _ (hcore.eq_of_fst_eq_zero he.injective (ha 1) (hae 1) rfl)
    have hα' := ht _ _ (hdom (ha (-1))) _
      (hcore.eq_of_fst_eq_zero he.injective (ha (-1)) (hae (-1)) rfl)
    have hφ := (h₁ _ _ _ (ha 1) (hae 1)).2
    have hφ' := (h₁ _ _ _ (ha (-1)) (hae (-1))).2
    have hψ := (h₂ _ _ _ (hb 1) (hbe 1)).2
    have hψ' := (h₂ _ _ _ (hb (-1)) (hbe (-1))).2
    have hp := det_newCrossing he hsupp hcore (Or.inl rfl) (ha 1) (hb 1) (hae 1) (hbe 1) hzp hzpab
    have hm := det_newCrossing he hsupp hcore (Or.inr rfl) (ha (-1)) (hb (-1)) (hae (-1))
      (hbe (-1)) hzm hzmab
    rw [det_crossMap_neg_one, ← h] at hm
    have key : ∀ (F L α α' φ φ' ψ ψ' : ℝ), 0 < t * α → 0 < t * α' → 0 < t₁ * φ → 0 < t₁ * φ' →
        0 < t₂ * ψ → 0 < t₂ * ψ' → F ≠ 0 → α * F = L * (φ * ψ) → α' * F = -L * (φ' * ψ') →
        False := by
      intro F L α α' φ φ' ψ ψ' hα hα' hφ hφ' hψ hψ' hF hp hm
      have h0 := mul_pos (mul_pos hα hα') (mul_self_pos.2 hF)
      have h1 : t * α * (t * α') * (F * F) = t * t * (α * F) * (α' * F) := by ring
      rw [h1, hp, hm] at h0
      have hφφ : 0 < φ * φ' := pos_of_mul_pos_right
        (mul_mul_mul_comm t₁ φ t₁ φ' ▸ mul_pos hφ hφ') (mul_self_nonneg t₁)
      have hψψ : 0 < ψ * ψ' := pos_of_mul_pos_right
        (mul_mul_mul_comm t₂ ψ t₂ ψ' ▸ mul_pos hψ hψ') (mul_self_nonneg t₂)
      have h2 : 0 ≤ t * t * (L * L) * ((φ * φ') * (ψ * ψ')) :=
        mul_nonneg (mul_nonneg (mul_self_nonneg t) (mul_self_nonneg _)) (mul_pos hφφ hψψ).le
      linarith
    exact key _ _ _ _ _ _ _ _ hα hα' hφ hφ' hψ hψ' (det_flipMap_ne_zero _) hp hm
  have hne : zp ≠ zm := fun h => hsigns (h ▸ rfl)
  have hidx : ∀ (z : (ι × ℂ) × (ι × ℂ)) (s : ℝ),
      (z.1 = a s ∧ z.2 = b s ∨ z.1 = b s ∧ z.2 = a s) →
      ((z.1.1 = i ∧ z.2.1 = i) ↔ (i₁ = i ∧ i₂ = i)) := by
    rintro z s (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      rw [h1, h2, (h₁ _ _ _ (ha s) (hae s)).1, (h₂ _ _ _ (hb s) (hbe s)).1]
    exact and_comm
  have hpairs : D'.pairs \ D.pairs = {zp, zm} := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hz, hzD⟩ => ?_,
      fun h => h.elim (fun e => e ▸ ⟨hzp, hzpD⟩) fun e => e ▸ ⟨hzm, hzmD⟩⟩
    obtain ⟨hn₁, hn₂⟩ := D'.norm_pairs z hz
    have h1 : ‖z.1.2‖ ≤ 1 := by linarith [D'.radius_pos]
    have h2 : ‖z.2.2‖ ≤ 1 := by linarith [D'.radius_pos]
    obtain ⟨s, hs, hz'⟩ :=
      exists_crossPoint_of_newPair he hcore hz ((hnew z hz).resolve_left hzD)
    have hzs : z.1 = a s ∧ z.2 = b s ∨ z.1 = b s ∧ z.2 = a s :=
      hz'.imp (fun h => ⟨he.preimage_unique (ha s) h1 (hae s) h.1,
          he.preimage_unique (hb s) h2 (hbe s) h.2⟩)
        fun h => ⟨he.preimage_unique (hb s) h1 (hbe s) h.2,
          he.preimage_unique (ha s) h2 (hae s) h.1⟩
    have key : ∀ z', z' ∈ D'.pairs →
        (z'.1 = a s ∧ z'.2 = b s ∨ z'.1 = b s ∧ z'.2 = a s) → z = z' :=
      fun z' h hzs' => D'.pairs_eq_of_preimages hz h (by
        rcases hzs with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hzs' with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
          simp [e1, e2, f1, f2])
    rcases hs with rfl | rfl
    exacts [Or.inl (key zp hzp hzpab), Or.inr (key zm hzm hzmab)]
  unfold selfCount
  rw [← Finset.sum_sdiff (fun z hz => (hold z hz).1), hpairs, Finset.sum_pair hne,
    Finset.sum_congr rfl (fun z hz => by rw [(hold z hz).2] : ∀ z ∈ D.pairs,
      (if z.1.1 = i ∧ z.2.1 = i then (if D'.sign z then (1 : ℤ) else -1) else 0) =
        if z.1.1 = i ∧ z.2.1 = i then (if D.sign z then 1 else -1) else 0), add_eq_right]
  simp only [hidx zp 1 hzpab, hidx zm (-1) hzmab]
  revert hsigns
  generalize D'.sign zp = u
  generalize D'.sign zm = v
  intro hsigns
  by_cases h : i₁ = i ∧ i₂ = i
  · rw [if_pos h, if_pos h]
    cases u <;> cases v <;> simp at hsigns ⊢
  · rw [if_neg h, if_neg h, add_zero]

end DiscEmbedding.PlumbedDiscs
