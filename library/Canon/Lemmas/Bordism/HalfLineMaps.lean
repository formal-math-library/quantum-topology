/-
Maps of two half lines into the open half line.
-/
import Canon.Bordism.HalfLine
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.HalfLineIcc
import Canon.Lemmas.Manifold.HalfSpaceT2
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Maps of two half lines into the open half line

The maps used to glue the open half line `(0, ∞)` from two copies of the closed half line along
their end points.

## Main definitions and results

* `BordismB.HalfLineSeam.collar`, `BordismB.HalfLineSeam.squareCollar`: the two maps
  `(t, _) ↦ t` and `(t, _) ↦ t ^ 2` out of `[0, ∞) × ℝ⁰`.
* `BordismB.HalfLineSeam.left`, `BordismB.HalfLineSeam.right`, `BordismB.HalfLineSeam.rootLeft`:
  the maps `u ↦ exp (-u)`, `u ↦ exp u` and `u ↦ exp (-√u)`.
* `BordismB.HalfLineSeam.twoSided`: the line, times a point, is the open half line.
* `BordismB.HalfLineSeam.not_contMDiff_rootLeft`: `u ↦ exp (-√u)` is not smooth at `0`.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB.HalfLineSeam

/-- The open half line, as an open subset of the closed one. -/
def openHalfLine : TopologicalSpace.Opens (EuclideanHalfSpace 1) :=
  ⟨{t | 0 < halfLineCoord t}, isOpen_lt continuous_const continuous_halfLineCoord⟩

/-- The collar `(t, _) ↦ t` of the end point of the half line. -/
def collar (p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0)) : EuclideanHalfSpace 1 := p.1

/-- The map `(t, _) ↦ t ^ 2`, which is no collar. -/
def squareCollar (p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0)) : EuclideanHalfSpace 1 :=
  halfLineMap (fun t => t ^ 2) p.1

/-- A positive real function as a map of the closed half line into the open one. -/
def lift (ψ : ℝ → ℝ) (h : ∀ t, 0 < ψ t) (u : EuclideanHalfSpace 1) : openHalfLine :=
  ⟨halfLineMap ψ u, by
    show 0 < halfLineCoord (halfLineMap ψ u)
    rw [halfLineCoord_map (h _).le]
    exact h _⟩

/-- The inclusion `u ↦ exp (-u)` of the first half line. -/
def left : EuclideanHalfSpace 1 → openHalfLine :=
  lift (fun t => Real.exp (-t)) fun _ => Real.exp_pos _

/-- The inclusion `u ↦ exp u` of the second half line. -/
def right : EuclideanHalfSpace 1 → openHalfLine := lift Real.exp Real.exp_pos

/-- The map `u ↦ exp (-√u)` of the first half line. -/
def rootLeft : EuclideanHalfSpace 1 → openHalfLine :=
  lift (fun t => Real.exp (-Real.sqrt t)) fun _ => Real.exp_pos _

/-- The coordinate of the image of a point under `lift ψ`. -/
theorem coord_lift (ψ : ℝ → ℝ) (h : ∀ t, 0 < ψ t) (u : EuclideanHalfSpace 1) :
    halfLineCoord (lift ψ h u : EuclideanHalfSpace 1) = ψ (halfLineCoord u) :=
  halfLineCoord_map (h _).le

/-- Two points of the open half line with the same coordinate are equal. -/
theorem openHalfLine_ext {x x' : openHalfLine}
    (h : halfLineCoord (x : EuclideanHalfSpace 1) = halfLineCoord (x' : EuclideanHalfSpace 1)) :
    x = x' :=
  Subtype.ext (halfLine_ext h)

/-- A continuous positive function gives a continuous map into the open half line. -/
theorem continuous_lift {ψ : ℝ → ℝ} (h : ∀ t, 0 < ψ t) (hψ : Continuous ψ) :
    Continuous (lift ψ h) :=
  ((continuous_halfLineMk.comp (hψ.comp continuous_halfLineCoord)).subtype_mk _)

/-- An injective positive function on `[0, ∞)` gives an injective map into the open half
line. -/
theorem injective_lift {ψ : ℝ → ℝ} (h : ∀ t, 0 < ψ t) (hψ : InjOn ψ (Ici 0)) :
    Injective (lift ψ h) := fun u v huv => by
  have := congrArg (fun x : openHalfLine => halfLineCoord (x : EuclideanHalfSpace 1)) huv
  rw [coord_lift, coord_lift] at this
  exact halfLine_ext (hψ (halfLineCoord_nonneg u) (halfLineCoord_nonneg v) this)

/-- Mutually inverse functions, smooth between open subsets of `(0, ∞)`, give a local
diffeomorphism of the half line. -/
theorem isLocalDiffeomorphAt_halfLineMap {ψ φ : ℝ → ℝ} {U V : Set ℝ} (hU : IsOpen U)
    (hV : IsOpen V) (hU0 : U ⊆ Ioi 0) (hV0 : V ⊆ Ioi 0) (hψ : MapsTo ψ U V)
    (hφ : MapsTo φ V U) (hl : ∀ x ∈ U, φ (ψ x) = x) (hr : ∀ x ∈ V, ψ (φ x) = x)
    (hψd : ContDiffOn ℝ ∞ ψ U) (hφd : ContDiffOn ℝ ∞ φ V) {p : EuclideanHalfSpace 1}
    (hp : halfLineCoord p ∈ U) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (halfLineMap ψ) p := by
  have hc : ∀ {f : ℝ → ℝ} {S T : Set ℝ}, T ⊆ Ioi 0 → MapsTo f S T → ∀ q : EuclideanHalfSpace 1,
      halfLineCoord q ∈ S → halfLineCoord (halfLineMap f q) = f (halfLineCoord q) :=
    fun hT hf q hq => halfLineCoord_map (le_of_lt (hT (hf hq)))
  have hs : ∀ {f : ℝ → ℝ} {S T : Set ℝ}, T ⊆ Ioi 0 → MapsTo f S T → ContDiffOn ℝ ∞ f S →
      ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞ (halfLineMap f) (halfLineCoord ⁻¹' S) := by
    intro f S T hT hf hd
    rw [contMDiffOn_iff_halfLineCoord_comp]
    exact (hd.contMDiffOn.comp contMDiff_halfLineCoord.contMDiffOn fun _ h => h).congr
      fun q hq => hc hT hf q hq
  refine ⟨{
    toFun := halfLineMap ψ
    invFun := halfLineMap φ
    source := halfLineCoord ⁻¹' U
    target := halfLineCoord ⁻¹' V
    map_source' := fun q hq => by rw [mem_preimage, hc hV0 hψ q hq]; exact hψ hq
    map_target' := fun q hq => by rw [mem_preimage, hc hU0 hφ q hq]; exact hφ hq
    left_inv' := fun q hq => halfLine_ext (by
      rw [hc hU0 hφ _ (by rw [hc hV0 hψ q hq]; exact hψ hq), hc hV0 hψ q hq, hl _ hq])
    right_inv' := fun q hq => halfLine_ext (by
      rw [hc hV0 hψ _ (by rw [hc hU0 hφ q hq]; exact hφ hq), hc hU0 hφ q hq, hr _ hq])
    open_source := hU.preimage continuous_halfLineCoord
    open_target := hV.preimage continuous_halfLineCoord
    contMDiffOn_toFun := hs hV0 hψ hψd
    contMDiffOn_invFun := hs hU0 hφ hφd }, hp, fun _ _ => rfl⟩

/-- The differential of `halfLineMap ψ` is multiplication by the derivative of `ψ`, at a point
where the values of `ψ` are nonnegative. -/
theorem hasMFDerivAt_halfLineMap_of_hasDerivAt {ψ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ ψ t) (hψ : Continuous ψ)
    {p : EuclideanHalfSpace 1} {d : ℝ} (hd : HasDerivAt ψ d (halfLineCoord p)) :
    HasMFDerivAt (𝓡∂ 1) (𝓡∂ 1) (halfLineMap ψ) p
      (d • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
  refine ⟨(continuous_halfLineMk.comp (hψ.comp continuous_halfLineCoord)).continuousAt, ?_⟩
  have hG : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) =>
      (WithLp.toLp 2 fun _ : Fin 1 => ψ (u 0)))
      (d • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) p.1 :=
    hasFDerivAt_toLp_comp_apply_zero hd
  rw [extChartAt_halfLine_self]
  have key : ∀ q : EuclideanHalfSpace 1,
      writtenInExtChartAt (𝓡∂ 1) (𝓡∂ 1) p (halfLineMap ψ) q.1 =
        (WithLp.toLp 2 fun _ : Fin 1 => ψ (q.1 0)) := by
    intro q
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_halfLine_symm_coe]
    rw [extChartAt_self_apply]
    show (halfLineMap ψ q).1 = _
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact halfLineCoord_map (h0 (halfLineCoord q))
  refine hG.hasFDerivWithinAt.congr ?_ (key p)
  rintro u ⟨q, rfl⟩
  exact key q

/-- An increasing `lift` preserves orientation and a decreasing one reverses it. -/
theorem preservesAt_lift {ψ : ℝ → ℝ} (h : ∀ t, 0 < ψ t) (hψ : Continuous ψ)
    {p : EuclideanHalfSpace 1} {d : ℝ} (hd : HasDerivAt ψ d (halfLineCoord p))
    (hloc : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (lift ψ h) p) :
    (0 < d → halfLine.PreservesAt (halfLine.restrictOpens openHalfLine) (lift ψ h) p) ∧
      (d < 0 → (-halfLine).PreservesAt (halfLine.restrictOpens openHalfLine) (lift ψ h) p) := by
  have hm := hasMFDerivAt_halfLineMap_of_hasDerivAt (fun t => (h t).le) hψ hd
  have hval : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1)
      (Subtype.val : openHalfLine → EuclideanHalfSpace 1) (lift ψ h p) :=
    (isLocalDiffeomorph_subtype_val (n := 1) openHalfLine _).mdifferentiableAt one_ne_zero
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · have hg : halfLine.PreservesAt halfLine
        ((Subtype.val : openHalfLine → EuclideanHalfSpace 1) ∘ lift ψ h) p := by
      refine ⟨LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) d hpos.ne', fun v => ?_, ?_⟩
      · rw [show (Subtype.val : openHalfLine → EuclideanHalfSpace 1) ∘ lift ψ h =
          halfLineMap ψ from rfl, hm.mfderiv]
        rfl
      · exact (_root_.Orientation.reindex_finCongr_rfl _ _).trans
          (Orientation.map_smul_line_of_pos hpos)
    exact Orientation.PreservesAt.of_comp_left (halfLine.restrictOpens_preserves openHalfLine _)
      hg hval (hloc.mdifferentiableAt (by simp))
  · have hg : (-halfLine).PreservesAt halfLine
        ((Subtype.val : openHalfLine → EuclideanHalfSpace 1) ∘ lift ψ h) p := by
      refine ⟨LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) d hneg.ne, fun v => ?_, ?_⟩
      · rw [show (Subtype.val : openHalfLine → EuclideanHalfSpace 1) ∘ lift ψ h =
          halfLineMap ψ from rfl, hm.mfderiv]
        rfl
      · refine (_root_.Orientation.reindex_finCongr_rfl _ _).trans ?_
        show _root_.Orientation.map _ _ (-Orientation.line) = Orientation.line
        rw [_root_.Orientation.map_neg, Orientation.map_smul_line_of_neg hneg]
        exact neg_neg Orientation.line
    exact Orientation.PreservesAt.of_comp_left (halfLine.restrictOpens_preserves openHalfLine _)
      hg hval (hloc.mdifferentiableAt (by simp))

/-- A local diffeomorphism of the half line with values in the open half line is one into it. -/
theorem isLocalDiffeomorphAt_lift {ψ : ℝ → ℝ} (h : ∀ t, 0 < ψ t) (hψ : Continuous ψ)
    {p : EuclideanHalfSpace 1}
    (hloc : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (halfLineMap ψ) p) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (lift ψ h) p :=
  isLocalDiffeomorphAt_of_comp_of_continuousAt
    (isLocalDiffeomorph_subtype_val openHalfLine (lift ψ h p)) hloc
    (continuous_lift h hψ).continuousAt

/-- Away from the end point, `u ↦ exp u` is an orientation-preserving local diffeomorphism. -/
theorem right_spec {p : EuclideanHalfSpace 1} (hp : 0 < halfLineCoord p) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ right p ∧
      halfLine.PreservesAt (halfLine.restrictOpens openHalfLine) right p := by
  have hloc : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ right p :=
    isLocalDiffeomorphAt_lift Real.exp_pos Real.continuous_exp
      (isLocalDiffeomorphAt_halfLineMap (φ := Real.log) (U := Ioi 0) (V := Ioi 1) isOpen_Ioi
        isOpen_Ioi Subset.rfl (Ioi_subset_Ioi zero_le_one)
        (fun x hx => Real.one_lt_exp_iff.2 hx) (fun x hx => Real.log_pos hx)
        (fun x _ => Real.log_exp x) (fun x hx => Real.exp_log (zero_lt_one.trans hx))
        Real.contDiff_exp.contDiffOn
        (Real.contDiffOn_log.mono fun x hx => (zero_lt_one.trans hx).ne') hp)
  exact ⟨hloc, (preservesAt_lift Real.exp_pos Real.continuous_exp (Real.hasDerivAt_exp _) hloc).1
    (Real.exp_pos _)⟩

/-- Away from the end point, `u ↦ exp (-u)` is an orientation-reversing local diffeomorphism. -/
theorem left_spec {p : EuclideanHalfSpace 1} (hp : 0 < halfLineCoord p) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ left p ∧
      (-halfLine).PreservesAt (halfLine.restrictOpens openHalfLine) left p := by
  have hc : Continuous fun t : ℝ => Real.exp (-t) := Real.continuous_exp.comp continuous_neg
  have hloc : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ left p :=
    isLocalDiffeomorphAt_lift (fun _ => Real.exp_pos _) hc
      (isLocalDiffeomorphAt_halfLineMap (φ := fun x => -Real.log x) (U := Ioi 0) (V := Ioo 0 1)
        isOpen_Ioi isOpen_Ioo Subset.rfl (fun x hx => hx.1)
        (fun x hx => ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)⟩)
        (fun x hx => neg_pos.2 (Real.log_neg hx.1 hx.2))
        (fun x _ => by simp) (fun x hx => by simp [Real.exp_log hx.1])
        (Real.contDiff_exp.comp contDiff_neg).contDiffOn
        ((Real.contDiffOn_log.mono fun x hx => hx.1.ne').neg) hp)
  refine ⟨hloc, (preservesAt_lift (fun _ => Real.exp_pos _) hc
    ((hasDerivAt_neg _).exp) hloc).2 ?_⟩
  simp [Real.exp_pos]

/-- Away from the end point, `u ↦ exp (-√u)` is an orientation-reversing local diffeomorphism. -/
theorem rootLeft_spec {p : EuclideanHalfSpace 1} (hp : 0 < halfLineCoord p) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ rootLeft p ∧
      (-halfLine).PreservesAt (halfLine.restrictOpens openHalfLine) rootLeft p := by
  have hc : Continuous fun t : ℝ => Real.exp (-Real.sqrt t) :=
    Real.continuous_exp.comp Real.continuous_sqrt.neg
  have hloc : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ rootLeft p :=
    isLocalDiffeomorphAt_lift (fun _ => Real.exp_pos _) hc
      (isLocalDiffeomorphAt_halfLineMap (φ := fun x => Real.log x ^ 2) (U := Ioi 0)
        (V := Ioo 0 1) isOpen_Ioi isOpen_Ioo Subset.rfl (fun x hx => hx.1)
        (fun x hx => ⟨Real.exp_pos _,
          Real.exp_lt_one_iff.2 (neg_lt_zero.2 (Real.sqrt_pos.2 hx))⟩)
        (fun x hx => show 0 < Real.log x ^ 2 from
          pow_two_pos_of_ne_zero (Real.log_neg hx.1 hx.2).ne)
        (fun x hx => by rw [Real.log_exp, neg_sq, Real.sq_sqrt (le_of_lt hx)])
        (fun x hx => by
          rw [Real.sqrt_sq_eq_abs, abs_of_neg (Real.log_neg hx.1 hx.2), neg_neg,
            Real.exp_log hx.1])
        (fun x hx => ((Real.contDiffAt_sqrt (ne_of_gt hx)).neg.exp).contDiffWithinAt)
        ((Real.contDiffOn_log.mono fun x hx => hx.1.ne').pow 2) hp)
  refine ⟨hloc, (preservesAt_lift (fun _ => Real.exp_pos _) hc
    ((Real.hasDerivAt_sqrt hp.ne').neg.exp) hloc).2 ?_⟩
  have : 0 < Real.sqrt (halfLineCoord p) := Real.sqrt_pos.2 hp
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.2 (by positivity))

/-- A continuous map into the open half line which is smooth into the closed one is smooth. -/
theorem contMDiff_of_subtype_val {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → openHalfLine}
    (hf : ContMDiff I (𝓡∂ 1) ∞ fun x => (f x : EuclideanHalfSpace 1)) (hc : Continuous f) :
    ContMDiff I (𝓡∂ 1) ∞ f := fun x => by
  have hL := isLocalDiffeomorph_subtype_val (I := 𝓡∂ 1) (n := ∞) openHalfLine (f x)
  refine (hL.localInverse_contMDiffAt.comp x (hf x)).congr_of_eventuallyEq ?_
  exact (hc.continuousAt.eventually hL.localInverse_eventuallyEq_left).mono fun y hy => hy.symm

/-- The real line, times a point, is the open half line, by `s ↦ exp s`. -/
def twoSided : (ℝ × EuclideanSpace ℝ (Fin 0)) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 0), 𝓡∂ 1⟯ openHalfLine where
  toFun p := ⟨halfLineMk (Real.exp p.1), by
    show 0 < halfLineCoord (halfLineMk _)
    rw [halfLineCoord_mk_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_pos _⟩
  invFun x := (Real.log (halfLineCoord x.1), 0)
  left_inv p := Prod.ext (by
    show Real.log (halfLineCoord (halfLineMk _)) = _
    rw [halfLineCoord_mk_of_nonneg (Real.exp_pos _).le, Real.log_exp]) (Subsingleton.elim _ _)
  right_inv x := openHalfLine_ext (by
    show halfLineCoord (halfLineMk (Real.exp (Real.log _))) = _
    rw [Real.exp_log x.2, halfLineCoord_mk_of_nonneg (le_of_lt x.2)])
  contMDiff_toFun := contMDiff_of_subtype_val
    (contMDiff_halfLineMk_comp (Real.contDiff_exp.contMDiff.comp contMDiff_fst)
      fun p => (Real.exp_pos p.1).le)
    (Continuous.subtype_mk (continuous_halfLineMk.comp (Real.continuous_exp.comp continuous_fst))
      fun p : ℝ × EuclideanSpace ℝ (Fin 0) => show 0 < halfLineCoord (halfLineMk (Real.exp p.1))
        from (halfLineCoord_mk_of_nonneg (Real.exp_pos _).le).symm ▸ Real.exp_pos _)
  contMDiff_invFun := by
    refine ContMDiff.prodMk (fun x => ?_) contMDiff_const
    exact ((Real.contDiffAt_log.2 (ne_of_gt x.2)).contMDiffAt).comp x
      ((contMDiff_halfLineCoord.comp contMDiff_subtype_val) x)

/-- The coordinate of `twoSided (s, z)` is `exp s`. -/
theorem coord_twoSided (p : ℝ × EuclideanSpace ℝ (Fin 0)) :
    halfLineCoord (twoSided p : EuclideanHalfSpace 1) = Real.exp p.1 :=
  halfLineCoord_mk_of_nonneg (Real.exp_pos p.1).le

/-- At height zero the collar and its square give the end point. -/
theorem collar_zero (z : EuclideanSpace ℝ (Fin 0)) :
    collar (halfLineMk 0, z) = halfLineMk 0 ∧ squareCollar (halfLineMk 0, z) = halfLineMk 0 :=
  ⟨rfl, by simp [squareCollar, halfLineMap_mk _ le_rfl]⟩

/-- The map `u ↦ exp (-√u)` is not smooth at the end point. -/
theorem not_contMDiff_rootLeft : ¬ ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ rootLeft := by
  intro h
  have hg : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞
      fun u => -Real.log (halfLineCoord (rootLeft u : EuclideanHalfSpace 1)) := fun u => by
    have hlog : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => -Real.log t)
        (halfLineCoord (rootLeft u : EuclideanHalfSpace 1)) :=
      (Real.contDiffAt_log.2 (ne_of_gt (rootLeft u).2)).neg.contMDiffAt
    exact ContMDiffAt.comp (g := fun t : ℝ => -Real.log t) u hlog
        (((contMDiff_halfLineCoord.comp contMDiff_subtype_val).comp h) u)
  have hgd : DifferentiableWithinAt ℝ Real.sqrt (Ici 0) 0 := by
    have hline : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 1) ∞ halfLineMk (Ici 0) 0 := by
      rw [contMDiffWithinAt_iff_halfLineCoord_comp]
      exact contMDiffWithinAt_id.congr (fun t ht => halfLineCoord_mk_of_nonneg ht)
        (halfLineCoord_mk_of_nonneg le_rfl)
    have h1 := ((hg (halfLineMk 0)).comp_contMDiffWithinAt (0 : ℝ) hline).contDiffWithinAt
    have h2 := h1.differentiableWithinAt (by simp)
    refine h2.congr (fun t ht => ?_) ?_
    · simp only [Function.comp_apply, rootLeft, coord_lift, halfLineCoord_mk_of_nonneg ht,
        Real.log_exp, neg_neg]
    · simp only [Function.comp_apply, rootLeft, coord_lift,
        halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ)), Real.log_exp, neg_neg]
  have hsq : HasDerivWithinAt (fun t : ℝ => Real.sqrt t * Real.sqrt t)
      (derivWithin Real.sqrt (Ici 0) 0 * Real.sqrt 0 +
        Real.sqrt 0 * derivWithin Real.sqrt (Ici 0) 0) (Ici 0) 0 :=
    hgd.hasDerivWithinAt.mul hgd.hasDerivWithinAt
  have hid : HasDerivWithinAt (fun t : ℝ => Real.sqrt t * Real.sqrt t) 1 (Ici 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).congr (fun t ht => Real.mul_self_sqrt ht)
      (Real.mul_self_sqrt le_rfl)
  have := ((uniqueDiffOn_Ici (0 : ℝ)) 0 self_mem_Ici).eq_deriv _ hsq hid
  simp at this

end BordismB.HalfLineSeam
