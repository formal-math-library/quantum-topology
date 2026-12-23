/-
The map from the box around the band of a star chart back to the box model of an edge.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackScalar
import Canon.Bridge.Proofs.Clasper.Model.Edge

/-!
# From the star chart back to the box of an edge

On the first half the map inverts the map of an edge, except that the position along the arm runs
by `Clasper.ModelBridge.armRun`; the heights of the arm are those of the constituent at that end.
Near the middle the halves commute with the half turns, so the two halves make one map.

## Main results

* `Clasper.ModelBridge.edgeBack_bounds`, `injective_edgeBack`, `posDerivAt_edgeBack`
* `Clasper.ModelBridge.contDiff_edgeBack`
* `Clasper.ModelBridge.endRead_eq_iff`: the two ends see the same points under the flip.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (Constituent edgeTurn joinMap)
open Canon.ClaspModel (clamp clamp_props clamp_neg contDiff_clamp exists_hasDerivAt_clamp)

variable {x : ℝ}

/-! ### The heights of the arms -/

/-- The extension of the position of a leaf or disk-leaf to a bijection of the line. -/
def endUExt : ℝ → ℝ := mix 1 (8 / 5) squeezeExt fun a => 419 / 200 + a / 200

theorem contDiff_endUExt : ContDiff ℝ ∞ endUExt :=
  contDiff_mix contDiff_squeezeExt (contDiff_const.add (contDiff_id.div_const _))

theorem exists_hasDerivAt_endUExt (x : ℝ) : ∃ d, 0 < d ∧ HasDerivAt endUExt d x := by
  obtain ⟨d, hd, hq⟩ := exists_hasDerivAt_squeezeExt x
  refine exists_hasDerivAt_mix (by norm_num) hq hd
    (((hasDerivAt_id x).div_const 200).const_add _) (by norm_num) fun hx => ?_
  rw [squeezeExt_eq (abs_le.2 ⟨by linarith [hx.1], hx.2.le⟩)]
  linarith [(abs_lt.1 (abs_squeeze_lt x)).2, hx.1]

theorem endUExt_eq (h : -8 / 5 ≤ x) : endUExt x = endU x := by
  rcases le_or_gt x (8 / 5) with h' | h'
  · simp only [endUExt, endU, mix, squeezeExt_eq (abs_le.2 ⟨by linarith, h'⟩)]
  · rw [endU_eq_line h'.le, endUExt, mix_eq_right (by norm_num) h'.le]

theorem surjective_endUExt : Surjective endUExt := by
  refine contDiff_endUExt.continuous.surjective
    (Tendsto.congr' (f₁ := fun a => 419 / 200 + a / 200) ?_ ?_) ?_
  · filter_upwards [eventually_ge_atTop (8 / 5 : ℝ)] with x hx
    rw [endUExt, mix_eq_right (by norm_num) hx]
  · exact tendsto_const_nhds.add_atTop (tendsto_id.atTop_div_const (by norm_num))
  · refine Tendsto.congr' (f₁ := squeezeExt) ?_ ?_
    · filter_upwards [eventually_le_atBot (1 : ℝ)] with x hx
      rw [endUExt, mix_eq_left (by norm_num) hx]
    · exact tendsto_atBot_atBot_of_monotone
        (strictMono_of_exists_hasDerivAt exists_hasDerivAt_squeezeExt).monotone
        fun y => let ⟨a, ha⟩ := surjective_squeezeExt y; ⟨a, ha.le⟩

/-- The coordinate along a leaf or disk-leaf over the position `u`. -/
def endX : ℝ → ℝ := invFun endUExt

theorem endX_props : ContDiff ℝ ∞ endX ∧ (∀ x, endX (endUExt x) = x) ∧
    (∀ y, endUExt (endX y) = y) ∧ ∀ y, ∃ d, 0 < d ∧ HasDerivAt endX d y :=
  invFun_props contDiff_endUExt exists_hasDerivAt_endUExt surjective_endUExt

/-- The coordinate along the first arm of a node over the position `x`, in units of `reach`. -/
def nodeX : ℝ → ℝ := invFun nodeU

theorem nodeX_props : ContDiff ℝ ∞ nodeX ∧ (∀ x, nodeX (nodeU x) = x) ∧
    (∀ y, nodeU (nodeX y) = y) ∧ ∀ y, ∃ d, 0 < d ∧ HasDerivAt nodeX d y :=
  invFun_props contDiff_nodeU exists_hasDerivAt_nodeU surjective_nodeU

theorem nodeX_eq_self (h : x ≤ 213 / 200) : nodeX x = x := by
  conv_lhs => rw [← nodeU_eq_self h]
  exact nodeX_props.2.1 x

/-- Short of the far part of an arm the compression is undone outwards. -/
theorem le_nodeX (h : x ≤ 141 / 100) : x ≤ nodeX x := by
  by_contra hlt
  have := nodeU_le ((not_le.1 hlt).le.trans h)
  rw [nodeX_props.2.2.1] at this
  exact hlt this

/-- A hundred times the height of the middle of the arm of a constituent over the position `u`. -/
def armLift (k : Constituent) (u : ℝ) : ℝ :=
  if k = .node then nodeX (u / reach) else step 1 (8 / 5) (endX u) * (4 + 2 * endX u)

/-- The rise of the arm of a constituent across it. -/
def armSlope (k : Constituent) (u : ℝ) : ℝ :=
  if k = .node then 1 else step 1 (8 / 5) (endX u)

/-- A hundred times the height of the plane of the hairpin of an arm, over the position `u` along
it and `y` across it. -/
def armRise (k : Constituent) (u y : ℝ) : ℝ := armLift k u + 3 / 2 * armSlope k u * y

theorem contDiff_armLift (k : Constituent) : ContDiff ℝ ∞ (armLift k) := by
  unfold armLift
  split
  · exact nodeX_props.1.comp (contDiff_id.div_const _)
  · exact (contDiff_step.comp endX_props.1).mul
      (contDiff_const.add (contDiff_const.mul endX_props.1))

theorem contDiff_armSlope (k : Constituent) : ContDiff ℝ ∞ (armSlope k) := by
  unfold armSlope
  split
  · exact contDiff_const
  · exact contDiff_step.comp endX_props.1

theorem contDiff_armRise (k : Constituent) : ContDiff ℝ ∞ fun z : ℝ × ℝ => armRise k z.1 z.2 :=
  ((contDiff_armLift k).comp contDiff_fst).add
    ((contDiff_const.mul ((contDiff_armSlope k).comp contDiff_fst)).mul contDiff_snd)

/-! ### The first half -/

/-- The height with its shear undone, over `(u, v)`. -/
def solveHeight (k : Constituent) (u v h : ℝ) : ℝ :=
  (h - tilt (edgeX u) * (gain (edgeX u) (clamp (17 / 10) (9 / 5) v) -
      bend u (clamp (17 / 10) (9 / 5) v)) * clamp (17 / 10) (9 / 5) v -
    (1 - tilt (edgeX u)) * armRise k u (v / breadth) / 100) /
      gain (edgeX u) (clamp (17 / 10) (9 / 5) v) + tilt (edgeX u) * v

/-- The position along the edge and the coordinates before their scaling. -/
def halfSolve (k : Constituent) (q : V) : V :=
  !₂[edgeX (q 0), q 1, solveHeight k (q 0) (q 1) (q 2)]

/-- The two scalings undone. -/
def halfUnscale (p : V) : V :=
  !₂[p 0,
    ((1 + tilt (p 0)) * p 1 - tilt (p 0) * p 2 +
      (1 - tilt (p 0)) * breadth * (p 2 / circScale (-p 0))) / ownScale (p 0),
    p 2 / circScale (-p 0)]

/-- The coordinates of the box. -/
def halfSettle (p : V) : V := !₂[armRun (edgeU (p 0)) - 10, settle (p 1), settle (p 2)]

/-- The map back to the first half of the box of an edge, at an end of a constituent of kind
`k`. -/
def halfBack (k : Constituent) (q : V) : V := halfSettle (halfUnscale (halfSolve k q))

theorem halfBack_zero (k : Constituent) (q : V) : halfBack k q 0 = armRun (q 0) - 10 := by
  simp [halfBack, halfSettle, halfUnscale, halfSolve, edgeX_props.2.2.1]

theorem contDiff_halfSolve (k : Constituent) : ContDiff ℝ ∞ (halfSolve k) := by
  have hx : ContDiff ℝ ∞ fun q : V => edgeX (q 0) := edgeX_props.1.comp (contDiff_coord 0)
  have hl : ContDiff ℝ ∞ fun q : V => tilt (edgeX (q 0)) :=
    (contDiff_step : ContDiff ℝ ∞ tilt).comp hx
  have hc : ContDiff ℝ ∞ fun q : V => clamp (17 / 10) (9 / 5) (q 1) :=
    contDiff_clamp.comp (contDiff_coord 1)
  have hg : ContDiff ℝ ∞ fun q : V => gain (edgeX (q 0)) (clamp (17 / 10) (9 / 5) (q 1)) := by
    simpa only [Function.comp_def] using contDiff_gain.comp (hx.prodMk hc)
  have hb : ContDiff ℝ ∞ fun q : V => bend (q 0) (clamp (17 / 10) (9 / 5) (q 1)) := by
    simpa only [Function.comp_def] using contDiff_bend.comp ((contDiff_coord 0).prodMk hc)
  have hr : ContDiff ℝ ∞ fun q : V => armRise k (q 0) (q 1 / breadth) := by
    simpa only [Function.comp_def] using
      (contDiff_armRise k).comp ((contDiff_coord 0).prodMk ((contDiff_coord 1).div_const _))
  have hs : ContDiff ℝ ∞ fun q : V => solveHeight k (q 0) (q 1) (q 2) :=
    ((((contDiff_coord 2).sub ((hl.mul (hg.sub hb)).mul hc)).sub
      (((contDiff_const.sub hl).mul hr).div_const 100)).div hg fun q => (gain_pos _ _).ne').add
        (hl.mul (contDiff_coord 1))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact hx
  · exact contDiff_coord 1
  · exact hs

theorem contDiff_halfUnscale : ContDiff ℝ ∞ halfUnscale := by
  have hl : ContDiff ℝ ∞ fun p : V => tilt (p 0) :=
    (contDiff_step : ContDiff ℝ ∞ tilt).comp (contDiff_coord 0)
  have hz : ContDiff ℝ ∞ fun p : V => p 2 / circScale (-p 0) :=
    (contDiff_coord 2).div (contDiff_circScale.comp (contDiff_coord 0).neg)
      fun p => (circScale_pos _).ne'
  have ho : ContDiff ℝ ∞ fun p : V => ownScale (p 0) :=
    (contDiff_mix (contDiff_const.mul (contDiff_const.add contDiff_step)) contDiff_circScale :
      ContDiff ℝ ∞ ownScale).comp (contDiff_coord 0)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_coord 0
  · exact ((((contDiff_const.add hl).mul (contDiff_coord 1)).sub
      (hl.mul (contDiff_coord 2))).add (((contDiff_const.sub hl).mul contDiff_const).mul hz)).div
        ho fun p => (ownScale_pos _).ne'
  · exact hz

theorem contDiff_halfSettle : ContDiff ℝ ∞ halfSettle := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [halfSettle]
  · simpa using (contDiff_armRun.comp (contDiff_edgeU.comp (contDiff_coord 0))).sub contDiff_const
  · simpa [Function.comp_def] using contDiff_settle.comp (contDiff_coord 1)
  · simpa [Function.comp_def] using contDiff_settle.comp (contDiff_coord 2)

theorem contDiff_halfBack (k : Constituent) : ContDiff ℝ ∞ (halfBack k) :=
  contDiff_halfSettle.comp (contDiff_halfUnscale.comp (contDiff_halfSolve k))

theorem injective_halfBack (k : Constituent) : Injective (halfBack k) := by
  have h1 : Injective (halfSolve k) := by
    intro p q h
    have h0 := congrArg (fun r : V => r 0) h
    have h1 := congrArg (fun r : V => r 1) h
    have h2 := congrArg (fun r : V => r 2) h
    simp [halfSolve, solveHeight] at h0 h1 h2
    have e0 := strictMono_edgeX.injective h0
    rw [e0, h1, add_left_inj, div_left_inj' (gain_pos _ _).ne'] at h2
    ext i
    fin_cases i
    · exact e0
    · exact h1
    · exact sub_left_inj.1 (sub_left_inj.1 h2)
  have h2 : Injective halfUnscale := by
    intro p q h
    have h0 := congrArg (fun r : V => r 0) h
    have h1 := congrArg (fun r : V => r 1) h
    have h2 := congrArg (fun r : V => r 2) h
    simp [halfUnscale] at h0 h1 h2
    rw [h0] at h1 h2
    rw [div_left_inj' (circScale_pos _).ne'] at h2
    rw [h2, div_left_inj' (ownScale_pos _).ne', add_left_inj, sub_left_inj] at h1
    ext i
    fin_cases i
    · exact h0
    · exact mul_left_cancel₀ (by linarith [tilt_nonneg (q 0)]) h1
    · exact h2
  have h3 : Injective halfSettle := by
    intro p q h
    ext i
    have := congrArg (fun r : V => r i) h
    fin_cases i <;> simp [halfSettle] at this
    · exact strictMono_edgeU.injective (strictMono_armRun.injective this)
    all_goals exact strictMono_settle.injective this
  exact h3.comp (h2.comp h1)

theorem posDerivAt_halfBack (k : Constituent) (q : V) : PosDerivAt (halfBack k) q := by
  refine PosDerivAt.comp (g := halfSettle) ?_ (PosDerivAt.comp (g := halfUnscale) ?_ ?_)
  · generalize halfUnscale (halfSolve k q) = p
    refine .of_triangular (contDiff_halfSettle.differentiable (by simp) p) (Equiv.refl _)
      (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
    · fin_cases i <;> fin_cases j <;> simp [halfSettle] at hij ⊢
    · fin_cases i
      · obtain ⟨a, ha, had⟩ := exists_hasDerivAt_edgeU (p 0)
        obtain ⟨b, hb, hbd⟩ := exists_hasDerivAt_armRun (edgeU (p 0))
        refine ⟨b * a, mul_pos hb ha, ?_⟩
        have h := (HasDerivAt.comp_const_add (p 0) 0 (f := fun y => armRun (edgeU y))
          (by rw [add_zero]; exact HasDerivAt.comp (p 0) hbd had)).sub_const (10 : ℝ)
        simpa [halfSettle] using h
      all_goals
        first
          | (obtain ⟨d, hd, h⟩ := exists_hasDerivAt_settle (p 1)
             exact ⟨d, hd, by
               simpa [halfSettle] using HasDerivAt.comp_const_add (p 1) 0 (by simpa using h)⟩)
          | (obtain ⟨d, hd, h⟩ := exists_hasDerivAt_settle (p 2)
             exact ⟨d, hd, by
               simpa [halfSettle] using HasDerivAt.comp_const_add (p 2) 0 (by simpa using h)⟩)
  · generalize halfSolve k q = p
    refine .of_triangular (contDiff_halfUnscale.differentiable (by simp) p) (Equiv.swap 1 2)
      (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
    · fin_cases i <;> fin_cases j <;> simp [halfUnscale, Equiv.swap_apply_def] at hij ⊢
    · fin_cases i
      · exact ⟨1, one_pos, by simpa [halfUnscale] using (hasDerivAt_id (0 : ℝ)).const_add (p 0)⟩
      · refine ⟨(1 + tilt (p 0)) / ownScale (p 0),
          div_pos (by linarith [tilt_nonneg (p 0)]) (ownScale_pos _), ?_⟩
        simpa [halfUnscale] using (((((hasDerivAt_id (0 : ℝ)).const_add (p 1)).const_mul
          (1 + tilt (p 0))).sub_const (tilt (p 0) * p 2)).add_const
            ((1 - tilt (p 0)) * breadth * (p 2 / circScale (-p 0)))).div_const (ownScale (p 0))
      · refine ⟨1 / circScale (-p 0), div_pos one_pos (circScale_pos _), ?_⟩
        simpa [halfUnscale] using
          ((hasDerivAt_id (0 : ℝ)).const_add (p 2)).div_const (circScale (-p 0))
  · refine .of_triangular ((contDiff_halfSolve k).differentiable (by simp) q) (Equiv.refl _)
      (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
    · fin_cases i <;> fin_cases j <;> simp [halfSolve] at hij ⊢
    · fin_cases i
      · obtain ⟨d, hd, h⟩ := edgeX_props.2.2.2 (q 0)
        exact ⟨d, hd, by
          simpa [halfSolve] using HasDerivAt.comp_const_add (q 0) 0 (by simpa using h)⟩
      · exact ⟨1, one_pos, by simpa [halfSolve] using (hasDerivAt_id (0 : ℝ)).const_add (q 1)⟩
      · set x := edgeX (q 0)
        set c := clamp (17 / 10) (9 / 5) (q 1)
        refine ⟨1 / gain x c, div_pos one_pos (gain_pos _ _), ?_⟩
        simpa [halfSolve, solveHeight, x, c] using
            ((((hasDerivAt_id (0 : ℝ)).const_add (q 2)).sub_const
          (tilt x * (gain x c - bend (q 0) c) * c)).sub_const
            ((1 - tilt x) * armRise k (q 0) (q 1 / breadth) / 100)).div_const (gain x c)
              |>.add_const (tilt x * q 1)

theorem edgeX_flip {u : ℝ} (h : |u - 13 / 5| < 4 / 250) :
    |edgeX u| < 3 / 50 ∧ edgeX (26 / 5 - u) = -edgeX u := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have e : ∀ x : ℝ, -8 / 5 ≤ x → edgeX (13 / 5 + 4 * x / 15) = x := fun x hx => by
    rw [← edgeU_eq_middle hx, edgeX_props.2.1]
  have hu := e (15 / 4 * (u - 13 / 5)) (by linarith)
  have hv := e (-(15 / 4 * (u - 13 / 5))) (by linarith)
  rw [show 13 / 5 + 4 * (15 / 4 * (u - 13 / 5)) / 15 = u by ring] at hu
  rw [show 13 / 5 + 4 * -(15 / 4 * (u - 13 / 5)) / 15 = 26 / 5 - u by ring] at hv
  rw [hu, hv, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, rfl⟩

/-- Near the middle the first halves at the two ends commute with the half turns. -/
theorem halfBack_planeFlip (k k' : Constituent) (b : Bool) {q : V}
    (h : |q 0 - 13 / 5| < 4 / 250) :
    halfBack k (planeFlip b q) = boxFlip b (halfBack k' q) := by
  obtain ⟨hx, hf⟩ := edgeX_flip h
  rw [abs_lt] at hx
  have t1 : tilt (edgeX (q 0)) = 1 := tilt_eq_one (by linarith)
  have t2 : tilt (-edgeX (q 0)) = 1 := tilt_eq_one (by linarith)
  have o1 := ownScale_eq_circScale (x := edgeX (q 0)) (by linarith)
  have o2 := ownScale_eq_circScale (x := -edgeX (q 0)) (by linarith)
  obtain ⟨a, b'⟩ := abs_lt.1 h
  have hr : armRun (26 / 5 - q 0) - 10 = -(armRun (q 0) - 10) := by
    rw [armRun_eq_edgeX (by linarith), armRun_eq_edgeX (by linarith), hf]
    ring
  have hg : ∀ c, gain (-edgeX (q 0)) c = gain (edgeX (q 0)) c := fun c => by
    simp only [gain, t1, t2, edgeX_props.2.2.1]
    rw [show edgeU (-edgeX (q 0)) = 26 / 5 - q 0 by rw [← hf, edgeX_props.2.2.1]]
    ring_nf
  have g0 := (gain_pos (edgeX (q 0)) (clamp (17 / 10) (9 / 5) (q 1))).ne'
  have gg : gain (edgeX (q 0)) (clamp (17 / 10) (9 / 5) (q 1)) =
      (bend (q 0) (clamp (17 / 10) (9 / 5) (q 1)) +
        bend (26 / 5 - q 0) (clamp (17 / 10) (9 / 5) (q 1))) / 2 := by
    simp only [gain, t1, edgeX_props.2.2.1]
    ring
  have gn : gain (edgeX (q 0)) (-clamp (17 / 10) (9 / 5) (q 1)) =
      gain (edgeX (q 0)) (clamp (17 / 10) (9 / 5) (q 1)) := by
    simp only [gain, bend_neg]
  ext i
  fin_cases i
  · simp [halfBack_zero, boxFlip, planeFlip, hr]
  all_goals
    cases b <;>
      simp [halfBack, halfSettle, halfUnscale, halfSolve, solveHeight, boxFlip, planeFlip,
          twistSign,
        hf, t1, t2, o1, o2, hg, gn, bend_neg, clamp_neg, ← settle_neg] <;>
      refine congrArg settle ?_ <;>
      field_simp <;>
      rw [gg] <;>
      ring_nf

/-! ### The edge -/

/-- The map back to the box of an edge with twist `b` between constituents of kinds `k₀`, `k₁`. -/
def edgeBack (k₀ k₁ : Constituent) (b : Bool) (q : V) : V :=
  if q 0 ≤ 13 / 5 then halfBack k₀ q else boxFlip b (halfBack k₁ (planeFlip b q))

theorem edgeBack_eventuallyEq (k₀ k₁ : Constituent) (b : Bool) {q : V} :
    (q 0 < 13 / 5 + 4 / 250 → edgeBack k₀ k₁ b =ᶠ[𝓝 q] halfBack k₀) ∧
      (13 / 5 - 4 / 250 < q 0 →
        edgeBack k₀ k₁ b =ᶠ[𝓝 q] boxFlip b ∘ halfBack k₁ ∘ planeFlip b) := by
  have hc : Continuous fun r : V => r 0 := (contDiff_coord 0).continuous
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with r (hr : r 0 < _)
    by_cases h0 : r 0 ≤ 13 / 5
    · simp [edgeBack, h0]
    · have := halfBack_planeFlip k₁ k₀ b (q := r) (abs_lt.2 ⟨by linarith, by linarith⟩)
      simp [edgeBack, h0, this, boxFlip_boxFlip]
  · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with r (hr : _ < r 0)
    by_cases h0 : r 0 ≤ 13 / 5
    · have := halfBack_planeFlip k₁ k₀ b (q := r) (abs_lt.2 ⟨by linarith, by linarith⟩)
      simp [edgeBack, h0, this, boxFlip_boxFlip]
    · simp [edgeBack, h0]

theorem contDiff_edgeBack (k₀ k₁ : Constituent) (b : Bool) : ContDiff ℝ ∞ (edgeBack k₀ k₁ b) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  rcases lt_or_ge (q 0) (13 / 5 + 4 / 250) with h | h
  · exact (contDiff_halfBack k₀).contDiffAt.congr_of_eventuallyEq
      ((edgeBack_eventuallyEq k₀ k₁ b).1 h)
  · exact ((contDiff_boxFlip b).comp ((contDiff_halfBack k₁).comp
        (contDiff_planeFlip b))).contDiffAt
      |>.congr_of_eventuallyEq ((edgeBack_eventuallyEq k₀ k₁ b).2 (by linarith))

theorem posDerivAt_edgeBack (k₀ k₁ : Constituent) (b : Bool) (q : V) :
    PosDerivAt (edgeBack k₀ k₁ b) q := by
  rcases lt_or_ge (q 0) (13 / 5 + 4 / 250) with h | h
  · exact (posDerivAt_halfBack k₀ q).congr ((edgeBack_eventuallyEq k₀ k₁ b).1 h)
  · exact ((posDerivAt_boxFlip b _).comp
      ((posDerivAt_halfBack k₁ _).comp (posDerivAt_planeFlip b q))).congr
        ((edgeBack_eventuallyEq k₀ k₁ b).2 (by linarith))

theorem edgeBack_zero_nonpos_iff (k₀ k₁ : Constituent) (b : Bool) (q : V) :
    edgeBack k₀ k₁ b q 0 ≤ 0 ↔ q 0 ≤ 13 / 5 := by
  by_cases h : q 0 ≤ 13 / 5
  · simp [edgeBack, h, halfBack_zero, armRun_le_ten_iff]
  · have h' : planeFlip b q 0 < 13 / 5 := by simp [planeFlip]; linarith
    have := halfBack_zero k₁ (planeFlip b q)
    have hlt : armRun (planeFlip b q 0) < 10 := by
      refine lt_of_le_of_ne (armRun_le_ten_iff.2 h'.le) fun e => ?_
      have e' : armRun (13 / 5) = 10 := by
        rw [armRun_eq_edgeX (by norm_num), edgeX_center, add_zero]
      exact h'.ne (strictMono_armRun.injective (e.trans e'.symm))
    simp [edgeBack, h, boxFlip, this]
    linarith

theorem injective_edgeBack (k₀ k₁ : Constituent) (b : Bool) : Injective (edgeBack k₀ k₁ b) := by
  intro p q h
  by_cases hp : p 0 ≤ 13 / 5
  · have hq : q 0 ≤ 13 / 5 :=
      (edgeBack_zero_nonpos_iff k₀ k₁ b q).1 (h ▸ (edgeBack_zero_nonpos_iff k₀ k₁ b p).2 hp)
    simp only [edgeBack, hp, hq, if_true] at h
    exact injective_halfBack k₀ h
  · have hq : ¬ q 0 ≤ 13 / 5 := fun hq =>
      hp ((edgeBack_zero_nonpos_iff k₀ k₁ b p).1 (h ▸ (edgeBack_zero_nonpos_iff k₀ k₁ b q).2 hq))
    simp only [edgeBack, hp, hq, if_false] at h
    exact (LeftInverse.injective (planeFlip_planeFlip b))
      (injective_halfBack k₁ ((LeftInverse.injective (boxFlip_boxFlip b)) h))

theorem mem_edgeRegion_iff {p : V} : p ∈ Canon.Clasper.edgeRegion ↔
    |p 0| ≤ 6 ∧ |p 1| ≤ 2 ∧ |p 2| ≤ 2 := by
  simp only [Canon.Clasper.edgeRegion, mem_iUnion, abs_le]
  constructor
  · rintro ⟨b, q, ⟨⟨a, a'⟩, ⟨c, c'⟩, d, d'⟩, rfl⟩
    cases b <;> simp [edgeTurn] <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨a, a'⟩, ⟨c, c'⟩, d, d'⟩
    rcases le_total (p 0) 0 with h | h
    · refine ⟨false, !₂[-p 0, p 1, -p 2], ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      case refine_7 => ext i; fin_cases i <;> simp [edgeTurn]
      all_goals (simp; linarith)
    · refine ⟨true, !₂[p 0, p 2, -p 1], ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      case refine_7 => ext i; fin_cases i <;> simp [edgeTurn]
      all_goals (simp; linarith)

/-- Over the box around the band the map goes into the box of the edge, without its ends. -/
theorem edgeBack_bounds (k₀ k₁ : Constituent) (b : Bool) {q : V} (h : 17 / 10 < q 0)
    (h' : q 0 < 7 / 2) :
    |edgeBack k₀ k₁ b q 0| < 6 ∧ |edgeBack k₀ k₁ b q 1| < 2 ∧ |edgeBack k₀ k₁ b q 2| < 2 := by
  have key : ∀ (k : Constituent) (r : V), 17 / 10 < r 0 → r 0 ≤ 13 / 5 →
      |halfBack k r 0| < 6 ∧ |halfBack k r 1| < 2 ∧ |halfBack k r 2| < 2 := fun k r h1 h2 => by
    refine ⟨?_, by simpa [halfBack, halfSettle] using abs_settle_lt _,
      by simpa [halfBack, halfSettle] using abs_settle_lt _⟩
    rw [halfBack_zero, abs_lt]
    exact ⟨by linarith [four_lt_armRun_iff.2 h1], by linarith [armRun_le_ten_iff.2 h2]⟩
  by_cases h0 : q 0 ≤ 13 / 5
  · simpa [edgeBack, h0] using key k₀ q h h0
  · have := key k₁ (planeFlip b q) (by simp [planeFlip]; linarith) (by simp [planeFlip]; linarith)
    cases b <;> simpa [edgeBack, h0, boxFlip, twistSign, and_comm] using this

/-! ### The box around the band, read from either end -/

/-- The turn by `π` about the axis of an edge, or nothing, after the sense of the band at its
first end. -/
def sideTurn (s : Bool) (p : V) : V := !₂[p 0, twistSign s * p 1, twistSign s * p 2]

theorem sideTurn_sideTurn (s : Bool) (p : V) : sideTurn s (sideTurn s p) = p := by
  cases s <;> ext i <;> fin_cases i <;> simp [sideTurn, twistSign]

/-- The map back to the box of an edge from the box around the band at its end `β`, for an edge
between constituents of kinds `k₀`, `k₁` with the senses `s₀`, `s₁`. -/
def endRead (β : Bool) (k₀ k₁ : Constituent) (s₀ s₁ : Bool) (z : ℝ × ℂ) : V :=
  sideTurn s₀ (edgeBack k₀ k₁ (s₀ == s₁)
    (planeChart.symm (if β then stdFlip (s₀ == s₁) z else z)))

theorem contDiff_endRead (β : Bool) (k₀ k₁ : Constituent) (s₀ s₁ : Bool) :
    ContDiff ℝ ∞ (endRead β k₀ k₁ s₀ s₁) := by
  have hs : ContDiff ℝ ∞ (sideTurn s₀) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp only [sideTurn]
    · simpa using contDiff_coord 0
    · simpa using contDiff_const.mul (contDiff_coord 1)
    · simpa using contDiff_const.mul (contDiff_coord 2)
  have hf : ContDiff ℝ ∞ fun z : ℝ × ℂ =>
      planeChart.symm (if β then stdFlip (s₀ == s₁) z else z) := by
    cases β
    · exact planeChart.symm.contDiff
    · have e : stdFlip (s₀ == s₁) =
          planeChart ∘ planeFlip (s₀ == s₁) ∘ planeChart.symm := by
        funext z
        simp only [comp_apply, planeChart_planeFlip, ContinuousLinearEquiv.apply_symm_apply]
      simp only [if_true, e]
      exact planeChart.symm.contDiff.comp (planeChart.contDiff.comp
        ((contDiff_planeFlip (s₀ == s₁)).comp planeChart.symm.contDiff))
  exact hs.comp ((contDiff_edgeBack k₀ k₁ _).comp hf)

theorem injective_endRead (β : Bool) (k₀ k₁ : Constituent) (s₀ s₁ : Bool) :
    Injective (endRead β k₀ k₁ s₀ s₁) := by
  intro z z' h
  have := planeChart.symm.injective
    (injective_edgeBack _ _ _ ((LeftInverse.injective (sideTurn_sideTurn s₀)) h))
  cases β
  · simpa using this
  · simp only [if_true] at this
    have hinv : ∀ b, Injective (stdFlip b) := fun b a a' e => by
      have := congrArg planeChart.symm e
      rw [← planeChart.apply_symm_apply a, ← planeChart.apply_symm_apply a'] at this
      simp only [← planeChart_planeFlip, ContinuousLinearEquiv.symm_apply_apply] at this
      exact planeChart.symm.injective ((LeftInverse.injective (planeFlip_planeFlip b)) this)
    exact hinv _ this

/-- The two ends read the same point exactly at points that correspond under the flip. -/
theorem endRead_eq_iff (k₀ k₁ : Constituent) (s₀ s₁ : Bool) (z z' : ℝ × ℂ) :
    endRead false k₀ k₁ s₀ s₁ z = endRead true k₀ k₁ s₀ s₁ z' ↔
      z' = stdFlip (s₀ == s₁) z := by
  have h2 : ∀ b x, stdFlip b (stdFlip b x) = x := fun b x => by
    rw [← planeChart.apply_symm_apply x, ← planeChart_planeFlip, ← planeChart_planeFlip,
      planeFlip_planeFlip]
  have e : ∀ x, endRead true k₀ k₁ s₀ s₁ x =
      endRead false k₀ k₁ s₀ s₁ (stdFlip (s₀ == s₁) x) := fun x => rfl
  rw [e, (injective_endRead false k₀ k₁ s₀ s₁).eq_iff]
  constructor
  · rintro rfl
    rw [h2]
  · rintro rfl
    rw [h2]

/-- The box around the band goes into the box of the edge, without its ends. -/
theorem endRead_bounds (β : Bool) (k₀ k₁ : Constituent) (s₀ s₁ : Bool) {z : ℝ × ℂ}
    (h : z ∈ stdOverlap) :
    |endRead β k₀ k₁ s₀ s₁ z 0| < 6 ∧ |endRead β k₀ k₁ s₀ s₁ z 1| < 2 ∧
      |endRead β k₀ k₁ s₀ s₁ z 2| < 2 := by
  obtain ⟨-, h1, h2, -⟩ := h
  have key : ∀ r : V, 17 / 10 < r 0 → r 0 < 7 / 2 →
      |sideTurn s₀ (edgeBack k₀ k₁ (s₀ == s₁) r) 0| < 6 ∧
      |sideTurn s₀ (edgeBack k₀ k₁ (s₀ == s₁) r) 1| < 2 ∧
      |sideTurn s₀ (edgeBack k₀ k₁ (s₀ == s₁) r) 2| < 2 := fun r a a' => by
    have := edgeBack_bounds k₀ k₁ (s₀ == s₁) a a'
    cases s₀ <;> simpa [sideTurn, twistSign] using this
  refine key _ ?_ ?_ <;>
    (cases β <;> cases s₀ <;> cases s₁ <;> simp [planeChart, stdFlip] <;> linarith)

theorem endRead_mem (β : Bool) (k₀ k₁ : Constituent) (s₀ s₁ : Bool) {z : ℝ × ℂ}
    (h : z ∈ stdOverlap) : endRead β k₀ k₁ s₀ s₁ z ∈ Canon.Clasper.edgeRegion := by
  obtain ⟨a, b, c⟩ := endRead_bounds β k₀ k₁ s₀ s₁ h
  exact mem_edgeRegion_iff.2 ⟨a.le, b.le, c.le⟩

end Clasper.ModelBridge
