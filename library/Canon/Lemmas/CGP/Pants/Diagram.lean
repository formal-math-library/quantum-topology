/-
The drawing of the graph of the pants in the cube.
-/
import Canon.Lemmas.CGP.Pants.Tubes
import Canon.Lemmas.CGP.UnitBall.Diagram

/-!
# The drawing of the graph of the pants

The graph of the pants from `Ŝ_0 ⊔ Ŝ_0` to `Ŝ_0` is drawn in the cube with three ribbons
coloured by `V_0` and a coupon which no ribbon meets: a vertical ribbon over the point
`(1/8, 1/2)`, a cap which joins the points `(5/8, 1/2)` and `(3/8, 1/2)` of the bottom face,
a vertical ribbon over the point `(7/8, 1/2)`, and a square coloured by the identity of the
unit object.

## Main definitions and results

* `CGP.Pants.capArc`: the cap, the cup of the unit ball turned over.
* `CGP.Pants.diagram r`: the diagram.
* `CGP.Pants.support_diagram_inter_openCube`, `CGP.Pants.strandFigure_diagram_inter_openCube`,
  `CGP.Pants.couponFigure_diagram`: its points and its figure.
* `CGP.Pants.isMeridianDisc_zero`, `CGP.Pants.isMeridianDisc_one`,
  `CGP.Pants.isMeridianDisc_two`: a meridian disc of each ribbon.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set CategoryTheory MonoidalCategory QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP.Pants

open CGP.UnitBall

/-! ### The cap and the diagram -/

/-- The cap of the pants in the cube: the cup of the unit ball turned over, run from its end
over `(5/8, 1/2)` to its end over `(3/8, 1/2)`, both on the bottom face. -/
def capArc (s : ℝ) : ℝ × ℝ × ℝ :=
  capMap (UnitBall.arc s)

/-- The cap starts at the point `(5/8, 1/2, 0)` of the bottom face. -/
theorem capArc_zero : capArc 0 = (5 / 8, 1 / 2, 0) := by
  rw [capArc, arc_zero]
  simp only [capMap, Prod.mk.injEq]
  norm_num

/-- The cap ends at the point `(3/8, 1/2, 0)` of the bottom face. -/
theorem capArc_one : capArc 1 = (3 / 8, 1 / 2, 0) := by
  rw [capArc, arc_one]
  simp only [capMap, Prod.mk.injEq]
  norm_num

/-- Near its first end the cap is the vertical segment over `(5/8, 1/2, 0)`. -/
theorem capArc_of_le {s : ℝ} (hs : s ≤ 1 / 4) :
    capArc s = (5 / 8, 1 / 2, (1 - (1 - 2 * s) ^ 2) / 4) := by
  rw [capArc, arc_of_le hs]
  simp only [capMap, Prod.mk.injEq]
  exact ⟨by norm_num, by norm_num, by ring⟩

/-- Near its second end the cap is the vertical segment over `(3/8, 1/2, 0)`. -/
theorem capArc_of_ge {s : ℝ} (hs : 3 / 4 ≤ s) :
    capArc s = (3 / 8, 1 / 2, (1 - (1 - 2 * s) ^ 2) / 4) := by
  rw [capArc, arc_of_ge hs]
  simp only [capMap, Prod.mk.injEq]
  exact ⟨by norm_num, by norm_num, by ring⟩

/-- The cap is smooth. -/
theorem contDiff_capArc : ContDiff ℝ ∞ capArc := by
  have h : ContDiff ℝ ∞ capMap := by
    unfold capMap
    fun_prop
  exact h.comp contDiff_arc

/-- The velocity of the cap. -/
theorem deriv_capArc (s : ℝ) :
    deriv capArc s = (-(deriv UnitBall.arc s).1 / 2, (deriv UnitBall.arc s).2.1 / 2,
      -(deriv UnitBall.arc s).2.2 / 2) := by
  have h1 : HasDerivAt UnitBall.arc (deriv UnitBall.arc s) s :=
    (contDiff_arc.differentiable (by simp) s).hasDerivAt
  have h2 := ((hasFDerivAt_capMap (UnitBall.arc s)).comp_hasDerivAt s h1).deriv
  rw [capLin_apply] at h2
  exact h2

/-- The cap stays in the plane of second coordinate `1/2`, between the first coordinates `3/8`
and `5/8`, under the height `3/8`; it is above the bottom face between its ends. -/
theorem capArc_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    3 / 8 ≤ (capArc s).1 ∧ (capArc s).1 ≤ 5 / 8 ∧ (capArc s).2.1 = 1 / 2 ∧
      0 ≤ (capArc s).2.2 ∧ (capArc s).2.2 ≤ 3 / 8 ∧ (s ∈ Ioo (0 : ℝ) 1 → 0 < (capArc s).2.2) := by
  have hb := abs_le.1 (abs_bendSide_le_one (1 - 2 * s))
  have hc0 := bendCap_nonneg (1 - 2 * s)
  have hc1 := bendCap_le_one (1 - 2 * s)
  have hsq : (1 - 2 * s) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have hsq0 : 0 ≤ (1 - 2 * s) ^ 2 := sq_nonneg _
  have h1 : (capArc s).1 = 3 / 4 - (UnitBall.arc s).1 / 2 := rfl
  have h2 : (capArc s).2.1 = 1 / 4 + (UnitBall.arc s).2.1 / 2 := rfl
  have h3 : (capArc s).2.2 = (1 - (UnitBall.arc s).2.2) / 2 := rfl
  have a1 : (UnitBall.arc s).1 = 1 / 2 - 1 / 4 * bendSide (1 - 2 * s) := by rw [arc_apply]
  have a2 : (UnitBall.arc s).2.1 = 1 / 2 := by rw [arc_apply]
  have a3 : (UnitBall.arc s).2.2 =
      1 / 2 + (1 - 2 * s) ^ 2 / 2 - 1 / 4 * bendCap (1 - 2 * s) := by
    rw [arc_apply]
  rw [h1, h2, h3, a1, a2]
  refine ⟨by linarith [hb.1], by linarith [hb.2], by norm_num, ?_, ?_, fun hs' => ?_⟩
  · rw [a3]
    linarith
  · rw [a3]
    linarith
  · have h4 : (UnitBall.arc s).2.2 < 1 := (arc_mem_openCube hs').2.2
    linarith

/-- The cap does not meet itself. -/
theorem capArc_injOn : InjOn capArc (Icc 0 1) := by
  intro s hs s' hs' h
  have h' : capInv (capMap (UnitBall.arc s)) = capInv (capMap (UnitBall.arc s')) :=
    congrArg capInv h
  rw [capInv_capMap, capInv_capMap] at h'
  exact arc_injOn hs hs' h'

/-- The framing vector `(0, -1, 0)` is nowhere tangent to the cap. -/
theorem linearIndependent_deriv_capArc (s : ℝ) :
    LinearIndependent ℝ ![deriv capArc s, ((0, -1, 0) : ℝ × ℝ × ℝ)] := by
  obtain ⟨h1, h2⟩ := deriv_arc_spec s
  rw [deriv_capArc, LinearIndependent.pair_iff]
  intro a b hab
  have e1 : a * (-(deriv UnitBall.arc s).1 / 2) = 0 := by simpa using congrArg Prod.fst hab
  have e2 : a * ((deriv UnitBall.arc s).2.1 / 2) + b * -1 = 0 := by
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hab
  have e3 : a * (-(deriv UnitBall.arc s).2.2 / 2) = 0 := by
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hab
  have ha : a = 0 := by
    rcases h2 with h2 | h2
    · refine (mul_eq_zero.1 e1).resolve_right fun h => h2 ?_
      linarith
    · refine (mul_eq_zero.1 e3).resolve_right fun h => h2 ?_
      linarith
  refine ⟨ha, ?_⟩
  rw [ha, zero_mul, zero_add] at e2
  linarith

/-- Between its ends, the cap lies in the tube of the cap. -/
theorem capArc_mem_capNhd {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : capArc s ∈ capNhd :=
  ⟨UnitBall.arc s, arc_mem_tubeNhd hs, rfl⟩

/-- The three strands of the drawing of the pants: the vertical segment over `(1/8, 1/2)`, the
cap, and the vertical segment over `(7/8, 1/2)`. -/
def strand (ρ : Fin 3) (s : ℝ) : ℝ × ℝ × ℝ :=
  ![((1 / 8, 1 / 2, s) : ℝ × ℝ × ℝ), capArc s, ((7 / 8, 1 / 2, s) : ℝ × ℝ × ℝ)] ρ

/-- The square of the coupon of the drawing of the pants, above the cap. -/
def plaque (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (3 / 8 + q.1 / 4, 1 / 2, 5 / 8 + q.2 / 4)

/-- The ribbon graph of the pants from `Ŝ_0 ⊔ Ŝ_0` to `Ŝ_0`: three ribbons, the first two
directed from their first end to their last end and the third one from its last end to its
first end, and a coupon to which no ribbon is attached. -/
def pantsGraph : RibbonGraphB where
  ribbons := 3
  coupons := 1
  dir := ![true, true, false]
  annular := fun _ => false
  legs := fun _ _ => []
  legs_nodup := fun _ _ => List.nodup_nil
  legs_disjoint := fun _ _ _ _ _ => List.disjoint_nil_left _
  annular_not_leg := fun _ _ _ _ h => absurd h (by simp)

/-- Every end of a ribbon of the graph of the pants is free. -/
theorem pantsGraph_isFree (b : Fin pantsGraph.ribbons × Bool) : pantsGraph.IsFree b :=
  ⟨rfl, fun _ _ => List.not_mem_nil⟩

variable (r : ℕ) [NeZero r]

/-- The four points of the bottom face where the drawing of the pants ends, all coloured by
`V_0` and framed by the vector `(0, -1)`: `(1/8, 1/2)` and `(5/8, 1/2)`, directed upwards, and
`(3/8, 1/2)` and `(7/8, 1/2)`, directed downwards. -/
def bottomBoundary : Boundary (WeightModuleB r) where
  pts := {((1 / 8, 1 / 2), (0, -1), typicalModule r 0, true),
    ((3 / 8, 1 / 2), (0, -1), typicalModule r 0, false),
    ((5 / 8, 1 / 2), (0, -1), typicalModule r 0, true),
    ((7 / 8, 1 / 2), (0, -1), typicalModule r 0, false)}
  finite := toFinite _
  mem_openSquare := by
    rintro a (rfl | rfl | rfl | rfl) <;> simp only [openSquare, mem_prod, mem_Ioo] <;> norm_num
  framing_ne_zero := by
    rintro a (rfl | rfl | rfl | rfl) <;> simp
  position_injective := by
    rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) h <;>
      first
      | rfl
      | (simp only [Prod.mk.injEq] at h
         norm_num at h)

/-- The two points of the top face where the drawing of the pants ends, coloured by `V_0` and
framed by the vector `(0, -1)`: `(1/8, 1/2)`, directed upwards, and `(7/8, 1/2)`, directed
downwards. -/
def topBoundary : Boundary (WeightModuleB r) where
  pts := {((1 / 8, 1 / 2), (0, -1), typicalModule r 0, true),
    ((7 / 8, 1 / 2), (0, -1), typicalModule r 0, false)}
  finite := toFinite _
  mem_openSquare := by
    rintro a (rfl | rfl) <;> simp only [openSquare, mem_prod, mem_Ioo] <;> norm_num
  framing_ne_zero := by
    rintro a (rfl | rfl) <;> simp
  position_injective := by
    rintro a (rfl | rfl) b (rfl | rfl) h <;>
      first
      | rfl
      | (simp only [Prod.mk.injEq] at h
         norm_num at h)

/-- The velocity of the vertical segment over a point `(c, 1/2)` is the vector `(0, 0, 1)`. -/
theorem hasDerivAt_vstrand (c s : ℝ) :
    HasDerivAt (fun s : ℝ => ((c, 1 / 2, s) : ℝ × ℝ × ℝ)) (0, 0, 1) s :=
  (hasDerivAt_const s c).prodMk ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk (hasDerivAt_id s))

/-- The velocity of the first strand. -/
theorem deriv_strand_zero (s : ℝ) : deriv (strand 0) s = (0, 0, 1) :=
  (hasDerivAt_vstrand (1 / 8) s).deriv

/-- The velocity of the third strand. -/
theorem deriv_strand_two (s : ℝ) : deriv (strand 2) s = (0, 0, 1) :=
  (hasDerivAt_vstrand (7 / 8) s).deriv

/-- The strands are smooth. -/
theorem contDiff_strand (ρ : Fin 3) : ContDiff ℝ ∞ (strand ρ) := by
  fin_cases ρ
  · exact contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  · exact contDiff_capArc
  · exact contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)

/-- The framing vector `(0, -1, 0)` is nowhere tangent to the strands. -/
theorem linearIndependent_deriv_strand (ρ : Fin 3) (s : ℝ) :
    LinearIndependent ℝ ![deriv (strand ρ) s, ((0, -1, 0) : ℝ × ℝ × ℝ)] := by
  have hv : LinearIndependent ℝ ![((0, 0, 1) : ℝ × ℝ × ℝ), ((0, -1, 0) : ℝ × ℝ × ℝ)] :=
    linearIndependent_vertical (v := (0, -1)) (by simp) one_ne_zero
  fin_cases ρ
  · show LinearIndependent ℝ ![deriv (strand 0) s, ((0, -1, 0) : ℝ × ℝ × ℝ)]
    rw [deriv_strand_zero]
    exact hv
  · exact linearIndependent_deriv_capArc s
  · show LinearIndependent ℝ ![deriv (strand 2) s, ((0, -1, 0) : ℝ × ℝ × ℝ)]
    rw [deriv_strand_two]
    exact hv

/-- The first coordinate of a point of the strand `ρ` is within `1/8` of `(3 ρ + 1) / 8`. -/
theorem strand_fst {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ρ : Fin 3) :
    |(strand ρ s).1 - (3 * (ρ : ℝ) + 1) / 8| ≤ 1 / 8 := by
  obtain ⟨h1, h2, -⟩ := capArc_mem hs
  fin_cases ρ
  · show |(1 / 8 : ℝ) - (3 * ((0 : ℕ) : ℝ) + 1) / 8| ≤ 1 / 8
    norm_num
  · show |(capArc s).1 - (3 * ((1 : ℕ) : ℝ) + 1) / 8| ≤ 1 / 8
    rw [abs_le]
    constructor <;> norm_num <;> linarith
  · show |(7 / 8 : ℝ) - (3 * ((2 : ℕ) : ℝ) + 1) / 8| ≤ 1 / 8
    norm_num

/-- The three strands are pairwise disjoint, and none of them meets itself. -/
theorem strand_injOn {ρ ρ' : Fin 3} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : strand ρ s = strand ρ' s') : ρ = ρ' ∧ s = s' := by
  have h1 := abs_le.1 (strand_fst hs ρ)
  have h2 := abs_le.1 (strand_fst hs' ρ')
  rw [h] at h1
  have h3 : ρ = ρ' := by
    have h4 : ((ρ : ℕ) : ℝ) < (ρ' : ℕ) + 1 := by linarith [h1.1, h2.2]
    have h5 : ((ρ' : ℕ) : ℝ) < (ρ : ℕ) + 1 := by linarith [h1.2, h2.1]
    have h6 : (ρ : ℕ) < (ρ' : ℕ) + 1 := by exact_mod_cast h4
    have h7 : (ρ' : ℕ) < (ρ : ℕ) + 1 := by exact_mod_cast h5
    exact Fin.ext (by omega)
  subst h3
  refine ⟨rfl, ?_⟩
  fin_cases ρ
  · exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  · exact capArc_injOn hs hs' h
  · exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h

/-- The derivative of the square of the coupon. -/
theorem hasFDerivAt_plaque (q : ℝ × ℝ) :
    HasFDerivAt plaque (((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
  have h : plaque = fun q : ℝ × ℝ => (3 / 8 + 1 / 4 * q.1, (1 / 2 : ℝ), 5 / 8 + 1 / 4 * q.2) := by
    funext q
    simp only [plaque, Prod.mk.injEq]
    exact ⟨by ring, trivial, by ring⟩
  rw [h]
  exact ((hasFDerivAt_fst.const_mul (1 / 4 : ℝ)).const_add (3 / 8)).prodMk
    ((hasFDerivAt_const (1 / 2 : ℝ) q).prodMk
      ((hasFDerivAt_snd.const_mul (1 / 4 : ℝ)).const_add (5 / 8)))

/-- The values of the derivative of the square of the coupon. -/
theorem fderiv_plaque (q u : ℝ × ℝ) : fderiv ℝ plaque q u = (1 / 4 * u.1, 0, 1 / 4 * u.2) := by
  rw [(hasFDerivAt_plaque q).fderiv]
  simp

/-- The square of the coupon is smooth. -/
theorem contDiff_plaque : ContDiff ℝ ∞ plaque := by
  unfold plaque
  fun_prop

/-- The square of the coupon does not meet itself. -/
theorem injective_plaque : Function.Injective plaque := by
  intro q q' h
  have h1 : 3 / 8 + q.1 / 4 = 3 / 8 + q'.1 / 4 := congrArg Prod.fst h
  have h2 : 5 / 8 + q.2 / 4 = 5 / 8 + q'.2 / 4 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  exact Prod.ext (by linarith) (by linarith)

/-- The coupon lies in the open cube, between the first coordinates `3/8`, `5/8`, above `5/8`. -/
theorem plaque_mem {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    plaque q ∈ openCube ∧ 3 / 8 ≤ (plaque q).1 ∧ (plaque q).1 ≤ 5 / 8 ∧
      5 / 8 ≤ (plaque q).2.2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · show 0 < 3 / 8 + q.1 / 4
    linarith
  · show 3 / 8 + q.1 / 4 < 1
    linarith
  · show (0 : ℝ) < 1 / 2
    norm_num
  · show (1 / 2 : ℝ) < 1
    norm_num
  · show 0 < 5 / 8 + q.2 / 4
    linarith
  · show 5 / 8 + q.2 / 4 < 1
    linarith
  · show 3 / 8 ≤ 3 / 8 + q.1 / 4
    linarith
  · show 3 / 8 + q.1 / 4 ≤ 5 / 8
    linarith
  · show 5 / 8 ≤ 5 / 8 + q.2 / 4
    linarith

/-- No strand meets the square of the coupon. -/
theorem strand_ne_plaque {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (ρ : Fin 3) : strand ρ s ≠ plaque q := by
  obtain ⟨-, h1, h2, h3⟩ := plaque_mem hq
  obtain ⟨-, -, -, -, h4, -⟩ := capArc_mem hs
  intro h
  rw [← h] at h1 h2 h3
  fin_cases ρ
  · have h5 : (3 / 8 : ℝ) ≤ 1 / 8 := h1
    norm_num at h5
  · have h5 : 5 / 8 ≤ (capArc s).2.2 := h3
    linarith
  · have h5 : (7 / 8 : ℝ) ≤ 5 / 8 := h2
    norm_num at h5

/-- Between their ends, the strands lie in the open cube. -/
theorem strand_mem_openCube_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ρ : Fin 3) :
    strand ρ s ∈ openCube := by
  obtain ⟨h1, h2, h3, -, h4, h5⟩ := capArc_mem ⟨hs.1.le, hs.2.le⟩
  have hv : ∀ c : ℝ, 0 < c → c < 1 → ((c, 1 / 2, s) : ℝ × ℝ × ℝ) ∈ openCube := fun c h0 h1 =>
    ⟨⟨⟨h0, h1⟩, ⟨by norm_num, by norm_num⟩⟩, hs⟩
  fin_cases ρ
  · exact hv (1 / 8) (by norm_num) (by norm_num)
  · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨h5 hs, ?_⟩⟩
    · show 0 < (capArc s).1
      linarith
    · show (capArc s).1 < 1
      linarith
    · show 0 < (capArc s).2.1
      linarith
    · show (capArc s).2.1 < 1
      linarith
    · show (capArc s).2.2 < 1
      linarith
  · exact hv (7 / 8) (by norm_num) (by norm_num)

/-- The ribbon diagram of the pants from `Ŝ_0 ⊔ Ŝ_0` to `Ŝ_0`: three ribbons coloured by `V_0`
and framed by the vector `(0, -1, 0)` - a vertical ribbon over `(1/8, 1/2)` directed upwards,
the cap directed from `(5/8, 1/2)` to `(3/8, 1/2)`, and a vertical ribbon over `(7/8, 1/2)`
directed downwards - and a coupon coloured by the identity of the unit object. -/
def diagram : Diagram (bottomBoundary r) (topBoundary r) where
  graph := pantsGraph
  colouring := ⟨fun _ => typicalModule r 0, fun _ => 𝟙 (𝟙_ (WeightModuleB r))⟩
  strand := strand
  framing := fun _ _ => (0, -1, 0)
  plaque := fun _ => plaque
  boundary_covered := by
    intro top a ha
    cases top
    · rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨((0 : Fin 3), false), pantsGraph_isFree _, rfl⟩
      · exact ⟨((1 : Fin 3), true), pantsGraph_isFree _, capArc_one⟩
      · exact ⟨((1 : Fin 3), false), pantsGraph_isFree _, capArc_zero⟩
      · exact ⟨((2 : Fin 3), false), pantsGraph_isFree _, rfl⟩
    · rcases ha with rfl | rfl
      · exact ⟨((0 : Fin 3), true), pantsGraph_isFree _, rfl⟩
      · exact ⟨((2 : Fin 3), true), pantsGraph_isFree _, rfl⟩
  plaque_upward := by
    intro _ q _
    rw [fderiv_plaque]
    norm_num
  strand_contDiff := contDiff_strand
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun _ => contDiff_plaque
  framing_independent := fun ρ s _ => linearIndependent_deriv_strand ρ s
  plaque_immersion := by
    intro _ q _ u u' h
    rw [fderiv_plaque, fderiv_plaque] at h
    have h1 : 1 / 4 * u.1 = 1 / 4 * u'.1 := congrArg Prod.fst h
    have h2 : 1 / 4 * u.2 = 1 / 4 * u'.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    exact Prod.ext (by linarith) (by linarith)
  annular_periodic := by
    intro ρ hρ
    exact absurd hρ (by simp [pantsGraph])
  strand_injective := by
    intro ρ ρ' s s' hs hs' h
    obtain ⟨h1, h2⟩ := strand_injOn hs hs' h
    exact ⟨h1, Or.inl h2⟩
  plaque_injective := by
    intro c c' q q' _ _ h
    exact ⟨Subsingleton.elim (α := Fin 1) c c', injective_plaque h⟩
  strand_plaque := by
    intro ρ _ s q hs hq h
    exact absurd h (strand_ne_plaque hs hq ρ)
  legs_attached := by
    intro _ _
    exact ⟨[], by simp [List.sortedLT_iff_pairwise], fun x hx => absurd hx List.not_mem_nil,
      List.Forall₂.nil⟩
  strand_mem_openCube := by
    intro ρ s hs h
    have h0 : s ≠ 0 := h false (pantsGraph_isFree _)
    have h1 : s ≠ 1 := h true (pantsGraph_isFree _)
    exact strand_mem_openCube_of_mem_Ioo
      ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩ ρ
  plaque_mem_openCube := fun _ q hq => (plaque_mem hq).1
  free_end := by
    have h0 : Iio (1 / 4 : ℝ) ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    have h1 : Ioi (3 / 4 : ℝ) ∈ 𝓝[Icc 0 1] (1 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
    rintro ⟨ρ, e⟩ -
    fin_cases ρ <;> cases e
    · exact ⟨false, ((1 / 8, 1 / 2), (0, -1), typicalModule r 0, true), Or.inl rfl, rfl, rfl,
        rfl, rfl, Filter.Eventually.of_forall fun s => ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨true, ((1 / 8, 1 / 2), (0, -1), typicalModule r 0, true), Or.inl rfl, rfl, rfl,
        rfl, rfl, Filter.Eventually.of_forall fun s => ⟨rfl, rfl, rfl⟩⟩
    · refine ⟨false, ((5 / 8, 1 / 2), (0, -1), typicalModule r 0, true),
        Or.inr (Or.inr (Or.inl rfl)), rfl, rfl, capArc_zero, rfl, ?_⟩
      filter_upwards [h0] with s hs
      show (capArc s).1 = 5 / 8 ∧ (capArc s).2.1 = 1 / 2 ∧ _
      rw [capArc_of_le (le_of_lt hs)]
      exact ⟨rfl, rfl, rfl⟩
    · refine ⟨false, ((3 / 8, 1 / 2), (0, -1), typicalModule r 0, false),
        Or.inr (Or.inl rfl), rfl, rfl, capArc_one, rfl, ?_⟩
      filter_upwards [h1] with s hs
      show (capArc s).1 = 3 / 8 ∧ (capArc s).2.1 = 1 / 2 ∧ _
      rw [capArc_of_ge (le_of_lt hs)]
      exact ⟨rfl, rfl, rfl⟩
    · exact ⟨false, ((7 / 8, 1 / 2), (0, -1), typicalModule r 0, false),
        Or.inr (Or.inr (Or.inr rfl)), rfl, rfl, rfl, rfl,
        Filter.Eventually.of_forall fun s => ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨true, ((7 / 8, 1 / 2), (0, -1), typicalModule r 0, false), Or.inr rfl, rfl, rfl,
        rfl, rfl, Filter.Eventually.of_forall fun s => ⟨rfl, rfl, rfl⟩⟩

variable {r}

/-! ### The points and the figure of the diagram -/

/-- The points of the drawing: the points of the three strands and of the coupon. -/
theorem mem_support_diagram_iff {p : ℝ × ℝ × ℝ} :
    p ∈ (diagram r).support ↔
      (∃ s ∈ Icc (0 : ℝ) 1, ((1 / 8, 1 / 2, s) : ℝ × ℝ × ℝ) = p) ∨
        (∃ s ∈ Icc (0 : ℝ) 1, capArc s = p) ∨
        (∃ s ∈ Icc (0 : ℝ) 1, ((7 / 8, 1 / 2, s) : ℝ × ℝ × ℝ) = p) ∨
        ∃ q ∈ unitSquare, plaque q = p := by
  constructor
  · rintro (hp | hp)
    · obtain ⟨-, ⟨ρ, rfl⟩, s, hs, rfl⟩ := hp
      rcases ρ with ⟨_ | _ | _ | n, hρ⟩
      · exact Or.inl ⟨s, hs, rfl⟩
      · exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩))
      · exact absurd (show n + 1 + 1 + 1 < 3 from hρ) (by omega)
    · obtain ⟨-, ⟨c, rfl⟩, q, hq, rfl⟩ := hp
      exact Or.inr (Or.inr (Or.inr ⟨q, hq, rfl⟩))
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl (mem_iUnion.2 ⟨(0 : Fin 3), s, hs, rfl⟩)
    · exact Or.inl (mem_iUnion.2 ⟨(1 : Fin 3), s, hs, rfl⟩)
    · exact Or.inl (mem_iUnion.2 ⟨(2 : Fin 3), s, hs, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), q, hq, rfl⟩)

/-- A point over the open square lies in the open cube exactly when its height is in `(0, 1)`. -/
theorem vertical_mem_openCube_iff {x y s : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ((x, y, s) : ℝ × ℝ × ℝ) ∈ openCube ↔ s ∈ Ioo (0 : ℝ) 1 :=
  ⟨fun h => h.2, fun h => ⟨⟨hx, hy⟩, h⟩⟩

/-- A point of the cap lies in the open cube exactly when it is not an end of the cap. -/
theorem capArc_mem_openCube_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    capArc s ∈ openCube ↔ s ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := capArc_mem hs
  constructor
  · intro h
    have hpos : 0 < (capArc s).2.2 := h.2.1
    refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · rintro rfl
      rw [capArc_zero] at hpos
      exact lt_irrefl _ hpos
    · rintro rfl
      rw [capArc_one] at hpos
      exact lt_irrefl _ hpos
  · intro h
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩, h6 h, by linarith⟩
    · show 0 < (capArc s).2.1
      rw [h3]
      norm_num
    · show (capArc s).2.1 < 1
      rw [h3]
      norm_num

/-- The square of the coupon lies in the open cube. -/
theorem plaque_mem_openCube_of_mem {q : ℝ × ℝ} (hq : q ∈ unitSquare) : plaque q ∈ openCube := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩ <;> simp only [plaque] <;> linarith

/-- The part of the drawing in the open cube: the three strands without their ends, and the
coupon. -/
theorem support_diagram_inter_openCube :
    (diagram r).support ∩ openCube =
      (fun s : ℝ => ((1 / 8, 1 / 2, s) : ℝ × ℝ × ℝ)) '' Ioo 0 1 ∪ capArc '' Ioo 0 1 ∪
        (fun s : ℝ => ((7 / 8, 1 / 2, s) : ℝ × ℝ × ℝ)) '' Ioo 0 1 ∪ plaque '' unitSquare := by
  have hx1 : (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hx2 : (7 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hy : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  ext p
  constructor
  · rintro ⟨hp, hc⟩
    rcases mem_support_diagram_iff.1 hp with
      ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Or.inl (Or.inl (Or.inl ⟨s, (vertical_mem_openCube_iff hx1 hy).1 hc, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨s, (capArc_mem_openCube_iff hs).1 hc, rfl⟩))
    · exact Or.inl (Or.inr ⟨s, (vertical_mem_openCube_iff hx2 hy).1 hc, rfl⟩)
    · exact Or.inr ⟨q, hq, rfl⟩
  · rintro (((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨q, hq, rfl⟩)
    · exact ⟨mem_support_diagram_iff.2 (Or.inl ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩),
        (vertical_mem_openCube_iff hx1 hy).2 hs⟩
    · exact ⟨mem_support_diagram_iff.2 (Or.inr (Or.inl ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩)),
        (capArc_mem_openCube_iff ⟨hs.1.le, hs.2.le⟩).2 hs⟩
    · exact ⟨mem_support_diagram_iff.2 (Or.inr (Or.inr (Or.inl ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩))),
        (vertical_mem_openCube_iff hx2 hy).2 hs⟩
    · exact ⟨mem_support_diagram_iff.2 (Or.inr (Or.inr (Or.inr ⟨q, hq, rfl⟩))),
        plaque_mem_openCube_of_mem hq⟩

/-- The velocity of a vertical segment is the vector `(0, 0, 1)`. -/
theorem deriv_vertical (x y s : ℝ) :
    deriv (fun s : ℝ => ((x, y, s) : ℝ × ℝ × ℝ)) s = (0, 0, 1) :=
  ((hasDerivAt_const s x).prodMk ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))).deriv

/-- The points in the open cube of the figure of the drawing: the three ribbons along the open
strands, the third one directed downwards. -/
theorem strandFigure_diagram_inter_openCube :
    {z ∈ (diagram r).figure.1 | z.1 ∈ openCube} =
      {z | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (((1 / 8, 1 / 2, s) : ℝ × ℝ × ℝ), a • ((0, 0, 1) : ℝ × ℝ × ℝ),
          b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • ((0, 0, 1) : ℝ × ℝ × ℝ), typicalModule r 0)} ∪
      {z | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (capArc s, a • deriv capArc s,
          b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • deriv capArc s, typicalModule r 0)} ∪
      {z | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (((7 / 8, 1 / 2, s) : ℝ × ℝ × ℝ), a • ((0, 0, -1) : ℝ × ℝ × ℝ),
          b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • ((0, 0, -1) : ℝ × ℝ × ℝ),
          typicalModule r 0)} := by
  have hx1 : (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hx2 : (7 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hy : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have ho : ∀ a : ℝ, a * outward true = a := fun a => by simp [outward]
  have hn : ∀ a : ℝ, (a * outward false) • ((0, 0, 1) : ℝ × ℝ × ℝ) =
      a • ((0, 0, -1) : ℝ × ℝ × ℝ) := fun a => by simp [outward]
  have hc : ∀ c : ℝ, c • ((0, 0, 1) : ℝ × ℝ × ℝ) = (-c) • ((0, 0, -1) : ℝ × ℝ × ℝ) :=
    fun c => by simp
  ext z
  constructor
  · rintro ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hz⟩
    rcases ρ with ⟨_ | _ | _ | n, hρ⟩
    · refine Or.inl (Or.inl ⟨s, (vertical_mem_openCube_iff hx1 hy).1 hz, a, ha, b, hb, c, ?_⟩)
      change (((1 / 8, 1 / 2, s) : ℝ × ℝ × ℝ),
        (a * outward true) • deriv (fun s : ℝ => (((1 / 8 : ℝ), (1 / 2 : ℝ), s) : ℝ × ℝ × ℝ)) s,
        b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
          c • deriv (fun s : ℝ => (((1 / 8 : ℝ), (1 / 2 : ℝ), s) : ℝ × ℝ × ℝ)) s,
        typicalModule r 0) = _
      rw [deriv_vertical, ho]
    · refine Or.inl (Or.inr ⟨s, (capArc_mem_openCube_iff hs).1 hz, a, ha, b, hb, c, ?_⟩)
      change (capArc s, (a * outward true) • deriv capArc s,
        b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • deriv capArc s, typicalModule r 0) = _
      rw [ho]
    · refine Or.inr ⟨s, (vertical_mem_openCube_iff hx2 hy).1 hz, a, ha, b, hb, -c, ?_⟩
      change (((7 / 8, 1 / 2, s) : ℝ × ℝ × ℝ),
        (a * outward false) • deriv (fun s : ℝ => (((7 / 8 : ℝ), (1 / 2 : ℝ), s) : ℝ × ℝ × ℝ)) s,
        b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
          c • deriv (fun s : ℝ => (((7 / 8 : ℝ), (1 / 2 : ℝ), s) : ℝ × ℝ × ℝ)) s,
        typicalModule r 0) = _
      rw [deriv_vertical, hn, hc]
    · exact absurd (show n + 1 + 1 + 1 < 3 from hρ) (by omega)
  · rintro ((⟨s, hs, a, ha, b, hb, c, rfl⟩ | ⟨s, hs, a, ha, b, hb, c, rfl⟩) |
      ⟨s, hs, a, ha, b, hb, c, rfl⟩)
    · refine ⟨⟨(0 : Fin 3), s, ⟨hs.1.le, hs.2.le⟩, a, ha, b, hb, c, ?_⟩,
        (vertical_mem_openCube_iff hx1 hy).2 hs⟩
      change _ = (((1 / 8, 1 / 2, s) : ℝ × ℝ × ℝ),
        (a * outward true) • deriv (fun s : ℝ => (((1 / 8 : ℝ), (1 / 2 : ℝ), s) : ℝ × ℝ × ℝ)) s,
        b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
          c • deriv (fun s : ℝ => (((1 / 8 : ℝ), (1 / 2 : ℝ), s) : ℝ × ℝ × ℝ)) s,
        typicalModule r 0)
      rw [deriv_vertical, ho]
    · refine ⟨⟨(1 : Fin 3), s, ⟨hs.1.le, hs.2.le⟩, a, ha, b, hb, c, ?_⟩,
        (capArc_mem_openCube_iff ⟨hs.1.le, hs.2.le⟩).2 hs⟩
      change _ = (capArc s, (a * outward true) • deriv capArc s,
        b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • deriv capArc s, typicalModule r 0)
      rw [ho]
    · refine ⟨⟨(2 : Fin 3), s, ⟨hs.1.le, hs.2.le⟩, a, ha, b, hb, -c, ?_⟩,
        (vertical_mem_openCube_iff hx2 hy).2 hs⟩
      change _ = (((7 / 8, 1 / 2, s) : ℝ × ℝ × ℝ),
        (a * outward false) • deriv (fun s : ℝ => (((7 / 8 : ℝ), (1 / 2 : ℝ), s) : ℝ × ℝ × ℝ)) s,
        b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
          -c • deriv (fun s : ℝ => (((7 / 8 : ℝ), (1 / 2 : ℝ), s) : ℝ × ℝ × ℝ)) s,
        typicalModule r 0)
      rw [deriv_vertical, hn, hc (-c), neg_neg]

/-- The drawing of the pants has one coupon, coloured by the identity of the unit object. -/
theorem couponFigure_diagram :
    (diagram r).figure.2 =
      {(unitSquare.domRestrict plaque, Arrow.mk (𝟙 (𝟙_ (WeightModuleB r))))} := by
  ext w
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rfl
  · rintro rfl
    exact ⟨(0 : Fin 1), rfl⟩

/-- The points of a flat disc with directions along the first two axes, and its parameters. -/
theorem flatDisc_eq {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) (p : ℝ × ℝ × ℝ) (e : ℝ) :
    p + x • ((e, 0, 0) : ℝ × ℝ × ℝ) + y • ((0, -1 / 32, 0) : ℝ × ℝ × ℝ) =
        (p.1 + x * e, p.2.1 - y / 32, p.2.2) ∧ |x| ≤ 1 ∧ |y| ≤ 1 := by
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), abs_le.2 ⟨by nlinarith, by nlinarith⟩,
    abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  · simp
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_zero,
      add_zero]
    ring
  · simp

/-- The flat disc of radius `1/32` across the first strand at the height `1/2` is a meridian
disc of the first ribbon. -/
theorem isMeridianDisc_zero :
    (diagram r).IsMeridianDisc (0 : Fin 3) (1 / 8, 1 / 2, 1 / 2) (-1 / 32, 0, 0)
      (0, -1 / 32, 0) := by
  refine ⟨1 / 2, by constructor <;> norm_num, rfl, ?_, ?_⟩
  · intro x y hxy hmem
    obtain ⟨hpt, hx, hy⟩ := flatDisc_eq hxy (1 / 8, 1 / 2, 1 / 2) (-1 / 32)
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    rw [hpt] at hmem
    rcases mem_support_diagram_iff.1 hmem with
      ⟨s, hs, h⟩ | ⟨s, hs, h⟩ | ⟨s, hs, h⟩ | ⟨q, hq, h⟩
    · have h1 : (1 / 8 : ℝ) = 1 / 8 + x * (-1 / 32) := congrArg Prod.fst h
      have h2 : (1 / 2 : ℝ) = 1 / 2 - y / 32 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
      constructor <;> linarith
    · have h1 : (capArc s).1 = 1 / 8 + x * (-1 / 32) := congrArg Prod.fst h
      have h2 := (capArc_mem hs).1
      linarith
    · have h1 : (7 / 8 : ℝ) = 1 / 8 + x * (-1 / 32) := congrArg Prod.fst h
      linarith
    · have h1 : (3 / 8 + q.1 / 4 : ℝ) = 1 / 8 + x * (-1 / 32) := congrArg Prod.fst h
      have h2 : 0 ≤ q.1 := hq.1.1
      linarith
  · show 0 < det3 (-1 / 32, 0, 0) (0, -1 / 32, 0)
      (outward true • deriv (fun s : ℝ => (((1 / 8 : ℝ), (1 / 2 : ℝ), s) : ℝ × ℝ × ℝ)) (1 / 2))
    rw [deriv_vertical]
    norm_num [det3, outward]

/-- Between its two vertical parts the cap is above the height `3/16`. -/
theorem capArc_height_ge {s : ℝ} (h1 : 1 / 4 ≤ s) (h2 : s ≤ 3 / 4) :
    3 / 16 ≤ (capArc s).2.2 := by
  have h3 : (capArc s).2.2 =
      (1 - (1 / 2 + (1 - 2 * s) ^ 2 / 2 - 1 / 4 * bendCap (1 - 2 * s))) / 2 := by
    rw [capArc, UnitBall.arc_apply]
    rfl
  have h4 := bendCap_nonneg (1 - 2 * s)
  rw [h3]
  nlinarith

/-- The velocity of the cap at the parameter `1/8` is the vector `(0, 0, 3/4)`. -/
theorem deriv_capArc_eighth : deriv capArc (1 / 8) = (0, 0, 3 / 4) := by
  rw [deriv_capArc, UnitBall.deriv_arc_of_le (by norm_num)]
  ext <;> norm_num

/-- The flat disc of radius `1/32` across the cap at the height `7/64`, over `(5/8, 1/2)`, is
a meridian disc of the second ribbon. -/
theorem isMeridianDisc_one :
    (diagram r).IsMeridianDisc (1 : Fin 3) (5 / 8, 1 / 2, 7 / 64) (-1 / 32, 0, 0)
      (0, -1 / 32, 0) := by
  refine ⟨1 / 8, by constructor <;> norm_num, ?_, ?_, ?_⟩
  · show ((5 / 8, 1 / 2, 7 / 64) : ℝ × ℝ × ℝ) = capArc (1 / 8)
    rw [capArc_of_le (by norm_num)]
    norm_num
  · intro x y hxy hmem
    obtain ⟨hpt, hx, hy⟩ := flatDisc_eq hxy (5 / 8, 1 / 2, 7 / 64) (-1 / 32)
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    rw [hpt] at hmem
    rcases mem_support_diagram_iff.1 hmem with
      ⟨s, hs, h⟩ | ⟨s, hs, h⟩ | ⟨s, hs, h⟩ | ⟨q, hq, h⟩
    · have h1 : (1 / 8 : ℝ) = 5 / 8 + x * (-1 / 32) := congrArg Prod.fst h
      linarith
    · have h1 : (capArc s).1 = 5 / 8 + x * (-1 / 32) := congrArg Prod.fst h
      have h2 : (capArc s).2.1 = 1 / 2 - y / 32 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
      have h3 : (capArc s).2.2 = 7 / 64 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      have h4 := (capArc_mem hs).2.2.1
      have hy0 : y = 0 := by linarith
      rcases le_or_gt s (1 / 4) with hle | hgt
      · rw [capArc_of_le hle] at h1
        exact ⟨by linarith, hy0⟩
      · rcases le_or_gt (3 / 4) s with hge | hlt
        · rw [capArc_of_ge hge] at h1
          linarith
        · have h5 := capArc_height_ge hgt.le hlt.le
          linarith
    · have h1 : (7 / 8 : ℝ) = 5 / 8 + x * (-1 / 32) := congrArg Prod.fst h
      linarith
    · have h1 : (5 / 8 + q.2 / 4 : ℝ) = 7 / 64 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      have h2 : 0 ≤ q.2 := hq.2.1
      linarith
  · show 0 < det3 (-1 / 32, 0, 0) (0, -1 / 32, 0) (outward true • deriv capArc (1 / 8))
    rw [deriv_capArc_eighth]
    norm_num [det3, outward]

/-- The flat disc of radius `1/32` across the third strand at the height `1/2` is a meridian
disc of the third ribbon. -/
theorem isMeridianDisc_two :
    (diagram r).IsMeridianDisc (2 : Fin 3) (7 / 8, 1 / 2, 1 / 2) (1 / 32, 0, 0)
      (0, -1 / 32, 0) := by
  refine ⟨1 / 2, by constructor <;> norm_num, rfl, ?_, ?_⟩
  · intro x y hxy hmem
    obtain ⟨hpt, hx, hy⟩ := flatDisc_eq hxy (7 / 8, 1 / 2, 1 / 2) (1 / 32)
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    rw [hpt] at hmem
    rcases mem_support_diagram_iff.1 hmem with
      ⟨s, hs, h⟩ | ⟨s, hs, h⟩ | ⟨s, hs, h⟩ | ⟨q, hq, h⟩
    · have h1 : (1 / 8 : ℝ) = 7 / 8 + x * (1 / 32) := congrArg Prod.fst h
      linarith
    · have h1 : (capArc s).1 = 7 / 8 + x * (1 / 32) := congrArg Prod.fst h
      have h2 := (capArc_mem hs).2.1
      linarith
    · have h1 : (7 / 8 : ℝ) = 7 / 8 + x * (1 / 32) := congrArg Prod.fst h
      have h2 : (1 / 2 : ℝ) = 1 / 2 - y / 32 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
      constructor <;> linarith
    · have h1 : (3 / 8 + q.1 / 4 : ℝ) = 7 / 8 + x * (1 / 32) := congrArg Prod.fst h
      have h2 : q.1 ≤ 1 := hq.1.2
      linarith
  · show 0 < det3 (1 / 32, 0, 0) (0, -1 / 32, 0)
      (outward false • deriv (fun s : ℝ => (((7 / 8 : ℝ), (1 / 2 : ℝ), s) : ℝ × ℝ × ℝ)) (1 / 2))
    rw [deriv_vertical]
    norm_num [det3, outward]

end CGP.Pants
