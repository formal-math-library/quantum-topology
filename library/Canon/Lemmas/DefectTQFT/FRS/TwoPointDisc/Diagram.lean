/-
The two-point drawing in the cube.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Apart
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network
import Canon.RibbonDiagram.Figure

/-!
# The two-point drawing in the cube

The part of the two-point drawing on the disc with `|y| ≤ 11/40`, turned so that it is read from
`y = 11/40` downwards, is a diagram in the plane of the centres from one point to one point: the
first leg comes from the bottom, the second from the top.

## Main definitions

* `DefectTQFT.TwoPointDisc.discGraph`, `DefectTQFT.TwoPointDisc.discColouring`: the graph.
* `DefectTQFT.TwoPointDisc.cubePt`: the plane of the disc in the cube.
* `DefectTQFT.TwoPointDisc.discDiagram`: the diagram.

## Main results

* `DefectTQFT.TwoPointDisc.isUpright_discDiagram`: it is upright.
-/

open CategoryTheory MonoidalCategory Set Real Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.TwoPointDisc

/-- The legs of the coupons: a square has an arc and a leg on the upper side, an arc on the
lower. -/
def discLegs (c : Fin 2) (top : Bool) : List (Fin 4 × Bool) :=
  if top then [(![2, 3] c, false)] else [(![3, 2] c, true), (![0, 1] c, true)]

/-- The graph of the two-point drawing. -/
abbrev discGraph : RibbonGraphB where
  ribbons := 4
  coupons := 2
  dir _ := true
  annular _ := false
  legs := discLegs
  legs_nodup c top := by rcases fin_two_eq c with rfl | rfl <;> cases top <;> simp [discLegs]
  legs_disjoint c top c' top' hne := by
    rcases fin_two_eq c with rfl | rfl <;> rcases fin_two_eq c' with rfl | rfl <;> cases top <;>
      cases top' <;> simp [discLegs] at hne ⊢
  annular_not_leg _ _ _ _ h := absurd h Bool.false_ne_true

theorem isFree_discGraph (r : Fin 4) (e : Bool) :
    discGraph.IsFree (r, e) ↔ r < 2 ∧ e = false := by
  constructor
  · rintro ⟨-, h⟩
    have h00 := h (0 : Fin 2) false
    have h01 := h (0 : Fin 2) true
    have h10 := h (1 : Fin 2) false
    have h11 := h (1 : Fin 2) true
    rcases fin_four_eq r with rfl | rfl | rfl | rfl <;> cases e <;>
      simp [discLegs] at h00 h01 h10 h11 ⊢
  · rintro ⟨hr, rfl⟩
    refine ⟨rfl, fun c top => ?_⟩
    rcases fin_four_eq r with rfl | rfl | rfl | rfl <;> rcases fin_two_eq c with rfl | rfl <;>
      cases top <;> simp [discLegs] at hr ⊢

theorem level_of_legs {c : Fin 2} {top : Bool} {r : Fin 4} {e : Bool}
    (h : (r, e) ∈ discLegs c top) : e = !top := by
  cases top <;> simp [discLegs] at h ⊢ <;> aesop

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colours of the two-point drawing. -/
def discColouring (o : Fin 4 → C) (f : o 3 ⊗ o 0 ⟶ o 2) (g : o 2 ⊗ o 1 ⟶ o 3) :
    discGraph.Colouring C where
  ribbon := o
  coupon
    | (0 : Fin 2) => f
    | (1 : Fin 2) => g

/-- A point of the disc in the plane of the centres of the cube. -/
def cubePt (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, p.1 + 1 / 2, 1 / 2 - 20 / 11 * p.2)

/-- The linear part of `cubePt`. -/
def cubeLin : (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((-(20 / 11) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem cubeLin_apply (v : ℝ × ℝ) : cubeLin v = (0, v.1, -(20 / 11) * v.2) := rfl

theorem hasFDerivAt_cubePt (p : ℝ × ℝ) : HasFDerivAt cubePt cubeLin p := by
  have e : cubePt = fun p => cubeLin p + ((1 / 2, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) := by
    funext p
    simp [cubePt, cubeLin_apply, sub_eq_add_neg]
    ring
  rw [e]
  exact cubeLin.hasFDerivAt.add_const _

theorem contDiff_cubePt : ContDiff ℝ ∞ cubePt := by
  unfold cubePt
  fun_prop

theorem cubePt_injective : Function.Injective cubePt := fun p q h => by
  simp only [cubePt, Prod.mk.injEq] at h
  exact Prod.ext (by linarith [h.2.1]) (by linarith [h.2.2])

theorem cubePt_mem_openCube {p : ℝ × ℝ} (hx : |p.1| < 1 / 2) (hy : |p.2| < 11 / 40) :
    cubePt p ∈ openCube := by
  obtain ⟨x1, x2⟩ := abs_lt.1 hx
  obtain ⟨y1, y2⟩ := abs_lt.1 hy
  refine ⟨⟨⟨by norm_num [cubePt], by norm_num [cubePt]⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [cubePt] <;> linarith

theorem capParam_mem_Icc : capParam ∈ Icc (1 / 25 : ℝ) 1 :=
  ⟨capParam_mem.1.le, by linarith [capParam_mem.2]⟩

theorem sqrt_radiusSq_capParam : √(radiusSq capParam 1) = 11 / 40 := by
  rw [radiusSq_capParam, sqrt_sq (by norm_num)]

/-- The curves of the part `|y| ≤ 11/40` keep inside it. -/
theorem stroke_cap_bounds (i : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |(stroke capParam i s).1| < 1 / 2 ∧
      ((i = 0 ∨ i = 1) → s = 0 → (stroke capParam i s).1 = 0) ∧
      (¬ ((i = 0 ∨ i = 1) ∧ s = 0) → |(stroke capParam i s).2| < 11 / 40) := by
  have hc := capParam_mem
  have key : ∀ (δ t : ℝ), δ ∈ Icc 0 capParam →
      |(polarPt δ t).1| < 1 / 2 ∧ (δ < capParam → |(polarPt δ t).2| < 11 / 40) := by
    intro δ t hδ
    have hu := sin_sq_mem t
    have hR := radiusSq_pos_of_nonneg hδ.1 hu
    have h1 := mul_loopSq_le hu.1 hu.2
    have hl := loopSq_le hu.2
    have hl0 := loopSq_pos hu.2
    refine ⟨abs_lt_of_sq_lt_sq ?_ (by norm_num), fun h => abs_lt_of_sq_lt_sq ?_ (by norm_num)⟩
    · have : (polarPt δ t).1 ^ 2 = radiusSq δ (sin t ^ 2) * cos t ^ 2 := by
        show (√(radiusSq δ (sin t ^ 2)) * cos t) ^ 2 = _
        rw [mul_pow, sq_sqrt hR.le]
      rw [this]
      refine lt_of_le_of_lt (mul_le_of_le_one_right hR.le (cos_sq_le_one t)) ?_
      rw [radiusSq]
      nlinarith [hδ.2, hc.2]
    · have : (polarPt δ t).2 ^ 2 = radiusSq δ (sin t ^ 2) * sin t ^ 2 := by
        show (√(radiusSq δ (sin t ^ 2)) * sin t) ^ 2 = _
        rw [mul_pow, sq_sqrt hR.le]
      rw [this, ← radiusSq_capParam, radiusSq, radiusSq]
      have hl1 := loopSq_one_lt
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - δ by linarith [hδ.2, hc.2]),
        mul_nonneg hδ.1 (show 0 ≤ 1 - sin t ^ 2 by linarith [hu.2]),
        mul_pos (sub_pos.2 h) (show 0 < 1 - loopSq 1 by linarith)]
  have leg : ∀ b, |(legPt capParam b s).1| < 1 / 2 ∧
      (s = 0 → (legPt capParam b s).1 = 0) ∧
      (¬ s = 0 → |(legPt capParam b s).2| < 11 / 40) := by
    intro b
    obtain ⟨hδ, hδ'⟩ := legParam_attach_mem capParam_mem_Icc b hs
    obtain ⟨h1, h2⟩ := key _ (legAngle b (legParam capParam (attachParam (legSlope b)) s))
      ⟨hδ'.1.le, hδ.2⟩
    refine ⟨h1, fun h => by subst h; rw [legPt_zero hc.1.le], fun h => h2 ?_⟩
    exact (strictAnti_legParam (attachParam_mem b).1
      (by linarith [(attachParam_mem b).2, hc.1]) (hs.1.lt_of_ne' h)).trans_eq (legParam_zero _ _)
  have h0 : 0 < capParam := by linarith [hc.1]
  have arc : ∀ b, |(arcPt b s).1| < 1 / 2 ∧ |(arcPt b s).2| < 11 / 40 := fun b =>
    ⟨(key 0 _ ⟨le_rfl, h0.le⟩).1, (key 0 _ ⟨le_rfl, h0.le⟩).2 h0⟩
  rcases fin_four_eq i with rfl | rfl | rfl | rfl <;> simp only [stroke, Matrix.cons_val]
  · exact ⟨(leg true).1, fun _ => (leg true).2.1, fun h => (leg true).2.2 (by simpa using h)⟩
  · exact ⟨(leg false).1, fun _ => (leg false).2.1, fun h => (leg false).2.2 (by simpa using h)⟩
  · exact ⟨(arc true).1, fun h => by simp at h, fun _ => (arc true).2⟩
  · exact ⟨(arc false).1, fun h => by simp at h, fun _ => (arc false).2⟩

/-- Where a curve meets a square, it is a leg of it. -/
theorem stroke_squarePt_legs {L : ℝ} (hL : L ∈ Icc (1 / 25 : ℝ) 1) {r : Fin 4} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {c : Fin 2} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (h : stroke L r s = squarePt c q) :
    ∃ e top, (r, e) ∈ discLegs c top ∧ s = level e ∧ q.2 = level top := by
  rcases stroke_squarePt hL hs hq h with ⟨h1, h2, rfl⟩ | ⟨hr, h1, h2, rfl⟩
  · refine ⟨true, false, ?_, h1, h2⟩
    rcases fin_four_eq r with rfl | rfl | rfl | rfl <;> simp [discLegs, endSquare]
  · refine ⟨false, true, ?_, h1, h2⟩
    rcases fin_four_eq r with rfl | rfl | rfl | rfl <;> simp at hr <;>
      simp [discLegs, startSquare]

/-- The velocity at an attached end crosses the side outwards. -/
theorem exists_leg_velocity {L : ℝ} (hL : 1 / 500 ≤ L) {c : Fin 2} {top : Bool} {r : Fin 4}
    {e : Bool} (h : (r, e) ∈ discLegs c top) :
    ∃ a : ℝ, ∃ b > 0, -outward e • deriv (stroke L r) (level e) =
      a • ((1 / 100 : ℝ), (0 : ℝ)) + (b * outward top) • ((0 : ℝ), -(1 / 100 : ℝ)) := by
  obtain ⟨d0, d1, d23⟩ := deriv_stroke_snd_neg hL
  obtain rfl := level_of_legs h
  have hlt : (deriv (stroke L r) (level (!top))).2 < 0 := by
    rcases fin_two_eq c with rfl | rfl <;> cases top <;> simp [discLegs] at h
    · rcases h with rfl | rfl
      exacts [(d23 true).2, d0]
    · subst h
      exact (d23 false).1
    · rcases h with rfl | rfl
      exacts [(d23 true).1, d1]
    · subst h
      exact (d23 false).2
  refine ⟨100 * (-outward (!top) * (deriv (stroke L r) (level (!top))).1),
    -100 * (deriv (stroke L r) (level (!top))).2, by nlinarith, ?_⟩
  ext <;> cases top <;> simp [outward] <;> ring

variable (o : Fin 4 → C) (f : o 3 ⊗ o 0 ⟶ o 2) (g : o 2 ⊗ o 1 ⟶ o 3)

/-- **The two-point drawing in the cube.** -/
def discDiagram : Diagram (RibbonDiagramB.point (o 0, true))
    (RibbonDiagramB.point (o 1, false)) where
  graph := discGraph
  colouring := discColouring o f g
  strand r s := cubePt (stroke capParam r s)
  framing _ _ := (1, 0, 0)
  plaque c q := cubePt (squarePt c q)
  boundary_covered top a ha := by
    obtain ⟨a0, a1, -, -⟩ := stroke_zero capParam_mem_Icc.1
    cases top
    · obtain rfl : a = ((1 / 2, 1 / 2), (1, 0), o 0, true) := ha
      refine ⟨((0 : Fin 4), false), (isFree_discGraph _ _).2 ⟨by decide, rfl⟩, ?_⟩
      simp [level, a0, cubePt, sqrt_radiusSq_capParam]
      norm_num
    · obtain rfl : a = ((1 / 2, 1 / 2), (1, 0), o 1, false) := ha
      refine ⟨((1 : Fin 4), false), (isFree_discGraph _ _).2 ⟨by decide, rfl⟩, ?_⟩
      simp [level, a1, cubePt, sqrt_radiusSq_capParam]
      norm_num
  plaque_upward c q _ := by
    rw [show (fun q => cubePt (squarePt c q)) = cubePt ∘ squarePt c from rfl,
      ((hasFDerivAt_cubePt _).comp q
        ((contDiff_squarePt c).differentiable (by simp) q).hasFDerivAt).fderiv]
    simp [fderiv_squarePt, cubeLin_apply]
  strand_contDiff r := contDiff_cubePt.comp
    (contDiff_stroke (by linarith [capParam_mem.1]) r)
  framing_contDiff _ := contDiff_const
  plaque_contDiff c := contDiff_cubePt.comp (contDiff_squarePt c)
  framing_independent r s hs := by
    rw [show deriv (fun s => cubePt (stroke capParam r s)) s = _ from
      ((hasFDerivAt_cubePt _).comp_hasDerivAt s
        ((contDiff_stroke (by linarith [capParam_mem.1]) r).differentiable (by simp) s
          |>.hasDerivAt)).deriv, LinearIndependent.pair_iff]
    intro x y hxy
    simp [cubeLin_apply] at hxy
    refine ⟨by_contra fun hx => deriv_stroke_ne_zero capParam_mem_Icc r hs ?_, hxy.1⟩
    exact Prod.ext (hxy.2.1.resolve_left hx) (hxy.2.2.resolve_left hx)
  plaque_immersion c q _ := fun v w hvw => by
    rw [show (fun q => cubePt (squarePt c q)) = cubePt ∘ squarePt c from rfl,
      ((hasFDerivAt_cubePt _).comp q
        ((contDiff_squarePt c).differentiable (by simp) q).hasFDerivAt).fderiv] at hvw
    simp [fderiv_squarePt, cubeLin_apply] at hvw
    exact Prod.ext (by linarith [hvw.1]) (by linarith [hvw.2])
  annular_periodic r hr := absurd hr Bool.false_ne_true
  strand_injective r r' s s' hs hs' h := by
    obtain ⟨h1, h2⟩ := stroke_injective capParam_mem_Icc hs hs' (cubePt_injective h)
    exact ⟨h1, Or.inl h2⟩
  plaque_injective c c' q q' hq hq' h := squarePt_injective hq hq' (cubePt_injective h)
  strand_plaque r c s q hs hq h :=
    stroke_squarePt_legs capParam_mem_Icc hs hq (cubePt_injective h)
  legs_attached c top := by
    have key : ∀ (b : Fin 4 × Bool) (x : ℝ), b ∈ discLegs c top →
        stroke capParam b.1 (level b.2) = squarePt c (x, level top) →
        IsLegAt (fun s => cubePt (stroke capParam b.1 s)) (fun _ => (1, 0, 0))
          (fun q => cubePt (squarePt c q)) b.2 top x := by
      intro b x hb hx
      have hd : ∀ v, fderiv ℝ (fun q => cubePt (squarePt c q)) (x, level top) v =
          cubeLin (fderiv ℝ (squarePt c) (x, level top) v) := fun v => by
        rw [show (fun q => cubePt (squarePt c q)) = cubePt ∘ squarePt c from rfl,
          ((hasFDerivAt_cubePt _).comp (x, level top)
            ((contDiff_squarePt c).differentiable (by simp) _).hasFDerivAt).fderiv]
        rfl
      refine ⟨congrArg cubePt hx, ?_, ?_⟩
      · obtain ⟨a, β, hβ, hv⟩ := exists_leg_velocity (L := capParam)
          (by linarith [capParam_mem.1]) hb
        refine ⟨a, β, hβ, ?_⟩
        rw [show deriv (fun s => cubePt (stroke capParam b.1 s)) (level b.2) = _ from
          ((hasFDerivAt_cubePt _).comp_hasDerivAt (level b.2)
            ((contDiff_stroke (by linarith [capParam_mem.1]) b.1).differentiable (by simp) _
              |>.hasDerivAt)).deriv, hd, hd, fderiv_squarePt, fderiv_squarePt, ← map_smul, hv,
          map_add, map_smul, map_smul]
        norm_num
      · rw [hd, hd, fderiv_squarePt, fderiv_squarePt, cubeLin_apply, cubeLin_apply]
        norm_num [det3]
    obtain ⟨a0, a1, a2, a3⟩ := stroke_zero capParam_mem_Icc.1
    obtain ⟨b0, b1, b2, b3⟩ := stroke_one (L := capParam) (by linarith [capParam_mem.1])
    refine ⟨if top then [1 / 2] else [1 / 2, 3 / 4], ?_, ?_, ?_⟩
    · cases top <;> norm_num [List.sortedLT_iff_pairwise]
    · cases top <;> norm_num
    · rcases fin_two_eq c with rfl | rfl <;> cases top <;>
        simp only [discLegs, if_true, if_false, Bool.false_eq_true, Matrix.cons_val]
      · exact .cons (key (3, true) _ (by simp [discLegs]) b3)
          (.cons (key (0, true) _ (by simp [discLegs]) b0) .nil)
      · exact .cons (key (2, false) _ (by simp [discLegs]) a2) .nil
      · exact .cons (key (2, true) _ (by simp [discLegs]) b2)
          (.cons (key (1, true) _ (by simp [discLegs]) b1) .nil)
      · exact .cons (key (3, false) _ (by simp [discLegs]) a3) .nil
  strand_mem_openCube r s hs h := by
    obtain ⟨h1, -, h3⟩ := stroke_cap_bounds r hs
    refine cubePt_mem_openCube h1 (h3 fun hh => ?_)
    refine h false ((isFree_discGraph r false).2 ⟨?_, rfl⟩) hh.2
    rcases hh.1 with rfl | rfl <;> decide
  plaque_mem_openCube c q hq := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := squarePt_bounds (c := c) hq
    refine cubePt_mem_openCube (abs_lt.2 ⟨by linarith, by linarith⟩) ?_
    rcases fin_two_eq c with rfl | rfl <;> simp [squareHeight] at h3 h4 <;>
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  free_end := by
    rintro ⟨r, e⟩ hb
    obtain ⟨hr, rfl⟩ := (isFree_discGraph r e).1 hb
    obtain ⟨a0, a1, -, -⟩ := stroke_zero capParam_mem_Icc.1
    have hev : ∀ b, ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0, (legPt capParam b s).1 = 0 := fun b => by
      have h := (contDiff_legParam capParam (attachParam (legSlope b))).continuous.continuousAt
        (x := 0) |>.eventually (lt_mem_nhds (show 1 / 25 < legParam capParam
          (attachParam (legSlope b)) 0 by rw [legParam_zero]; exact capParam_mem.1))
      filter_upwards [mem_nhdsWithin_of_mem_nhds h] with s hs
      rw [legPt, legAngle_of_ge b hs.le]
      cases b <;> simp [polarPt, radial]
    rcases fin_four_eq r with rfl | rfl | rfl | rfl <;> simp at hr
    · refine ⟨false, _, rfl, rfl, by simp [RibbonGraphB.upward], ?_, ?_, ?_⟩
      · simp [level, a0, cubePt, sqrt_radiusSq_capParam]
        norm_num
      · simp
      · filter_upwards [hev true] with s hs
        simp [cubePt, stroke, hs]
    · refine ⟨true, _, rfl, rfl, by simp [RibbonGraphB.upward], ?_, ?_, ?_⟩
      · simp [level, a1, cubePt, sqrt_radiusSq_capParam]
        norm_num
      · simp
      · filter_upwards [hev false] with s hs
        simp [cubePt, stroke, hs]

/-- The drawing is upright. -/
theorem isUpright_discDiagram : FrobeniusNetwork.IsUprightDiagram (discDiagram o f g) where
  annular _ := rfl
  ends _ _ _ _ h := level_of_legs h
  inPlane _ _ _ := ⟨rfl, one_pos⟩
  upright c := by
    refine ⟨11 / 20 - 1 / 200, 11 / 20 + 1 / 200,
      1 / 2 - 20 / 11 * (squareHeight c + 1 / 200), 1 / 2 - 20 / 11 * (squareHeight c - 1 / 200),
      by norm_num, by linarith, fun q _ => ?_⟩
    show cubePt (squarePt c q) = _
    simp only [cubePt, squarePt, Prod.mk.injEq]
    exact ⟨trivial, by ring, by ring⟩
  legs_ne c := ⟨true, by simp [discDiagram, discLegs]⟩

end DefectTQFT.TwoPointDisc

end
