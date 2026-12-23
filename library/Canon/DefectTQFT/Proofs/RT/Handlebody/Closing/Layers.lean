/-
The pieces of the layers of the closing: a coupon in a window, sliding lanes, and canonical
vertical segments.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Lanes.LabelledLanes
import Canon.Lemmas.LatticeConjectures.Skein.Loop.UprightCoupon
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.EvalLaws.StandardCoupon
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The pieces of the layers

A coupon in a given window with straight ribbons above it, lanes which step out in depth while
they slide to new places, and the figure of a vertical ribbon, which depends only on the heights
of its ends.

## Main definitions

* `DefectTQFT.HandlebodyModel.windowCoupon`: the coupon in a window.
* `DefectTQFT.HandlebodyModel.stepLanes`: the lanes.

## Main results

* `DefectTQFT.HandlebodyModel.curveFigureOn_vertical`: vertical ribbons.
* `DefectTQFT.HandlebodyModel.layered_stepLanes`, `DefectTQFT.HandlebodyModel.hasLabels_of_sorted`:
  the lanes are layered and carry the labels of sorted rows.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open LatticeConjectures.Skein.LabelledLanes
open scoped ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.HandlebodyModel

section Coupon

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {B : Boundary V} (hB : B.IsCentred) (f : (Boundary.empty : Boundary V).evalObj ⟶ B.evalObj)
  {a w t h : ℝ} (hw : 0 < w) (hh : 0 < h) (ha : 0 < a) (haw : a + w < 1) (ht : 0 < t)
  (hth : t + h < 1) (hwin : ∀ b ∈ B.pts, b.1.2 ∈ Ioo a (a + w))

/-- One coupon coloured by `f` on the rectangle with second coordinates in `[a, a + w]` and
heights in `[t, t + h]` of the plane of the centres, with straight ribbons up to the points. -/
def windowCoupon : Diagram Boundary.empty B where
  graph := crownGraph fun j => (B.pointList.get j).2.2.2
  colouring :=
    { ribbon := fun j => (B.pointList.get j).2.2.1
      coupon := fun c => eqToHom (Boundary.evalObj_empty (C := V)).symm ≫ f ≫
        eqToHom (B.crownGraph_baseColour_true c).symm }
  strand := fun j => vsegment (1 / 2, (B.pointList.get j).1.2) (t + h) 1
  framing := fun _ _ => (1, 0, 0)
  plaque := fun _ => flatPlaque (1 / 2, a, t) w h
  boundary_covered top b hb := by
    cases top
    · exact absurd hb (Set.notMem_empty b)
    · obtain ⟨j, hj⟩ := List.get_of_mem (B.mem_pointList.2 (show b ∈ B.pts from hb))
      refine ⟨(j, true), (crownGraph_isFree_iff _ _).2 rfl, ?_⟩
      show vsegment (1 / 2, (B.pointList.get j).1.2) (t + h) 1 (level true) = _
      rw [vsegment_level, hj, ← (hB b hb).1]
      rfl
  plaque_upward _ q _ := by
    rw [fderiv_flatPlaque]
    simpa using hh
  strand_contDiff _ := contDiff_vsegment _ _ _
  framing_contDiff _ := contDiff_const
  plaque_contDiff _ := contDiff_flatPlaque _ _ _
  framing_independent j s _ := by
    show LinearIndependent ℝ ![deriv (vsegment (1 / 2, (B.pointList.get j).1.2) (t + h) 1) s, _]
    rw [deriv_vsegment]
    exact linearIndependent_vertical (v := (1, 0)) (by simp) (sub_pos.2 hth).ne'
  plaque_immersion _ q _ := fderiv_flatPlaque_injective _ hw.ne' hh.ne' q
  annular_periodic _ hr := absurd hr (by simp [crownGraph])
  strand_injective j j' s s' _ _ he := by
    obtain rfl := hB.get_pointList_injective (congrArg (fun z => z.2.1) he :)
    exact ⟨rfl, Or.inl (vsegment_injective _ hth.ne he)⟩
  plaque_injective c c' q q' _ _ he :=
    ⟨Subsingleton.elim (α := Fin 1) c c', flatPlaque_injective _ hw.ne' hh.ne' he⟩
  strand_plaque j c s q hs hq he := by
    have h3 : t + h + (1 - (t + h)) * s = t + h * q.2 := congrArg (fun z => z.2.2) he
    have h1 : 0 ≤ (1 - (t + h)) * s := mul_nonneg (by linarith) hs.1
    have h2 : 0 ≤ h * (1 - q.2) := mul_nonneg hh.le (sub_nonneg.2 hq.2.2)
    refine ⟨false, true, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩, ?_, ?_⟩
    · simp only [level, Bool.false_eq_true, if_false]
      nlinarith
    · simp only [level, if_true]
      nlinarith
  legs_attached c top := by
    cases top
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
    · refine ⟨(List.finRange B.pointList.length).map fun j =>
        ((B.pointList.get j).1.2 - a) / w, ?_, ?_, ?_⟩
      · rw [List.sortedLT_iff_pairwise]
        exact List.Pairwise.map _ (fun i j hij => div_lt_div_of_pos_right
          (by linarith [hB.get_pointList_lt hij]) hw) (List.pairwise_lt_finRange _)
      · intro x hx
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        obtain ⟨h1, h2⟩ := hwin _ (B.get_pointList_mem j)
        exact ⟨div_pos (by linarith) hw, (div_lt_one hw).2 (by linarith)⟩
      · show List.Forall₂ (fun (b : Fin B.pointList.length × Bool) (x : ℝ) =>
            IsLegAt (vsegment (1 / 2, (B.pointList.get b.1).1.2) (t + h) 1)
              (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (flatPlaque (1 / 2, a, t) w h) b.2 true x)
          ((List.finRange B.pointList.length).map fun j => (j, false)) _
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        intro j _
        refine isLegAt_vsegment_flatPlaque _ _ _ _ hw hh false true _ rfl ?_
          (by simp [level]) (by simp [outward]; linarith)
        show (B.pointList.get j).1.2 = a + w * (((B.pointList.get j).1.2 - a) / w)
        field_simp
        ring
  strand_mem_openCube j s hs hfree := by
    have hlt : s < 1 := lt_of_le_of_ne hs.2 (hfree true ((crownGraph_isFree_iff _ _).2 rfl))
    have hp := B.mem_openSquare _ (B.get_pointList_mem j)
    rw [(show (B.pointList.get j).1 = (1 / 2, (B.pointList.get j).1.2) from
      Prod.ext (hB _ (B.get_pointList_mem j)).1 rfl)] at hp
    refine ⟨hp, ?_, ?_⟩
    · show 0 < t + h + (1 - (t + h)) * s
      linarith [mul_nonneg (sub_pos.2 hth).le hs.1]
    · show t + h + (1 - (t + h)) * s < 1
      nlinarith [sub_pos.2 hth]
  plaque_mem_openCube c q hq := by
    refine flatPlaque_mem_openCube ?_ ?_ hq
    · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
      exact ⟨⟨⟨by norm_num, by norm_num⟩, ha, by linarith⟩, ht, by linarith⟩
    · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
      exact ⟨⟨⟨by norm_num, by norm_num⟩, by linarith, haw⟩, by linarith, hth⟩
  free_end := by
    rintro ⟨j, e⟩ hb
    obtain rfl : e = true := (crownGraph_isFree_iff _ _).1 hb
    have hj := B.get_pointList_mem j
    refine ⟨true, B.pointList.get j, hj, rfl, ?_, ?_, ?_, ?_⟩
    · show (B.pointList.get j).2.2.2 = ((true == (B.pointList.get j).2.2.2) == true)
      cases (B.pointList.get j).2.2.2 <;> rfl
    · show vsegment (1 / 2, (B.pointList.get j).1.2) (t + h) 1 (level true) = _
      rw [vsegment_level, (hB _ hj).1]
      rfl
    · show ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = _
      rw [(hB _ hj).2]
    · exact Filter.Eventually.of_forall fun s => ⟨(hB _ hj).1.symm, rfl, rfl⟩

/-- The value of the coupon in a window is its colour. -/
theorem presentedVal_windowCoupon [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V]
    {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ) :
    (windowCoupon hB f hw hh ha haw ht hth hwin).presentedVal hθ Boundary.isCentred_empty hB =
      f := by
  have key : ∀ {X Y X' Y' : V} (g : X ⟶ Y) (e : X' = X) (e' : Y = Y'),
      Arrow.mk (eqToHom e ≫ g ≫ eqToHom e') = Arrow.mk g := by
    rintro X Y _ _ g rfl rfl
    simp
  refine Arrow.mk_injective _ _ ((LatticeConjectures.Skein.arrow_presentedVal_of_uprightCoupon hθ
    hB _ (c := (0 : Fin 1)) (fun c => Subsingleton.elim (α := Fin 1) _ _)
    (fun r => List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩)
    (y := fun r => (B.pointList.get r).1.2) (h := fun _ s => t + h + (1 - (t + h)) * s)
    (ρ := fun x => a + w * x) (η := fun x => t + h * x)
    (fun r => fun s _ s' _ hs => by nlinarith [sub_pos.2 hth])
    (fun r s _ => rfl) (fun r s _ => rfl)
    (fun x _ y _ hxy => by nlinarith) (fun q _ => rfl)).trans ?_)
  exact key _ _ _

end Coupon

section Vertical

variable {C : Type u} [Category.{v} C]

/-- A ribbon which rises vertically, framed horizontally, has the figure of the straight segment
between its ends. -/
theorem curveFigureOn_vertical {h : ℝ → ℝ} (hh : Differentiable ℝ h) {a b : ℝ} (hab : a ≤ b)
    (hpos : ∀ s ∈ Icc a b, 0 < deriv h s) (p ν : ℝ × ℝ) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ s ∈ Icc a b, γ s = (p.1, p.2, h s) ∧ deriv γ s = (0, 0, deriv h s))
    (σ : ℝ) (X : C) :
    curveFigureOn (Icc a b) γ (fun _ => (ν.1, ν.2, 0)) σ X =
      curveFigureOn (Icc (h a) (h b)) (fun u => (p.1, p.2, u)) (fun _ => (ν.1, ν.2, 0)) σ X := by
  have hd : ∀ u : ℝ, deriv (fun u : ℝ => ((p.1, p.2, u) : ℝ × ℝ × ℝ)) u = (0, 0, 1) := fun u =>
    ((hasDerivAt_const u _).prodMk ((hasDerivAt_const u _).prodMk (hasDerivAt_id u))).deriv
  have hmono : MonotoneOn h (Icc a b) := (strictMonoOn_of_deriv_pos (convex_Icc a b)
    hh.continuous.continuousOn fun x hx => hpos x (interior_subset hx)).monotoneOn
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    refine ⟨h s, ⟨hmono (left_mem_Icc.2 hab) hs hs.1, hmono hs (right_mem_Icc.2 hab) hs.2⟩,
      x * deriv h s, mul_pos hx (hpos s hs), y, hy, e * deriv h s, ?_⟩
    rw [(hγ s hs).1, (hγ s hs).2, hd]
    simp [mul_comm, mul_left_comm]
  · rintro ⟨u, hu, x, hx, y, hy, e, rfl⟩
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hab hh.continuous.continuousOn hu
    have hp := hpos s hs
    refine ⟨s, hs, x / deriv h s, div_pos hx hp, y, hy, e / deriv h s, ?_⟩
    rw [(hγ s hs).1, (hγ s hs).2, hd]
    ext <;> simp <;> field_simp

end Vertical

section Lanes

/-- The step out in depth. -/
def stepOut (t : ℝ) : ℝ :=
  smoothStep (1 / 20) (3 / 10) t * (1 - smoothStep (23 / 25) (49 / 50) t)

/-- The progress of the slide. -/
def stepAlong (t : ℝ) : ℝ :=
  smoothStep (7 / 20) (9 / 10) t

theorem stepOut_mem (t : ℝ) : stepOut t ∈ Icc (0 : ℝ) 1 := by
  have h1 := smoothStep_nonneg (1 / 20) (3 / 10) t
  have h2 := smoothStep_le_one (1 / 20) (3 / 10) t
  have h3 := smoothStep_nonneg (23 / 25) (49 / 50) t
  have h4 := smoothStep_le_one (23 / 25) (49 / 50) t
  unfold stepOut
  constructor <;> nlinarith

/-- While the slide goes on the step out is complete. -/
theorem stepOut_eq_one {t : ℝ} (h : 3 / 10 ≤ t) (h' : t ≤ 23 / 25) : stepOut t = 1 := by
  rw [stepOut, smoothStep_of_ge (by norm_num) h, smoothStep_of_le (by norm_num) h']
  norm_num

/-- Outside the times of the step out the slide has not begun or is over. -/
theorem stepAlong_of_stepOut_ne_one {t : ℝ} (h : stepOut t ≠ 1) :
    t < 3 / 10 ∧ stepAlong t = 0 ∨ 23 / 25 < t ∧ stepAlong t = 1 := by
  rcases lt_or_ge t (3 / 10) with h1 | h1
  · exact Or.inl ⟨h1, smoothStep_of_le (by norm_num) (by linarith)⟩
  rcases le_or_gt t (23 / 25) with h2 | h2
  · exact absurd (stepOut_eq_one h1 h2) h
  · exact Or.inr ⟨h2, smoothStep_of_ge (by norm_num) (by linarith)⟩

variable {ι : Type w} (a b d : ι → ℝ)

/-- The place of a label at a time. -/
def stepPath (x : ι) (t : ℝ) : ℝ × ℝ :=
  (1 / 2 + stepOut t * d x, (1 - stepAlong t) * a x + stepAlong t * b x)

/-- The conditions under which stepping lanes are lanes: the ends are in the square, different
labels have different ends, and two labels of one depth do not move. -/
structure IsSteppable (l : List ι) : Prop where
  start_mem : ∀ x ∈ l, a x ∈ Ioo (0 : ℝ) 1
  end_mem : ∀ x ∈ l, b x ∈ Ioo (0 : ℝ) 1
  depth_mem : ∀ x ∈ l, d x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
  injOn_start : InjOn a {x | x ∈ l}
  injOn_end : InjOn b {x | x ∈ l}
  still : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → d x = d y → a x = b x ∧ a y = b y

variable {a b d} {l : List ι}

/-- Two labels at one place at one time are one label. -/
theorem IsSteppable.eq_of_snd (h : IsSteppable a b d l) {x y : ι} (hx : x ∈ l) (hy : y ∈ l)
    {t : ℝ} (he : (stepPath a b d x t).2 = (stepPath a b d y t).2) :
    x = y ∨ stepOut t = 1 ∧ d x ≠ d y := by
  by_contra hne
  push Not at hne
  simp only [stepPath] at he
  by_cases h1 : stepOut t = 1
  · obtain ⟨ex, ey⟩ := h.still x hx y hy hne.1 (hne.2 h1)
    rw [← ex, ← ey] at he
    exact hne.1 (h.injOn_start hx hy (by linarith))
  · rcases stepAlong_of_stepOut_ne_one h1 with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at he
    · exact hne.1 (h.injOn_start hx hy (by linarith))
    · exact hne.1 (h.injOn_end hx hy (by linarith))

/-- The lanes which step out, slide and step back, one for each label of a list. -/
def stepLanes (h : IsSteppable a b d l) (hnd : l.Nodup) : Lanes l.length where
  pos i := stepPath a b d (l.get i)
  contDiff_pos i := by
    have h1 := contDiff_smoothStep (1 / 20) (3 / 10)
    have h2 := contDiff_smoothStep (23 / 25) (49 / 50)
    have h3 := contDiff_smoothStep (7 / 20) (9 / 10)
    unfold stepPath stepOut stepAlong
    fun_prop
  pos_mem i t := by
    obtain ⟨h0, h1⟩ := stepOut_mem t
    obtain ⟨d0, d1⟩ := h.depth_mem _ (l.get_mem i)
    refine ⟨⟨?_, ?_⟩, MovingPoints.combo_mem_Ioo (h.start_mem _ (l.get_mem i))
      (h.end_mem _ (l.get_mem i)) (smoothStep_nonneg _ _ _) (smoothStep_le_one _ _ _)⟩ <;>
      simp only [stepPath] <;> nlinarith
  pos_injective i j t he := by
    rcases h.eq_of_snd (l.get_mem i) (l.get_mem j) (congrArg Prod.snd he) with e | ⟨e1, e2⟩
    · exact hnd.injective_get e
    · have := congrArg Prod.fst he
      simp only [stepPath, e1] at this
      exact absurd (by linarith) e2
  const_near := ⟨1 / 50, by norm_num, fun i t => ⟨fun ht => by
      simp only [stepPath, stepOut, stepAlong]
      rw [smoothStep_of_le (a := 1 / 20) (by norm_num) (by linarith),
        smoothStep_of_le (a := 1 / 20) (by norm_num) (by norm_num),
        smoothStep_of_le (a := 7 / 20) (by norm_num) (by linarith),
        smoothStep_of_le (a := 7 / 20) (by norm_num) (by norm_num)]
      simp,
    fun ht => by
      simp only [stepPath, stepOut, stepAlong]
      rw [smoothStep_of_ge (b := 49 / 50) (by norm_num) (by linarith),
        smoothStep_of_ge (b := 49 / 50) (by norm_num) (by norm_num),
        smoothStep_of_ge (b := 9 / 10) (by norm_num) (by linarith),
        smoothStep_of_ge (b := 9 / 10) (by norm_num) (by norm_num)]
      simp⟩⟩
  fst_zero i := by
    simp only [stepPath, stepOut]
    rw [smoothStep_of_le (a := 1 / 20) (by norm_num) (by norm_num)]
    simp
  fst_one i := by
    simp only [stepPath, stepOut]
    rw [smoothStep_of_ge (b := 49 / 50) (by norm_num) (by norm_num)]
    simp

theorem stepLanes_pos (h : IsSteppable a b d l) (hnd : l.Nodup) (i : Fin l.length) (t : ℝ) :
    (stepLanes h hnd).pos i t = stepPath a b d (l.get i) t :=
  rfl

theorem stepLanes_pos_zero (h : IsSteppable a b d l) (hnd : l.Nodup) (i : Fin l.length) :
    (stepLanes h hnd).pos i 0 = (1 / 2, a (l.get i)) := by
  rw [stepLanes_pos, stepPath, stepOut, stepAlong,
    smoothStep_of_le (a := 1 / 20) (by norm_num) (by norm_num),
    smoothStep_of_le (a := 7 / 20) (by norm_num) (by norm_num)]
  simp

theorem stepLanes_pos_one (h : IsSteppable a b d l) (hnd : l.Nodup) (i : Fin l.length) :
    (stepLanes h hnd).pos i 1 = (1 / 2, b (l.get i)) := by
  rw [stepLanes_pos, stepPath, stepOut, stepAlong,
    smoothStep_of_ge (b := 49 / 50) (by norm_num) (by norm_num),
    smoothStep_of_ge (b := 9 / 10) (by norm_num) (by norm_num)]
  simp

/-- Stepping lanes whose depths follow the ranks are layered. -/
theorem layered_stepLanes (h : IsSteppable a b d l) (hnd : l.Nodup) {rank : ι → ℝ}
    (hr : ∀ x ∈ l, ∀ y ∈ l, rank x < rank y → d x ≤ d y) :
    (stepLanes h hnd).Layered (rank ∘ l.get) := fun t i j he hij => by
  rcases h.eq_of_snd (l.get_mem i) (l.get_mem j) he with e | ⟨e1, e2⟩
  · simp only [Function.comp_apply, e, lt_self_iff_false] at hij
  · have := lt_of_le_of_ne (hr _ (l.get_mem i) _ (l.get_mem j) hij) e2
    simp only [stepLanes_pos, stepPath, e1]
    linarith

/-- Lanes labelled by a list carry at a time the labels of every row which is a permutation of
the list sorted by the places at that time. -/
theorem hasLabels_of_sorted {L : Lanes l.length} {t : ℝ} {W : FreeMonoidalCategory ι}
    {c : ι → ℝ} (hc : ∀ i, (L.pos i t).2 = c (l.get i)) (hperm : (labels W).Perm l)
    (hnd : l.Nodup) (hsort : (labels W).Pairwise fun x y => c x < c y) :
    HasLabels L l.get t W := by
  classical
  let e : Fin l.length ≃ Fin l.length :=
    (finCongr hperm.length_eq.symm).trans <|
      ((List.Nodup.getEquiv _ (hperm.nodup_iff.2 hnd)).trans
        ((Equiv.subtypeEquivRight fun x => hperm.mem_iff).trans
          (List.Nodup.getEquiv l hnd).symm))
  have hget : ∀ i, l.get (e i) = (labels W).get (finCongr hperm.length_eq.symm i) := fun i => by
    simp only [e, Equiv.trans_apply]
    exact congrArg Subtype.val ((List.Nodup.getEquiv l hnd).apply_symm_apply _)
  refine ⟨e, fun i j hij => ?_, ?_⟩
  · simp only [hc, hget]
    exact List.pairwise_iff_get.1 hsort _ _ hij
  · refine List.ext_get (by simp [hperm.length_eq]) fun i h₁ h₂ => ?_
    simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply]
    exact (hget _).trans rfl

end Lanes

end DefectTQFT.HandlebodyModel

end
