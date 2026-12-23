/-
The loops of the linking feet above a word.
-/
import Canon.DGGPR.StateSpace.Proofs.Bichrome.WordLayer

/-!
# The loops above a word

Above a word the linking feet slide to their starts, step round the holes and close up in pairs.
So they form loops, one for each hole, whose colours are free.

## Main definitions

* `FieldTheoryResults.DGGPR.loopSet`: **the loop of two linking feet** above a word.

## Main results

* `FieldTheoryResults.DGGPR.map_feet_eq_loops`: the linking feet above a word are the loops.
* `FieldTheoryResults.DGGPR.isConnected_loopSet`: a loop is connected and starts at the ends of the word.
* `FieldTheoryResults.DGGPR.loopSet_mem`: the loops are in the cube.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (layerMap HoleFoot Foot footPoint footColour holeRow linkRow
  endPlace startPlace cubePlace segFigure labels_linkRow_mem stepPath footDepth capCurve restLanes
  slideLanes linkArchesAlone)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-! ### Ribbons without colours -/

/-- The image of a set of places with directions and framings. -/
def moveSet (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  (fun z => (h z.1, fderiv ℝ h z.1 z.2.1, fderiv ℝ h z.1 z.2.2)) '' S

/-- The ribbon along a curve, framed across the plane of the centre line. -/
def ribbonSet (γ : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
    z = (γ s, (a * σ) • deriv γ s, b • (1, 0, 0) + e • deriv γ s)}

variable {C : Type u} [Category.{v} C]

/-- Ribbons of one colour. -/
def paint (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) (V : C) : Figure C :=
  ({z | (z.1, z.2.1, z.2.2.1) ∈ S ∧ z.2.2.2 = V}, ∅)

theorem curveFigure_eq_paint (γ : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (V : C) :
    curveFigure γ (fun _ => (1, 0, 0)) σ V = paint (ribbonSet γ σ) V := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
  · rintro ⟨⟨s, hs, a, ha, b, hb, e, h⟩, h'⟩
    refine ⟨s, hs, a, ha, b, hb, e, ?_⟩
    obtain ⟨z1, z2, z3, z4⟩ := z
    simp only [Prod.mk.injEq] at h
    simp only at h'
    rw [h.1, h.2.1, h.2.2, h']

theorem paint_map (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) (V : C)
    (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : (paint S V).map h = paint (moveSet h S) V := by
  refine Prod.ext (Set.ext fun z => ?_) (by simp [paint, Figure.map])
  constructor
  · rintro ⟨w, ⟨hw, rfl⟩, rfl⟩
    exact ⟨⟨_, hw, rfl⟩, rfl⟩
  · rintro ⟨⟨w, hw, e⟩, h'⟩
    obtain ⟨z1, z2, z3, z4⟩ := z
    simp only [Prod.mk.injEq] at e
    simp only at h'
    exact ⟨(w.1, w.2.1, w.2.2, V), ⟨hw, rfl⟩, by
      simp only
      rw [e.1, e.2.1, e.2.2, h']⟩

theorem paint_union (S T : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) (V : C) :
    paint (S ∪ T) V = paint S V ⊔ paint T V :=
  Prod.ext (Set.ext fun _ => or_and_right) (union_self ∅).symm

/-! ### The loops of the linking feet -/

variable (g : ℕ)

/-- The curve of a foot that steps aside while it slides. -/
def stepCurve (b : HoleFoot → ℝ) (x : HoleFoot) (s : ℝ) : ℝ × ℝ × ℝ :=
  ((stepPath (startPlace g) b (footDepth g) x s).1, (stepPath (startPlace g) b (footDepth g) x s).2,
    s)

/-- The ribbon of one linking foot from a word to the arch of its loop. -/
def footSet (x : HoleFoot) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  moveSet (layerMap 0 (1 / 4)) (moveSet (layerMap (3 / 4) (1 / 4)) (ribbonSet
    (slideCurve (cubePlace g (16 / 5 * footAbscissa g x - 5 / 2)) (startPlace g x))
      (outward (decide (x.1 = Foot.front))))) ∪
    (moveSet (layerMap (1 / 4) (1 / 8)) (ribbonSet (stepCurve g (startPlace g) x)
      (outward (decide (x.1 = Foot.front)))) ∪
    moveSet (layerMap (3 / 8) (1 / 16)) (ribbonSet (stepCurve g (endPlace g) x)
      (outward (decide (x.1 = Foot.front)))))

/-- **The loop of two linking feet** above a word. -/
def loopSet (j : ℕ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  moveSet (squeeze true) ((footSet g (Foot.back, j) ∪ footSet g (Foot.front, j)) ∪
    moveSet (layerMap (7 / 16) (1 / 16)) (ribbonSet (capCurve g .back j) (outward false)))

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The linking feet above a word are the loops. -/
theorem map_feet_eq_loops (X Y : ℕ → C) :
    (((wordFeet g (footColour X Y)).map (layerMap (3 / 4) (1 / 4))).map (layerMap 0 (1 / 4)) ⊔
        feetPart g X Y (linkSlide g X Y)).map (squeeze true) =
      ({z | ∃ j ≤ g, (z.1, z.2.1, z.2.2.1) ∈ loopSet g j ∧ z.2.2.2 = Y j}, ∅) := by
  have hc : ∀ x ∈ labels (linkRow (g + 1)), footColour X Y x =
      (Y x.2, decide (x.1 = Foot.front)) := by
    rintro ⟨k, j⟩ hx
    rcases (labels_linkRow_mem.1 hx).1 with rfl | rfl <;> rfl
  have harch : (linkArchesAlone X Y g).diagram.figure =
      ⨆ j : Fin (g + 1), curveFigure (capCurve g .back j)
        (fun _ => (1, 0, 0)) (outward false) (Y j) :=
    (DefectTQFT.HandlebodyModel.figure_capData X Y g (k := .back)
      (L := labels (linkRow (g + 1))) (l := []) _ _ _ _ _ _ _).trans (by simp [footColour])
  have hrest : (labelTracks (footColour X Y) (restLanes (g := g)
      (fun _ h => (labels_linkRow_mem.1 h).2) (DefectTQFT.HandlebodyModel.nodup_linkRow g))
      (labels (linkRow (g + 1))).get).figure = ⨆ x ∈ labels (linkRow (g + 1)),
        curveFigure (stepCurve g (startPlace g) x) (fun _ => (1, 0, 0))
          (outward (footColour X Y x).2) (footColour X Y x).1 :=
    DefectTQFT.HandlebodyModel.figure_stepLanes _ _ _
  have hslide : linkSlide g X Y = ⨆ x ∈ labels (linkRow (g + 1)),
        curveFigure (stepCurve g (endPlace g) x) (fun _ => (1, 0, 0))
          (outward (footColour X Y x).2) (footColour X Y x).1 :=
    DefectTQFT.HandlebodyModel.figure_stepLanes _ _ _
  have hfoot : ∀ (γ : HoleFoot → ℝ → ℝ × ℝ × ℝ) (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      (⨆ x ∈ labels (linkRow (g + 1)), curveFigure (γ x) (fun _ => (1, 0, 0))
        (outward (footColour X Y x).2) (footColour X Y x).1).map h =
      ⨆ x ∈ labels (linkRow (g + 1)), paint (moveSet h (ribbonSet (γ x)
        (outward (decide (x.1 = Foot.front))))) (Y x.2) := fun γ h => by
    rw [DefectTQFT.HandlebodyModel.map_iSup_mem]
    exact iSup_congr fun x => iSup_congr fun hx => by rw [hc x hx, curveFigure_eq_paint, paint_map]
  have hall : ((wordFeet g (footColour X Y)).map (layerMap (3 / 4) (1 / 4))).map
        (layerMap 0 (1 / 4)) ⊔ feetPart g X Y (linkSlide g X Y) =
      (⨆ x ∈ labels (linkRow (g + 1)), paint (footSet g x) (Y x.2)) ⊔
        ⨆ j : Fin (g + 1), paint (moveSet (layerMap (7 / 16) (1 / 16))
          (ribbonSet (capCurve g .back j) (outward false))) (Y j) := by
    rw [feetPart, hrest, hslide, harch, wordFeet, slideFigure, hfoot, hfoot, hfoot,
      DefectTQFT.HandlebodyModel.map_iSup_mem, Figure.map_iSup]
    simp only [curveFigure_eq_paint, paint_map, footSet, paint_union, iSup_sup_eq, sup_assoc]
  rw [hall, Figure.map_sup, DefectTQFT.HandlebodyModel.map_iSup_mem, Figure.map_iSup]
  simp only [paint_map]
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · simp only [Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union, mem_union, mem_iUnion]
    have hloop : ∀ j w, w ∈ loopSet g j ↔ w ∈ moveSet (squeeze true) (footSet g (Foot.back, j)) ∨
        w ∈ moveSet (squeeze true) (footSet g (Foot.front, j)) ∨
        w ∈ moveSet (squeeze true) (moveSet (layerMap (7 / 16) (1 / 16))
          (ribbonSet (capCurve g .back j) (outward false))) := fun j w => by
      simp only [loopSet, moveSet, image_union, mem_union, or_assoc]
    constructor
    · rintro (⟨⟨k, j⟩, hx, hz, e⟩ | ⟨j, hz, e⟩)
      · obtain ⟨hk, hj⟩ := labels_linkRow_mem.1 hx
        refine ⟨j, Nat.lt_succ_iff.1 hj, (hloop j _).2 ?_, e⟩
        rcases hk with h | h <;> simp only at h <;> subst h
        · exact Or.inl hz
        · exact Or.inr (Or.inl hz)
      · exact ⟨j, Nat.lt_succ_iff.1 j.2, (hloop j _).2 (Or.inr (Or.inr hz)), e⟩
    · rintro ⟨j, hj, hz, e⟩
      have hj' := Nat.lt_succ_iff.2 hj
      rcases (hloop j _).1 hz with h | h | h
      · exact Or.inl ⟨(Foot.back, j), labels_linkRow_mem.2 ⟨Or.inl rfl, hj'⟩, h, e⟩
      · exact Or.inl ⟨(Foot.front, j), labels_linkRow_mem.2 ⟨Or.inr rfl, hj'⟩, h, e⟩
      · exact Or.inr ⟨⟨j, hj'⟩, h, e⟩
  · simp [Prod.snd_iSup, paint]

/-! ### The places of the loops -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

theorem fst_moveSet (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
    Prod.fst '' moveSet h S = h '' (Prod.fst '' S) := by
  simp only [moveSet, image_image]

theorem fst_ribbonSet (γ : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) : Prod.fst '' ribbonSet γ σ = γ '' Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨_, ⟨s, hs, a, -, b, -, e, rfl⟩, rfl⟩
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The points of one linking foot from a word to the arch of its loop. -/
def footTrace (x : HoleFoot) : Set (ℝ × ℝ × ℝ) :=
  (fun s => layerMap (3 / 16) (1 / 16) (slideCurve (cubePlace g (16 / 5 * footAbscissa g x - 5 / 2))
    (startPlace g x) s)) '' Icc 0 1 ∪
  ((fun s => layerMap (1 / 4) (1 / 8) (stepCurve g (startPlace g) x s)) '' Icc 0 1 ∪
    (fun s => layerMap (3 / 8) (1 / 16) (stepCurve g (endPlace g) x s)) '' Icc 0 1)

theorem fst_footSet (x : HoleFoot) : Prod.fst '' footSet g x = footTrace g x := by
  simp only [footSet, image_union, fst_moveSet, fst_ribbonSet, image_image, footTrace]
  congr 2
  funext s
  simp only [layerMap]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  ring

theorem fst_loopSet (j : ℕ) : Prod.fst '' loopSet g j = squeeze true ''
    ((footTrace g (Foot.back, j) ∪ footTrace g (Foot.front, j)) ∪
      (fun s => layerMap (7 / 16) (1 / 16) (capCurve g .back j s)) '' Icc 0 1) := by
  simp only [loopSet, fst_moveSet, image_union, fst_footSet, fst_ribbonSet, image_image]

theorem continuous_stepCurve (b : HoleFoot → ℝ) (x : HoleFoot) : Continuous (stepCurve g b x) := by
  have h1 := (contDiff_smoothStep (1 / 20) (3 / 10)).continuous
  have h2 := (contDiff_smoothStep (23 / 25) (49 / 50)).continuous
  have h3 := (contDiff_smoothStep (7 / 20) (9 / 10)).continuous
  unfold stepCurve stepPath DefectTQFT.HandlebodyModel.stepOut
    DefectTQFT.HandlebodyModel.stepAlong
  fun_prop

theorem stepCurve_zero (b : HoleFoot → ℝ) (x : HoleFoot) :
    stepCurve g b x 0 = (1 / 2, startPlace g x, 0) := by
  rw [stepCurve, stepPath, DefectTQFT.HandlebodyModel.stepOut, DefectTQFT.HandlebodyModel.stepAlong,
    smoothStep_of_le (a := 1 / 20) (by norm_num) (by norm_num),
    smoothStep_of_le (a := 7 / 20) (by norm_num) (by norm_num)]
  simp

theorem stepCurve_one (b : HoleFoot → ℝ) (x : HoleFoot) :
    stepCurve g b x 1 = (1 / 2, b x, 1) := by
  rw [stepCurve, stepPath, DefectTQFT.HandlebodyModel.stepOut, DefectTQFT.HandlebodyModel.stepAlong,
    smoothStep_of_ge (b := 49 / 50) (by norm_num) (by norm_num),
    smoothStep_of_ge (b := 9 / 10) (by norm_num) (by norm_num)]
  simp

theorem slideCurve_zero (a b : ℝ) : slideCurve a b 0 = (1 / 2, a, 0) := by
  rw [slideCurve, smoothStep_of_le (by norm_num) (by norm_num)]
  simp

theorem slideCurve_one (a b : ℝ) : slideCurve a b 1 = (1 / 2, b, 1) := by
  rw [slideCurve, smoothStep_of_ge (by norm_num) (by norm_num)]
  simp

/-- The points of a linking foot are connected, from the word to the arch. -/
theorem isConnected_footTrace (x : HoleFoot) : _root_.IsConnected (footTrace g x) ∧
    (1 / 2, cubePlace g (16 / 5 * footAbscissa g x - 5 / 2), 3 / 16) ∈ footTrace g x ∧
    (1 / 2, endPlace g x, 7 / 16) ∈ footTrace g x := by
  have hl : ∀ a b : ℝ, Continuous (layerMap a b) := fun a b =>
    (DefectTQFT.HandlebodyModel.differentiable_layerMap a b).continuous
  have hs : ∀ a b : ℝ, Continuous (slideCurve a b) := fun a b => by
    have := (contDiff_smoothStep (1 / 3) (2 / 3)).continuous
    unfold slideCurve
    fun_prop
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI : _root_.IsConnected (Icc (0 : ℝ) 1) := isConnected_Icc zero_le_one
  refine ⟨_root_.IsConnected.union ⟨(1 / 2, startPlace g x, 1 / 4), ⟨1, h1, ?_⟩, Or.inl ⟨0, h0, ?_⟩⟩
    (hI.image _ ((hl _ _).comp (hs _ _)).continuousOn)
    (_root_.IsConnected.union ⟨(1 / 2, startPlace g x, 3 / 8), ⟨1, h1, ?_⟩, ⟨0, h0, ?_⟩⟩
      (hI.image _ ((hl _ _).comp (continuous_stepCurve g _ x)).continuousOn)
      (hI.image _ ((hl _ _).comp (continuous_stepCurve g _ x)).continuousOn)),
    Or.inl ⟨0, h0, ?_⟩, Or.inr (Or.inr ⟨1, h1, ?_⟩)⟩ <;>
  simp only [slideCurve_zero, slideCurve_one, stepCurve_zero, stepCurve_one, layerMap] <;>
  norm_num

/-- **The loops are connected** and start at the ends of the word. -/
theorem isConnected_loopSet (j : ℕ) : _root_.IsConnected (Prod.fst '' loopSet g j) ∧
    ∀ k : Foot, k = .back ∨ k = .front →
      (1 / 2, cubePlace g (16 / 5 * footAbscissa g (k, j) - 5 / 2), 19 / 32) ∈
        Prod.fst '' loopSet g j := by
  have hsq : Continuous (squeeze true) := Differentiable.continuous fun p =>
    (hasFDerivAt_squeeze true p).differentiableAt
  obtain ⟨b1, b2, b3⟩ := isConnected_footTrace g (Foot.back, j)
  obtain ⟨f1, f2, f3⟩ := isConnected_footTrace g (Foot.front, j)
  have hI : _root_.IsConnected (Icc (0 : ℝ) 1) := isConnected_Icc zero_le_one
  set A := (fun s => layerMap (7 / 16) (1 / 16) (capCurve g .back j s)) '' Icc 0 1
  have hA : _root_.IsConnected A := hI.image _
    ((DefectTQFT.HandlebodyModel.differentiable_layerMap _ _).continuous.comp
      (DefectTQFT.HandlebodyModel.contDiff_capCurve g .back j).continuous).continuousOn
  have hend : ∀ e : Bool,
      (1 / 2, endPlace g (if e then Foot.front else Foot.back, j), 7 / 16) ∈ A := fun e =>
    ⟨level e, level_mem_Icc e, by
      dsimp only
      rw [DefectTQFT.HandlebodyModel.capCurve_level]
      cases e <;> simp [layerMap, endPlace, DefectTQFT.HandlebodyModel.endAbscissa,
        DefectTQFT.HandlebodyModel.capWidth, sub_eq_add_neg]⟩
  have hall : _root_.IsConnected
      ((footTrace g (Foot.back, j) ∪ footTrace g (Foot.front, j)) ∪ A) := by
    rw [union_assoc, union_comm (footTrace g (Foot.front, j)), ← union_assoc]
    exact (b1.union ⟨_, b3, hend false⟩ hA).union ⟨_, Or.inr (hend true), f3⟩ f1
  rw [fst_loopSet]
  refine ⟨hall.image _ hsq.continuousOn, ?_⟩
  rintro k (rfl | rfl)
  · exact ⟨_, Or.inl (Or.inl b2), by norm_num [squeeze, level]⟩
  · exact ⟨_, Or.inl (Or.inr f2), by norm_num [squeeze, level]⟩

variable {g : ℕ}

theorem footAbscissa_mem (x : HoleFoot) : footAbscissa g x ∈ Ioo (0 : ℝ) 1 := by
  have h : (1 : ℝ) ≤ 2 ^ (g - x.2) := one_le_pow₀ one_le_two
  have h0 : (0 : ℝ) < 2 ^ (g - x.2) := by positivity
  rw [footAbscissa]
  constructor
  · have : (if x.1 = Foot.front then 5 / 8 else 7 / 8) / (2 : ℝ) ^ (g - x.2) < 1 :=
      (div_lt_one h0).2 (by split_ifs <;> linarith)
    linarith
  · have : 0 < (if x.1 = Foot.front then 5 / 8 else 7 / 8) / (2 : ℝ) ^ (g - x.2) := by
      split_ifs <;> positivity
    linarith

/-- The window of a word is in the cube. -/
theorem cubePlace_window_mem {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    cubePlace g (16 / 5 * y - 5 / 2) ∈ Ioo (0 : ℝ) 1 := by
  have hg := g.cast_nonneg (α := ℝ)
  have hmono := DefectTQFT.HandlebodyModel.strictMono_cubePlace g
  have h0 : 0 < cubePlace g (-(5 / 2)) := by
    have : 1 / (3 * (g : ℝ) + 6) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    rw [cubePlace, DGGPR.StateSpace.Handlebody.xinv, show (-(5 / 2) + 3 / 2 : ℝ) = -1 by norm_num,
      neg_div]
    linarith
  exact ⟨h0.trans (hmono (by linarith [hy.1])),
    (hmono (by linarith [hy.2])).trans
      (DefectTQFT.HandlebodyModel.half_lt_cubePlace g (q := 9 / 10) (by norm_num) (by linarith)).2⟩

/-- The linking feet above a word are in the cube. -/
theorem footTrace_mem {x : HoleFoot} (hx : x ∈ labels (linkRow (g + 1))) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ footTrace g x) : (p.1, p.2.1) ∈ openSquare ∧ p.2.2 ∈ Icc (3 / 16 : ℝ) (7 / 16) := by
  have hs := DefectTQFT.HandlebodyModel.startPlace_mem (labels_linkRow_mem.1 hx).2
  have he : ∀ i : Fin [x].length, [x].get i = x := fun i => List.mem_singleton.1 ([x].get_mem i)
  have hl : ∀ y ∈ [x], y.2 < g + 1 := fun y hy =>
    List.mem_singleton.1 hy ▸ (labels_linkRow_mem.1 hx).2
  rcases hp with ⟨s, hs', rfl⟩ | ⟨s, hs', rfl⟩ | ⟨s, hs', rfl⟩
  · refine ⟨⟨⟨by norm_num [layerMap, slideCurve], by norm_num [layerMap, slideCurve]⟩,
      MovingPoints.combo_mem_Ioo (cubePlace_window_mem (footAbscissa_mem x)) hs
        (smoothStep_nonneg _ _ _) (smoothStep_le_one _ _ _)⟩, ?_⟩
    simp only [layerMap, slideCurve]
    constructor <;> linarith [hs'.1, hs'.2]
  · refine ⟨(restLanes hl (List.nodup_singleton x)).pos_mem 0 s, ?_⟩
    simp only [layerMap, stepCurve]
    constructor <;> linarith [hs'.1, hs'.2]
  · refine ⟨(slideLanes hl (List.nodup_singleton x)).pos_mem 0 s, ?_⟩
    simp only [layerMap, stepCurve]
    constructor <;> linarith [hs'.1, hs'.2]

/-- **The loops are in the cube**, above the word. -/
theorem loopSet_mem {j : ℕ} (hj : j ≤ g) {p : ℝ × ℝ × ℝ} (hp : p ∈ Prod.fst '' loopSet g j) :
    p ∈ openCube ∧ 19 / 32 ≤ p.2.2 := by
  rw [fst_loopSet] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have key : (q.1, q.2.1) ∈ openSquare ∧ q.2.2 ∈ Icc (3 / 16 : ℝ) (1 / 2) := by
    rcases hq with (hq | hq) | ⟨s, hs, rfl⟩
    · obtain ⟨h1, h2⟩ := footTrace_mem
        (labels_linkRow_mem.2 ⟨Or.inl rfl, Nat.lt_succ_iff.2 hj⟩) hq
      exact ⟨h1, h2.1, h2.2.trans (by norm_num)⟩
    · obtain ⟨h1, h2⟩ := footTrace_mem
        (labels_linkRow_mem.2 ⟨Or.inr rfl, Nat.lt_succ_iff.2 hj⟩) hq
      exact ⟨h1, h2.1, h2.2.trans (by norm_num)⟩
    · obtain ⟨a1, a2⟩ := abs_le.1 (DefectTQFT.HandlebodyModel.abs_capWidth_mul_le .back
        (DefectTQFT.HandlebodyModel.capTime .back s))
      obtain ⟨w0, w1⟩ := DefectTQFT.HandlebodyModel.capWidth_mem .back
      have hj' : (j : ℝ) ≤ g := by exact_mod_cast hj
      obtain ⟨h1, h2⟩ := DefectTQFT.HandlebodyModel.half_lt_cubePlace g
        (q := 3 * ((j : ℝ) + 1) - DefectTQFT.HandlebodyModel.capWidth .back *
          DGGPR.StateSpace.Handlebody.loopProfile (DefectTQFT.HandlebodyModel.capTime .back s))
        (by linarith [j.cast_nonneg (α := ℝ)]) (by linarith)
      refine ⟨⟨⟨by norm_num [layerMap, capCurve], by norm_num [layerMap, capCurve]⟩,
        (by norm_num : (0 : ℝ) < 1 / 2).trans h1, h2⟩, ?_⟩
      obtain ⟨t0, t1⟩ := DefectTQFT.HandlebodyModel.capTime_mem_Icc .back hs
      have h0 := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t0)
        (mul_le_of_le_one_right Real.pi_pos.le t1)
      have h3 := Real.sin_le_one (Real.pi * DefectTQFT.HandlebodyModel.capTime .back s)
      simp only [layerMap, capCurve, DefectTQFT.HandlebodyModel.capHeight,
        DefectTQFT.HandlebodyModel.capRise, DefectTQFT.HandlebodyModel.capStart, mul_zero,
        Real.sin_zero, sub_zero]
      constructor <;> linarith
  refine ⟨⟨key.1, ?_⟩, ?_⟩ <;> simp only [squeeze, level, if_true] <;>
    first | constructor <;> linarith [key.2.1, key.2.2] | linarith [key.2.1]

end FieldTheoryResults.DGGPR
