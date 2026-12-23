/-
The drawing in the cube of the closed gluing, layer upon layer, and its value.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Arches
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# The tower of the closing

The two coupons beside each other, the feet at rest, their slide to the holes and the two layers
of arches are stacked in the cube. The value is the product of the coupons followed by the values
of the lanes and of the caps.

## Main definitions

* `DefectTQFT.HandlebodyModel.restLanes`, `DefectTQFT.HandlebodyModel.slideLanes`: the lanes.
* `DefectTQFT.HandlebodyModel.linkCoupon`, `DefectTQFT.HandlebodyModel.holeCoupon`: the coupons.
* `DefectTQFT.HandlebodyModel.linkArches`, `DefectTQFT.HandlebodyModel.holeArches`: the arches.

## Main results

* `DefectTQFT.HandlebodyModel.exists_tower`: layers over any bottom stack to a diagram.
* `DefectTQFT.HandlebodyModel.exists_closingTower`: the tower and its value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat
open DGGPR.StateSpace.Handlebody (xinv strictMono_xinv width_pos)
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

/-- The map of the cube which carries the height affinely to the heights from `a` to `a + b`. -/
def layerMap (a b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, a + b * p.2.2)

variable {g : ℕ}

/-- The feet of a list at rest. -/
def restLanes {l : List HoleFoot} (hl : ∀ x ∈ l, x.2 < g + 1) (hnd : l.Nodup) : Lanes l.length :=
  stepLanes (isSteppable_rest hl) hnd

/-- The feet of a list sliding from their starts to their ends. -/
def slideLanes {l : List HoleFoot} (hl : ∀ x ∈ l, x.2 < g + 1) (hnd : l.Nodup) : Lanes l.length :=
  stepLanes (isSteppable_feet hl) hnd

theorem boundary_restLanes {C : Type u} {pt : HoleFoot → C × Bool} {l : List HoleFoot}
    (hl : ∀ x ∈ l, x.2 < g + 1) (hnd : l.Nodup) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    ((labelTracks pt (restLanes hl hnd) l.get).boundary t).pts =
      footPoint pt (startPlace g) '' {x | x ∈ l} := by
  have hpos : ∀ i, (restLanes hl hnd).pos i t = (1 / 2, startPlace g (l.get i)) := fun i => by
    rcases ht with rfl | rfl
    · exact stepLanes_pos_zero _ hnd i
    · exact stepLanes_pos_one _ hnd i
  ext z
  simp only [MovingPoints.boundary, Lanes.tracks, hpos, mem_image, mem_ofPred_eq, footPoint]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, l.get_mem i, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    exact ⟨i, rfl⟩

theorem boundary_slideLanes {C : Type u} {pt : HoleFoot → C × Bool} {l : List HoleFoot}
    (hl : ∀ x ∈ l, x.2 < g + 1) (hnd : l.Nodup) (top : Bool) :
    ((labelTracks pt (slideLanes hl hnd) l.get).boundary (level top)).pts =
      footPoint pt (if top then endPlace g else startPlace g) '' {x | x ∈ l} := by
  have hpos : ∀ i, (slideLanes hl hnd).pos i (level top) =
      (1 / 2, (if top then endPlace g else startPlace g) (l.get i)) := fun i => by
    cases top
    · simpa [level, slideLanes] using stepLanes_pos_zero (isSteppable_feet hl) hnd i
    · simpa [level, slideLanes] using stepLanes_pos_one (isSteppable_feet hl) hnd i
  ext z
  simp only [MovingPoints.boundary, Lanes.tracks, hpos, mem_image, mem_ofPred_eq, footPoint]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, l.get_mem i, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    exact ⟨i, rfl⟩

/-- A boundary with points at sorted places carries the row of their labels. -/
theorem map_ptObj_of_pts {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (pt : HoleFoot → C × Bool) {B : Boundary C} {p : HoleFoot → ℝ} {l : List HoleFoot}
    {W : FreeMonoidalCategory HoleFoot} (h : B.pts = footPoint pt p '' {x | x ∈ l})
    (hperm : ∀ x, x ∈ labels W ↔ x ∈ l)
    (hsort : (labels W).Pairwise fun x y => p x < p y) :
    B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (labelRow pt W) := by
  rw [pointList_of_pts h hperm hsort, endObjs_labelRow, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  have key : ∀ q : C × Bool, Boundary.ptObj ((1 / 2, p a), ((1 : ℝ), (0 : ℝ)), q) =
      RibbonDiagramB.signedObj q := by rintro ⟨_, _ | _⟩ <;> rfl
  exact key (pt a)

section Tower

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : IsRibbon θ) (pt : HoleFoot → C × Bool) {l : List HoleFoot}
  (hl : ∀ x ∈ l, x.2 < g + 1) (hnd : l.Nodup)

/-- **Layers over any bottom**: the bottom, the feet at rest, the slide and two more diagrams
stack to a diagram whose figure is the union of theirs moved to their heights and whose value is
the composite of their values. -/
theorem exists_tower {E P M M' Z : Boundary C} (hE : E.IsCentred) (hP' : P.IsCentred)
    (hM'' : M.IsCentred) (hN : M'.IsCentred) (hZ : Z.IsCentred) (D₁ : Diagram E P)
    (hP : P.pts = footPoint pt (startPlace g) '' {x | x ∈ l})
    (hM : M.pts = footPoint pt (endPlace g) '' {x | x ∈ l})
    (D₄ : Diagram M M') (D₅ : Diagram M' Z) :
    ∃ (S : Diagram P P) (L : Diagram P M) (H : Diagram E Z),
      S.figure = (labelTracks pt (restLanes hl hnd) l.get).figure ∧
      L.figure = (labelTracks pt (slideLanes hl hnd) l.get).figure ∧
      H.figure = D₁.figure.map (layerMap 0 (1 / 4)) ⊔
        (S.figure.map (layerMap (1 / 4) (1 / 8)) ⊔
          (L.figure.map (layerMap (3 / 8) (1 / 16)) ⊔
            D₄.figure.map (layerMap (7 / 16) (1 / 16)))) ⊔
        D₅.figure.map (layerMap (1 / 2) (1 / 2)) ∧
      H.presentedVal hθ hE hZ = (D₁.presentedVal hθ hE hP' ≫ S.presentedVal hθ hP' hP' ≫
        L.presentedVal hθ hP' hM'' ≫ D₄.presentedVal hθ hM'' hN) ≫
          D₅.presentedVal hθ hN hZ := by
  obtain ⟨S, hS⟩ := MovingPoints.exists_diagram (labelTracks pt (restLanes hl hnd) l.get) P P
    (hP.trans (boundary_restLanes hl hnd (Or.inl rfl)).symm)
    (hP.trans (boundary_restLanes hl hnd (Or.inr rfl)).symm)
  obtain ⟨L, hL⟩ := MovingPoints.exists_diagram (labelTracks pt (slideLanes hl hnd) l.get) P M
    (hP.trans (boundary_slideLanes (pt := pt) hl hnd false).symm)
    (hM.trans (boundary_slideLanes (pt := pt) hl hnd true).symm)
  obtain ⟨U₁, h₁⟩ := L.exists_isStack D₄
  obtain ⟨U₂, h₂⟩ := S.exists_isStack U₁
  obtain ⟨T, h₃⟩ := D₁.exists_isStack U₂
  obtain ⟨H, h₄⟩ := T.exists_isStack D₅
  refine ⟨S, L, H, hS, hL, ?_, ?_⟩
  · have hsup : ∀ {A B E : Boundary C} {F : Diagram A B} {F' : Diagram B E} {F'' : Diagram A E},
        F.IsStack F' F'' →
          F''.figure = F.figure.map (squeeze false) ⊔ F'.figure.map (squeeze true) :=
      fun h => Prod.ext h.1 h.2
    have hsq : ∀ top, Differentiable ℝ (squeeze top) := fun top p =>
      (hasFDerivAt_squeeze top p).differentiableAt
    have hmap : ∀ (F : Figure C) {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}, Differentiable ℝ m →
        ∀ top, (F.map m).map (squeeze top) = F.map (squeeze top ∘ m) := fun F m hm top =>
      Figure.map_map hm (hsq top) F
    have h2 : ∀ (F : Figure C) t t',
        (F.map (squeeze t)).map (squeeze t') = F.map (squeeze t' ∘ squeeze t) := fun F t t' =>
      hmap F (hsq t) t'
    have h3 : ∀ (F : Figure C) t t' t'', ((F.map (squeeze t)).map (squeeze t')).map (squeeze t'') =
        F.map (squeeze t'' ∘ squeeze t' ∘ squeeze t) := fun F t t' t'' => by
      rw [h2]
      exact Figure.map_map (hsq t) ((hsq t'').comp (hsq t')) F
    have h4 : ∀ (F : Figure C) t t' t'' u,
        (((F.map (squeeze t)).map (squeeze t')).map (squeeze t'')).map (squeeze u) =
        F.map (squeeze u ∘ squeeze t'' ∘ squeeze t' ∘ squeeze t) := fun F t t' t'' u => by
      rw [h3]
      exact Figure.map_map (hsq t) ((hsq u).comp ((hsq t'').comp (hsq t'))) F
    rw [hsup h₄, hsup h₃, hsup h₂, hsup h₁]
    simp only [Figure.map_sup]
    rw [h4, h4, h3, h2]
    congr <;> funext p <;> simp [layerMap, squeeze, level] <;> ring
  · rw [h₄.presentedVal_eq hθ hE hN hZ, h₃.presentedVal_eq hθ hE hP' hN,
      h₂.presentedVal_eq hθ hP' hP' hN, h₁.presentedVal_eq hθ hP' hM'' hN]

/-- The value of the feet at rest. -/
theorem presentedVal_rest {W : FreeMonoidalCategory HoleFoot} {P : Boundary C}
    (hP' : P.IsCentred) (hP : P.pts = footPoint pt (startPlace g) '' {x | x ∈ l})
    (hperm : (labels W).Perm l)
    (hsort : (labels W).Pairwise fun x y => startPlace g x < startPlace g y) {S : Diagram P P}
    (hS : S.figure = (labelTracks pt (restLanes hl hnd) l.get).figure) :
    S.presentedVal hθ hP' hP' = 𝟙 _ := by
  have hlab : ∀ t, (t = 0 ∨ t = 1) → HasLabels (restLanes hl hnd) l.get t W := fun t ht =>
    hasLabels_of_sorted (c := startPlace g) (fun i => by
      rcases ht with rfl | rfl
      · exact congrArg Prod.snd (stepLanes_pos_zero (isSteppable_rest hl) hnd i)
      · exact congrArg Prod.snd (stepLanes_pos_one (isSteppable_rest hl) hnd i)) hperm hnd hsort
  have e := map_ptObj_of_pts pt hP (fun _ => hperm.mem_iff) hsort
  rw [(isLaneValue_id hθ W).presentedVal_eq (rank := footRank)
    (((hperm.nodup_iff).2 hnd).map injective_footRank) (hlab 0 (Or.inl rfl))
    (hlab 1 (Or.inr rfl)) (layered_stepLanes _ hnd fun _ _ _ _ h => footDepth_le h) hP' hP'
    (hP.trans (boundary_restLanes hl hnd (Or.inl rfl)).symm)
    (hP.trans (boundary_restLanes hl hnd (Or.inr rfl)).symm) e e hS]
  simp

end Tower

section Closing

theorem mem_window_link {x : HoleFoot} (hx : x ∈ labels (linkRow (g + 1))) :
    2 * startPlace g x ∈ Ioo (1 / (2 * (3 * (g : ℝ) + 6)))
      (1 / (2 * (3 * (g : ℝ) + 6)) + 3 / (2 * (3 * g + 6))) := by
  obtain ⟨h, h'⟩ := labels_linkRow_mem.1 hx
  obtain ⟨a, b⟩ := startPlace_mem_link h h'
  have hW := width_pos g
  have e1 : 1 / (2 * (3 * (g : ℝ) + 6)) = 2 * (1 / (4 * (3 * g + 6))) := by field_simp; ring
  have e2 : 1 / (2 * (3 * (g : ℝ) + 6)) + 3 / (2 * (3 * g + 6)) = 2 * (1 / (3 * g + 6)) := by
    field_simp; ring
  rw [e2, e1]
  constructor <;> linarith

theorem mem_window_hole {x : HoleFoot} (hx : x ∈ labels (holeRow (g + 1))) :
    2 * startPlace g x - 1 ∈ Ioo (xinv g (-(6 / 5)))
      (xinv g (-(6 / 5)) + (3 * (g : ℝ) + 567 / 100) / (3 * g + 6)) := by
  obtain ⟨f, j⟩ := x
  obtain ⟨h, h'⟩ := labels_holeRow_mem.1 hx
  have e : 2 * startPlace g (f, j) - 1 = xinv g (endAbscissa (f, j)) := by
    rcases h with rfl | rfl <;> simp only [startPlace, endPlace, cubePlace, xinv] <;> ring
  obtain ⟨a, b⟩ := endAbscissa_mem (g := g) h'
  refine ⟨e ▸ strictMono_xinv g a, e ▸ (strictMono_xinv g b).trans_le (le_of_eq ?_)⟩
  simp only [xinv]
  field_simp
  ring

theorem window_mem_Ioo {a w x : ℝ} (ha : 0 < a) (haw : a + w < 1) (hx : x ∈ Ioo a (a + w)) :
    x ∈ Ioo (0 : ℝ) 1 :=
  ⟨ha.trans hx.1, hx.2.trans haw⟩

theorem link_window (g : ℕ) :
    0 < 3 / (2 * (3 * (g : ℝ) + 6)) ∧ 0 < 1 / (2 * (3 * (g : ℝ) + 6)) ∧
      1 / (2 * (3 * (g : ℝ) + 6)) + 3 / (2 * (3 * g + 6)) < 1 := by
  have hW := width_pos g
  refine ⟨by positivity, by positivity, ?_⟩
  rw [← add_div, div_lt_one (by positivity)]
  linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]

theorem hole_window (g : ℕ) :
    0 < (3 * (g : ℝ) + 567 / 100) / (3 * g + 6) ∧ 0 < xinv g (-(6 / 5)) ∧
      xinv g (-(6 / 5)) + (3 * (g : ℝ) + 567 / 100) / (3 * g + 6) < 1 := by
  have hW := width_pos g
  refine ⟨by positivity,
    (DGGPR.StateSpace.Handlebody.xinv_mem g (by norm_num)
      (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])).1, ?_⟩
  rw [xinv, ← add_div, div_lt_one hW]
  linarith

variable (g) {C : Type u} (pt : HoleFoot → C × Bool)

/-- The points over the linking coupon. -/
def linkBoundary : Boundary C :=
  footBoundary pt (fun x => 2 * startPlace g x) (labels (linkRow (g + 1)))
    (fun _ hx => window_mem_Ioo (link_window g).2.1 (link_window g).2.2 (mem_window_link hx))
    (fun _ hx _ hy h => injOn_startPlace (g := g) (labels_linkRow_mem.1 hx).2
      (labels_linkRow_mem.1 hy).2 (mul_left_cancel₀ two_ne_zero h))

/-- The points over the coupon of the loops round the holes. -/
def holeBoundary : Boundary C :=
  footBoundary pt (fun x => 2 * startPlace g x - 1) (labels (holeRow (g + 1)))
    (fun _ hx => window_mem_Ioo (hole_window g).2.1 (hole_window g).2.2 (mem_window_hole hx))
    (fun _ hx _ hy h => injOn_startPlace (g := g) (labels_holeRow_mem.1 hx).2
      (labels_holeRow_mem.1 hy).2 (mul_left_cancel₀ two_ne_zero (sub_left_injective h)))

/-- All points at the ends of the slide. -/
def slotBoundary : Boundary C :=
  footBoundary pt (endPlace g) (labels (slotRow (g + 1)))
    (fun x hx => ⟨lt_trans (by norm_num) (endPlace_mem (labels_slotRow_mem.1 hx)).1,
      (endPlace_mem (labels_slotRow_mem.1 hx)).2⟩)
    (fun _ _ _ _ h => endAbscissa_injective ((strictMono_cubePlace g).injective h))

/-- The points round the holes at their places. -/
def archBoundary : Boundary C :=
  footBoundary pt (endPlace g) (labels (holeRow (g + 1)))
    (fun x hx => ⟨lt_trans (by norm_num) (endPlace_mem (labels_holeRow_mem.1 hx).2).1,
      (endPlace_mem (labels_holeRow_mem.1 hx).2).2⟩)
    (fun _ _ _ _ h => endAbscissa_injective ((strictMono_cubePlace g).injective h))

/-- The two coupons side by side have all points at their starts. -/
theorem pts_linkBoundary_tensor : ((linkBoundary g pt).tensor (holeBoundary g pt)).pts =
    footPoint pt (startPlace g) ''
      {x | x ∈ labels ((linkRow (g + 1)).tensor (holeRow (g + 1)))} := by
  have e1 : ∀ x, Boundary.movePt Block.lHalf (footPoint pt (fun y => 2 * startPlace g y) x) =
      footPoint pt (startPlace g) x := fun x => by
    simp [Boundary.movePt, footPoint, Block.lHalf, Block.app_rect, Block.lin_rect]
  have e2 : ∀ x, Boundary.movePt Block.rHalf (footPoint pt (fun y => 2 * startPlace g y - 1) x) =
      footPoint pt (startPlace g) x := fun x => by
    simp [Boundary.movePt, footPoint, Block.rHalf, Block.app_rect, Block.lin_rect]
    ring
  change Boundary.movePt _ '' (footPoint pt _ '' _) ∪ Boundary.movePt _ '' (footPoint pt _ '' _) = _
  rw [image_image, image_image, image_congr (fun x _ => e1 x), image_congr (fun x _ => e2 x),
    ← image_union]
  congr 1
  ext x
  exact List.mem_append.symm

theorem far_holeRow {x : HoleFoot} (hx : x ∈ labels (holeRow (g + 1))) (i : ℕ) :
    capWidth .back < |endAbscissa x - 3 * ((i : ℝ) + 1)| := by
  obtain ⟨f, j⟩ := x
  have hij : (j : ℝ) + 1 ≤ i ∨ (j : ℝ) = i ∨ (i : ℝ) + 1 ≤ j := by
    rcases lt_trichotomy j i with h | h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inr (Or.inr (by exact_mod_cast h))
  rw [lt_abs]
  rcases (labels_holeRow_mem.1 hx).1 with rfl | rfl <;>
    simp only [capWidth, endAbscissa] <;> rcases hij with h | h | h <;>
    first
      | exact Or.inl (by linarith)
      | exact Or.inr (by linarith)

theorem mem_slotRow_iff (x : HoleFoot) : x ∈ labels (slotRow (g + 1)) ↔
    x ∈ labels (holeRow (g + 1)) ∨
      ((x.1 = Foot.back ∨ x.1 = Foot.back.partner) ∧ x.2 < g + 1) := by
  rw [labels_slotRow_mem, labels_holeRow_mem]
  obtain ⟨f, j⟩ := x
  cases f <;> simp [Foot.partner]

theorem nodup_holeRow : (labels (holeRow (g + 1))).Nodup :=
  (pairwise_holeRow (g := g) (n := g + 1)).imp fun h e => by subst e; exact lt_irrefl _ h

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coupon of the linking loops. -/
def linkCoupon (f : 𝟙_ C ⟶ labelObj pt (linkRow (g + 1))) :
    Diagram Boundary.empty (linkBoundary g pt) :=
  windowCoupon (t := 1 / 3) (h := 1 / 3) (isCentred_of_pts rfl)
    (eqToHom Boundary.evalObj_empty ≫ f ≫ (rowComparison (linkBoundary g pt) _
      (map_ptObj_of_pts pt rfl (fun _ => Iff.rfl)
        ((pairwise_linkRow le_rfl).imp fun h => by linarith))).inv)
    (link_window g).1 (by norm_num) (link_window g).2.1 (link_window g).2.2 (by norm_num)
    (by norm_num) (by rintro _ ⟨x, hx, rfl⟩; exact mem_window_link hx)

theorem pairwise_holeBoundary : (labels (holeRow (g + 1))).Pairwise fun x y =>
    2 * startPlace g x - 1 < 2 * startPlace g y - 1 := by
  refine (List.pairwise_append.1 (pairwise_startPlace (g := g))).2.1.imp fun h => ?_
  linarith

/-- The coupon of the loops round the holes. -/
def holeCoupon (φ : 𝟙_ C ⟶ labelObj pt (holeRow (g + 1))) :
    Diagram Boundary.empty (holeBoundary g pt) :=
  windowCoupon (t := 9 / 10) (h := 1 / 15) (isCentred_of_pts rfl)
    (eqToHom Boundary.evalObj_empty ≫ φ ≫ (rowComparison (holeBoundary g pt) _
      (map_ptObj_of_pts pt rfl (fun _ => Iff.rfl) (pairwise_holeBoundary g))).inv)
    (hole_window g).1 (by norm_num) (hole_window g).2.1 (hole_window g).2.2 (by norm_num)
    (by norm_num) (by rintro _ ⟨x, hx, rfl⟩; exact mem_window_hole hx)

variable (X Y : ℕ → C)

/-- The arches which close the linking feet, beside the feet round the holes. -/
def linkArches : CurvesData (slotBoundary g (footColour X Y)) (archBoundary g (footColour X Y))
    (g + 1 + (labels (holeRow (g + 1))).length) :=
  capData X Y (Or.inl rfl) rfl rfl (mem_slotRow_iff g) (fun _ hx => (labels_holeRow_mem.1 hx).2)
    (nodup_holeRow g) (fun _ hx i => far_holeRow g hx i)

/-- The upper parts of the loops round the holes. -/
def holeArches : CurvesData (archBoundary g (footColour X Y)) Boundary.empty (g + 1 + 0) :=
  capData X Y (g := g) (Or.inr rfl) rfl (l := [])
    (show (∅ : Set _) = _ by simp)
    (fun x => by simp [labels_holeRow_mem, Foot.partner]) (by simp) List.nodup_nil (by simp)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : IsRibbon θ)

/-- **The tower of the closing**: its figure and its value. -/
theorem exists_closingTower (f : 𝟙_ C ⟶ labelObj (footColour X Y) (linkRow (g + 1)))
    (φ : 𝟙_ C ⟶ labelObj (footColour X Y) (holeRow (g + 1))) :
    ∃ H : Diagram (Boundary.empty.tensor Boundary.empty) (Boundary.empty : Boundary C),
      H.figure =
        ((linkCoupon g (footColour X Y) f).figure.map (Block.tube fun _ => Block.lHalf) ⊔
          (holeCoupon g (footColour X Y) φ).figure.map (Block.tube fun _ => Block.rHalf)).map
            (layerMap 0 (1 / 4)) ⊔
        ((labelTracks (footColour X Y) (restLanes (g := g)
            (fun _ => labels_startRow_mem.1) nodup_startRow)
            (labels ((linkRow (g + 1)).tensor (holeRow (g + 1)))).get).figure.map
              (layerMap (1 / 4) (1 / 8)) ⊔
          ((labelTracks (footColour X Y) (slideLanes (g := g)
              (fun _ => labels_startRow_mem.1) nodup_startRow)
              (labels ((linkRow (g + 1)).tensor (holeRow (g + 1)))).get).figure.map
                (layerMap (3 / 8) (1 / 16)) ⊔
            (linkArches g X Y).diagram.figure.map (layerMap (7 / 16) (1 / 16)))) ⊔
        (holeArches g X Y).diagram.figure.map (layerMap (1 / 2) (1 / 2)) ∧
      H.presentedVal hθ (Boundary.isCentred_empty.tensor Boundary.isCentred_empty)
          Boundary.isCentred_empty =
        eqToHom ((Boundary.evalObj_empty_tensor _).trans Boundary.evalObj_empty) ≫
          ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ φ) ≫ linkLanesValue X Y (g + 1) ≫
            capHoleValue X Y (g + 1) ≫ capArchValue X Y (g + 1)) ≫
          eqToHom Boundary.evalObj_empty.symm := by
  have hA : (linkBoundary g (footColour X Y)).IsCentred := isCentred_of_pts rfl
  have hC : (holeBoundary g (footColour X Y)).IsCentred := isCentred_of_pts rfl
  have hM : (slotBoundary g (footColour X Y)).IsCentred := isCentred_of_pts rfl
  have hN : (archBoundary g (footColour X Y)).IsCentred := isCentred_of_pts rfl
  have hP := pts_linkBoundary_tensor g (footColour X Y)
  obtain ⟨D₁, hT⟩ := (linkCoupon g (footColour X Y) f).exists_isTensor
    (holeCoupon g (footColour X Y) φ)
  obtain ⟨S, L, H, hS, hL, hfig, hval⟩ := exists_tower hθ (footColour X Y)
    (fun _ => labels_startRow_mem.1) nodup_startRow
    (Boundary.isCentred_empty.tensor Boundary.isCentred_empty) (hA.tensor hC) hM hN
    Boundary.isCentred_empty D₁ hP (M := slotBoundary g (footColour X Y))
    (congrArg (footPoint _ _ '' ·) (Set.ext fun x => perm_slotRow.mem_iff))
    (linkArches g X Y).diagram (holeArches g X Y).diagram
  refine ⟨H, ?_, ?_⟩
  · rw [hfig, hS, hL, hT]
  have eA : (linkBoundary g (footColour X Y)).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (footColour X Y) (linkRow (g + 1))) :=
    map_ptObj_of_pts _ rfl (fun _ => Iff.rfl)
      ((pairwise_linkRow le_rfl).imp fun h => by linarith)
  have eC : (holeBoundary g (footColour X Y)).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (footColour X Y) (holeRow (g + 1))) :=
    map_ptObj_of_pts _ rfl (fun _ => Iff.rfl) (pairwise_holeBoundary g)
  have eP : ((linkBoundary g (footColour X Y)).tensor
      (holeBoundary g (footColour X Y))).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs
        (labelRow (footColour X Y) ((linkRow (g + 1)).tensor (holeRow (g + 1)))) :=
    map_ptObj_of_pts _ hP (fun _ => Iff.rfl) pairwise_startPlace
  have eM : (slotBoundary g (footColour X Y)).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (footColour X Y) (slotRow (g + 1))) :=
    map_ptObj_of_pts _ rfl (fun _ => Iff.rfl) pairwise_endPlace
  have eN : (archBoundary g (footColour X Y)).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (footColour X Y) (holeRow (g + 1))) :=
    map_ptObj_of_pts _ rfl (fun _ => Iff.rfl) pairwise_holeRow
  have eZ : (Boundary.empty : Boundary C).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (footColour X Y) .unit) :=
    map_ptObj_of_pts _ (p := endPlace g) (l := []) (by simp [Boundary.empty])
      (fun _ => Iff.rfl) List.Pairwise.nil
  have hsub : (labels (holeRow (g + 1))).Sublist (labels (slotRow (g + 1))) :=
    List.sublist_of_subperm_of_pairwise (r := fun x y => endPlace g x < endPlace g y)
      ((nodup_holeRow g).subperm fun x hx => labels_slotRow_mem.2 (labels_holeRow_mem.1 hx).2)
      pairwise_holeRow pairwise_endPlace
  have hz : (rowComparison (Boundary.empty : Boundary C) _ eZ).inv =
      eqToHom Boundary.evalObj_empty.symm := by
    simp only [rowComparison, Iso.trans_inv, eqToIso.inv]
    exact Category.id_comp _
  have hv₄ : (linkArches g X Y).diagram.presentedVal hθ hM hN =
      (rowComparison _ _ eM).hom ≫ capHoleValue X Y (g + 1) ≫ (rowComparison _ _ eN).inv :=
    presentedVal_capData hθ X Y _ _ _ (mem_slotRow_iff g) _ _ _ hsub pairwise_endPlace
      (adjacentCaps_capHoleValue θ X Y (g + 1)) eM eN
  have hv₅ : (holeArches g X Y).diagram.presentedVal hθ hN Boundary.isCentred_empty =
      (rowComparison _ _ eN).hom ≫ capArchValue X Y (g + 1) ≫
        eqToHom Boundary.evalObj_empty.symm := by
    rw [← hz]
    exact presentedVal_capData hθ X Y (W := holeRow (g + 1)) (W' := .unit) _ _ _
      (fun x => ⟨fun hx => Or.inr (labels_holeRow_mem.1 hx),
        fun hx => hx.elim (fun h => absurd h List.not_mem_nil) labels_holeRow_mem.2⟩) _ _ _
      (List.nil_sublist _) pairwise_holeRow (adjacentCaps_capArchValue θ X Y (g + 1)) eN eZ
  rw [hval, presentedVal_rest (g := g) hθ (footColour X Y) (fun _ => labels_startRow_mem.1)
      nodup_startRow (hA.tensor hC) hP (List.Perm.refl _)
      pairwise_startPlace hS,
    presentedVal_tensor_eq hθ hA hC hT eA eC eP
      (presentedVal_windowCoupon _ _ _ _ _ _ _ _ _ hθ)
      (presentedVal_windowCoupon _ _ _ _ _ _ _ _ _ hθ),
    (isLaneValue_linkLanesValue X Y hθ (g + 1)).presentedVal_eq
      (nodup_startRow.map injective_footRank)
      (hasLabels_of_sorted (c := startPlace g)
        (fun i => congrArg Prod.snd (stepLanes_pos_zero (isSteppable_feet
          (g := g) fun _ => labels_startRow_mem.1) nodup_startRow i))
        (List.Perm.refl _) nodup_startRow pairwise_startPlace)
      (hasLabels_of_sorted (c := endPlace g)
        (fun i => congrArg Prod.snd (stepLanes_pos_one (isSteppable_feet
          (g := g) fun _ => labels_startRow_mem.1) nodup_startRow i))
        perm_slotRow nodup_startRow pairwise_endPlace)
      (layered_stepLanes (isSteppable_feet (g := g) fun _ => labels_startRow_mem.1) nodup_startRow
        fun _ _ _ _ h => footDepth_le h)
      (hA.tensor hC) hM
      (hP.trans (boundary_slideLanes (g := g) (fun _ => labels_startRow_mem.1) nodup_startRow
        false).symm)
      ((congrArg (footPoint _ _ '' ·) (Set.ext fun x => perm_slotRow.mem_iff)).trans
        (boundary_slideLanes (g := g) (fun _ => labels_startRow_mem.1) nodup_startRow
          true).symm) eP eM hL, hv₄, hv₅]
  have key : ∀ {E P M N Z A B Q R : C} (e : E ⟶ 𝟙_ C) (a : P ≅ A ⊗ B) (b : M ≅ Q) (c : N ≅ R)
      (u : 𝟙_ C ⟶ A) (v : 𝟙_ C ⟶ B) (l : A ⊗ B ⟶ Q) (κ : Q ⟶ R) (κ' : R ⟶ 𝟙_ C) (z : 𝟙_ C ⟶ Z),
      ((e ≫ v ≫ (λ_ B).inv ≫ u ▷ B ≫ a.inv) ≫ 𝟙 P ≫ (a.hom ≫ l ≫ b.inv) ≫
          (b.hom ≫ κ ≫ c.inv)) ≫ c.hom ≫ κ' ≫ z =
        e ≫ ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ l ≫ κ ≫ κ') ≫ z := by
    intros
    simp [MonoidalCategory.tensorHom_def']
  exact key _ _ _ _ f φ _ _ _ _

end Closing

end DefectTQFT.HandlebodyModel

end
