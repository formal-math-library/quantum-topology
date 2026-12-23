/-
The linking loops of the closing in the outside of the handlebody.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Figures
import Canon.DGGPR.Proofs.StateSpace.Model.ComplementDomain
import Canon.Lemmas.RibbonGraph.Juxtaposition

/-!
# The cofilling of the closing

The cube of the closing is put into space so that the cube of the handlebody inside it lands as
the flat cube. The linking part of the tower is then off the handlebody: it starts beside it,
passes over or under it and ends in the holes. So it is a graph in the outside of the handlebody.

## Main definitions

* `DefectTQFT.HandlebodyModel.closeMap`: the cube of the closing in space.
* `DefectTQFT.HandlebodyModel.linkingFigure`: the linking part of the tower.
* `DefectTQFT.HandlebodyModel.IsOff`: figures which land off the handlebody.

## Main results

* `DefectTQFT.HandlebodyModel.closeMap_closingPlace`: the cube of the handlebody lands flat.
* `DefectTQFT.HandlebodyModel.exists_linkingDiagram`: the linking part is a drawing off the
  handlebody.
-/

open CategoryTheory MonoidalCategory Set Real RibbonGraphB TensorCat
open DGGPR.StateSpace (Handlebody.solid)
open DGGPR.StateSpace.Handlebody (xinv loopProfile abs_loopProfile_le)
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open scoped ContDiff Manifold

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

section Space

variable (g : ℕ)

/-- The cube of the closing in space. -/
def closeMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((3 * g + 6) * (2 * p.2.1 - 1) - 3 / 2, 6 * (p.2.2 - 3 / 40) - 3,
    (4 * g + 12) * (p.1 - 1 / 2))

/-- **The cube of the handlebody lands flat.** -/
theorem closeMap_closingPlace (p : ℝ × ℝ × ℝ) :
    closeMap g (closingPlace g p) = cubeToSpace g p := by
  simp only [closeMap, closingPlace, cubeToSpace]
  refine Prod.ext (by ring) (Prod.ext (by ring) ?_)
  field_simp
  ring

theorem contDiff_closeMap : ContDiff ℝ ∞ (closeMap g) := by
  unfold closeMap
  fun_prop

theorem injective_closeMap : Function.Injective (closeMap g) := fun p q h => by
  simp only [closeMap, Prod.mk.injEq, sub_left_inj, mul_eq_mul_left_iff,
    (show (3 * (g : ℝ) + 6) ≠ 0 by positivity), (show (4 * (g : ℝ) + 12) ≠ 0 by positivity),
    or_false, OfNat.ofNat_ne_zero] at h
  exact Prod.ext h.2.2 (Prod.ext (by linarith [h.1]) h.2.1)

theorem hasFDerivAt_closeMap (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (closeMap g)
      (((3 * (g : ℝ) + 6) • ((2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
        (((6 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((4 * (g : ℝ) + 12) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))) p := by
  have h1 := (((((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).const_mul (2 : ℝ)).sub_const 1).const_mul
      (3 * (g : ℝ) + 6)).sub_const (3 / 2)
  have h2 := ((((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).sub_const (3 / 40)).const_mul 6).sub_const 3
  have h3 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const (1 / 2 : ℝ)).const_mul
    (4 * (g : ℝ) + 12)
  exact h1.prodMk (h2.prodMk h3)

theorem preservesAt_closeMap (p : ℝ × ℝ × ℝ) :
    spaceManifoldOrientation.PreservesAt spaceManifoldOrientation (closeMap g) p := by
  refine preservesAt_space_of_det3_pos ?_
  rw [(hasFDerivAt_closeMap g p).fderiv]
  have : 0 < (3 * (g : ℝ) + 6) * 2 * (6 * (4 * g + 12)) := by positivity
  simp [det3]
  linarith

/-- The abscissa in space of a place over the holes. -/
theorem closeMap_cubePlace (x q u : ℝ) : (closeMap g (x, cubePlace g q, u)).1 = q := by
  simp only [closeMap, cubePlace, xinv]
  field_simp
  ring

theorem edge_le_one : Canon.HandlebodyProfile.edge ≤ 1 := by
  have h : ∀ x, expNegInvGlue x ≤ 1 := fun x => by
    unfold expNegInvGlue
    split
    · exact zero_le_one
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (le_of_not_ge ‹_›)))
  exact h _

/-- A point over which a factor of the profile is negative is off the handlebody. -/
theorem notMem_solid_of_factor {q : ℝ × ℝ × ℝ} (k : Option (Fin (g + 1)))
    (h : Canon.HandlebodyProfile.factor (g + 1) k (Skein.ofCoords3 q) < 0) :
    q ∉ Handlebody.solid g := fun hq => by
  have hp : Canon.StandardCollar.level (g + 1) / 2 ≤
      Canon.HandlebodyProfile.rounded (g + 1) (Skein.ofCoords3 q) := hq
  rw [Canon.HandlebodyProfile.rounded] at hp
  have hneg : Canon.HandlebodyProfile.profile (g + 1) (Skein.ofCoords3 q) < 0 :=
    not_le.1 fun h0 => (Canon.HandlebodyProfile.factor_nonneg h0 k).not_gt h
  linarith [(Canon.StandardCollar.level_spec (g + 1)).1,
    sq_nonneg (Skein.ofCoords3 q 2)]

/-- The part of the cube beside the handlebody. -/
theorem closeMap_notMem_of_far {p : ℝ × ℝ × ℝ} (h : p.2.1 ≤ 1 / (3 * (g : ℝ) + 6)) :
    closeMap g p ∉ Handlebody.solid g := by
  refine notMem_solid_of_factor g none ?_
  have hW : (0 : ℝ) < 3 * g + 6 := by positivity
  have h' : (3 * (g : ℝ) + 6) * p.2.1 ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hW).1 h
  simp [Canon.HandlebodyProfile.factor, closeMap, Skein.ofCoords3_apply]
  nlinarith [sq_nonneg (6 * (p.2.2 - 3 / 40) - 3), g.cast_nonneg (α := ℝ)]

/-- The part of the cube in front of or behind the handlebody. -/
theorem closeMap_notMem_of_deep {p : ℝ × ℝ × ℝ} (h : 1 < |(4 * (g : ℝ) + 12) * (p.1 - 1 / 2)|) :
    closeMap g p ∉ Handlebody.solid g := fun hq => by
  have hp : Canon.StandardCollar.level (g + 1) / 2 ≤
      Canon.HandlebodyProfile.rounded (g + 1) (Skein.ofCoords3 (closeMap g p)) := hq
  rw [Canon.HandlebodyProfile.rounded] at hp
  have e : Skein.ofCoords3 (closeMap g p) 2 = (4 * (g : ℝ) + 12) * (p.1 - 1 / 2) := by
    simp [closeMap, Skein.ofCoords3_apply]
  have h2 : 1 < ((4 * (g : ℝ) + 12) * (p.1 - 1 / 2)) ^ 2 := (one_lt_sq_iff_one_lt_abs _).2 h
  rw [e] at hp
  linarith [(Canon.StandardCollar.level_spec (g + 1)).1, edge_le_one,
    Canon.HandlebodyProfile.profile_le_edge (g + 1) (Skein.ofCoords3 (closeMap g p))]

/-- The part of the cube inside a hole. -/
theorem closeMap_notMem_of_hole (x : ℝ) {q u : ℝ} {j : ℕ} (hj : j < g + 1)
    (hq : |q - 3 * ((j : ℝ) + 1)| ≤ 3 / 10) (hu : u ∈ Icc (43 / 100 : ℝ) (1 / 2)) :
    closeMap g (x, cubePlace g q, u) ∉ Handlebody.solid g := by
  refine notMem_solid_of_factor g (some ⟨j, hj⟩) ?_
  have e : (closeMap g (x, cubePlace g q, u)).1 = q := closeMap_cubePlace g x q u
  obtain ⟨h1, h2⟩ := abs_le.1 hq
  obtain ⟨u0, u1⟩ := hu
  simp [Canon.HandlebodyProfile.factor, Skein.ofCoords3_apply, e]
  simp only [closeMap]
  nlinarith

end Space

variable {C : Type u} [Category.{v} C]

/-- The depth of a linking foot is outside the layer of the handlebody. -/
theorem one_lt_footDepth {g : ℕ} {x : HoleFoot} (hx : x.1 = .back ∨ x.1 = .front) :
    1 < |(4 * (g : ℝ) + 12) * footDepth g x| := by
  obtain ⟨f, j⟩ := x
  have hM : (0 : ℝ) < 4 * g + 12 := by positivity
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  rcases hx with rfl | rfl <;> simp only [footDepth, footRank, mul_div_cancel₀ _ hM.ne', lt_abs]
  · right; linarith
  · left; linarith

/-- A foot while it slides is off the handlebody. -/
theorem closeMap_slide_notMem {g : ℕ} {x : HoleFoot} (hx : x.1 = .back ∨ x.1 = .front)
    (hj : x.2 < g + 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    closeMap g (layerMap (3 / 8) (1 / 16)
      ((stepPath (startPlace g) (endPlace g) (footDepth g) x t).1,
        (stepPath (startPlace g) (endPlace g) (footDepth g) x t).2, t)) ∉
      Handlebody.solid g := by
  by_cases h1 : stepOut t = 1
  · refine closeMap_notMem_of_deep g ?_
    simpa [layerMap, stepPath, h1] using one_lt_footDepth (g := g) hx
  rcases stepAlong_of_stepOut_ne_one h1 with ⟨-, e⟩ | ⟨ht', e⟩
  · refine closeMap_notMem_of_far g ?_
    simpa [layerMap, stepPath, e] using (startPlace_mem_link hx hj).2.le
  · obtain ⟨f, j⟩ := x
    have hq : |endAbscissa (f, j) - 3 * ((j : ℝ) + 1)| ≤ 3 / 10 := by
      rcases hx with rfl | rfl <;> simp [endAbscissa, abs_of_pos]
    have := closeMap_notMem_of_hole g (1 / 2 + stepOut t * footDepth g (f, j))
      (q := endAbscissa (f, j)) (u := 3 / 8 + 1 / 16 * t) hj hq
      ⟨by linarith, by linarith [ht.2]⟩
    simpa [layerMap, stepPath, e, endPlace] using this

/-- An arch inside a hole is off the handlebody. -/
theorem closeMap_capCurve_notMem {g j : ℕ} (hj : j < g + 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    closeMap g (layerMap (7 / 16) (1 / 16) (capCurve g .back j s)) ∉ Handlebody.solid g := by
  have hq : |3 * ((j : ℝ) + 1) - capWidth .back * loopProfile (capTime .back s) -
      3 * ((j : ℝ) + 1)| ≤ 3 / 10 := by
    rw [sub_sub_cancel_left, abs_neg, abs_mul, capWidth, abs_of_pos (by norm_num : (0:ℝ) < 3 / 10)]
    exact mul_le_of_le_one_right (by norm_num) (abs_loopProfile_le _)
  obtain ⟨t0, t1⟩ := capTime_mem_Icc .back hs
  have h0 := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le t0)
    (mul_le_of_le_one_right pi_pos.le t1)
  have h1 := sin_le_one (π * capTime .back s)
  have hu : 7 / 16 + 1 / 16 * capHeight .back s ∈ Icc (43 / 100 : ℝ) (1 / 2) := by
    simp only [capHeight, capRise, capStart, mul_zero, sin_zero, sub_zero]
    constructor <;> linarith
  exact closeMap_notMem_of_hole g (1 / 2) hj hq hu

/-- A figure of the cube of the closing which lands off the handlebody. -/
def IsOff (g : ℕ) (F : Figure C) : Prop :=
  (∀ z ∈ F.1, closeMap g z.1 ∉ Handlebody.solid g) ∧
    ∀ w ∈ F.2, ∀ q, closeMap g (w.1 q) ∉ Handlebody.solid g

theorem isOff_sup {g : ℕ} {F G : Figure C} (hF : IsOff g F) (hG : IsOff g G) :
    IsOff g (F ⊔ G) :=
  ⟨fun z hz => hz.elim (hF.1 z) (hG.1 z), fun w hw => hw.elim (hF.2 w) (hG.2 w)⟩

theorem isOff_map {g : ℕ} {F : Figure C} {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h1 : ∀ z ∈ F.1, closeMap g (h z.1) ∉ Handlebody.solid g)
    (h2 : ∀ w ∈ F.2, ∀ q, closeMap g (h (w.1 q)) ∉ Handlebody.solid g) :
    IsOff g (F.map h) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact h1 z hz
  · rintro _ ⟨w, hw, rfl⟩
    exact h2 w hw

variable [MonoidalCategory C] [RightRigidCategory C] (X Y : ℕ → C) (g : ℕ)

/-- The linking part of the tower. -/
def linkingFigure (f : 𝟙_ C ⟶ labelObj (footColour X Y) (linkRow (g + 1))) : Figure C :=
  ((linkCoupon g (footColour X Y) f).figure.map (Block.tube fun _ => Block.lHalf)).map
      (layerMap 0 (1 / 4)) ⊔
    ((labelTracks (footColour X Y) (restLanes (g := g)
        (fun _ h => (labels_linkRow_mem.1 h).2) (nodup_linkRow g))
        (labels (linkRow (g + 1))).get).figure.map (layerMap (1 / 4) (1 / 8)) ⊔
      ((labelTracks (footColour X Y) (slideLanes (g := g)
          (fun _ h => (labels_linkRow_mem.1 h).2) (nodup_linkRow g))
          (labels (linkRow (g + 1))).get).figure.map (layerMap (3 / 8) (1 / 16)) ⊔
        (linkArchesAlone X Y g).diagram.figure.map (layerMap (7 / 16) (1 / 16))))

/-- The linking coupon and its ribbons are beside the handlebody. -/
theorem isOff_linkCoupon (f : 𝟙_ C ⟶ labelObj (footColour X Y) (linkRow (g + 1))) :
    IsOff g (((linkCoupon g (footColour X Y) f).figure.map
      (Block.tube fun _ => Block.lHalf)).map (layerMap 0 (1 / 4))) := by
  have e2 : (2 : ℝ) / (3 * g + 6) = 2 * (1 / (3 * g + 6)) := by ring
  have hfar : ∀ p : ℝ × ℝ × ℝ, p.2.1 ≤ 2 / (3 * (g : ℝ) + 6) →
      closeMap g (layerMap 0 (1 / 4) (Block.tube (fun _ => Block.lHalf) p)) ∉
        Handlebody.solid g := fun p hp => by
    refine closeMap_notMem_of_far g ?_
    have : 1 / 2 * p.2.1 ≤ 1 / (3 * (g : ℝ) + 6) := by linarith
    simpa [layerMap, Block.tube, Block.lHalf, Block.app_rect] using this
  rw [linkCoupon, figure_windowCoupon (footColour X Y) _
    (pointList_of_pts rfl (fun _ => Iff.rfl)
      ((pairwise_linkRow (g := g) le_rfl).imp fun h => by linarith))]
  refine isOff_map ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    rcases hz with hz | hz
    · simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨x, hx, s, -, a, -, b, -, c, rfl⟩ := hz
      refine hfar _ ?_
      have := (startPlace_mem_link (g := g) (labels_linkRow_mem.1 hx).1
        (labels_linkRow_mem.1 hx).2).2.le
      show 2 * startPlace g x ≤ 2 / (3 * (g : ℝ) + 6)
      linarith
    · exact hz.elim
  · rintro _ ⟨w, hw, rfl⟩ q
    rcases hw with hw | hw
    · simp [Prod.snd_iSup, segFigure] at hw
    · obtain rfl := mem_singleton_iff.1 hw
      refine hfar _ ?_
      have e3 : 1 / (2 * (3 * (g : ℝ) + 6)) + 3 / (2 * (3 * g + 6)) = 2 / (3 * g + 6) := by
        field_simp; ring
      show 1 / (2 * (3 * (g : ℝ) + 6)) + 3 / (2 * (3 * g + 6)) * q.1.1 ≤ 2 / (3 * (g : ℝ) + 6)
      have := mul_le_of_le_one_right (link_window g).1.le q.2.1.2
      linarith

/-- The linking part of the tower is off the handlebody. -/
theorem isOff_linkingFigure (f : 𝟙_ C ⟶ labelObj (footColour X Y) (linkRow (g + 1))) :
    IsOff g (linkingFigure X Y g f) := by
  refine isOff_sup (isOff_linkCoupon X Y g f) (isOff_sup ?_ (isOff_sup ?_ ?_))
  · refine isOff_map ?_ ?_ <;> rw [restLanes, figure_stepLanes]
    · rintro z hz
      simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨x, hx, s, -, a, -, b, -, c, rfl⟩ := hz
      refine closeMap_notMem_of_far g ?_
      have := (startPlace_mem_link (g := g) (labels_linkRow_mem.1 hx).1
        (labels_linkRow_mem.1 hx).2).2.le
      have e : (1 - stepAlong s) * startPlace g x + stepAlong s * startPlace g x =
          startPlace g x := by ring
      simpa [layerMap, stepPath, e] using this
    · simp [Prod.snd_iSup, curveFigure]
  · refine isOff_map ?_ ?_ <;> rw [slideLanes, figure_stepLanes]
    · rintro z hz
      simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨x, hx, s, hs, a, -, b, -, c, rfl⟩ := hz
      exact closeMap_slide_notMem (labels_linkRow_mem.1 hx).1 (labels_linkRow_mem.1 hx).2 hs
    · simp [Prod.snd_iSup, curveFigure]
  · have halone : (linkArchesAlone X Y g).diagram.figure =
        (⨆ j : Fin (g + 1), curveFigure (capCurve g .back j) (fun _ => (1, 0, 0)) (outward false)
            (Y j)) :=
      (figure_capData X Y g (k := .back) (L := labels (linkRow (g + 1))) (l := [])
        _ _ _ _ _ _ _).trans (by simp [footColour])
    refine isOff_map ?_ ?_ <;> rw [halone]
    · rintro z hz
      simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨j, s, hs, a, -, b, -, c, rfl⟩ := hz
      exact closeMap_capCurve_notMem j.2 hs
    · simp [Prod.snd_iSup, curveFigure]

/-- **The linking part of the tower is a drawing off the handlebody.** -/
theorem exists_linkingDiagram [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (f : 𝟙_ C ⟶ labelObj (footColour X Y) (linkRow (g + 1))) :
    ∃ (E : Boundary C) (_ : E.pts = ∅) (Γ : Diagram E (Boundary.empty : Boundary C)),
      Γ.figure = linkingFigure X Y g f ∧
        ∀ p ∈ Γ.support, closeMap g p ∉ Handlebody.solid g := by
  have hdet : 0 < Block.lHalf.det := by norm_num [Block.lHalf, Block.det_rect]
  have hm : ∀ p ∈ openSquare, Block.lHalf.app p ∈ openSquare := fun p hp => by
    simp only [openSquare, mem_prod, mem_Ioo] at hp
    simp only [Block.lHalf, Block.app_rect, openSquare, mem_prod, mem_Ioo]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1],
      by linarith [hp.2.2]⟩
  have hP : ((linkBoundary g (footColour X Y)).moveBy Block.lHalf hdet hm).pts =
      footPoint (footColour X Y) (startPlace g) '' {x | x ∈ labels (linkRow (g + 1))} := by
    refine (image_image _ _ _).trans (image_congr fun x _ => ?_)
    simp [footPoint, Block.lHalf, Block.app_rect, Block.lin_rect]
  obtain ⟨S, L, H, hS, hL, hfig, -⟩ := exists_tower hθ (footColour X Y)
    (g := g) (l := labels (linkRow (g + 1))) (fun _ h => (labels_linkRow_mem.1 h).2)
    (nodup_linkRow g) (E := (Boundary.empty : Boundary C).moveBy Block.lHalf hdet hm)
    (Z := Boundary.empty) (fun a ha => by simp [Boundary.moveBy, Boundary.empty] at ha)
    (isCentred_of_pts hP) (isCentred_of_pts rfl) Boundary.isCentred_empty
    Boundary.isCentred_empty ((linkCoupon g (footColour X Y) f).moveBy Block.lHalf hdet hm) hP
    rfl (linkArchesAlone X Y g).diagram (Diagram.void rfl rfl)
  have e : H.figure = linkingFigure X Y g f := by
    have e0 : Figure.map (layerMap (1 / 2) (1 / 2)) ((∅, ∅) : Figure C) = ⊥ := by
      simp [Figure.map]
      rfl
    refine hfig.trans ((sup_of_le_left ?_).trans ?_)
    · exact (((congrArg (Figure.map _) (Diagram.void_figure _ _)).trans e0).le).trans bot_le
    · simp only [hS, hL, Diagram.figure_moveBy, linkingFigure]
  refine ⟨_, by simp [Boundary.moveBy, Boundary.empty], H, e, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := isOff_linkingFigure X Y g f
  rw [Diagram.support_eq_figure, e] at hp
  rcases hp with ⟨z, hz, rfl⟩ | hp
  · exact h1 z hz
  · simp only [mem_iUnion, mem_range, exists_prop] at hp
    obtain ⟨w, hw, q, rfl⟩ := hp
    exact h2 w hw q

end DefectTQFT.HandlebodyModel

end
