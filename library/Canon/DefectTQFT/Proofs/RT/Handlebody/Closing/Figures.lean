/-
The tower of the closing as the drawing in the handlebody beside that in its complement.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Tower
import Canon.DefectTQFT.Proofs.RT.Handlebody.Model
import Canon.Lemmas.RibbonGraph.CurveCalculus

/-!
# The figure of the tower

The straight ribbons over the coupon of the loops round the holes join the arches over the holes to
the loops of the drawing in the handlebody, put into the cube of the closing.  What remains of the
tower is the linking part.

## Main definitions

* `DefectTQFT.HandlebodyModel.closingPlace`: the cube of the handlebody in that of the closing.
* `DefectTQFT.HandlebodyModel.linkArchesAlone`: the arches which close the linking feet.

## Main results

* `DefectTQFT.HandlebodyModel.tower_figure_eq`: the figure of the tower in two parts.
-/

open CategoryTheory MonoidalCategory Set Real RibbonGraphB TensorCat
open DGGPR.StateSpace.Handlebody (xinv loopProfile loopProfile_of_le loopProfile_of_ge
  contDiff_loopProfile loopStrand loopHeight contDiff_loopStrand handleSquare handleDiagram
  arrow_handleColouring)
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

/-- The cube of the handlebody, turned and put into the cube of the closing. -/
def closingPlace (g : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - layer / (4 * (g : ℝ) + 12) * (p.2.1 - 1 / 2), (1 + p.1) / 2, p.2.2 + 3 / 40)

theorem differentiable_closingPlace (g : ℕ) : Differentiable ℝ (closingPlace g) := by
  unfold closingPlace
  fun_prop

theorem differentiable_layerMap (a b : ℝ) : Differentiable ℝ (layerMap a b) := by
  unfold layerMap
  fun_prop

/-- An affine map of each coordinate keeps the first direction up to its factor. -/
theorem fderiv_axes (a b c d : ℝ) (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => (p.1, c + d * p.2.1, a + b * p.2.2)) q (1, 0, 0) =
      (1, 0, 0) := by
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have h2 := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := q.2)).comp q
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))).const_mul d).const_add c
  have h3 := ((((hasFDerivAt_snd (𝕜 := ℝ) (p := q.2)).comp q
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))).const_mul b).const_add a
  have h : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, c + d * p.2.1, a + b * p.2.2)) _ q :=
    h1.prodMk (h2.prodMk h3)
  rw [h.fderiv]
  simp

theorem fderiv_closingPlace (g : ℕ) (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (closingPlace g) q (0, -1, 0) =
      (layer / (4 * (g : ℝ) + 12)) • ((1, 0, 0) : ℝ × ℝ × ℝ) := by
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := q.2)).comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have h : HasFDerivAt (closingPlace g) _ q :=
    (((h2.sub_const (1 / 2)).const_mul (layer / (4 * (g : ℝ) + 12))).const_sub (1 / 2)).prodMk
      ((((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_add 1).mul_const (2⁻¹ : ℝ)).prodMk
        (((hasFDerivAt_snd (𝕜 := ℝ) (p := q.2)).comp q
          (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).add_const (3 / 40 : ℝ)))
  rw [h.fderiv]
  simp

variable {C : Type u} [Category.{v} C]

/-- A positive multiple of a framing gives the same figure. -/
theorem curveFigureOn_smul_framing (I : Set ℝ) (γ ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (X : C) {r : ℝ}
    (hr : 0 < r) :
    curveFigureOn I γ (fun s => r • ν s) σ X = curveFigureOn I γ ν σ X := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨s, hs, x, hx, y * r, mul_pos hy hr, e, by rw [smul_smul]⟩
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨s, hs, x, hx, y / r, div_pos hy hr, e, by rw [smul_smul, div_mul_cancel₀ _ hr.ne']⟩

/-- The vertical segment over a place, with the colour and direction of a foot. -/
def segFigure (pt : HoleFoot → C × Bool) (x : HoleFoot) (y a b : ℝ) : Figure C :=
  curveFigureOn (Icc a b) (fun u => (1 / 2, y, u)) (fun _ => (1, 0, 0)) (outward (pt x).2) (pt x).1

variable (pt : HoleFoot → C × Bool) (x : HoleFoot)

theorem segFigure_sup {y a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    segFigure pt x y a b ⊔ segFigure pt x y b c = segFigure pt x y a c := by
  rw [segFigure, segFigure, ← curveFigureOn_union, Icc_union_Icc_eq_Icc hab hbc, segFigure]

/-- An affine map of each coordinate carries a vertical segment to one. -/
theorem segFigure_map (y t₀ t₁ a c d : ℝ) {b : ℝ} (hb : 0 < b) :
    (segFigure pt x y t₀ t₁).map (fun p => (p.1, c + d * p.2.1, a + b * p.2.2)) =
      segFigure pt x (c + d * y) (a + b * t₀) (a + b * t₁) := by
  have e : (fun u => b * u + a) '' Icc t₀ t₁ = Icc (a + b * t₀) (a + b * t₁) := by
    rw [Set.image_affine_Icc' hb, add_comm (b * t₀), add_comm (b * t₁)]
  rw [segFigure, curveFigureOn_map (by fun_prop) (by fun_prop), segFigure, ← e,
    ← curveFigureOn_comp_affine_of_pos _ _ _ _ _ hb a]
  congr 1
  · funext u
    simp [add_comm]
  · funext u
    exact fderiv_axes a b c d _

theorem curveFigure_vsegment {y t₀ t₁ : ℝ} (h : t₀ < t₁) :
    curveFigure (vsegment (1 / 2, y) t₀ t₁) (fun _ => (1, 0, 0)) (outward (pt x).2) (pt x).1 =
      segFigure pt x y t₀ t₁ :=
  curveFigure_comp_affine h (fun u => (1 / 2, y, u)) (fun _ => (1, 0, 0)) _ _

omit [Category.{v} C] in
/-- A union over the members of a list is one over its indices. -/
theorem iSup_get {α : Type*} [CompleteLattice α] {ι : Type*} (l : List ι) (F : ι → α) :
    ⨆ i, F (l.get i) = ⨆ x ∈ l, F x := by
  refine le_antisymm (iSup_le fun i => le_iSup₂_of_le _ (l.get_mem i) le_rfl)
    (iSup₂_le fun x hx => ?_)
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  exact le_iSup (fun i => F (l.get i)) i

omit [Category.{v} C] in
theorem iSup_addCases {α : Type*} [CompleteLattice α] {m n : ℕ} (F : Fin (m + n) → α) :
    ⨆ r, F r = (⨆ i, F (Fin.castAdd n i)) ⊔ ⨆ i, F (Fin.natAdd m i) := by
  refine le_antisymm (iSup_le fun r => ?_)
    (sup_le (iSup_le fun i => le_iSup F _) (iSup_le fun i => le_iSup F _))
  induction r using Fin.addCases with
  | left i => exact le_sup_of_le_left (le_iSup (fun i => F (Fin.castAdd n i)) i)
  | right i => exact le_sup_of_le_right (le_iSup (fun i => F (Fin.natAdd m i)) i)

omit [Category.{v} C] in
theorem iSup_mem_append {α : Type*} [CompleteLattice α] {ι : Type*} (l l' : List ι) (F : ι → α) :
    ⨆ x ∈ l ++ l', F x = (⨆ x ∈ l, F x) ⊔ ⨆ x ∈ l', F x := by
  simp only [List.mem_append, iSup_or, iSup_sup_eq]

omit [Category.{v} C] in
theorem iSup_mem_holeRow {α : Type*} [CompleteLattice α] (n : ℕ) (F : HoleFoot → α) :
    ⨆ x ∈ labels (holeRow n), F x =
      ⨆ j : Fin n, F (Foot.left, (j : ℕ)) ⊔ F (Foot.right, (j : ℕ)) := by
  refine le_antisymm (iSup₂_le fun x hx => ?_) (iSup_le fun j => sup_le ?_ ?_)
  · obtain ⟨f, j⟩ := x
    obtain ⟨h, hj⟩ := labels_holeRow_mem.1 hx
    refine le_iSup_of_le ⟨j, hj⟩ ?_
    rcases h with rfl | rfl
    · exact le_sup_left
    · exact le_sup_right
  · exact le_iSup₂_of_le _ (labels_holeRow_mem.2 ⟨Or.inl rfl, j.2⟩) le_rfl
  · exact le_iSup₂_of_le _ (labels_holeRow_mem.2 ⟨Or.inr rfl, j.2⟩) le_rfl

/-- The image of a union over the members of a list. -/
theorem map_iSup_mem (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) {ι : Type*} (l : List ι) (F : ι → Figure C) :
    (⨆ x ∈ l, F x).map h = ⨆ x ∈ l, (F x).map h := by
  rw [← iSup_get l F, ← iSup_get l fun x => (F x).map h, Figure.map_iSup]

section Lanes

variable {g : ℕ} {l : List HoleFoot}

/-- The figure of stepping lanes is the union over the labels. -/
theorem figure_stepLanes {a b d : HoleFoot → ℝ} (h : IsSteppable a b d l) (hnd : l.Nodup) :
    (labelTracks pt (stepLanes h hnd) l.get).figure =
      ⨆ x ∈ l, curveFigure (fun s => ((stepPath a b d x s).1, (stepPath a b d x s).2, s))
        (fun _ => (1, 0, 0)) (outward (pt x).2) (pt x).1 := by
  rw [MovingPoints.figure_eq_iSup_curveFigure]
  exact iSup_get l fun x => curveFigure
    (fun s => ((stepPath a b d x s).1, (stepPath a b d x s).2, s))
    (fun _ => (1, 0, 0)) (outward (pt x).2) (pt x).1

/-- A foot round a hole stands still. -/
theorem curveFigure_still {a b d : HoleFoot → ℝ} {y : ℝ} (ha : a x = y) (hb : b x = y)
    (hd : d x = 0) :
    curveFigure (fun s => ((stepPath a b d x s).1, (stepPath a b d x s).2, s))
        (fun _ => (1, 0, 0)) (outward (pt x).2) (pt x).1 = segFigure pt x y 0 1 := by
  have e : (fun s => ((stepPath a b d x s).1, (stepPath a b d x s).2, s)) =
      fun u : ℝ => ((1 / 2 : ℝ), y, u) := by
    funext s
    simp [stepPath, ha, hb, hd]
    ring
  rw [e]
  rfl

end Lanes

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The figure of a coupon in a window. -/
theorem figure_windowCoupon {B : Boundary C} (hB : B.IsCentred) {l : List HoleFoot}
    {p : HoleFoot → ℝ} (hl : B.pointList = l.map (footPoint pt p))
    (f : (Boundary.empty : Boundary C).evalObj ⟶ B.evalObj) {a w t h : ℝ} (hw : 0 < w)
    (hh : 0 < h) (ha : 0 < a) (haw : a + w < 1) (ht : 0 < t) (hth : t + h < 1)
    (hwin : ∀ b ∈ B.pts, b.1.2 ∈ Ioo a (a + w)) :
    (windowCoupon hB f hw hh ha haw ht hth hwin).figure =
      (⨆ x ∈ l, segFigure pt x (p x) (t + h) 1) ⊔
        (∅, {(unitSquare.domRestrict (flatPlaque (1 / 2, a, t) w h), Arrow.mk f)}) := by
  have key : ∀ {X Y X' Y' : C} (g : X ⟶ Y) (e : X' = X) (e' : Y = Y'),
      Arrow.mk (eqToHom e ≫ g ≫ eqToHom e') = Arrow.mk g := by
    rintro X Y _ _ g rfl rfl
    simp
  have hseg : ∀ j : Fin B.pointList.length, curveFigure
      (vsegment (1 / 2, (B.pointList.get j).1.2) (t + h) 1) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward (B.pointList.get j).2.2.2) (B.pointList.get j).2.2.1 =
      segFigure pt (l.get (j.cast (by simp [hl]))) (p (l.get (j.cast (by simp [hl]))))
        (t + h) 1 := fun j => by
    rw [← curveFigure_vsegment pt _ hth]
    have e : B.pointList.get j = footPoint pt p (l.get (j.cast (by simp [hl]))) := by
      simp [hl]
    rw [e]
    rfl
  have hsup : (⨆ x ∈ l, segFigure pt x (p x) (t + h) 1) =
      ⨆ j : Fin B.pointList.length, curveFigure
        (vsegment (1 / 2, (B.pointList.get j).1.2) (t + h) 1)
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        (outward (B.pointList.get j).2.2.2) (B.pointList.get j).2.2.1 := by
    rw [← iSup_get, iSup_congr hseg]
    exact (Equiv.iSup_comp (finCongr (show B.pointList.length = l.length by simp [hl]))
      (g := fun i => segFigure pt (l.get i) (p (l.get i)) (t + h) 1)).symm
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sup, hsup, Prod.fst_iSup, iSup_eq_iUnion]
    refine Eq.trans ?_ (union_empty _).symm
    ext z
    rw [mem_iUnion]
    rfl
  · have e : ((⨆ x ∈ l, segFigure pt x (p x) (t + h) 1 : Figure C)).2 = ∅ := by
      simp [Prod.snd_iSup, segFigure]
    rw [Prod.snd_sup, e]
    refine Eq.trans ?_ (empty_union _).symm
    change range _ = _
    refine (range_unique (ι := Fin 1)).trans ?_
    exact congrArg (fun z => ({(_, z)} : Set _)) (key _ _ _)

variable (X Y : ℕ → C) (g : ℕ)

/-- The figure of the arches beside straight ribbons. -/
theorem figure_capData {k : Foot} (hk : k = .back ∨ k = .left) {A B : Boundary C}
    {L l : List HoleFoot}
    (hA : A.pts = footPoint (footColour X Y) (endPlace g) '' {x | x ∈ L})
    (hB : B.pts = footPoint (footColour X Y) (endPlace g) '' {x | x ∈ l})
    (hL : ∀ x, x ∈ L ↔ x ∈ l ∨ ((x.1 = k ∨ x.1 = k.partner) ∧ x.2 < g + 1))
    (hlt : ∀ x ∈ l, x.2 < g + 1) (hnd : l.Nodup)
    (hfar : ∀ x ∈ l, ∀ i : ℕ, capWidth k < |endAbscissa x - 3 * ((i : ℝ) + 1)|) :
    (capData X Y hk hA hB hL hlt hnd hfar).diagram.figure =
      (⨆ j : Fin (g + 1), curveFigure (capCurve g k j) (fun _ => (1, 0, 0)) (outward false)
          (footColour X Y (k, (j : ℕ))).1) ⊔
        ⨆ x ∈ l, segFigure (footColour X Y) x (endPlace g x) 0 1 := by
  rw [CurvesData.figure_diagram, iSup_addCases,
    ← iSup_get l fun x => segFigure (footColour X Y) x (endPlace g x) 0 1]
  simp only [capData, Fin.addCases_left, Fin.addCases_right, curveFigure_vsegment _ _ zero_lt_one]

/-- The arches which close the linking feet, without the feet round the holes. -/
def linkArchesAlone : CurvesData
    (footBoundary (footColour X Y) (endPlace g) (labels (linkRow (g + 1)))
      (fun x hx => ⟨lt_trans (by norm_num) (endPlace_mem (labels_linkRow_mem.1 hx).2).1,
        (endPlace_mem (labels_linkRow_mem.1 hx).2).2⟩)
      (fun _ _ _ _ h => endAbscissa_injective ((strictMono_cubePlace g).injective h)))
    Boundary.empty (g + 1 + 0) :=
  capData X Y (g := g) (Or.inl rfl) rfl (l := [])
    (show (∅ : Set _) = _ by simp)
    (fun x => by simp [labels_linkRow_mem, Foot.partner]) (by simp) List.nodup_nil (by simp)

theorem nodup_linkRow : (labels (linkRow (g + 1))).Nodup :=
  (pairwise_linkRow (g := g) le_rfl).imp fun h e => by subst e; exact lt_irrefl _ h

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of the loop of one hole in the cube of the closing: two straight stretches and
the arch over them. -/
theorem loop_figure_eq (j : Fin (g + 1)) (col : C) :
    (curveFigure (loopStrand g j) (fun _ => (0, -1, 0)) (outward false) col).map (closingPlace g) =
      segFigure (fun x => (col, x.1 = Foot.right)) (Foot.left, (j : ℕ))
          (endPlace g (Foot.left, (j : ℕ))) (29 / 120) (1 / 2) ⊔
        segFigure (fun x => (col, x.1 = Foot.right)) (Foot.right, (j : ℕ))
          (endPlace g (Foot.right, (j : ℕ))) (29 / 120) (1 / 2) ⊔
        (curveFigure (capCurve g .left j) (fun _ => (1, 0, 0)) (outward false) col).map
          (layerMap (1 / 2) (1 / 2)) := by
  have hr : 0 < layer / (4 * (g : ℝ) + 12) := div_pos layer_pos (by positivity)
  have hdiff := (contDiff_loopStrand g j).differentiable (by simp)
  rw [curveFigure, curveFigureOn_map (differentiable_closingPlace g) hdiff,
    funext fun s => fderiv_closingPlace g (loopStrand g j s),
    curveFigureOn_smul_framing _ _ _ _ _ hr]
  set γ := closingPlace g ∘ loopStrand g j
  set h := fun s => loopHeight s + 3 / 40
  have hγ : ∀ s, γ s = (1 / 2,
      cubePlace g (3 * ((j : ℕ) + 1 : ℝ) - 29 / 20 * loopProfile s), h s) := fun s => by
    simp [γ, h, closingPlace, loopStrand, cubePlace, xinv, DGGPR.StateSpace.Handlebody.loopPlace]
  obtain ⟨s0, s1⟩ := capStart_mem .left
  set s₀ := capStart .left
  have hh : Differentiable ℝ h := fun s =>
    ((DGGPR.StateSpace.Handlebody.hasDerivAt_loopHeight s).add_const (3 / 40)).differentiableAt
  have hdh : ∀ s, deriv h s = 69 / 100 * (π * cos (π * s)) := fun s =>
    ((DGGPR.StateSpace.Handlebody.hasDerivAt_loopHeight s).add_const (3 / 40)).deriv
  have hh0 : h 0 = 29 / 120 := by simp [h, loopHeight]; norm_num
  have hh1 : h s₀ = 1 / 2 := by
    simp only [h, loopHeight, s₀, sin_capStart .left (Or.inl rfl)]
    norm_num
  have hder : ∀ {F : ℝ → ℝ} {y : ℝ} {s : ℝ}, (∀ᶠ u in 𝓝 s, F u = y) → ∀ {H : ℝ → ℝ},
      DifferentiableAt ℝ H s →
      deriv (fun u => (((1 / 2 : ℝ)), F u, H u)) s = (0, 0, deriv H s) := by
    intro F y s hF H hH
    have hy : HasDerivAt F 0 s := (hasDerivAt_const s y).congr_of_eventuallyEq hF
    exact ((hasDerivAt_const s _).prodMk (hy.prodMk hH.hasDerivAt)).deriv
  have hpos : ∀ s ∈ Icc (0 : ℝ) s₀, 0 < deriv h s := fun s hs => by
    rw [hdh]
    exact mul_pos (by norm_num) (mul_pos pi_pos (cos_pos_of_mem_Ioo
      ⟨by nlinarith [pi_pos, hs.1], by nlinarith [pi_pos, hs.2]⟩))
  have hflip : ∀ s, h (1 - s) = h s := fun s => by
    simp only [h, loopHeight]
    rw [show π * (1 - s) = π - π * s by ring, sin_pi_sub]
  have left : curveFigureOn (Icc 0 s₀) γ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward false) col =
      segFigure (fun x => (col, x.1 = Foot.right)) (Foot.left, (j : ℕ))
        (endPlace g (Foot.left, (j : ℕ))) (29 / 120) (1 / 2) := by
    rw [curveFigureOn_vertical hh s0 hpos (1 / 2, endPlace g (Foot.left, (j : ℕ))) (1, 0), hh0, hh1]
    · rfl
    intro s hs
    have hs' : s < 1 / 8 := lt_of_le_of_lt hs.2 s1
    refine ⟨?_, ?_⟩
    · rw [hγ, loopProfile_of_le hs'.le, mul_one]
      rfl
    · rw [funext hγ]
      refine hder (y := endPlace g (Foot.left, (j : ℕ))) ?_ (hh s)
      filter_upwards [Iio_mem_nhds hs'] with u hu
      rw [loopProfile_of_le (le_of_lt hu), mul_one]
      rfl
  have right : curveFigureOn (Icc (1 - s₀) 1) γ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward false) col =
      segFigure (fun x => (col, x.1 = Foot.right)) (Foot.right, (j : ℕ))
        (endPlace g (Foot.right, (j : ℕ))) (29 / 120) (1 / 2) := by
    have e : (fun s : ℝ => (-1 : ℝ) * s + 1) '' Icc 0 s₀ = Icc (1 - s₀) 1 := by
      rw [show (fun s : ℝ => (-1 : ℝ) * s + 1) = fun s => 1 - s by funext s; ring,
        Set.image_const_sub_Icc, sub_zero]
    have e' : outward false = -outward true := by simp [outward]
    rw [← e, e', ← curveFigureOn_comp_affine_of_neg _ γ _ _ _ (by norm_num : (-1 : ℝ) < 0) 1,
      curveFigureOn_vertical hh s0 hpos (1 / 2, endPlace g (Foot.right, (j : ℕ))) (1, 0), hh0, hh1]
    · simp [segFigure]
    intro s hs
    have hs' : s < 1 / 8 := lt_of_le_of_lt hs.2 s1
    have hγ' : ∀ u, γ (-1 * u + 1) = (1 / 2,
        cubePlace g (3 * ((j : ℕ) + 1 : ℝ) - 29 / 20 * loopProfile (1 - u)), h u) := fun u => by
      rw [hγ, show (-1 : ℝ) * u + 1 = 1 - u by ring, hflip]
    refine ⟨?_, ?_⟩
    · rw [hγ', loopProfile_of_ge (by linarith)]
      simp [endPlace, endAbscissa]
    · rw [funext hγ']
      refine hder (y := endPlace g (Foot.right, (j : ℕ))) ?_ (hh s)
      filter_upwards [Iio_mem_nhds hs'] with u hu
      rw [loopProfile_of_ge (by linarith [show u < 1 / 8 from hu])]
      simp [endPlace, endAbscissa]
  have middle : curveFigureOn (Icc s₀ (1 - s₀)) γ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward false) col =
      (curveFigure (capCurve g .left j) (fun _ => (1, 0, 0)) (outward false) col).map
        (layerMap (1 / 2) (1 / 2)) := by
    rw [← curveFigure_comp_affine (by linarith : s₀ < 1 - s₀), curveFigure, curveFigure,
      curveFigureOn_map (differentiable_layerMap _ _)
        ((contDiff_capCurve g _ _).differentiable (by simp))]
    congr 1
    · funext s
      rw [hγ]
      have ht : capTime .left s = s₀ + (1 - s₀ - s₀) * s := by
        simp only [capTime, s₀]; ring
      simp only [Function.comp_apply, layerMap, capCurve, capHeight, capWidth, capRise, ht, h,
        loopHeight, sin_capStart .left (Or.inl rfl), s₀]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      ring
    · funext s
      have e : layerMap (1 / 2) (1 / 2) =
          fun p : ℝ × ℝ × ℝ => (p.1, 0 + 1 * p.2.1, 1 / 2 + 1 / 2 * p.2.2) := by
        funext p; simp [layerMap]
      rw [e]
      exact (fderiv_axes (1 / 2) (1 / 2) 0 1 (capCurve g .left j s)).symm
  rw [← Icc_union_Icc_eq_Icc (by linarith : (0 : ℝ) ≤ 1 - s₀) (by linarith : 1 - s₀ ≤ (1 : ℝ)),
    curveFigureOn_union, ← Icc_union_Icc_eq_Icc s0 (by linarith : s₀ ≤ 1 - s₀),
    curveFigureOn_union, left, right, middle, sup_right_comm]

theorem rHalf_then_layer :
    layerMap 0 (1 / 4) ∘ Block.tube (fun _ => Block.rHalf) =
      fun p => (p.1, 1 / 2 + 1 / 2 * p.2.1, 0 + 1 / 4 * p.2.2) := by
  funext p
  simp [layerMap, Block.tube, Block.rHalf, Block.app_rect]

/-- The figure of the coupon of the loops round the holes. -/
theorem figure_holeCoupon (φ : 𝟙_ C ⟶ labelObj (footColour X Y) (holeRow (g + 1)))
    (φ₀ : 𝟙_ C ⟶ DGGPR.Spanning.rowObj (footRow g fun j => X j))
    (hφ : ∀ e : (holeBoundary g (footColour X Y)).pointList.map Boundary.ptObj =
        RibbonDiagramB.endObjs (labelRow (footColour X Y) (holeRow (g + 1))),
      Arrow.mk (eqToHom Boundary.evalObj_empty ≫ φ ≫
        (rowComparison (holeBoundary g (footColour X Y)) _ e).inv) = Arrow.mk φ₀) :
    (holeCoupon g (footColour X Y) φ).figure =
    (⨆ x ∈ labels (holeRow (g + 1)),
        segFigure (footColour X Y) x (2 * startPlace g x - 1) (9 / 10 + 1 / 15) 1) ⊔
      (∅, {(unitSquare.domRestrict (flatPlaque (1 / 2, xinv g (-(6 / 5)), 9 / 10)
        ((3 * (g : ℝ) + 567 / 100) / (3 * g + 6)) (1 / 15)), Arrow.mk φ₀)}) := by
  rw [holeCoupon, figure_windowCoupon (footColour X Y) _
    (pointList_of_pts rfl (fun _ => Iff.rfl) (pairwise_holeBoundary g))]
  exact congrArg (fun z => _ ⊔ ((∅ : Set _), ({(_, z)} : Set _))) (hφ _)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The coupon of the loops round the holes is that of the drawing in the handlebody. -/
theorem map_holeSquare {P Q : C} (φ₀ : P ⟶ Q) :
    Figure.map (layerMap 0 (1 / 4)) (Figure.map (Block.tube fun _ => Block.rHalf)
    ((∅, {(unitSquare.domRestrict (flatPlaque (1 / 2, xinv g (-(6 / 5)), 9 / 10)
      ((3 * (g : ℝ) + 567 / 100) / (3 * g + 6)) (1 / 15)), Arrow.mk φ₀)}) : Figure C)) =
    (∅, {(closingPlace g ∘ unitSquare.domRestrict (handleSquare g), Arrow.mk φ₀)}) := by
  simp only [Figure.map, image_empty, image_singleton]
  refine congrArg (fun z => ((∅ : Set _), ({(z, Arrow.mk φ₀)} : Set _))) (funext fun q => ?_)
  have hg : (3 * (g : ℝ) + 6) ≠ 0 := by positivity
  simp [layerMap, Block.tube, Block.rHalf, Block.app_rect, flatPlaque, closingPlace,
    handleSquare, xinv, Set.domRestrict]
  constructor <;> field_simp <;> ring

/-- The points of a loop of the drawing in the handlebody. -/
theorem handleDiagram_loop_point (φ₀ : 𝟙_ C ⟶ DGGPR.Spanning.rowObj (footRow g fun j => X j))
    (j : Fin (g + 1)) (u a b c : ℝ) :
    let D := handleDiagram g [] (loopColours g fun j => X j) φ₀
    (D.strand (Fin.natAdd 0 j) u,
      (a * outward (D.graph.dir (Fin.natAdd 0 j))) • deriv (D.strand (Fin.natAdd 0 j)) u,
      b • D.framing (Fin.natAdd 0 j) u + c • deriv (D.strand (Fin.natAdd 0 j)) u,
      D.colouring.ribbon (Fin.natAdd 0 j)) =
    (loopStrand g j u, (a * outward false) • deriv (loopStrand g j) u,
      b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • deriv (loopStrand g j) u, X j) := by
  intro D
  have e₁ : D.strand (Fin.natAdd 0 j) = loopStrand g j := by
    change DGGPR.StateSpace.Handlebody.handleStrand g 0 (Fin.natAdd 0 j) = _
    simp only [DGGPR.StateSpace.Handlebody.handleStrand, Fin.addCases_right]
  have e₂ : D.colouring.ribbon (Fin.natAdd 0 j) = X j := by
    change DGGPR.StateSpace.Handlebody.handleColour g [] (loopColours g fun j => X j)
      (Fin.natAdd 0 j) = _
    unfold DGGPR.StateSpace.Handlebody.handleColour
    exact Fin.addCases_right j
  have e₃ : D.graph.dir (Fin.natAdd 0 j) = false := by
    change (Fin.addCases (m := 0) (n := g + 1) (motive := fun _ => Bool) (fun i => i.elim0)
      (fun _ => false) (Fin.natAdd 0 j)) = false
    exact Fin.addCases_right j
  rw [e₁, e₂, e₃]
  rfl

/-- The figure of the drawing in the handlebody, put into the cube of the closing. -/
theorem figure_handleDiagram_map (φ₀ : 𝟙_ C ⟶ DGGPR.Spanning.rowObj (footRow g fun j => X j)) :
    (handleDiagram g [] (loopColours g fun j => X j) φ₀).figure.map (closingPlace g) =
    (⨆ j : Fin (g + 1), (curveFigure (loopStrand g j) (fun _ => (0, -1, 0)) (outward false)
      (X j)).map (closingPlace g)) ⊔
    (∅, {(closingPlace g ∘ unitSquare.domRestrict (handleSquare g), Arrow.mk φ₀)}) := by
  have e : (handleDiagram g [] (loopColours g fun j => X j) φ₀).figure =
      (⨆ j : Fin (g + 1), curveFigure (loopStrand g j) (fun _ => (0, -1, 0)) (outward false)
        (X j)) ⊔ (∅, {(unitSquare.domRestrict (handleSquare g), Arrow.mk φ₀)}) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion]
      refine Eq.trans ?_ (union_empty _).symm
      ext z
      rw [mem_iUnion]
      constructor
      · rintro ⟨r, hr⟩
        change Fin (0 + (g + 1)) at r
        induction r using Fin.addCases with
        | left i => exact i.elim0
        | right j =>
          obtain ⟨u, hu, a, ha, b, hb, c, rfl⟩ := hr
          exact ⟨j, u, hu, a, ha, b, hb, c, handleDiagram_loop_point X g φ₀ j u a b c⟩
      · rintro ⟨j, u, hu, a, ha, b, hb, c, rfl⟩
        exact ⟨Fin.natAdd 0 j, u, hu, a, ha, b, hb, c,
          (handleDiagram_loop_point X g φ₀ j u a b c).symm⟩
    · rw [Prod.snd_sup, Prod.snd_iSup]
      simp only [curveFigure, curveFigureOn_snd, iSup_eq_iUnion, iUnion_empty]
      refine Eq.trans ?_ (empty_union _).symm
      change range _ = _
      refine (range_unique (ι := Fin 1)).trans ?_
      exact congrArg (fun z => ({(_, z)} : Set _)) (arrow_handleColouring g φ₀ _)
  rw [e, Figure.map_sup, Figure.map_iSup]
  simp only [Figure.map, image_empty, image_singleton]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The loop of a hole in the colours of the feet. -/
theorem loop_figure_footColour (j : Fin (g + 1)) :
    (curveFigure (loopStrand g j) (fun _ => (0, -1, 0)) (outward false) (X j)).map
        (closingPlace g) =
      segFigure (footColour X Y) (Foot.left, (j : ℕ)) (endPlace g (Foot.left, (j : ℕ)))
        (29 / 120) (1 / 2) ⊔
      segFigure (footColour X Y) (Foot.right, (j : ℕ)) (endPlace g (Foot.right, (j : ℕ)))
        (29 / 120) (1 / 2) ⊔
      (curveFigure (capCurve g .left j) (fun _ => (1, 0, 0)) (outward false) (X j)).map
        (layerMap (1 / 2) (1 / 2)) := by
  rw [loop_figure_eq]
  simp [segFigure, footColour]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The straight stretches round the holes join. -/
theorem iSup_segFigure_join :
    (⨆ x ∈ labels (holeRow (g + 1)),
      segFigure (footColour X Y) x (endPlace g x) (29 / 120) (1 / 4)) ⊔
    ((⨆ x ∈ labels (holeRow (g + 1)),
        segFigure (footColour X Y) x (endPlace g x) (1 / 4) (1 / 4 + 1 / 8)) ⊔
      ((⨆ x ∈ labels (holeRow (g + 1)),
          segFigure (footColour X Y) x (endPlace g x) (3 / 8) (3 / 8 + 1 / 16)) ⊔
        ⨆ x ∈ labels (holeRow (g + 1)),
          segFigure (footColour X Y) x (endPlace g x) (7 / 16) (7 / 16 + 1 / 16))) =
    ⨆ j : Fin (g + 1),
      segFigure (footColour X Y) (Foot.left, (j : ℕ)) (endPlace g (Foot.left, (j : ℕ)))
        (29 / 120) (1 / 2) ⊔
      segFigure (footColour X Y) (Foot.right, (j : ℕ)) (endPlace g (Foot.right, (j : ℕ)))
        (29 / 120) (1 / 2) := by
  rw [← iSup_mem_holeRow (g + 1) fun x => segFigure (footColour X Y) x (endPlace g x)
      (29 / 120) (1 / 2),
    ← iSup_sup_eq, ← iSup_sup_eq, ← iSup_sup_eq]
  refine iSup_congr fun x => ?_
  rw [← iSup_sup_eq, ← iSup_sup_eq, ← iSup_sup_eq]
  refine iSup_congr fun _ => ?_
  norm_num
  rw [segFigure_sup (footColour X Y) x (by norm_num) (by norm_num),
    segFigure_sup (footColour X Y) x (by norm_num)
    (by norm_num), segFigure_sup (footColour X Y) x (by norm_num) (by norm_num)]

/-- **The figure of the tower in two parts**: the linking part, and the drawing in the
handlebody. -/
theorem tower_figure_eq (f : 𝟙_ C ⟶ labelObj (footColour X Y) (linkRow (g + 1)))
    (φ : 𝟙_ C ⟶ labelObj (footColour X Y) (holeRow (g + 1)))
    (φ₀ : 𝟙_ C ⟶ DGGPR.Spanning.rowObj (footRow g fun j => X j))
    (hφ : ∀ e : (holeBoundary g (footColour X Y)).pointList.map Boundary.ptObj =
        RibbonDiagramB.endObjs (labelRow (footColour X Y) (holeRow (g + 1))),
      Arrow.mk (eqToHom Boundary.evalObj_empty ≫ φ ≫
        (rowComparison (holeBoundary g (footColour X Y)) _ e).inv) = Arrow.mk φ₀) :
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
      (holeArches g X Y).diagram.figure.map (layerMap (1 / 2) (1 / 2)) =
    ((linkCoupon g (footColour X Y) f).figure.map (Block.tube fun _ => Block.lHalf)).map
        (layerMap 0 (1 / 4)) ⊔
      ((labelTracks (footColour X Y) (restLanes (g := g)
          (fun _ h => (labels_linkRow_mem.1 h).2) (nodup_linkRow g))
          (labels (linkRow (g + 1))).get).figure.map (layerMap (1 / 4) (1 / 8)) ⊔
        ((labelTracks (footColour X Y) (slideLanes (g := g)
            (fun _ h => (labels_linkRow_mem.1 h).2) (nodup_linkRow g))
            (labels (linkRow (g + 1))).get).figure.map (layerMap (3 / 8) (1 / 16)) ⊔
          (linkArchesAlone X Y g).diagram.figure.map (layerMap (7 / 16) (1 / 16)))) ⊔
      (handleDiagram g [] (loopColours g fun j => X j) φ₀).figure.map (closingPlace g) := by
  have hX : ∀ x ∈ labels (holeRow (g + 1)), startPlace g x = endPlace g x ∧ footDepth g x = 0 :=
    fun x hx => by
      obtain ⟨f, j⟩ := x
      rcases (labels_holeRow_mem.1 hx).1 with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have happend : labels ((linkRow (g + 1)).tensor (holeRow (g + 1))) =
      labels (linkRow (g + 1)) ++ labels (holeRow (g + 1)) := rfl
  -- the feet round the holes rise straight
  have hL : ∀ (a b : ℝ), 0 < b → ∀ x ∈ labels (holeRow (g + 1)),
      (segFigure (footColour X Y) x (endPlace g x) 0 1).map (layerMap a b) =
        segFigure (footColour X Y) x (endPlace g x) a (a + b) := fun a b hb x _ => by
    have := segFigure_map (footColour X Y) x (endPlace g x) 0 1 a 0 1 hb
    simp only [one_mul, zero_add, mul_zero, add_zero, mul_one] at this
    exact this
  have hstill : ∀ {b : HoleFoot → ℝ}, (∀ x ∈ labels (holeRow (g + 1)), b x = endPlace g x) →
      ∀ (u w : ℝ), 0 < w →
      (⨆ x ∈ labels (holeRow (g + 1)), (curveFigure (fun s => (
          (stepPath (startPlace g) b (footDepth g) x s).1,
          (stepPath (startPlace g) b (footDepth g) x s).2, s))
        (fun _ => (1, 0, 0)) (outward (footColour X Y x).2)
          (footColour X Y x).1).map (layerMap u w)) =
        ⨆ x ∈ labels (holeRow (g + 1)), segFigure (footColour X Y) x (endPlace g x) u (u + w) :=
    fun {b} hb u w hw => iSup_congr fun x => iSup_congr fun hx => by
      rw [curveFigure_still (footColour X Y) x (hX x hx).1 (hb x hx) (hX x hx).2, hL u w hw x hx]
  have hlegs : ∀ x ∈ labels (holeRow (g + 1)),
      ((segFigure (footColour X Y) x (2 * startPlace g x - 1) (9 / 10 + 1 / 15) 1).map
          (Block.tube fun _ => Block.rHalf)).map (layerMap 0 (1 / 4)) =
        segFigure (footColour X Y) x (endPlace g x) (29 / 120) (1 / 4) := fun x hx => by
    rw [Figure.map_map ((Block.contDiff_tube contDiff_const).differentiable (by simp))
      (differentiable_layerMap _ _), rHalf_then_layer,
      segFigure_map (footColour X Y) x _ _ _ 0 _ _ (by norm_num), ← (hX x hx).1]
    congr 1 <;> ring
  have hlink : (linkArches g X Y).diagram.figure =
      (⨆ j : Fin (g + 1), curveFigure (capCurve g .back j) (fun _ => (1, 0, 0)) (outward false)
          (Y j)) ⊔
        ⨆ x ∈ labels (holeRow (g + 1)), segFigure (footColour X Y) x (endPlace g x) 0 1 :=
    figure_capData X Y g (Or.inl rfl) rfl rfl (mem_slotRow_iff g) _ _ _
  have halone : (linkArchesAlone X Y g).diagram.figure =
      (⨆ j : Fin (g + 1), curveFigure (capCurve g .back j) (fun _ => (1, 0, 0)) (outward false)
          (Y j)) :=
    (figure_capData X Y g (k := .back) (L := labels (linkRow (g + 1))) (l := [])
      _ _ _ _ _ _ _).trans (by simp [footColour])
  have harch : (holeArches g X Y).diagram.figure =
      (⨆ j : Fin (g + 1), curveFigure (capCurve g .left j) (fun _ => (1, 0, 0)) (outward false)
          (X j)) :=
    (figure_capData X Y g (k := .left) (L := labels (holeRow (g + 1))) (l := [])
      _ _ _ _ _ _ _).trans (by simp [footColour])
  have key : ∀ {α : Type (max u v)} [Lattice α] (A Sy Sx Ly Lx AY St DC K T : α),
      ((A ⊔ (DC ⊔ K)) ⊔ ((Sy ⊔ Sx) ⊔ ((Ly ⊔ Lx) ⊔ (AY ⊔ St)))) ⊔ T =
        (A ⊔ (Sy ⊔ (Ly ⊔ AY))) ⊔ (((DC ⊔ (Sx ⊔ (Lx ⊔ St))) ⊔ T) ⊔ K) := by
    intros
    ac_rfl
  simp only [restLanes, slideLanes, figure_stepLanes, happend, iSup_mem_append, Figure.map_sup,
    hlink, halone, harch, map_iSup_mem, figure_holeCoupon X Y g φ φ₀ hφ, map_holeSquare,
    figure_handleDiagram_map, loop_figure_footColour X Y g]
  simp only [Figure.map_iSup]
  rw [(iSup_congr fun x => iSup_congr (hlegs x)),
    hstill (fun x hx => (hX x hx).1) (1 / 4) (1 / 8) (by norm_num),
    hstill (fun _ _ => rfl) (3 / 8) (1 / 16) (by norm_num),
    (iSup_congr fun x => iSup_congr (hL (7 / 16) (1 / 16) (by norm_num) x)), iSup_sup_eq,
    ← iSup_segFigure_join X Y g]
  exact key _ _ _ _ _ _ _ _ _ _

end DefectTQFT.HandlebodyModel

end
