/-
Two coupons on a loop seen from both sides.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.SlideFigure
import Canon.DefectTQFT.Proofs.RT.Surgery.LoopChart

/-!
# A pair of coupons on a loop

In the column along a loop let `f : G ⟶ a` and `g : a ⟶ G` stand on the loop of colour `G`, beside
a straight strand.  Round the rest of the loop the same figure shows `g` below `f` on the loop of
colour `a`.

## Main definitions

* `DefectTQFT.RT.loopColumn`, `DefectTQFT.RT.loopSlide`: the two charts.
* `DefectTQFT.RT.outArc`, `DefectTQFT.RT.midArc`: what is left of the loop outside them.

## Main results

* `DefectTQFT.RT.IsLoopCoords.slideFigure_eq`: a pair seen in both charts.
* `DefectTQFT.RT.IsLoopCoords.midArc_sup_slide`, `DefectTQFT.RT.IsLoopCoords.outArc_sup_column`:
  the whole loop of one colour in either chart.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB Filter DGGPR
open DGGPR.Spanning (axisPoints columnFigure columnAngle slideAngle columnPair slidePair
  slideDomain strandPoints figureImage_congr figureImage_map)
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.RT

section Angles

/-- The angles outside the column. -/
def outArc : Set Real.Angle :=
  (fun t : ℝ => (t : Real.Angle)) '' Icc (columnAngle 2) (columnAngle (-1) + 2 * π)

/-- The angles outside the chart about the rest of the loop. -/
def midArc : Set Real.Angle :=
  (fun t : ℝ => (columnAngle t : Real.Angle)) '' Icc (5 / 16) (11 / 16)

/-- An interval of a full turn holds all angles. -/
theorem coe_image_Ico_eq_univ (a : ℝ) :
    (fun t : ℝ => (t : Real.Angle)) '' Ico a (a + 2 * π) = univ :=
  eq_univ_of_forall fun x => by
    induction x using Real.Angle.induction_on with
    | _ θ =>
      refine ⟨toIcoMod Real.two_pi_pos a θ, toIcoMod_mem_Ico .., ?_⟩
      rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      exact ⟨-toIcoDiv Real.two_pi_pos a θ, by
        have := self_sub_toIcoMod Real.two_pi_pos a θ
        simp only [zsmul_eq_mul] at this
        push_cast
        linarith⟩

theorem coe_slideAngle_low {t : ℝ} (ht : t ≤ 3 / 8) :
    (slideAngle t : Real.Angle) = columnAngle (15 / 16 + t / 4) := by
  rw [Spanning.slideAngle_low ht]

theorem coe_slideAngle_high {t : ℝ} (ht : 5 / 8 ≤ t) :
    (slideAngle t : Real.Angle) = columnAngle ((t - 3 / 4) / 4) := by
  rw [Spanning.slideAngle_high ht, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

theorem outArc_union_column :
    outArc ∪ (fun t : ℝ => (columnAngle t : Real.Angle)) '' Ioo (-1) 2 = univ := by
  rw [eq_univ_iff_forall]
  intro x
  obtain ⟨θ, ⟨h1, h2⟩, rfl⟩ := (coe_image_Ico_eq_univ (columnAngle (-1))).ge (mem_univ x)
  rcases h1.eq_or_lt with h | h
  · refine Or.inl ⟨θ + 2 * π, ⟨?_, by linarith⟩, by simp [Real.Angle.coe_two_pi]⟩
    simp only [columnAngle] at h ⊢
    linarith [Real.pi_pos]
  rcases lt_or_ge θ (columnAngle 2) with h' | h'
  · obtain ⟨t, ht, rfl⟩ := (Spanning.image_columnAngle_Ioo (-1) 2).ge ⟨h, h'⟩
    exact Or.inr ⟨t, ht, rfl⟩
  · exact Or.inl ⟨θ, ⟨h', h2.le⟩, rfl⟩

theorem midArc_union_slide :
    midArc ∪ (fun t : ℝ => (slideAngle t : Real.Angle)) '' Ioo (-1) 2 = univ := by
  rw [eq_univ_iff_forall]
  intro x
  obtain ⟨θ, ⟨h1, h2⟩, rfl⟩ := (coe_image_Ico_eq_univ (columnAngle (5 / 16))).ge (mem_univ x)
  rcases le_or_gt θ (columnAngle (11 / 16)) with h | h
  · obtain ⟨t, ht, rfl⟩ := (Spanning.image_columnAngle_Icc _ _ (by norm_num)).ge ⟨h1, h⟩
    exact Or.inl ⟨t, ht, rfl⟩
  · have hlo : slideAngle (-1) = columnAngle (11 / 16) := by
      rw [Spanning.slideAngle_low (by norm_num)]
      norm_num
    have hhi : slideAngle 2 = columnAngle (5 / 16) + 2 * π := by
      rw [Spanning.slideAngle_high (by norm_num)]
      norm_num
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo (by norm_num)
      Spanning.continuous_slideAngle.continuousOn
      (show θ ∈ Ioo (slideAngle (-1)) (slideAngle 2) from ⟨hlo.trans_lt h, h2.trans_eq hhi.symm⟩)
    exact Or.inr ⟨t, ht, rfl⟩

theorem outArc_union_ends :
    outArc ∪ (fun t : ℝ => (columnAngle t : Real.Angle)) '' (Ioc (-1) 0 ∪ Ico 1 2) =
      (fun t : ℝ => (slideAngle t : Real.Angle)) '' Icc (1 / 4) (3 / 4) := by
  rw [← image_image (fun t : ℝ => (t : Real.Angle)) slideAngle,
    Spanning.image_slideAngle_middle]
  have hm : ∀ {s t : ℝ}, s ≤ t → columnAngle s ≤ columnAngle t := fun h =>
    Spanning.strictMono_columnAngle.monotone h
  apply Subset.antisymm
  · rintro _ (⟨θ, ⟨h1, h2⟩, rfl⟩ | ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩, rfl⟩)
    · exact ⟨θ, ⟨(hm (by norm_num)).trans h1, h2.trans (by linarith [hm (show (-1:ℝ) ≤ 0 by
        norm_num)])⟩, rfl⟩
    · refine ⟨columnAngle t + 2 * π, ⟨?_, by linarith [hm h2]⟩, by simp [Real.Angle.coe_two_pi]⟩
      have := hm h1.le
      simp only [columnAngle] at this ⊢
      linarith [Real.pi_pos]
    · refine ⟨columnAngle t, ⟨hm h1, ?_⟩, rfl⟩
      have := hm h2.le
      simp only [columnAngle] at this ⊢
      linarith [Real.pi_pos]
  · rintro _ ⟨θ, ⟨h1, h2⟩, rfl⟩
    rcases lt_or_ge θ (columnAngle 2) with h | h
    · obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ :=
        (Spanning.image_columnAngle_Icc 1 2 (by norm_num)).ge ⟨h1, h.le⟩
      exact Or.inr ⟨t, Or.inr ⟨ht, Spanning.strictMono_columnAngle.lt_iff_lt.1 h⟩, rfl⟩
    rcases le_or_gt θ (columnAngle (-1) + 2 * π) with h' | h'
    · exact Or.inl ⟨θ, ⟨h, h'⟩, rfl⟩
    · obtain ⟨t, ⟨ht, ht'⟩, e⟩ := (Spanning.image_columnAngle_Icc (-1) 0 (by norm_num)).ge
        (show θ - 2 * π ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
      refine Or.inr ⟨t, Or.inl ⟨Spanning.strictMono_columnAngle.lt_iff_lt.1 (by linarith), ht'⟩, ?_⟩
      simp [e, Real.Angle.coe_two_pi]

theorem midArc_union_ends :
    midArc ∪ (fun t : ℝ => (slideAngle t : Real.Angle)) '' (Ioc (-1) 0 ∪ Ico 1 2) =
      (fun t : ℝ => (columnAngle t : Real.Angle)) '' Icc (1 / 16) (15 / 16) := by
  apply Subset.antisymm
  · rintro _ (⟨t, ⟨h1, h2⟩, rfl⟩ | ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩, rfl⟩)
    · exact mem_image_of_mem _ ⟨by linarith, by linarith⟩
    · exact ⟨15 / 16 + t / 4, ⟨by linarith, by linarith⟩, (coe_slideAngle_low (by linarith)).symm⟩
    · exact ⟨(t - 3 / 4) / 4, ⟨by linarith, by linarith⟩,
        (coe_slideAngle_high (by linarith)).symm⟩
  · rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩
    rcases lt_or_ge t (5 / 16) with h | h
    · refine Or.inr ⟨4 * t + 3 / 4, Or.inr ⟨by linarith, by linarith⟩, ?_⟩
      show (slideAngle (4 * t + 3 / 4) : Real.Angle) = _
      rw [coe_slideAngle_high (by linarith)]
      ring_nf
    rcases le_or_gt t (11 / 16) with h' | h'
    · exact Or.inl (mem_image_of_mem _ ⟨h, h'⟩)
    · refine Or.inr ⟨4 * t - 15 / 4, Or.inl ⟨by linarith, by linarith⟩, ?_⟩
      show (slideAngle (4 * t - 15 / 4) : Real.Angle) = _
      rw [coe_slideAngle_low (by linarith)]
      ring_nf

end Angles

section Figures

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
  {T : ℝ × ℝ × ℝ → X}

/-- The column with the loop over `(1/2, 1/4)` and the strand beside it. -/
def loopColumn (T : ℝ × ℝ × ℝ → X) : ℝ × ℝ × ℝ → X :=
  T ∘ loopMap columnAngle (fun _ => 1) ∘ fun p => (p.1, 2 * p.2.1, p.2.2)

/-- The chart about the rest of the loop. -/
def loopSlide (T : ℝ × ℝ × ℝ → X) : ℝ × ℝ × ℝ → X :=
  T ∘ loopMap slideAngle fun _ => 1

/-- The part of an interval of heights. -/
def loopPart (T : ℝ × ℝ × ℝ → X) (φ : ℝ → ℝ) (l w : ℝ) : ℝ × ℝ × ℝ → X :=
  T ∘ loopMap (fun t => φ (l + w * t)) fun _ => 1

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
theorem loopColumn_comp_lHalf :
    loopColumn T ∘ Block.tube (fun _ => Block.lHalf) = T ∘ loopMap columnAngle fun _ => 1 :=
  funext fun p => congrArg T (by simp [loopMap, Block.tube, Block.lHalf, Block.app_rect])

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The axis retracted into the left half. -/
theorem map_lHalf_axisPoints (b : C × Bool) :
    Figure.map (Block.tube fun _ => Block.lHalf) (axisPoints b (Ioo (-1) 2), ∅) =
      (strandPoints (1 / 4) b.2 b.1, ∅) := by
  show Figure.map (Block.tube fun _ => Block.rect 0 1 0 (1 / 2))
    (axisPoints b (Ioo (-1) 2), ∅) = _
  rw [Figure.map_tube_rect]
  refine Prod.ext (Set.ext fun z => ?_) (Set.image_empty _)
  constructor
  · rintro ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨t, ht, x, hx, y, hy, w, by norm_num⟩
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, by norm_num⟩

variable (hT : IsLoopCoords o T)

include hT

theorem IsLoopCoords.image_part_comp {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    {Y₁ Y₂ Y₃ : FreeMonoidalCategory (C × Bool)} {l w : ℝ} (m v : ℝ)
    (f : RibbonDiagramB C Y₁ Y₂) (g : RibbonDiagramB C Y₂ Y₃) (hm : l + w / 2 = m)
    (hv : w / 2 = v) :
    Figure.image (𝓡∂ (2 + 1)) (loopPart T φ l w) (f.comp g).figure =
      Figure.image (𝓡∂ (2 + 1)) (loopPart T φ l v) f.figure ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopPart T φ m v) g.figure := by
  subst hm hv
  rw [loopPart, hT.image_comp (φ := fun t => φ (l + w * t)) (ρ := fun _ => 1) f g
    (fun t _ => (hφ _).comp t ((differentiableAt_id.const_mul w).const_add l))
    fun _ _ => differentiableAt_const 1]
  simp only [loopPart]
  congr 4 <;> funext t <;> ring_nf

theorem IsLoopCoords.image_part_id {φ : ℝ → ℝ} (hφ : ∀ t, ∃ d > (0 : ℝ), HasDerivAt φ d t)
    {l w : ℝ} (r : ℝ) (a : C) (hw : 0 < w) (hr : l + w = r) :
    Figure.image (𝓡∂ (2 + 1)) (loopPart T φ l w)
        (RibbonDiagramB.id (FreeMonoidalCategory.of (a, true))).figure =
      (loopArc T (a, true) ((fun t => (φ t : Real.Angle)) '' Icc l r), ∅) := by
  subst hr
  rw [loopPart, hT.image_id (a, true) (fun t _ => ?_) (fun _ _ => differentiableAt_const 1)
    fun _ _ => one_pos]
  · congr 2
    rw [show (fun t => (φ (l + w * t) : Real.Angle)) =
        (fun t => (φ t : Real.Angle)) ∘ (fun t => l + t) ∘ fun t => w * t from rfl,
      Set.image_comp, Set.image_comp, image_mul_left_Icc hw.le zero_le_one,
      image_const_add_Icc]
    simp
  · obtain ⟨d, hd, h⟩ := hφ (l + w * t)
    exact ⟨d * w, mul_pos hd hw, h.comp t
      (by simpa using ((hasDerivAt_id t).const_mul w).const_add l)⟩

theorem IsLoopCoords.image_columnPair {φ : ℝ → ℝ} (hφ : ∀ t, ∃ d > (0 : ℝ), HasDerivAt φ d t)
    {G a : C} (f : G ⟶ a) (g : a ⟶ G) :
    Figure.image (𝓡∂ (2 + 1)) (T ∘ loopMap φ fun _ => 1) (columnPair f g).figure =
      Figure.image (𝓡∂ (2 + 1)) (loopPart T φ 0 (1 / 16))
          (RibbonDiagramB.coupon (.of (G, true)) (.of (a, true)) f).figure ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopPart T φ (15 / 16) (1 / 16))
          (RibbonDiagramB.coupon (.of (a, true)) (.of (G, true)) g).figure ⊔
        (loopArc T (a, true) ((fun t => (φ t : Real.Angle)) '' Icc (1 / 16) (15 / 16)), ∅) := by
  have hd : Differentiable ℝ φ := fun t => (hφ t).elim fun _ h => h.2.differentiableAt
  have e : Icc (1 / 16 : ℝ) (15 / 16) = Icc (1 / 16) (1 / 8) ∪ Icc (1 / 8) (1 / 4) ∪
      Icc (1 / 4) (1 / 2) ∪ Icc (1 / 2) (3 / 4) ∪ Icc (3 / 4) (7 / 8) ∪ Icc (7 / 8) (15 / 16) := by
    norm_num [Icc_union_Icc_eq_Icc]
  rw [show T ∘ loopMap φ (fun _ => 1) = loopPart T φ 0 1 by simp [loopPart], columnPair,
    hT.image_part_comp hd (1 / 2) (1 / 2) (hm := by norm_num) (hv := by norm_num),
    hT.image_part_comp hd (l := 0) (1 / 4) (1 / 4) (hm := by norm_num) (hv := by norm_num),
    hT.image_part_comp hd (l := 0) (1 / 8) (1 / 8) (hm := by norm_num) (hv := by norm_num),
    hT.image_part_comp hd (l := 0) (1 / 16) (1 / 16) (hm := by norm_num) (hv := by norm_num),
    hT.image_part_comp hd (l := 1 / 2) (3 / 4) (1 / 4) (hm := by norm_num) (hv := by norm_num),
    hT.image_part_comp hd (l := 3 / 4) (7 / 8) (1 / 8) (hm := by norm_num) (hv := by norm_num),
    hT.image_part_comp hd (l := 7 / 8) (15 / 16) (1 / 16) (hm := by norm_num) (hv := by norm_num),
    hT.image_part_id hφ (l := 1 / 16) (1 / 8) a (by norm_num) (by norm_num),
    hT.image_part_id hφ (l := 1 / 8) (1 / 4) a (by norm_num) (by norm_num),
    hT.image_part_id hφ (l := 1 / 4) (1 / 2) a (by norm_num) (by norm_num),
    hT.image_part_id hφ (l := 1 / 2) (3 / 4) a (by norm_num) (by norm_num),
    hT.image_part_id hφ (l := 3 / 4) (7 / 8) a (by norm_num) (by norm_num),
    hT.image_part_id hφ (l := 7 / 8) (15 / 16) a (by norm_num) (by norm_num), e]
  simp only [image_union, loopArc_union, Prod.ext_iff, Prod.fst_sup, Prod.snd_sup,
    Set.sup_eq_union]
  constructor <;> ext z <;> simp only [mem_union, mem_empty_iff_false] <;> tauto

theorem IsLoopCoords.image_slidePair {φ : ℝ → ℝ} (hφ : ∀ t, ∃ d > (0 : ℝ), HasDerivAt φ d t)
    {G a : C} (f : G ⟶ a) (g : a ⟶ G) :
    Figure.image (𝓡∂ (2 + 1)) (T ∘ loopMap φ fun _ => 1) (slidePair f g).figure =
      Figure.image (𝓡∂ (2 + 1)) (loopPart T φ 0 (1 / 4))
          (RibbonDiagramB.coupon (.of (a, true)) (.of (G, true)) g).figure ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopPart T φ (3 / 4) (1 / 4))
          (RibbonDiagramB.coupon (.of (G, true)) (.of (a, true)) f).figure ⊔
        (loopArc T (G, true) ((fun t => (φ t : Real.Angle)) '' Icc (1 / 4) (3 / 4)), ∅) := by
  have hd : Differentiable ℝ φ := fun t => (hφ t).elim fun _ h => h.2.differentiableAt
  have e : Icc (1 / 4 : ℝ) (3 / 4) = Icc (1 / 4) (1 / 2) ∪ Icc (1 / 2) (3 / 4) :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [show T ∘ loopMap φ (fun _ => 1) = loopPart T φ 0 1 by simp [loopPart], slidePair,
    hT.image_part_comp hd (1 / 2) (1 / 2) (hm := by norm_num) (hv := by norm_num),
    hT.image_part_comp hd (l := 0) (1 / 4) (1 / 4) (hm := by norm_num) (hv := by norm_num),
    hT.image_part_comp hd (l := 1 / 2) (3 / 4) (1 / 4) (hm := by norm_num) (hv := by norm_num),
    hT.image_part_id hφ (l := 1 / 4) (1 / 2) G (by norm_num) (by norm_num),
    hT.image_part_id hφ (l := 1 / 2) (3 / 4) G (by norm_num) (by norm_num), e]
  simp only [image_union, loopArc_union, Prod.ext_iff, Prod.fst_sup, Prod.snd_sup,
    Set.sup_eq_union]
  constructor <;> ext z <;> simp only [mem_union, mem_empty_iff_false] <;> tauto

/-- An expression on the loop beside a strand, in the column. -/
theorem IsLoopCoords.image_loopColumn {G : C} (p : C × Bool)
    (E : RibbonDiagramB C (.of (G, true)) (.of (G, true))) :
    Figure.image (𝓡∂ (2 + 1)) (loopColumn T)
        (columnFigure (E.tensor (RibbonDiagramB.id (.of p)))) =
      Figure.image (𝓡∂ (2 + 1)) (T ∘ loopMap columnAngle fun _ => 1) (columnFigure E) ⊔
        (pushPoint (loopColumn T) '' strandPoints (3 / 4) p.2 p.1, ∅) := by
  have hd : ∀ q : ℝ × ℝ × ℝ, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      ((T ∘ loopMap columnAngle fun _ => 1) ∘ fun q => (q.1, 2 * q.2.1, q.2.2)) q :=
    fun q => (hT.mdifferentiableAt_chart (p := (q.1, 2 * q.2.1, q.2.2))
      (Spanning.hasDerivAt_columnAngle _).differentiableAt (differentiableAt_const _)).comp q
        (by fun_prop : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => (q.1, 2 * q.2.1, q.2.2))
          q).mdifferentiableAt
  rw [Spanning.columnFigure_tensor_id, Spanning.image_sup,
    figureImage_map (X := X) (φ := loopColumn T) (fun z _ => hd _)
      ((Block.contDiff_tube contDiff_const).differentiable (by simp)),
    loopColumn_comp_lHalf, Spanning.columnFigure_id_point, Spanning.map_rHalf_axisPoints]
  exact congrArg _ (Prod.ext rfl (eq_empty_of_forall_notMem fun w hw => hw.elim fun _ h => h.1))

/-- **A pair in the column is one in the chart about the rest of the loop.** -/
theorem IsLoopCoords.slideFigure_eq {G a : C} (f : G ⟶ a) (g : a ⟶ G) :
    (loopArc T (G, true) outArc, ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (T ∘ loopMap columnAngle fun _ => 1)
          (columnFigure (columnPair f g)) =
      ((loopArc T (a, true) midArc, ∅) : BordismFigure C X) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopSlide T) (columnFigure (slidePair f g)) := by
  have hc : ∀ t, ∃ d > (0 : ℝ), HasDerivAt columnAngle d t := fun t =>
    ⟨_, by positivity, Spanning.hasDerivAt_columnAngle t⟩
  have hs := Spanning.hasDerivAt_slideAngle
  rw [hT.image_columnFigure (G, true) _ (fun t _ => hc t) (fun _ _ => differentiableAt_const 1)
      (fun _ _ => one_pos), hT.image_columnPair hc, loopSlide,
    hT.image_columnFigure (a, true) _ (fun t _ => hs t) (fun _ _ => differentiableAt_const 1)
      (fun _ _ => one_pos), hT.image_slidePair hs]
  have hι : Figure.image (𝓡∂ (2 + 1)) (loopPart T slideAngle 0 (1 / 4))
      (RibbonDiagramB.coupon (.of (a, true)) (.of (G, true)) g).figure =
      Figure.image (𝓡∂ (2 + 1)) (loopPart T columnAngle (15 / 16) (1 / 16))
        (RibbonDiagramB.coupon (.of (a, true)) (.of (G, true)) g).figure := by
    have key : ∀ p : ℝ × ℝ × ℝ, p.2.2 < 3 / 2 →
        loopPart T slideAngle 0 (1 / 4) p = loopPart T columnAngle (15 / 16) (1 / 16) p :=
      fun p hp => (hT.eq_iff _ _).2 ⟨(coe_slideAngle_low (by linarith)).trans
        (by simp only [loopMap]; ring_nf), rfl⟩
    exact figureImage_congr (fun z hz => Filter.eventually_of_mem
      ((isOpen_Iio.preimage (continuous_snd.comp continuous_snd)).mem_nhds
        (show z.1.2.2 < 3 / 2 by linarith [(Spanning.fst_mem_closedCube _ hz).2.2])) key)
      fun w hw q => key _ (by linarith [(Spanning.snd_mem_closedCube _ hw q).2.2])
  have hπ : Figure.image (𝓡∂ (2 + 1)) (loopPart T slideAngle (3 / 4) (1 / 4))
      (RibbonDiagramB.coupon (.of (G, true)) (.of (a, true)) f).figure =
      Figure.image (𝓡∂ (2 + 1)) (loopPart T columnAngle 0 (1 / 16))
        (RibbonDiagramB.coupon (.of (G, true)) (.of (a, true)) f).figure := by
    have key : ∀ p : ℝ × ℝ × ℝ, -1 / 2 < p.2.2 →
        loopPart T slideAngle (3 / 4) (1 / 4) p = loopPart T columnAngle 0 (1 / 16) p :=
      fun p hp => (hT.eq_iff _ _).2 ⟨(coe_slideAngle_high (by linarith)).trans
        (by simp only [loopMap]; ring_nf), rfl⟩
    exact figureImage_congr (fun z hz => Filter.eventually_of_mem
      ((isOpen_Ioi.preimage (continuous_snd.comp continuous_snd)).mem_nhds
        (show -1 / 2 < z.1.2.2 by linarith [(Spanning.fst_mem_closedCube _ hz).2.1])) key)
      fun w hw q => key _ (by linarith [(Spanning.snd_mem_closedCube _ hw q).2.1])
  have hG : loopArc T (G, true) ((fun t : ℝ => (slideAngle t : Real.Angle)) '' Icc (1 / 4) (3 / 4))
      = loopArc T (G, true) outArc ∪ loopArc T (G, true)
        ((fun t : ℝ => (columnAngle t : Real.Angle)) '' (Ioc (-1) 0 ∪ Ico 1 2)) := by
    rw [← loopArc_union, outArc_union_ends]
  have hA : loopArc T (a, true)
      ((fun t : ℝ => (columnAngle t : Real.Angle)) '' Icc (1 / 16) (15 / 16)) =
      loopArc T (a, true) midArc ∪ loopArc T (a, true)
        ((fun t : ℝ => (slideAngle t : Real.Angle)) '' (Ioc (-1) 0 ∪ Ico 1 2)) := by
    rw [← loopArc_union, midArc_union_ends]
  rw [hι, hπ, hG, hA]
  generalize Figure.image (𝓡∂ (2 + 1)) (loopPart T columnAngle 0 (1 / 16))
    (RibbonDiagramB.coupon (.of (G, true)) (.of (a, true)) f).figure = P
  generalize Figure.image (𝓡∂ (2 + 1)) (loopPart T columnAngle (15 / 16) (1 / 16))
    (RibbonDiagramB.coupon (.of (a, true)) (.of (G, true)) g).figure = Q
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sup, Prod.snd_sup, Set.sup_eq_union] <;> ext z <;>
    simp only [mem_union, mem_empty_iff_false] <;> tauto

/-- The whole loop of one colour, in the chart about the rest of it. -/
theorem IsLoopCoords.midArc_sup_slide (a : C) :
    ((loopArc T (a, true) midArc, ∅) : BordismFigure C X) ⊔ Figure.image (𝓡∂ (2 + 1)) (loopSlide T)
      (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of (a, true)))) =
      (loopArc T (a, true) univ, ∅) := by
  rw [Spanning.columnFigure_id_point, ← midArc_union_slide, loopArc_union]
  refine Prod.ext (congrArg (_ ∪ ·) ?_) ?_
  · exact hT.image_axisPoints _ (fun t _ => Spanning.hasDerivAt_slideAngle t)
      (fun _ _ => differentiableAt_const 1) fun _ _ => one_pos
  · exact (empty_union _).trans (eq_empty_of_forall_notMem fun w hw => hw.elim fun _ h => h.1)

/-- The whole loop of colour `G` and the strand, in the column. -/
theorem IsLoopCoords.outArc_sup_column (G : C) (p : C × Bool) :
    ((loopArc T (G, true) outArc, ∅) : BordismFigure C X) ⊔ Figure.image (𝓡∂ (2 + 1)) (loopColumn T)
      (columnFigure (RibbonDiagramB.id
        (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)))) =
      (loopArc T (G, true) univ ∪ pushPoint (loopColumn T) '' strandPoints (3 / 4) p.2 p.1, ∅) := by
  have e := hT.image_loopColumn p (RibbonDiagramB.id (.of (G, true)))
  have hpair : columnFigure (RibbonDiagramB.id
      (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))) =
      columnFigure ((RibbonDiagramB.id (.of (G, true))).tensor (RibbonDiagramB.id (.of p))) := by
    rw [Spanning.columnFigure_tensor_id, Spanning.columnFigure_id_pair,
      Spanning.columnFigure_id_point, Spanning.columnFigure_id_point, map_lHalf_axisPoints,
      Spanning.map_rHalf_axisPoints]
    exact Prod.ext rfl (empty_union _).symm
  rw [hpair, e, Spanning.columnFigure_id_point, ← outArc_union_column, loopArc_union]
  refine Prod.ext ?_ ?_
  · show _ ∪ (pushPoint _ '' axisPoints _ _ ∪ _) = _
    rw [hT.image_axisPoints _ (fun t _ => ⟨_, by positivity, Spanning.hasDerivAt_columnAngle t⟩)
      (fun _ _ => differentiableAt_const 1) fun _ _ => one_pos, union_assoc]
  · exact eq_empty_of_forall_notMem fun w hw => hw.elim id fun h => h.elim
      (fun ⟨_, h', _⟩ => h') id

end Figures

end DefectTQFT.RT

end
