/-
The points of the graph of a local modification in the cube.
-/
import Canon.Lemmas.CGP.Modification.Bigon
import Canon.Lemmas.CGP.Modification.OutsidePush

/-!
# The points of the graph of a local modification

The graph `Γ` of a local modification, drawn in the cube, lies in a rectangle `R` of the plane
`x = 1 / 2` around the centre and in the two ends of the axis below and above it.

## Main definitions and results

* `CGP.bigonSupport f g`: the points of `Γ`.
* `CGP.bigonRectangle`: the rectangle `x = 1 / 2`, `1 / 4 ≤ y ≤ 3 / 4`, `1 / 6 ≤ t ≤ 5 / 6`.
* `CGP.mem_bigonPoints_cases`: where the points of `Γ` lie.
* `CGP.notMem_bigonPoints_of_ray`: a ray from the centre which passes a point of the cube
  outside `R` and off `Γ` does not meet `Γ` afterwards in the cube.
* `CGP.mem_bigonRectangle_cases`: the points of `R` off `Γ` lie at the heights between the two
  coupons, off the two middle ribbons.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace CGP

open RibbonDiagramB

variable {P V W : C} (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P)

/-- The points of the graph `Γ` of a local modification, drawn in the cube. -/
def bigonSupport : Set (ℝ × ℝ × ℝ) :=
  Prod.fst '' (RibbonDiagramB.bigon f g).figure.1 ∪
    ⋃ w ∈ (RibbonDiagramB.bigon f g).figure.2, range w.1

/-- The rectangle of the plane `x = 1 / 2` spanned by the bigon and the two coupons. -/
def bigonRectangle : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 = 1 / 2 ∧ q.2.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ q.2.2 ∈ Icc (1 / 6 : ℝ) (5 / 6)}

/-- The rectangle is compact. -/
theorem isCompact_bigonRectangle : IsCompact bigonRectangle := by
  have h : bigonRectangle =
      ({1 / 2} : Set ℝ) ×ˢ (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (1 / 6 : ℝ) (5 / 6)) := rfl
  rw [h]
  exact isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)

/-- The rectangle lies in the cube. -/
theorem bigonRectangle_subset_Icc : bigonRectangle ⊆ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  rintro q ⟨h1, ⟨h2, h3⟩, h4, h5⟩
  simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one, h1]
  exact ⟨⟨by norm_num, by linarith, by linarith⟩, by norm_num, by linarith, by linarith⟩

/-- A coupon drawn in the cube has one square, in the middle of the cube. -/
theorem figure_coupon_snd_range {X Y : FreeMonoidalCategory (C × Bool)}
    (h : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hw : w ∈ (RibbonDiagramB.coupon X Y h).figure.2) : w.1 = unitSquare.domRestrict square := by
  simp only [RibbonDiagramB.figure, legFigure, Prod.snd_sup, Prod.snd_iSup] at hw
  rcases hw with (hw | hw) | hw
  · exact absurd hw (by simp)
  · exact absurd hw (by simp)
  · rw [mem_singleton_iff.1 hw]

/-- The squares of the coupons of `Γ`. -/
theorem eq_of_mem_figure_bigon_snd {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hw : w ∈ (RibbonDiagramB.bigon f g).figure.2) :
    ∃ b : Bool, w.1 = squeeze b ∘ unitSquare.domRestrict square := by
  rcases hw with ⟨w₀, hw₀, rfl⟩ | ⟨w₀, hw₀, rfl⟩
  · exact ⟨false, congrArg (squeeze false ∘ ·) (figure_coupon_snd_range _ hw₀)⟩
  · exact ⟨true, congrArg (squeeze true ∘ ·) (figure_coupon_snd_range _ hw₀)⟩

/-- **Where the points of `Γ` lie**: on the two ends of the axis, in the squares of the two
coupons, or on one of the two middle ribbons. -/
theorem mem_bigonPoints_cases {q : ℝ × ℝ × ℝ} (hq : q ∈ bigonSupport f g) :
    q.1 = 1 / 2 ∧
      ((q.2.1 = 1 / 2 ∧ (q.2.2 ≤ 1 / 6 ∨ 5 / 6 ≤ q.2.2)) ∨
        (q.2.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
          (q.2.2 ∈ Icc (1 / 6 : ℝ) (1 / 3) ∨ q.2.2 ∈ Icc (2 / 3 : ℝ) (5 / 6))) ∨
        (q.2.2 ∈ Icc (1 / 3 : ℝ) (2 / 3) ∧
          (q.2.1 = 1 / 2 - bigonWidth q.2.2 ∨ q.2.1 = 1 / 2 + bigonWidth q.2.2))) := by
  rcases hq with ⟨z, hz, rfl⟩ | hq
  · rcases mem_figure_bigon f g hz with ⟨-, t, ht, hp⟩ | ⟨-, t, ht, hp, -⟩ | ⟨-, t, ht, hp, -⟩
    · rw [hp]
      exact ⟨rfl, Or.inl ⟨rfl, ht⟩⟩
    · rw [hp]
      exact ⟨rfl, Or.inr (Or.inr ⟨ht, Or.inl rfl⟩)⟩
    · rw [hp]
      exact ⟨rfl, Or.inr (Or.inr ⟨ht, Or.inr rfl⟩)⟩
  · obtain ⟨w, hw, x, rfl⟩ := mem_iUnion₂.1 hq
    obtain ⟨b, hb⟩ := eq_of_mem_figure_bigon_snd f g hw
    rw [hb]
    obtain ⟨⟨a, c⟩, ⟨ha0, ha1⟩, hc0, hc1⟩ := x
    dsimp only at ha0 ha1 hc0 hc1
    refine ⟨rfl, Or.inr (Or.inl ?_)⟩
    cases b
    · refine ⟨⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;>
        simp only [Function.comp_apply, Set.domRestrict_apply, squeeze, square, level,
          Bool.false_eq_true, if_false] <;> linarith
    · refine ⟨⟨?_, ?_⟩, Or.inr ⟨?_, ?_⟩⟩ <;>
        simp only [Function.comp_apply, Set.domRestrict_apply, squeeze, square, level,
          if_true] <;> linarith

/-- The ends of the axis are points of `Γ`. -/
theorem axis_mem_bigonPoints {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 6) ∨ t ∈ Icc (5 / 6 : ℝ) 1) :
    ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ bigonSupport f g := by
  refine Or.inl ?_
  rw [figure_bigon_fst]
  rcases ht with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨_, Or.inl ⟨_, Or.inl ⟨6 * t, ⟨by linarith, by linarith⟩, 1, one_pos, 1, one_pos, 0,
      rfl⟩, rfl⟩, ?_⟩
    rw [one_app, leg_apply]
    simp only [squeeze, level, Bool.false_eq_true, if_false]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show (1 : ℝ) / 2 + legStep false (6 * t) * (1 / 4 - 1 / 2 / 2) = 1 / 2
      ring
    · show (0 + (0 + 6 * t / 3)) / 2 = t
      ring
  · refine ⟨_, Or.inr ⟨_, Or.inr ⟨6 * t - 5, ⟨by linarith, by linarith⟩, 1, one_pos, 1, one_pos, 0,
      rfl⟩, rfl⟩, ?_⟩
    rw [one_app, leg_apply]
    simp only [squeeze, level, if_true]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show (1 : ℝ) / 2 + legStep true (6 * t - 5) * (1 / 4 - 1 / 2 / 2) = 1 / 2
      ring
    · show (1 + (2 / 3 + (6 * t - 5) / 3)) / 2 = t
      ring

/-- The squares of the two coupons consist of points of `Γ`. -/
theorem square_mem_bigonPoints {y t : ℝ} (hy : y ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (ht : t ∈ Icc (1 / 6 : ℝ) (1 / 3) ∨ t ∈ Icc (2 / 3 : ℝ) (5 / 6)) :
    ((1 / 2 : ℝ), y, t) ∈ bigonSupport f g := by
  obtain ⟨h1, h2⟩ := hy
  refine Or.inr ?_
  rcases ht with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · refine mem_iUnion₂.2 ⟨_, lowerSquare_mem_figure_bigon f g,
      ⟨(2 * y - 1 / 2, 6 * t - 1), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩, ?_⟩
    simp only [Function.comp_apply, Set.domRestrict_apply, squeeze, square, level,
      Bool.false_eq_true, if_false]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring
  · refine mem_iUnion₂.2 ⟨_, upperSquare_mem_figure_bigon f g,
      ⟨(2 * y - 1 / 2, 6 * t - 4), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩, ?_⟩
    simp only [Function.comp_apply, Set.domRestrict_apply, squeeze, square, level, if_true]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring

/-- The two middle ribbons consist of points of `Γ`. -/
theorem ribbon_mem_bigonPoints {y t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3))
    (hy : y = 1 / 2 - bigonWidth t ∨ y = 1 / 2 + bigonWidth t) :
    ((1 / 2 : ℝ), y, t) ∈ bigonSupport f g := by
  refine mem_figure_bigon_of_bigonFunction_eq_zero f g (bigonFunction_eq_zero_iff.2 ⟨rfl, ?_⟩)
  rw [bigonCap_of_mem ht]
  rcases hy with rfl | rfl <;> ring

/-- The points of the rectangle off `Γ` lie at the heights between the two coupons, off the two
middle ribbons. -/
theorem mem_bigonRectangle_cases {q : ℝ × ℝ × ℝ} (hq : q ∈ bigonRectangle)
    (hqΓ : q ∉ bigonSupport f g) :
    q.2.2 ∈ Ioo (1 / 3 : ℝ) (2 / 3) ∧ q.2.1 ≠ 1 / 2 - bigonWidth q.2.2 ∧
      q.2.1 ≠ 1 / 2 + bigonWidth q.2.2 := by
  obtain ⟨h1, hy, h3, h4⟩ := hq
  obtain ⟨x, y, t⟩ := q
  dsimp only at h1 hy h3 h4 hqΓ ⊢
  subst h1
  have ht : t ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
    constructor
    · by_contra h
      exact hqΓ (square_mem_bigonPoints f g hy (Or.inl ⟨h3, not_lt.1 h⟩))
    · by_contra h
      exact hqΓ (square_mem_bigonPoints f g hy (Or.inr ⟨not_lt.1 h, h4⟩))
  exact ⟨ht, fun h => hqΓ (ribbon_mem_bigonPoints f g (Ioo_subset_Icc_self ht) (Or.inl h)),
    fun h => hqΓ (ribbon_mem_bigonPoints f g (Ioo_subset_Icc_self ht) (Or.inr h))⟩

/-- **The rays.**  A ray from the centre which passes a point of the cube outside the rectangle
and off `Γ` does not meet `Γ` afterwards in the cube. -/
theorem notMem_bigonPoints_of_ray {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (hqR : q ∉ bigonRectangle) (hqΓ : q ∉ bigonSupport f g) {s : ℝ} (hs : 1 ≤ s)
    (hmem : pushCentre + s • (q - pushCentre) ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    pushCentre + s • (q - pushCentre) ∉ bigonSupport f g := by
  intro h
  obtain ⟨x, y, t⟩ := q
  obtain ⟨h1, h2⟩ := mem_bigonPoints_cases f g h
  simp only [pushCentre, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1 h2
  have hs0 : s ≠ 0 := by linarith
  have hx : x = 1 / 2 := by
    have : s * (x - 1 / 2) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left hs0]
  subst hx
  obtain ⟨⟨-, -, h5⟩, -, -, h6⟩ := hq
  dsimp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h5 h6
  -- the coordinates of a point nearer to the centre are smaller
  have key : ∀ u r : ℝ, |s * u| ≤ r → |u| ≤ r := fun u r hu => by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ s)] at hu
    nlinarith [abs_nonneg u]
  have hrect : |s * (y - 1 / 2)| ≤ 1 / 4 → |s * (t - 1 / 2)| ≤ 1 / 3 → False := fun ha hb => by
    have hy := abs_le.1 (key _ _ ha)
    have ht := abs_le.1 (key _ _ hb)
    exact hqR ⟨rfl, ⟨by dsimp only; linarith, by dsimp only; linarith⟩, by dsimp only; linarith,
      by dsimp only; linarith⟩
  rcases h2 with ⟨hy, -⟩ | ⟨⟨hy1, hy2⟩, ht⟩ | ⟨⟨ht1, ht2⟩, hy⟩
  · have hy' : y = 1 / 2 := by
      have : s * (y - 1 / 2) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hs0]
    subst hy'
    rcases le_or_gt t (1 / 6) with ht | ht
    · exact hqΓ (axis_mem_bigonPoints f g (Or.inl ⟨h5, ht⟩))
    rcases le_or_gt (5 / 6) t with ht' | ht'
    · exact hqΓ (axis_mem_bigonPoints f g (Or.inr ⟨ht', h6⟩))
    exact hqR ⟨rfl, ⟨by norm_num, by norm_num⟩, ht.le, ht'.le⟩
  · refine hrect (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ?_)
    rcases ht with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
  · have hw := bigonWidth_mem (1 / 2 + s * (t - 1 / 2))
    refine hrect (abs_le.2 ?_) (abs_le.2 ⟨by linarith, by linarith⟩)
    rcases hy with hy | hy <;> constructor <;> linarith [hw.1, hw.2]

end CGP
