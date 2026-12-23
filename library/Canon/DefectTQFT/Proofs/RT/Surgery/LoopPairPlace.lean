/-
A pair of coupons at given places of a loop.
-/
import Canon.DefectTQFT.Proofs.RT.Surgery.LoopPair
import Canon.Lemmas.LatticeConjectures.Skein.Loop.SameCoupon
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A pair of coupons at given places of a loop

The two coupons of `IsLoopCoords.exists_pair` may be any two rectangles across the loop, one after
the other within less than a turn.

## Main definitions

* `DefectTQFT.RT.loopRect T u v r`: the rectangle across the loop between two angles, of the
  breadth `r`.

## Main results

* `DefectTQFT.RT.IsLoopCoords.image_coupon`: a coupon drawn along the loop.
* `DefectTQFT.RT.IsLoopCoords.exists_placedPair`: the pair at given rectangles and its vector.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB DGGPR Real
open DGGPR.Spanning (column columnSlab axisPoints)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.RT

section Coords

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
  {T : ℝ × ℝ × ℝ → X}

/-- The rectangle across the loop over the angles from `u` to `v`, of the breadth `r`, in the
plane of the last two of the coordinates with the middle one zero. -/
def loopRect (T : ℝ × ℝ × ℝ → X) (u v r : ℝ) (q : unitSquare) : X :=
  T (u + (v - u) * (q : ℝ × ℝ).2, 0, r * ((q : ℝ × ℝ).1 - 1 / 2))

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
/-- A square drawn in a chart whose angle rises and whose breadth stands is a rectangle. -/
theorem isSameCoupon_loopRect {φ ρ : ℝ → ℝ} {l h r : ℝ} (hlh : l < h)
    (hφ : StrictMonoOn φ (Icc l h)) (hc : ContinuousOn φ (Icc l h))
    (hρ : ∀ t ∈ Icc l h, ρ t = 2 * r) (g : ℝ → ℝ) (hg : ∀ y, g y = l + (h - l) * y) :
    IsSameCoupon (loopRect T (φ l) (φ h) r) fun q : unitSquare =>
      T (φ (g (q : ℝ × ℝ).2), 0, ρ (g (q : ℝ × ℝ).2) * ((q : ℝ × ℝ).1 / 2 - 1 / 4)) := by
  have hgI : MapsTo g (Icc 0 1) (Icc l h) := fun y hy => by
    rw [hg]
    constructor <;> nlinarith [hy.1, hy.2]
  have hlt : φ l < φ h := hφ (left_mem_Icc.2 hlh.le) (right_mem_Icc.2 hlh.le) hlh
  have hs : StrictMonoOn (fun y => (φ (g y) - φ l) / (φ h - φ l)) (Icc 0 1) := fun y hy z hz hyz =>
    div_lt_div_of_pos_right (sub_lt_sub_right
      (hφ (hgI hy) (hgI hz) (by rw [hg, hg]; nlinarith)) _) (sub_pos.2 hlt)
  refine LatticeConjectures.Skein.isSameCoupon_of_height hs ?_ ?_ ?_ (fun q => ?_) fun q => ?_
  · refine ((hc.comp ?_ hgI).sub continuousOn_const).div_const _
    rw [funext hg]
    fun_prop
  · simp [hg]
  · show (φ (g 1) - φ l) / (φ h - φ l) = 1
    rw [hg, mul_one, add_sub_cancel, div_self (sub_pos.2 hlt).ne']
  · obtain ⟨hx, hy⟩ := q.2
    refine ⟨hx, div_nonneg ?_ (sub_pos.2 hlt).le, (div_le_one (sub_pos.2 hlt)).2 ?_⟩
    · linarith [hφ.monotoneOn (left_mem_Icc.2 hlh.le) (hgI hy) (hgI hy).1]
    · linarith [hφ.monotoneOn (hgI hy) (right_mem_Icc.2 hlh.le) (hgI hy).2]
  · refine congrArg T (Prod.ext ?_ (Prod.ext rfl ?_))
    · show φ _ = φ l + (φ h - φ l) * ((φ _ - φ l) / (φ h - φ l))
      rw [mul_div_cancel₀ _ (sub_pos.2 hlt).ne', add_sub_cancel]
    · show ρ _ * _ = r * ((q : ℝ × ℝ).1 - 1 / 2)
      rw [hρ _ (hgI q.2.2)]
      ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A coupon drawn along a loop** is a square between two arcs. -/
theorem IsLoopCoords.image_coupon (hT : IsLoopCoords o T) {φ ρ : ℝ → ℝ} (a b : C × Bool)
    (f : RibbonDiagramB.obj (.of a) ⟶ RibbonDiagramB.obj (.of b))
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d > (0 : ℝ), HasDerivAt φ d t)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ ρ t) (hρ0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ρ t) :
    Figure.image (𝓡∂ (2 + 1)) (T ∘ loopMap φ ρ)
        (RibbonDiagramB.coupon (.of a) (.of b) f).figure =
      (loopArc T a ((fun t => (φ t : Real.Angle)) '' Icc 0 (1 / 3)) ∪
          loopArc T b ((fun t => (φ t : Real.Angle)) '' Icc (2 / 3) 1),
        {w | w.2 = Arrow.mk f ∧ IsSameCoupon (fun q : unitSquare =>
          T (φ (1 / 3 + (q : ℝ × ℝ).2 / 3), 0,
            ρ (1 / 3 + (q : ℝ × ℝ).2 / 3) * ((q : ℝ × ℝ).1 / 2 - 1 / 4))) w.1}) := by
  have hleg : ∀ (top : Bool) (c : C × Bool), (RibbonDiagramB.legFigure top Block.one c).1 =
      axisPoints c (Icc (if top then 2 / 3 else 0) ((if top then 2 / 3 else 0) + 1 / 3)) := by
    intro top c
    have e : ∀ s, RibbonDiagramB.leg top (Block.one.app (1 / 2, 1 / 2)).2 s =
        (1 / 2, 1 / 2, (if top then 2 / 3 else 0) + s / 3) := fun s => by
      simp only [RibbonDiagramB.leg, Block.one, Block.app]
      norm_num
    have hd : ∀ s, deriv (RibbonDiagramB.leg top (Block.one.app (1 / 2, 1 / 2)).2) s =
        ((0 : ℝ), (0 : ℝ), (1 / 3 : ℝ)) := fun s => by
      rw [funext e]
      exact ((hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk
        (((hasDerivAt_id s).div_const 3).const_add _))).deriv.trans rfl
    ext z
    simp only [RibbonDiagramB.legFigure, axisPoints, mem_ofPred_eq, e, hd]
    constructor
    · rintro ⟨s, hs, x, hx, y, hy, w, rfl⟩
      refine ⟨(if top then 2 / 3 else 0) + s / 3, ⟨by linarith [hs.1], by linarith [hs.2]⟩, x / 3,
        by positivity, y, hy, w / 3, ?_⟩
      simp
      ring_nf
      trivial
    · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
      refine ⟨3 * (t - if top then 2 / 3 else 0), ⟨by linarith [ht.1], by linarith [ht.2]⟩, 3 * x,
        by positivity, y, hy, 3 * w, ?_⟩
      simp
      ring_nf
      trivial
  have h1 : ∀ J ⊆ Icc (0 : ℝ) 1, ∀ c : C × Bool, pushPoint (T ∘ loopMap φ ρ) '' axisPoints c J =
      loopArc T c ((fun t => (φ t : Real.Angle)) '' J) := fun J hJ c =>
    hT.image_axisPoints c (fun t ht => hφ t (hJ ht)) (fun t ht => hρ t (hJ ht))
      fun t ht => hρ0 t (hJ ht)
  have hfig : (RibbonDiagramB.coupon (.of a) (.of b) f).figure =
      (axisPoints a (Icc 0 (1 / 3)) ∪ axisPoints b (Icc (2 / 3) 1),
        {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk f)}) := by
    simp only [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends,
      List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, iSup_iSup_eq_left]
    refine Prod.ext ?_ ?_
    · show ((RibbonDiagramB.legFigure false _ a).1 ∪ (RibbonDiagramB.legFigure true _ b).1) ∪ ∅ = _
      rw [union_empty, hleg, hleg]
      norm_num
    · show (∅ ∪ ∅) ∪ {_} = ({_} : Set _)
      rw [union_empty, empty_union]
      rw [RibbonDiagramB.rowIso, RibbonDiagramB.rowIso, Iso.refl_hom, Iso.refl_inv]
      erw [Category.id_comp, Category.comp_id]
      rfl
  rw [hfig]
  refine Prod.ext ?_ (Set.ext fun w => ?_)
  · show pushPoint (T ∘ loopMap φ ρ) '' _ = _
    rw [image_union, h1 (Icc 0 (1 / 3)) (Icc_subset_Icc_right (by norm_num)),
      h1 (Icc (2 / 3) 1) (Icc_subset_Icc_left (by norm_num))]
  · have e : (T ∘ loopMap φ ρ) ∘ unitSquare.domRestrict RibbonDiagramB.square =
        fun q : unitSquare => T (φ (1 / 3 + (q : ℝ × ℝ).2 / 3), 0,
          ρ (1 / 3 + (q : ℝ × ℝ).2 / 3) * ((q : ℝ × ℝ).1 / 2 - 1 / 4)) := funext fun q => by
      simp only [Function.comp_apply, Set.domRestrict_apply, RibbonDiagramB.square, loopMap]
      refine congrArg T (Prod.ext rfl (Prod.ext ?_ ?_)) <;> dsimp only <;> ring
    constructor
    · rintro ⟨_, rfl, h2, h3⟩
      exact ⟨h2, e ▸ h3⟩
    · rintro ⟨h2, h3⟩
      exact ⟨_, rfl, h2, e ▸ h3⟩

end Coords

/-- An angle along the chart which takes four given values. -/
theorem exists_angle {u₁ u₂ u₃ u₄ m : ℝ} (h₁₂ : u₁ < u₂) (h₂₃ : u₂ < u₃) (h₃₄ : u₃ < u₄)
    (hm : 0 < m) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, ∃ d > (0 : ℝ), HasDerivAt φ d t) ∧ StrictMono φ ∧
      (φ (1 / 12) = u₁ ∧ φ (1 / 6) = u₂ ∧ φ (2 / 3) = u₃ ∧ φ (5 / 6) = u₄) ∧
      ∀ t ∈ Ioo (-2 : ℝ) 3, φ t ∈ Icc (u₁ - m) (u₄ + m) := by
  obtain ⟨l, hl0, hl1, hl2, hl3, hl4⟩ : ∃ l > (0 : ℝ), l / 12 ≤ u₂ - u₁ ∧ l / 2 ≤ u₃ - u₂ ∧
      l / 6 ≤ u₄ - u₃ ∧ 3 * l ≤ m := by
    refine ⟨min (min (u₂ - u₁) (u₃ - u₂)) (min (u₄ - u₃) (m / 3)), ?_, ?_, ?_, ?_, ?_⟩
    · simp only [gt_iff_lt, lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    all_goals
      have h1 := min_le_left (min (u₂ - u₁) (u₃ - u₂)) (min (u₄ - u₃) (m / 3))
      have h2 := min_le_right (min (u₂ - u₁) (u₃ - u₂)) (min (u₄ - u₃) (m / 3))
      linarith [min_le_left (u₂ - u₁) (u₃ - u₂), min_le_right (u₂ - u₁) (u₃ - u₂),
        min_le_left (u₄ - u₃) (m / 3), min_le_right (u₄ - u₃) (m / 3)]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun t => u₁ + l * (t - 1 / 12) +
      (u₂ - u₁ - l / 12) * smoothTransition ((t - 1 / 12) * 12) +
      (u₃ - u₂ - l / 2) * smoothTransition ((t - 1 / 6) * 2) +
      (u₄ - u₃ - l / 6) * smoothTransition ((t - 2 / 3) * 6) := ⟨_, rfl⟩
  have hst : ∀ x c : ℝ, ContDiff ℝ ∞ fun t : ℝ => smoothTransition ((t - x) * c) := fun x c =>
    smoothTransition.contDiff.comp (by fun_prop)
  have hφs : ContDiff ℝ ∞ φ := by
    rw [hφ]
    exact (((contDiff_const.add (by fun_prop)).add (contDiff_const.mul (hst _ _))).add
      (contDiff_const.mul (hst _ _))).add (contDiff_const.mul (hst _ _))
  have hd : ∀ t, ∃ d > (0 : ℝ), HasDerivAt φ d t := fun t => by
    have key : ∀ x c : ℝ, 0 ≤ c → 0 ≤ deriv (fun t : ℝ => smoothTransition ((t - x) * c)) t :=
      fun x c hc => (smoothTransition.monotone.comp fun s s' h =>
        mul_le_mul_of_nonneg_right (sub_le_sub_right h x) hc).deriv_nonneg
    have hh : ∀ x c : ℝ, HasDerivAt (fun t : ℝ => smoothTransition ((t - x) * c))
        (deriv (fun t : ℝ => smoothTransition ((t - x) * c)) t) t := fun x c =>
      ((hst x c).differentiable (by simp) t).hasDerivAt
    obtain ⟨F, hF⟩ : ∃ F, F = φ := ⟨_, rfl⟩
    rw [← hF]
    rw [hφ] at hF
    subst hF
    refine ⟨_, ?_, ((((((hasDerivAt_id t).sub_const (1 / 12)).const_mul l).const_add u₁).add
      ((hh (1 / 12) 12).const_mul (u₂ - u₁ - l / 12))).add
      ((hh (1 / 6) 2).const_mul (u₃ - u₂ - l / 2))).add
      ((hh (2 / 3) 6).const_mul (u₄ - u₃ - l / 6))⟩
    have h1 := mul_nonneg (sub_nonneg.2 hl1) (key (1 / 12) 12 (by norm_num))
    have h2 := mul_nonneg (sub_nonneg.2 hl2) (key (1 / 6) 2 (by norm_num))
    have h3 := mul_nonneg (sub_nonneg.2 hl3) (key (2 / 3) 6 (by norm_num))
    linarith
  have hmono : StrictMono φ := strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd0, h⟩ := hd t
    rwa [h.deriv]
  have hv : φ (1 / 12) = u₁ ∧ φ (1 / 6) = u₂ ∧ φ (2 / 3) = u₃ ∧ φ (5 / 6) = u₄ := by
    subst hφ
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> norm_num [smoothTransition.zero_of_nonpos,
      smoothTransition.one_of_one_le] <;> linarith
  have hbound : ∀ t ∈ Ioo (-2 : ℝ) 3, φ t ∈ Icc (u₁ - m) (u₄ + m) := fun t ht => by
    subst hφ
    have a1 := smoothTransition.nonneg ((t - 1 / 12) * 12)
    have a2 := smoothTransition.le_one ((t - 1 / 12) * 12)
    have b1 := smoothTransition.nonneg ((t - 1 / 6) * 2)
    have b2 := smoothTransition.le_one ((t - 1 / 6) * 2)
    have c1 := smoothTransition.nonneg ((t - 2 / 3) * 6)
    have c2 := smoothTransition.le_one ((t - 2 / 3) * 6)
    constructor <;> dsimp only <;> nlinarith [ht.1, ht.2,
      mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 hl1), mul_le_mul_of_nonneg_left b2
      (sub_nonneg.2 hl2), mul_le_mul_of_nonneg_left c2 (sub_nonneg.2 hl3)]
  exact ⟨φ, hφs, hd, hmono, hv, hbound⟩

/-- A breadth along the chart which stands at two given values. -/
theorem exists_breadth {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, 0 < ρ t ∧ ρ t ≤ 2 * max r₁ r₂) ∧
      (∀ t ∈ Icc (1 / 12 : ℝ) (1 / 6), ρ t = 2 * r₁) ∧
      ∀ t ∈ Icc (2 / 3 : ℝ) (5 / 6), ρ t = 2 * r₂ := by
  refine ⟨fun t => 2 * r₁ + (2 * r₂ - 2 * r₁) * smoothTransition ((t - 1 / 6) * 2),
    contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))),
    fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := smoothTransition.nonneg ((t - 1 / 6) * 2)
    have h2 := smoothTransition.le_one ((t - 1 / 6) * 2)
    have h3 := le_max_left r₁ r₂
    have h4 := le_max_right r₁ r₂
    constructor <;> rcases le_total r₁ r₂ with h | h <;> nlinarith
  · dsimp only
    rw [smoothTransition.zero_of_nonpos (x := (t - 1 / 6) * 2) (by linarith [ht.2])]
    ring
  · dsimp only
    rw [smoothTransition.one_of_one_le (x := (t - 1 / 6) * 2) (by linarith [ht.1])]
    ring

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **A pair of coupons at given rectangles of a loop.**  Up the angle the first, from `a` to `b`,
is met at `u₁` and left at `u₂`, the second at `u₃` and `u₄`. -/
theorem IsLoopCoords.exists_placedPair (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {S : DecoratedSurface C}
    {B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
    {T : ℝ × ℝ × ℝ → B.carrier} (hT : IsLoopCoords B.orientation T) {u₁ u₂ u₃ u₄ m : ℝ}
    (h₁₂ : u₁ < u₂) (h₂₃ : u₂ < u₃) (h₃₄ : u₃ < u₄) (hm : 0 < m)
    (hturn : u₄ - u₁ + 2 * m < 2 * π) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {a b : C × Bool}
    (f : RibbonDiagramB.obj (.of a) ⟶ RibbonDiagramB.obj (.of b))
    (g : RibbonDiagramB.obj (.of b) ⟶ RibbonDiagramB.obj (.of a)) (c : k)
    (hfg : f ≫ g = c • 𝟙 (RibbonDiagramB.obj (.of a))) (R : BordismFigure C B.carrier)
    (hR : ∀ x p q, x ∈ Icc (u₁ - m) (u₄ + m) → |p| ≤ max r₁ r₂ → |q| ≤ max r₁ r₂ →
      (∀ z ∈ R.1, z.1 ≠ T (x, p, q)) ∧ ∀ w ∈ R.2, ∀ s, w.1 s ≠ T (x, p, q)) (n : ℤ)
    (M₀ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S) B)
    (hM₀ : M₀.figure = R ⊔ (loopArc T a univ, ∅)) :
    ∃ M : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S) B,
      M.figure = R ⊔ (loopArc T a ((fun t : ℝ => (t : Real.Angle)) '' Ioo u₁ u₄)ᶜ ∪
          loopArc T b ((fun t : ℝ => (t : Real.Angle)) '' Icc u₂ u₃),
        {w | w.2 = Arrow.mk f ∧ IsSameCoupon (loopRect T u₁ u₂ r₁) w.1 ∨
          w.2 = Arrow.mk g ∧ IsSameCoupon (loopRect T u₃ u₄ r₂) w.1}) ∧
      fillingVector Z.map Z.unit ⟨B, M, n⟩ = c • fillingVector Z.map Z.unit ⟨B, M₀, n⟩ := by
  obtain ⟨φ, hφs, hd, hmono, hv, hbound⟩ := exists_angle h₁₂ h₂₃ h₃₄ hm
  obtain ⟨ρ, hρs, hρ0, hρv⟩ := exists_breadth hr₁ hr₂
  have hbox : ∀ x : ℝ × ℝ × ℝ, x ∈ column → φ x.2.2 ∈ Icc (u₁ - m) (u₄ + m) ∧
      |(loopMap φ ρ x).2.1| ≤ max r₁ r₂ ∧ |(loopMap φ ρ x).2.2| ≤ max r₁ r₂ := fun x hx => by
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hx
    obtain ⟨k0, k1⟩ := hρ0 x.2.2
    refine ⟨hbound _ ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;>
      refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [loopMap] <;> nlinarith
  obtain ⟨M, hM, hvec⟩ := hT.exists_pair hθ hD Z (φ := φ) (ρ := ρ) (I := Ioo (-2) 3) isOpen_Ioo
    (Icc_subset_Ioo (by norm_num) (by norm_num)) hφs.contDiffOn hρs.contDiffOn (fun t _ => hd t)
    (hmono.strictMonoOn _) (fun t _ => (hρ0 t).1) (fun s hs t ht => by
      linarith [(hbound s hs).2, (hbound t ht).1]) f g c hfg R (fun z hz => by
      rintro ⟨x, hx, e⟩
      obtain ⟨h1, h2, h3⟩ := hbox x (Spanning.columnSlab_subset_column hx)
      exact (hR _ _ _ h1 h2 h3).1 z hz e.symm) (fun w hw s => by
      rintro ⟨x, hx, e⟩
      obtain ⟨h1, h2, h3⟩ := hbox x hx
      exact (hR _ _ _ h1 h2 h3).2 w hw s e.symm) n M₀ hM₀
  refine ⟨M, hM.trans ?_, hvec⟩
  -- the parts of the chart
  have hdq : ∀ (l w : ℝ), 0 < w → ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ d > (0 : ℝ), HasDerivAt (fun s => φ (l + w * s)) d t := fun l w hw t _ => by
    obtain ⟨d, hd0, h⟩ := hd (l + w * t)
    exact ⟨d * w, mul_pos hd0 hw,
      h.comp t (by simpa using ((hasDerivAt_id t).const_mul w).const_add l)⟩
  have hρd : ∀ (l w : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun s => ρ (l + w * s)) t :=
    fun l w t _ => ((hρs.comp (by fun_prop)).differentiable (by simp)) t
  have harc : ∀ l w c d : ℝ, 0 < w →
      (fun t => (φ (l + w * t) : Real.Angle)) '' Icc c d =
        (fun t => (φ t : Real.Angle)) '' Icc (l + w * c) (l + w * d) := fun l w c d hw => by
    rw [← image_const_add_Icc, ← image_mul_left_Icc' hw, image_image, image_image]
  have hrect : ∀ (l h : ℝ) (r : ℝ), l < h → (∀ t ∈ Icc l h, ρ t = 2 * r) →
      ∀ (w : unitSquare → B.carrier), IsSameCoupon (fun q : unitSquare =>
        T (φ (l + (h - l) * (q : ℝ × ℝ).2), 0,
          ρ (l + (h - l) * (q : ℝ × ℝ).2) * ((q : ℝ × ℝ).1 / 2 - 1 / 4))) w ↔
        IsSameCoupon (loopRect T (φ l) (φ h) r) w := fun l h r hlh hρl w => by
    have key := isSameCoupon_loopRect (T := T) hlh (hmono.strictMonoOn _)
      hφs.continuous.continuousOn hρl (fun y => l + (h - l) * y) fun _ => rfl
    exact ⟨key.trans, key.symm.trans⟩
  rw [show (fun t => φ (t / 4)) = fun s => φ (0 + 1 / 4 * s) from funext fun s => by ring_nf,
    show (fun t => ρ (t / 4)) = fun s => ρ (0 + 1 / 4 * s) from funext fun s => by ring_nf,
    show (fun t => φ ((1 + t) / 2)) = fun s => φ (1 / 2 + 1 / 2 * s) from
      funext fun s => by ring_nf,
    show (fun t => ρ ((1 + t) / 2)) = fun s => ρ (1 / 2 + 1 / 2 * s) from
      funext fun s => by ring_nf,
    hT.image_coupon a b f (hdq _ _ (by norm_num)) (hρd _ _) (fun t _ => (hρ0 _).1),
    hT.image_coupon b a g (hdq _ _ (by norm_num)) (hρd _ _) (fun t _ => (hρ0 _).1),
    harc 0 (1 / 4) _ _ (by norm_num), harc 0 (1 / 4) _ _ (by norm_num),
    harc (1 / 2) (1 / 2) _ _ (by norm_num), harc (1 / 2) (1 / 2) _ _ (by norm_num)]
  have hIoo : (fun t : ℝ => (t : Real.Angle)) '' Ioo u₁ u₄ =
      (fun t => (φ t : Real.Angle)) '' Ioo (1 / 12) (5 / 6) := by
    rw [← hv.1, ← hv.2.2.2, show (fun t => (φ t : Real.Angle)) = (fun t : ℝ => (t : Real.Angle)) ∘ φ
      from rfl,
      Set.image_comp]
    refine congrArg _ (Subset.antisymm ?_ (image_subset_iff.2 fun t ht =>
      ⟨hmono ht.1, hmono ht.2⟩))
    exact intermediate_value_Ioo (by norm_num) hφs.continuous.continuousOn
  have hIcc : (fun t : ℝ => (t : Real.Angle)) '' Icc u₂ u₃ =
      (fun t => (φ t : Real.Angle)) '' Icc (1 / 6) (2 / 3) := by
    rw [← hv.2.1, ← hv.2.2.1,
      show (fun t => (φ t : Real.Angle)) = (fun t : ℝ => (t : Real.Angle)) ∘ φ from rfl,
      Set.image_comp]
    exact congrArg _ (Subset.antisymm (intermediate_value_Icc (by norm_num)
      hφs.continuous.continuousOn) (image_subset_iff.2 fun t ht =>
      ⟨hmono.monotone ht.1, hmono.monotone ht.2⟩))
  have hinj : InjOn (fun t => (φ t : Real.Angle)) (Ioo (-2) 3) := fun s hs t ht e => by
    obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 e
    have h5 : (j : ℝ) < 1 := by
      nlinarith [(hbound s hs).2, (hbound t ht).1, Real.two_pi_pos]
    have h6 : (-1 : ℝ) < j := by
      nlinarith [(hbound t ht).2, (hbound s hs).1, Real.two_pi_pos]
    norm_cast at h5 h6
    obtain rfl : j = 0 := by omega
    exact hmono.injective (by simpa [sub_eq_zero] using hj)
  have hcompl : ((fun t : ℝ => (t : Real.Angle)) '' Ioo u₁ u₄)ᶜ =
      ((fun t => (φ t : Real.Angle)) '' Ioo 0 1)ᶜ ∪
        ((fun t => (φ t : Real.Angle)) '' Icc 0 (1 / 12) ∪
          (fun t => (φ t : Real.Angle)) '' Icc (5 / 6) 1) := by
    rw [hIoo, ← image_union]
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ (fun t => (φ t : Real.Angle)) '' Ioo 0 1
      · obtain ⟨t, ht, rfl⟩ := h
        refine Or.inr (mem_image_of_mem _ ?_)
        rcases le_or_gt t (1 / 12) with h' | h'
        · exact Or.inl ⟨ht.1.le, h'⟩
        rcases le_or_gt (5 / 6) t with h'' | h''
        exacts [Or.inr ⟨h'', ht.2.le⟩,
          absurd (mem_image_of_mem _ (show t ∈ Ioo (1 / 12) (5 / 6) from ⟨h', h''⟩)) hx]
      · exact Or.inl h
    · rintro (hx | ⟨t, ht, rfl⟩) ⟨s, ⟨hs₁, hs₂⟩, e⟩
      · exact hx ⟨s, ⟨by linarith, by linarith⟩, e⟩
      · obtain rfl := hinj ⟨by linarith, by linarith⟩
          (by rcases ht with h | h <;> constructor <;> linarith [h.1, h.2]) e
        rcases ht with h | h <;> linarith [h.1, h.2]
  have hmid : (fun t => (φ t : Real.Angle)) '' Icc (1 / 6) (2 / 3) =
      (fun t => (φ t : Real.Angle)) '' Icc (1 / 6) (1 / 4) ∪
        (fun t => (φ t : Real.Angle)) '' Icc (1 / 4) (1 / 2) ∪
          (fun t => (φ t : Real.Angle)) '' Icc (1 / 2) (2 / 3) := by
    rw [← image_union, ← image_union]
    norm_num [Icc_union_Icc_eq_Icc]
  rw [hcompl, hIcc, hmid]
  refine Prod.ext ?_ (Set.ext fun w => ?_)
  · simp only [loopArc_union, Prod.fst_sup, Set.sup_eq_union]
    norm_num
    ext z
    simp only [mem_union]
    tauto
  · have e₁ := hrect (1 / 12) (1 / 6) r₁ (by norm_num) hρv.1 w.1
    have e₂ := hrect (2 / 3) (5 / 6) r₂ (by norm_num) hρv.2 w.1
    rw [hv.1, hv.2.1] at e₁
    rw [hv.2.2.1, hv.2.2.2] at e₂
    simp only [Prod.snd_sup, Set.sup_eq_union, mem_union, mem_empty_iff_false, or_false,
      mem_ofPred_eq, ← e₁, ← e₂]
    ring_nf
    tauto

end DefectTQFT.RT

end
