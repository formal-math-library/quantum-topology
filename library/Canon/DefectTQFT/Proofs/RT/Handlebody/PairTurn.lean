/-
A layer in which two neighbouring points of a row make a full turn.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.PointTurn
import Canon.DefectTQFT.Proofs.RT.Handlebody.Turns
import Canon.Lemmas.RibbonGraph.Eval.Monoidal
import Canon.Lemmas.RibbonGraph.TubeAlgebra
import Canon.Lemmas.RibbonGraph.TwistHom

/-!
# A turning layer

Two points on the centre line whose segment turns once about the centre of the square have the
twist of their product as value; beside straight ribbons on both sides the value is the turn of
a segment of the row.

## Main definitions

* `DefectTQFT.HandlebodyModel.labelBoundary`: labelled points at increasing places.
* `DefectTQFT.HandlebodyModel.pairPoints`: two points on a turning segment.

## Main results

* `DefectTQFT.HandlebodyModel.exists_turnLayer`: the layer and its value.
-/

open scoped ContDiff
open CategoryTheory MonoidalCategory Set RibbonGraphB DGGPR.Spanning
open DefectTQFT.RT (IsRestingAngle)

noncomputable section

universe w v u

namespace DefectTQFT.HandlebodyModel

variable {C : Type u}

/-! ### Labelled rows of points -/

/-- The points of labels at increasing places of the centre line, framed towards the viewer. -/
def labelBoundary (col : ℕ → C × Bool) (p : ℕ → ℝ) (l : List ℕ)
    (hp : ∀ n ∈ l, p n ∈ Ioo (0 : ℝ) 1) (hl : l.Pairwise fun a b => p a < p b) : Boundary C where
  pts := (fun n => ((1 / 2, p n), (1, 0), col n)) '' {n | n ∈ l}
  finite := l.finite_toSet.image _
  mem_openSquare := by
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨⟨by norm_num, by norm_num⟩, hp n hn⟩
  framing_ne_zero := by
    rintro _ ⟨n, -, rfl⟩ h
    exact one_ne_zero (α := ℝ) (congrArg Prod.fst h)
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    have he : p a = p b := congrArg Prod.snd h
    obtain rfl | hab := eq_or_ne a b
    · rfl
    have hpw : l.Pairwise fun a b => p a ≠ p b := hl.imp fun h => h.ne
    have : Std.Symm fun a b => p a ≠ p b := ⟨fun _ _ h => h.symm⟩
    exact absurd he (hpw.forall ha hb hab)

theorem isCentred_labelBoundary {col : ℕ → C × Bool} {p : ℕ → ℝ} {l : List ℕ}
    {hp : ∀ n ∈ l, p n ∈ Ioo (0 : ℝ) 1} {hl : l.Pairwise fun a b => p a < p b} :
    (labelBoundary col p l hp hl).IsCentred := by
  rintro _ ⟨n, -, rfl⟩
  exact ⟨rfl, rfl⟩

theorem map_ptObj_labelBoundary [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {col : ℕ → C × Bool} {p : ℕ → ℝ} {l : List ℕ}
    {hp : ∀ n ∈ l, p n ∈ Ioo (0 : ℝ) 1} {hl : l.Pairwise fun a b => p a < p b} :
    (labelBoundary col p l hp hl).pointList.map Boundary.ptObj = (l.map col).map endColour := by
  rw [← Boundary.eq_pointList (labelBoundary col p l hp hl)
      (l := l.map fun n => ((1 / 2, p n), (1, 0), col n))
      (List.pairwise_map.2 (hl.imp fun h => Or.inl h)) (fun z => by simp [labelBoundary]),
    List.map_map, List.map_map]
  rfl

/-! ### Two points on a turning segment -/

/-- The two places on the centre line. -/
def pairPlace (k : Fin 2) : ℝ :=
  ![3 / 10, 7 / 10] k

/-- The two points carried by blocks which shrink and turn the square about its centre. -/
def pairPoints (col : Fin 2 → C × Bool) {c φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc' : ∀ t, c t ∈ Ioc (0 : ℝ) 1) (hφ : ContDiff ℝ ∞ φ)
    (hrest : ∃ δ > (0 : ℝ), ∀ t, (t ≤ δ → c t = c 0 ∧ φ t = φ 0) ∧
      (1 - δ ≤ t → c t = c 1 ∧ φ t = φ 1)) :
    MovingPoints (Fin 2) C where
  pos k t := (1 / 2 - c t * (pairPlace k - 1 / 2) * Real.sin (φ t),
    1 / 2 + c t * (pairPlace k - 1 / 2) * Real.cos (φ t))
  frame _ t := (Real.cos (φ t), Real.sin (φ t))
  colour k := (col k).1
  dir k := (col k).2
  pos_contDiff k := (contDiff_const.sub ((hc.mul contDiff_const).mul
    (Real.contDiff_sin.comp hφ))).prodMk
      (contDiff_const.add ((hc.mul contDiff_const).mul (Real.contDiff_cos.comp hφ)))
  frame_contDiff _ := (Real.contDiff_cos.comp hφ).prodMk (Real.contDiff_sin.comp hφ)
  pos_mem k t := by
    have h : |c t * (pairPlace k - 1 / 2)| ≤ 1 / 5 := by
      rw [abs_mul, abs_of_pos (hc' t).1]
      have : |pairPlace k - 1 / 2| = 1 / 5 := by fin_cases k <;> norm_num [pairPlace]
      rw [this]
      nlinarith [(hc' t).2]
    have hs := abs_le.1 (((abs_mul _ _).le).trans
      (mul_le_mul h (Real.abs_sin_le_one (φ t)) (abs_nonneg _) (by norm_num)))
    have hk := abs_le.1 (((abs_mul _ _).le).trans
      (mul_le_mul h (Real.abs_cos_le_one (φ t)) (abs_nonneg _) (by norm_num)))
    simp only [openSquare, mem_prod, mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2, hk.1, hk.2]
  frame_ne_zero _ t e := by
    simp only [Prod.mk_eq_zero] at e
    simpa [e.1, e.2] using Real.sin_sq_add_cos_sq (φ t)
  pos_injective i j t h := by
    simp only [Prod.mk.injEq, sub_right_inj, add_right_inj] at h
    by_contra hne
    have hd : pairPlace i - 1 / 2 ≠ pairPlace j - 1 / 2 := by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hne
        | norm_num [pairPlace]
    have h1 : Real.sin (φ t) = 0 := by
      by_contra hs
      exact hd (mul_left_cancel₀ (hc' t).1.ne' (mul_right_cancel₀ hs h.1))
    have h2 : Real.cos (φ t) ≠ 0 := fun h2 => by
      simpa [h1, h2] using Real.sin_sq_add_cos_sq (φ t)
    exact hd (mul_left_cancel₀ (hc' t).1.ne' (mul_right_cancel₀ h2 h.2))
  const_near := by
    obtain ⟨δ, hδ, hr⟩ := hrest
    exact ⟨δ, hδ, fun _ t => ⟨fun ht => by simp only [((hr t).1 ht).1, ((hr t).1 ht).2, and_self],
      fun ht => by simp only [((hr t).2 ht).1, ((hr t).2 ht).2, and_self]⟩⟩

/-- The object of the two places. -/
def pairBoundary (col : Fin 2 → C × Bool) : Boundary C :=
  labelBoundary (fun n => if n = 0 then col 0 else col 1)
    (fun n => if n = 0 then 3 / 10 else 7 / 10) [0, 1]
    (by intro n hn; split_ifs <;> exact ⟨by norm_num, by norm_num⟩)
    (by simp; norm_num)

theorem isCentred_pairBoundary (col : Fin 2 → C × Bool) : (pairBoundary col).IsCentred :=
  isCentred_labelBoundary

variable [Category.{v} C]

omit [Category.{v} C] in
theorem pts_pairPoints (col : Fin 2 → C × Bool) {c φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc' : ∀ t, c t ∈ Ioc (0 : ℝ) 1) (hφ : ContDiff ℝ ∞ φ)
    (hrest : ∃ δ > (0 : ℝ), ∀ t, (t ≤ δ → c t = c 0 ∧ φ t = φ 0) ∧
      (1 - δ ≤ t → c t = c 1 ∧ φ t = φ 1))
    {t : ℝ} (h : c t = 1 ∧ Real.cos (φ t) = 1 ∧ Real.sin (φ t) = 0) :
    (pairBoundary col).pts = ((pairPoints col hc hc' hφ hrest).boundary t).pts := by
  ext z
  simp only [pairBoundary, labelBoundary, MovingPoints.boundary, pairPoints, h.1, h.2.1, h.2.2,
    mem_image, mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, mem_range,
    mul_zero, sub_zero, mul_one, one_mul, Prod.mk.eta]
  constructor
  · rintro ⟨n, rfl | rfl, rfl⟩
    · exact ⟨0, by simp [pairPlace]⟩
    · exact ⟨1, by simp [pairPlace]⟩
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact ⟨0, Or.inl rfl, by simp [pairPlace]⟩
    · exact ⟨1, Or.inr rfl, by simp [pairPlace]⟩

/-- The moving points sweep out the tube of the two points. -/
theorem figure_pairPoints [MonoidalCategory C] [RightRigidCategory C] (col : Fin 2 → C × Bool)
    {c φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hc' : ∀ t, c t ∈ Ioc (0 : ℝ) 1) (hφ : ContDiff ℝ ∞ φ)
    (hrest : ∃ δ > (0 : ℝ), ∀ t, (t ≤ δ → c t = c 0 ∧ φ t = φ 0) ∧
      (1 - δ ≤ t → c t = c 1 ∧ φ t = φ 1)) :
    (pairPoints col hc hc' hφ hrest).figure =
      (pairBoundary col).tubeFigure fun t => Block.spin (c t) (φ t) := by
  have hQ : ContDiff ℝ ∞ fun t => Block.spin (c t) (φ t) := by
    have hcos := Real.contDiff_cos.comp hφ
    have hsin := Real.contDiff_sin.comp hφ
    exact ((contDiff_const.sub ((hc.mul (hcos.sub hsin)).div_const 2)).prodMk
      (contDiff_const.sub ((hc.mul (hsin.add hcos)).div_const 2))).prodMk
        (((hc.mul hcos).prodMk (hc.mul hsin)).prodMk ((hc.mul hsin).neg.prodMk (hc.mul hcos)))
  set W := pairPoints col hc hc' hφ hrest
  have hcurve : ∀ k, W.curve k = fun s => Block.tube (fun t => Block.spin (c t) (φ t))
      ((1 / 2 : ℝ), pairPlace k, s) := fun k => funext fun s => by
    simp only [W, MovingPoints.curve, pairPoints, Block.tube, Block.spin, Block.app]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp <;> ring
  have hlin : ∀ t, ((Block.spin (c t) (φ t)).lin (1, 0)) =
      (c t * Real.cos (φ t), c t * Real.sin (φ t)) := fun t => by
    ext <;> simp [Block.spin, Block.lin_fst, Block.lin_snd]
  have hnormal : ∀ k t y, y • W.normal k t =
      (y / c t) • (((Block.spin (c t) (φ t)).lin (1, 0)).1,
        ((Block.spin (c t) (φ t)).lin (1, 0)).2, (0 : ℝ)) := fun k t y => by
    have := (hc' t).1.ne'
    simp only [W, MovingPoints.normal, pairPoints, hlin]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> field_simp
  refine Prod.ext (Set.ext fun z => ?_) (Boundary.tubeFigure_snd _ _).symm
  rw [Boundary.mem_tubeFigure_fst _ hQ]
  constructor
  · rintro ⟨k, t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨((1 / 2, pairPlace k), (1, 0), col k), ?_, t, ht, x, hx, y / c t,
      div_pos hy (hc' t).1, w, ?_⟩
    · fin_cases k
      · exact ⟨0, by simp, by simp [pairPlace]⟩
      · exact ⟨1, by simp, by simp [pairPlace]⟩
    · rw [← W.deriv_curve, hcurve, hnormal]
      rfl
  · rintro ⟨_, ⟨n, hn, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩
    simp only [mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hn
    have hne := (hc' t).1.ne'
    rcases hn with rfl | rfl
    · refine ⟨0, t, ht, x, hx, y * c t, mul_pos hy (hc' t).1, w, ?_⟩
      rw [← W.deriv_curve, hcurve, hnormal, mul_div_cancel_right₀ _ hne]
      simp [W, pairPoints, pairPlace]
    · refine ⟨1, t, ht, x, hx, y * c t, mul_pos hy (hc' t).1, w, ?_⟩
      rw [← W.deriv_curve, hcurve, hnormal, mul_div_cancel_right₀ _ hne]
      simp [W, pairPoints, pairPlace]

variable [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The value of a full turn of any centred object. -/
theorem presentedVal_fullTurn (k : Type w) [CommRing k] [Linear k C] [MonoidalLinear k C]
    (hθ : TensorCat.IsRibbon θ) {A : Boundary C} (hA : A.IsCentred) {E : Diagram A A}
    (hE : E.figure = A.tubeFigure Block.fullTurn) :
    E.presentedVal hθ hA hA = θ.hom.app A.evalObj := by
  have hev := isCentredEvaluation_presentedVal hθ
  have h := hev.functor_map_twist k hθ.1 ⟨A, hA⟩
  have he : (hev.functor k).map ((RibbonCat.centredTwist k C).hom.app ⟨A, hA⟩) =
      E.presentedVal hθ hA hA :=
    (congrArg (hev.evalHom k _ _) (RibbonCat.twistHom_eq k A hE)).trans
      (hev.evalHom_toHom k _ _ E)
  exact he.symm.trans h

/-- The value of a full turn of the segment between the two points. -/
theorem presentedVal_pairPoints (k : Type w) [CommRing k] [Linear k C] [MonoidalLinear k C]
    (hθ : TensorCat.IsRibbon θ) (col : Fin 2 → C × Bool) {φ : ℝ → ℝ} (h : IsRestingAngle φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 2 * Real.pi) {E : Diagram (pairBoundary col) (pairBoundary col)}
    (hE : E.figure = (pairBoundary col).tubeFigure fun t => Block.spin 1 (φ t)) :
    E.presentedVal hθ (isCentred_pairBoundary col) (isCentred_pairBoundary col) =
      θ.hom.app (pairBoundary col).evalObj := by
  obtain ⟨δ, hδ, hr⟩ := h.2
  have hr1 : ∃ δ > (0 : ℝ), ∀ t, (t ≤ δ → (1 : ℝ) = 1 ∧ φ t = φ 0) ∧
      (1 - δ ≤ t → (1 : ℝ) = 1 ∧ φ t = φ 1) :=
    ⟨δ, hδ, fun t => ⟨fun ht => ⟨rfl, ((hr t).1 ht).1⟩, fun ht => ⟨rfl, ((hr t).2 ht).1⟩⟩⟩
  have hS : ContDiff ℝ ∞ Block.turnScale :=
    contDiff_const.sub (((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)).div_const 2)
  have hT : ContDiff ℝ ∞ Block.turnAngle := contDiff_const.mul (contDiff_smoothStep _ _)
  have hS' : ∀ t, Block.turnScale t ∈ Ioc (0 : ℝ) 1 := fun t => by
    rw [Block.turnScale]
    refine ⟨by linarith [smoothStep_le_one (1 / 9) (2 / 9) t,
      smoothStep_nonneg (7 / 9) (8 / 9) t], ?_⟩
    rcases le_or_gt t (1 / 2) with ht | ht
    · rw [smoothStep_of_le (a := 7 / 9) (by norm_num) (by linarith)]
      linarith [smoothStep_nonneg (1 / 9) (2 / 9) t]
    · rw [smoothStep_of_ge (b := 2 / 9) (by norm_num) (by linarith)]
      linarith [smoothStep_le_one (7 / 9) (8 / 9) t]
  have hl : ∀ t ≤ (1 / 9 : ℝ), Block.turnScale t = 1 ∧ Block.turnAngle t = 0 := fun t ht => by
    rw [Block.turnScale, Block.turnAngle, smoothStep_of_le (a := 1 / 9) (by norm_num) ht,
      smoothStep_of_le (a := 7 / 9) (by norm_num) (by linarith),
      smoothStep_of_le (a := 4 / 9) (by norm_num) (by linarith)]
    simp
  have hu : ∀ t ≥ (8 / 9 : ℝ), Block.turnScale t = 1 ∧ Block.turnAngle t = 2 * Real.pi :=
    fun t ht => by
    rw [Block.turnScale, Block.turnAngle, smoothStep_of_ge (b := 8 / 9) (by norm_num) ht,
      smoothStep_of_ge (b := 2 / 9) (by norm_num) (by linarith),
      smoothStep_of_ge (b := 5 / 9) (by norm_num) (by linarith)]
    simp
  have hrT : ∃ δ > (0 : ℝ), ∀ t,
      (t ≤ δ → Block.turnScale t = Block.turnScale 0 ∧ Block.turnAngle t = Block.turnAngle 0) ∧
      (1 - δ ≤ t →
        Block.turnScale t = Block.turnScale 1 ∧ Block.turnAngle t = Block.turnAngle 1) :=
    ⟨1 / 9, by norm_num, fun t => ⟨fun ht => by
      simp [hl t ht, hl 0 (by norm_num)], fun ht => by
      simp [hu t (by linarith), hu 1 (by norm_num)]⟩⟩
  set W := pairPoints col contDiff_const (fun _ => ⟨one_pos, le_rfl⟩) h.1 hr1
  set W' := pairPoints col hS hS' hT hrT
  have hb0 := pts_pairPoints col contDiff_const (fun _ => ⟨one_pos, le_rfl⟩) h.1 hr1 (t := 0)
    ⟨rfl, by simp [h0], by simp [h0]⟩
  have hb1 := pts_pairPoints col contDiff_const (fun _ => ⟨one_pos, le_rfl⟩) h.1 hr1 (t := 1)
    ⟨rfl, by simp [h1], by simp [h1]⟩
  obtain ⟨E', hE'⟩ := W'.exists_diagram (pairBoundary col) (pairBoundary col)
    (pts_pairPoints col hS hS' hT hrT (t := 0)
      ⟨(hl 0 (by norm_num)).1, by simp [(hl 0 (by norm_num)).2],
        by simp [(hl 0 (by norm_num)).2]⟩)
    (pts_pairPoints col hS hS' hT hrT (t := 1)
      ⟨(hu 1 (by norm_num)).1, by simp [(hu 1 (by norm_num)).2],
        by simp [(hu 1 (by norm_num)).2]⟩)
  have hfull : E'.figure = (pairBoundary col).tubeFigure Block.fullTurn := by
    rw [hE', figure_pairPoints]
    rfl
  rw [← presentedVal_fullTurn k hθ (isCentred_pairBoundary col) hfull]
  set m := min δ (1 / 9) with hm
  have hl' : ∀ u t : ℝ, t ≤ m → (1 - u) * φ t + u * Block.turnAngle t = 0 ∧
      (1 - u) + u * Block.turnScale t = 1 := fun u t ht => by
    rw [((hr t).1 (ht.trans (min_le_left _ _))).1, h0, (hl t (ht.trans (min_le_right _ _))).1,
      (hl t (ht.trans (min_le_right _ _))).2]
    constructor <;> ring
  have hu' : ∀ u t : ℝ, 1 - m ≤ t → (1 - u) * φ t + u * Block.turnAngle t = 2 * Real.pi ∧
      (1 - u) + u * Block.turnScale t = 1 := fun u t ht => by
    have a := min_le_left δ (1 / 9)
    have b := min_le_right δ (1 / 9)
    rw [((hr t).2 (by linarith)).1, h1, (hu t (by linarith)).1, (hu t (by linarith)).2]
    constructor <;> ring
  have hm0 : 0 < m := lt_min hδ (by norm_num)
  have hA : ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 - z.1) * φ z.2 + z.1 * Block.turnAngle z.2 :=
    ((contDiff_const.sub contDiff_fst).mul (h.1.comp contDiff_snd)).add
      (contDiff_fst.mul (hT.comp contDiff_snd))
  have hC : ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 - z.1) + z.1 * Block.turnScale z.2 :=
    (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (hS.comp contDiff_snd))
  have hC' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, (1 - u) + u * Block.turnScale t ∈ Ioc (0 : ℝ) 1 :=
    fun u hu t => ⟨by
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · simpa using (hS' t).1
      · nlinarith [(hS' t).1, hu.1], by nlinarith [(hS' t).2, hu.1]⟩
  -- the moving points at a parameter are again turning segments
  let P := fun (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) => pairPoints col
    (c := fun t => (1 - u) + u * Block.turnScale t)
    (φ := fun t => (1 - u) * φ t + u * Block.turnAngle t)
    (hC.comp (contDiff_const.prodMk contDiff_id)) (hC' u hu)
    (hA.comp (contDiff_const.prodMk contDiff_id))
    ⟨m, hm0, fun t => ⟨fun ht => by simp [hl' u t ht, hl' u 0 hm0.le],
      fun ht => by simp [hu' u t ht, hu' u 1 (by linarith)]⟩⟩
  refine MovingPoints.presentedVal_eq_of_homotopy hθ
    (fun i z => (1 / 2 - ((1 - z.1) + z.1 * Block.turnScale z.2) * (pairPlace i - 1 / 2) *
        Real.sin ((1 - z.1) * φ z.2 + z.1 * Block.turnAngle z.2),
      1 / 2 + ((1 - z.1) + z.1 * Block.turnScale z.2) * (pairPlace i - 1 / 2) *
        Real.cos ((1 - z.1) * φ z.2 + z.1 * Block.turnAngle z.2)))
    (fun _ z => (Real.cos ((1 - z.1) * φ z.2 + z.1 * Block.turnAngle z.2),
      Real.sin ((1 - z.1) * φ z.2 + z.1 * Block.turnAngle z.2)))
    (fun i => (contDiff_const.sub ((hC.mul contDiff_const).mul
      (Real.contDiff_sin.comp hA))).prodMk
        (contDiff_const.add ((hC.mul contDiff_const).mul (Real.contDiff_cos.comp hA))))
    (fun _ => (Real.contDiff_cos.comp hA).prodMk (Real.contDiff_sin.comp hA))
    (fun i u hu t => (P u hu).pos_mem i t) (fun i u hu t => (P u hu).frame_ne_zero i t)
    (fun i j u hu t e => (P u hu).pos_injective i j t e)
    ⟨m, hm0, fun i u _ t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    W W' rfl rfl (fun i t => ⟨by simp [W, pairPoints], by simp [W, pairPoints]⟩)
    (fun i t => ⟨by simp [W', pairPoints], by simp [W', pairPoints]⟩) _ _ hb0 hb1
    (hE.trans (figure_pairPoints col contDiff_const (fun _ => ⟨one_pos, le_rfl⟩) h.1 hr1).symm)
    hE'
  · simp [hl' u t ht, h0]
  · simp [hu' u t ht, h1]

/-! ### The layer -/

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- A turn of the middle factor of three, read in the rows of the factors. -/
theorem turn_middle {A B D : Boundary C} {R : List (C × Bool)} {i m : ℕ}
    (hA : A.pointList.map Boundary.ptObj = (R.take i).map endColour)
    (hB : B.pointList.map Boundary.ptObj = ((R.drop i).take m).map endColour)
    (hD : D.pointList.map Boundary.ptObj = ((R.drop i).drop m).map endColour)
    (e : (A.tensor (B.tensor D)).evalObj = rowObj R) :
    (Boundary.evalObjTensor A (B.tensor D)).inv ≫
        A.evalObj ◁ ((Boundary.evalObjTensor B D).inv ≫ θ.hom.app B.evalObj ▷ D.evalObj ≫
          (Boundary.evalObjTensor B D).hom) ≫ (Boundary.evalObjTensor A (B.tensor D)).hom =
      eqToHom e ≫ rowTurn θ R i m ≫ eqToHom e.symm := by
  have key : ∀ (a b d a' b' d' : List C), a = a' → b = b' → d = d' →
      ∀ (bd bd' : List C) (e₁ : bd = b ++ d) (e₁' : bd' = b' ++ d') (all all' : List C)
        (e₂ : all = a ++ bd) (e₂' : all' = a' ++ bd')
        (ee : RibbonGraphB.tensorList all = RibbonGraphB.tensorList all'),
      (tensorListAppend a bd ≪≫ eqToIso (congrArg RibbonGraphB.tensorList e₂.symm)).inv ≫
          RibbonGraphB.tensorList a ◁
            ((tensorListAppend b d ≪≫ eqToIso (congrArg RibbonGraphB.tensorList e₁.symm)).inv ≫
            θ.hom.app (RibbonGraphB.tensorList b) ▷ RibbonGraphB.tensorList d ≫
              (tensorListAppend b d ≪≫ eqToIso (congrArg RibbonGraphB.tensorList e₁.symm)).hom) ≫
            (tensorListAppend a bd ≪≫ eqToIso (congrArg RibbonGraphB.tensorList e₂.symm)).hom =
        eqToHom ee ≫
          ((eqToIso (congrArg RibbonGraphB.tensorList e₂') ≪≫ (tensorListAppend a' bd').symm ≪≫
            whiskerLeftIso (RibbonGraphB.tensorList a')
              (eqToIso (congrArg RibbonGraphB.tensorList e₁') ≪≫
              (tensorListAppend b' d').symm)).hom ≫
          RibbonGraphB.tensorList a' ◁
            θ.hom.app (RibbonGraphB.tensorList b') ▷ RibbonGraphB.tensorList d' ≫
            (eqToIso (congrArg RibbonGraphB.tensorList e₂') ≪≫ (tensorListAppend a' bd').symm ≪≫
              whiskerLeftIso (RibbonGraphB.tensorList a')
                (eqToIso (congrArg RibbonGraphB.tensorList e₁') ≪≫
                (tensorListAppend b' d').symm)).inv) ≫ eqToHom ee.symm := by
    rintro a b d _ _ _ rfl rfl rfl bd bd' rfl rfl all all' rfl rfl ee
    simp
  have e₂' : R.map endColour =
      (R.take i).map endColour ++ ((R.drop i).take m ++ (R.drop i).drop m).map endColour := by
    rw [← List.map_append, take_append_segment]
  exact key _ _ _ _ _ _ hA hB hD _ _ (Boundary.map_ptObj_pointList_tensor B D) List.map_append _ _
    (Boundary.map_ptObj_pointList_tensor A (B.tensor D)) e₂' e

/-- **The turning layer and its value.** -/
theorem exists_turnLayer (k : Type w) [CommRing k] [Linear k C] [MonoidalLinear k C]
    (hθ : TensorCat.IsRibbon θ) {A D : Boundary C} (hA : A.IsCentred) (hD : D.IsCentred)
    (col : Fin 2 → C × Bool) {φ : ℝ → ℝ} (h : IsRestingAngle φ) (h0 : φ 0 = 0)
    (h1 : φ 1 = 2 * Real.pi) :
    ∃ H : Diagram (A.tensor ((pairBoundary col).tensor D)) (A.tensor ((pairBoundary col).tensor D)),
      H.figure = A.cylinder.map (Block.tube fun _ => Block.lHalf) ⊔
        (((pairBoundary col).tubeFigure fun t => Block.spin 1 (φ t)).map
            (Block.tube fun _ => Block.lHalf) ⊔
          D.cylinder.map (Block.tube fun _ => Block.rHalf)).map
            (Block.tube fun _ => Block.rHalf) ∧
      H.presentedVal hθ (hA.tensor ((isCentred_pairBoundary col).tensor hD))
          (hA.tensor ((isCentred_pairBoundary col).tensor hD)) =
        (Boundary.evalObjTensor A ((pairBoundary col).tensor D)).inv ≫
          A.evalObj ◁ ((Boundary.evalObjTensor (pairBoundary col) D).inv ≫
            θ.hom.app (pairBoundary col).evalObj ▷ D.evalObj ≫
              (Boundary.evalObjTensor (pairBoundary col) D).hom) ≫
            (Boundary.evalObjTensor A ((pairBoundary col).tensor D)).hom := by
  obtain ⟨δ, hδ, hr⟩ := h.2
  have hr1 : ∃ δ > (0 : ℝ), ∀ t, (t ≤ δ → (1 : ℝ) = 1 ∧ φ t = φ 0) ∧
      (1 - δ ≤ t → (1 : ℝ) = 1 ∧ φ t = φ 1) :=
    ⟨δ, hδ, fun t => ⟨fun ht => ⟨rfl, ((hr t).1 ht).1⟩, fun ht => ⟨rfl, ((hr t).2 ht).1⟩⟩⟩
  set W := pairPoints col contDiff_const (fun _ => ⟨one_pos, le_rfl⟩) h.1 hr1
  obtain ⟨E, hE⟩ := W.exists_diagram (pairBoundary col) (pairBoundary col)
    (pts_pairPoints col contDiff_const (fun _ => ⟨one_pos, le_rfl⟩) h.1 hr1 (t := 0)
      ⟨rfl, by simp [h0], by simp [h0]⟩)
    (pts_pairPoints col contDiff_const (fun _ => ⟨one_pos, le_rfl⟩) h.1 hr1 (t := 1)
      ⟨rfl, by simp [h1], by simp [h1]⟩)
  have hfig := hE.trans (figure_pairPoints col contDiff_const (fun _ => ⟨one_pos, le_rfl⟩) h.1 hr1)
  obtain ⟨F, hF⟩ := A.exists_isVertical
  obtain ⟨G, hG⟩ := D.exists_isVertical
  obtain ⟨K, hK⟩ := E.exists_isTensor G
  obtain ⟨H, hH⟩ := F.exists_isTensor K
  refine ⟨H, ?_, ?_⟩
  · rw [hH, hK, hF, hG, hfig]
  have hev := isCentredEvaluation_presentedVal hθ
  have hann : ∀ r, E.graph.annular r = false := E.annular_eq_false_of_figure fun z hz => by
    rw [hE] at hz
    obtain ⟨i, s, -, x, hx, y, -, w, rfl⟩ := hz
    cases W.dir i <;> simp [MovingPoints.velocity, outward, hx.ne']
  rw [hev.tensorLeft hA ((isCentred_pairBoundary col).tensor hD)
      ((isCentred_pairBoundary col).tensor hD)
      _ _ hF hH,
    hev.tensorRight (isCentred_pairBoundary col) (isCentred_pairBoundary col) hD _ _
      (E.coupons_eq_zero_of_figure (by rw [hE]; rfl)) hann hG hK,
    presentedVal_pairPoints k hθ col h h0 h1 hfig]

end DefectTQFT.HandlebodyModel

end
