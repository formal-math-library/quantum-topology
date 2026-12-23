/-
An expression for a full turn of a row about the centre of the square.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.PairTurn
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Carry

/-!
# A full turn of a row, carried onto an expression

The vertical ribbons over a row which are turned once about the axis of the cube, at any heights
inside it and without shrinking, are carried by a diffeomorphism supported in the cube onto the
drawing of an expression whose value is the twist of the row.

## Main definitions

* `FieldTheoryResults.DGGPR.spunPoints`: the points of a row on a turning segment.

## Main results

* `FieldTheoryResults.DGGPR.exists_turnExpression`.
-/

open scoped ContDiff Manifold
open CategoryTheory MonoidalCategory Set RibbonGraphB
open DefectTQFT.RT (IsRestingAngle)

noncomputable section

universe w v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u}

theorem abs_offset_lt (A : Boundary C) (a : A.pts) : |a.1.1.2 - 1 / 2| < 1 / 2 := by
  obtain ⟨-, h1, h2⟩ := A.mem_openSquare a.1 a.2
  rw [abs_lt]
  constructor <;> linarith

variable {n : ℕ} {A : Boundary C}

/-- The points of a row on a segment which shrinks and turns about the centre of the square. -/
def spunPoints (hA : A.IsCentred) (e : Fin n ≃ A.pts) {c φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc' : ∀ t, c t ∈ Ioc (0 : ℝ) 1) (hφ : ContDiff ℝ ∞ φ)
    (hrest : ∃ δ > (0 : ℝ), ∀ t, (t ≤ δ → c t = c 0 ∧ φ t = φ 0) ∧
      (1 - δ ≤ t → c t = c 1 ∧ φ t = φ 1)) :
    MovingPoints (Fin n) C where
  pos i t := (1 / 2 - c t * ((e i).1.1.2 - 1 / 2) * Real.sin (φ t),
    1 / 2 + c t * ((e i).1.1.2 - 1 / 2) * Real.cos (φ t))
  frame _ t := (Real.cos (φ t), Real.sin (φ t))
  colour i := (e i).1.2.2.1
  dir i := (e i).1.2.2.2
  pos_contDiff i := (contDiff_const.sub ((hc.mul contDiff_const).mul
    (Real.contDiff_sin.comp hφ))).prodMk
      (contDiff_const.add ((hc.mul contDiff_const).mul (Real.contDiff_cos.comp hφ)))
  frame_contDiff _ := (Real.contDiff_cos.comp hφ).prodMk (Real.contDiff_sin.comp hφ)
  pos_mem i t := by
    have h : |c t * ((e i).1.1.2 - 1 / 2)| < 1 / 2 := by
      rw [abs_mul, abs_of_pos (hc' t).1]
      nlinarith [(hc' t).2, (hc' t).1, abs_offset_lt A (e i), abs_nonneg ((e i).1.1.2 - 1 / 2)]
    have hs : |c t * ((e i).1.1.2 - 1 / 2) * Real.sin (φ t)| < 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans_lt h
    have hk : |c t * ((e i).1.1.2 - 1 / 2) * Real.cos (φ t)| < 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans_lt h
    rw [abs_lt] at hs hk
    simp only [openSquare, mem_prod, mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2, hk.1, hk.2]
  frame_ne_zero _ t he := by
    simp only [Prod.mk_eq_zero] at he
    simpa [he.1, he.2] using Real.sin_sq_add_cos_sq (φ t)
  pos_injective i j t h := by
    simp only [Prod.mk.injEq, sub_right_inj, add_right_inj] at h
    have hy : (e i).1.1.2 = (e j).1.1.2 := by
      by_contra hne
      have hd : (e i).1.1.2 - 1 / 2 ≠ (e j).1.1.2 - 1 / 2 := fun h' => hne (by linarith)
      have h1 : Real.sin (φ t) = 0 := by
        by_contra hs
        exact hd (mul_left_cancel₀ (hc' t).1.ne' (mul_right_cancel₀ hs h.1))
      have h2 : Real.cos (φ t) ≠ 0 := fun h2 => by
        simpa [h1, h2] using Real.sin_sq_add_cos_sq (φ t)
      exact hd (mul_left_cancel₀ (hc' t).1.ne' (mul_right_cancel₀ h2 h.2))
    refine e.injective (Subtype.ext (A.position_injective _ (e i).2 _ (e j).2
      (Prod.ext ((hA _ (e i).2).1.trans (hA _ (e j).2).1.symm) hy)))
  const_near := by
    obtain ⟨δ, hδ, hr⟩ := hrest
    exact ⟨δ, hδ, fun _ t => ⟨fun ht => by simp only [((hr t).1 ht).1, ((hr t).1 ht).2, and_self],
      fun ht => by simp only [((hr t).2 ht).1, ((hr t).2 ht).2, and_self]⟩⟩

variable (hA : A.IsCentred) (e : Fin n ≃ A.pts) {c φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
  (hc' : ∀ t, c t ∈ Ioc (0 : ℝ) 1) (hφ : ContDiff ℝ ∞ φ)
  (hrest : ∃ δ > (0 : ℝ), ∀ t, (t ≤ δ → c t = c 0 ∧ φ t = φ 0) ∧
    (1 - δ ≤ t → c t = c 1 ∧ φ t = φ 1))

theorem pts_spunPoints {t : ℝ} (h : c t = 1 ∧ Real.cos (φ t) = 1 ∧ Real.sin (φ t) = 0) :
    A.pts = ((spunPoints hA e hc hc' hφ hrest).boundary t).pts := by
  ext z
  simp only [MovingPoints.boundary, spunPoints, h.1, h.2.1, h.2.2, one_mul, mul_zero, sub_zero,
    mul_one, mem_range]
  constructor
  · intro hz
    refine ⟨e.symm ⟨z, hz⟩, ?_⟩
    obtain ⟨h1, h2⟩ := hA z hz
    simp only [Equiv.apply_symm_apply]
    exact Prod.ext (Prod.ext h1.symm (by ring)) (Prod.ext h2.symm rfl)
  · rintro ⟨i, rfl⟩
    obtain ⟨h1, h2⟩ := hA _ (e i).2
    convert (e i).2 using 1
    exact Prod.ext (Prod.ext h1.symm (by ring)) (Prod.ext h2.symm rfl)

variable [Category.{v} C]

/-- The moving points sweep out the turned tube of the row. -/
theorem figure_spunPoints :
    (spunPoints hA e hc hc' hφ hrest).figure =
      A.tubeFigure fun t => Block.spin (c t) (φ t) := by
  have hQ : ContDiff ℝ ∞ fun t => Block.spin (c t) (φ t) := by
    have hcos := Real.contDiff_cos.comp hφ
    have hsin := Real.contDiff_sin.comp hφ
    exact ((contDiff_const.sub ((hc.mul (hcos.sub hsin)).div_const 2)).prodMk
      (contDiff_const.sub ((hc.mul (hsin.add hcos)).div_const 2))).prodMk
        (((hc.mul hcos).prodMk (hc.mul hsin)).prodMk ((hc.mul hsin).neg.prodMk (hc.mul hcos)))
  set W := spunPoints hA e hc hc' hφ hrest
  have hcurve : ∀ k, W.curve k = fun s => Block.tube (fun t => Block.spin (c t) (φ t))
      ((1 / 2 : ℝ), (e k).1.1.2, s) := fun k => funext fun s => by
    simp only [W, MovingPoints.curve, spunPoints, Block.tube, Block.spin, Block.app]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp <;> ring
  have hlin : ∀ t, ((Block.spin (c t) (φ t)).lin (1, 0)) =
      (c t * Real.cos (φ t), c t * Real.sin (φ t)) := fun t => by
    ext <;> simp [Block.spin, Block.lin_fst, Block.lin_snd]
  have hnormal : ∀ k t y, y • W.normal k t =
      (y / c t) • (((Block.spin (c t) (φ t)).lin (1, 0)).1,
        ((Block.spin (c t) (φ t)).lin (1, 0)).2, (0 : ℝ)) := fun k t y => by
    have := (hc' t).1.ne'
    simp only [W, MovingPoints.normal, spunPoints, hlin]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> field_simp
  refine Prod.ext (Set.ext fun z => ?_) (Boundary.tubeFigure_snd _ _).symm
  rw [Boundary.mem_tubeFigure_fst _ hQ]
  constructor
  · rintro ⟨k, t, ht, x, hx, y, hy, w, rfl⟩
    obtain ⟨h1, h2⟩ := hA _ (e k).2
    refine ⟨(e k).1, (e k).2, t, ht, x, hx, y / c t, div_pos hy (hc' t).1, w, ?_⟩
    rw [← W.deriv_curve, hcurve, hnormal, h1, h2]
    rfl
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    obtain ⟨h1, h2⟩ := hA a ha
    have hne := (hc' t).1.ne'
    refine ⟨e.symm ⟨a, ha⟩, t, ht, x, hx, y * c t, mul_pos hy (hc' t).1, w, ?_⟩
    rw [← W.deriv_curve, hcurve, hnormal, mul_div_cancel_right₀ _ hne]
    simp only [Equiv.apply_symm_apply, h1, h2, W, spunPoints]

variable [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The value of a full turn without shrinking of a row. -/
theorem presentedVal_spun (k : Type w) [CommRing k] [Linear k C] [MonoidalLinear k C]
    (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) {φ : ℝ → ℝ} (h : IsRestingAngle φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 2 * Real.pi) :
    ∃ E : Diagram A A, E.figure = (A.tubeFigure fun t => Block.spin 1 (φ t)) ∧
      E.graph.coupons = 0 ∧ E.presentedVal hθ hA hA = θ.hom.app A.evalObj := by
  have := A.finite.to_subtype
  let e : Fin (Nat.card A.pts) ≃ A.pts := (Finite.equivFin A.pts).symm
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
  set W := spunPoints hA e contDiff_const (fun _ => ⟨one_pos, le_rfl⟩) h.1 hr1
  set W' := spunPoints hA e hS hS' hT hrT
  have hb0 := pts_spunPoints hA e contDiff_const (fun _ => ⟨one_pos, le_rfl⟩) h.1 hr1 (t := 0)
    ⟨rfl, by simp [h0], by simp [h0]⟩
  have hb1 := pts_spunPoints hA e contDiff_const (fun _ => ⟨one_pos, le_rfl⟩) h.1 hr1 (t := 1)
    ⟨rfl, by simp [h1], by simp [h1]⟩
  obtain ⟨E, hE⟩ := W.exists_diagram A A hb0 hb1
  obtain ⟨E', hE'⟩ := W'.exists_diagram A A
    (pts_spunPoints hA e hS hS' hT hrT (t := 0)
      ⟨(hl 0 (by norm_num)).1, by simp [(hl 0 (by norm_num)).2],
        by simp [(hl 0 (by norm_num)).2]⟩)
    (pts_spunPoints hA e hS hS' hT hrT (t := 1)
      ⟨(hu 1 (by norm_num)).1, by simp [(hu 1 (by norm_num)).2],
        by simp [(hu 1 (by norm_num)).2]⟩)
  refine ⟨E, hE.trans (figure_spunPoints hA e _ _ _ _), E.coupons_eq_zero_of_figure
    (by rw [hE]; rfl), ?_⟩
  have hfull : E'.figure = A.tubeFigure Block.fullTurn :=
    hE'.trans (figure_spunPoints hA e hS hS' hT hrT)
  rw [← DefectTQFT.HandlebodyModel.presentedVal_fullTurn k hθ hA hfull]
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
  have hB : ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 - z.1) * φ z.2 + z.1 * Block.turnAngle z.2 :=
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
  let P := fun (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) => spunPoints hA e
    (c := fun t => (1 - u) + u * Block.turnScale t)
    (φ := fun t => (1 - u) * φ t + u * Block.turnAngle t)
    (hC.comp (contDiff_const.prodMk contDiff_id)) (hC' u hu)
    (hB.comp (contDiff_const.prodMk contDiff_id))
    ⟨m, hm0, fun t => ⟨fun ht => by simp [hl' u t ht, hl' u 0 hm0.le],
      fun ht => by simp [hu' u t ht, hu' u 1 (by linarith)]⟩⟩
  refine MovingPoints.presentedVal_eq_of_homotopy hθ
    (fun i z => (1 / 2 - ((1 - z.1) + z.1 * Block.turnScale z.2) * ((e i).1.1.2 - 1 / 2) *
        Real.sin ((1 - z.1) * φ z.2 + z.1 * Block.turnAngle z.2),
      1 / 2 + ((1 - z.1) + z.1 * Block.turnScale z.2) * ((e i).1.1.2 - 1 / 2) *
        Real.cos ((1 - z.1) * φ z.2 + z.1 * Block.turnAngle z.2)))
    (fun _ z => (Real.cos ((1 - z.1) * φ z.2 + z.1 * Block.turnAngle z.2),
      Real.sin ((1 - z.1) * φ z.2 + z.1 * Block.turnAngle z.2)))
    (fun i => (contDiff_const.sub ((hC.mul contDiff_const).mul
      (Real.contDiff_sin.comp hB))).prodMk
        (contDiff_const.add ((hC.mul contDiff_const).mul (Real.contDiff_cos.comp hB))))
    (fun _ => (Real.contDiff_cos.comp hB).prodMk (Real.contDiff_sin.comp hB))
    (fun i u hu t => (P u hu).pos_mem i t) (fun i u hu t => (P u hu).frame_ne_zero i t)
    (fun i j u hu t h' => (P u hu).pos_injective i j t h')
    ⟨m, hm0, fun i u _ t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    W W' rfl rfl (fun i t => ⟨by simp [W, spunPoints], by simp [W, spunPoints]⟩)
    (fun i t => ⟨by simp [W', spunPoints], by simp [W', spunPoints]⟩) _ _ hb0 hb1 hE hE'
  · simp [hl' u t ht, h0]
  · simp [hu' u t ht, h1]

/-- **A full turn of a row is carried onto an expression.** -/
theorem exists_turnExpression (k : Type w) [CommRing k] [Linear k C] [MonoidalLinear k C]
    (hθ : TensorCat.IsRibbon θ) (X : FreeMonoidalCategory (C × Bool)) {φ : ℝ → ℝ}
    (h : IsRestingAngle φ) (h0 : φ 0 = 0) (h1 : φ 1 = 2 * Real.pi) :
    ∃ D : RibbonDiagramB C X X,
      RibbonDiagramB.eval θ D = θ.hom.app (RibbonDiagramB.obj X) ∧
      ∃ (Θ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
        (K : Set (ℝ × ℝ × ℝ)), IsCompact K ∧ K ⊆ openCube ∧ (∀ x ∉ K, Θ x = x) ∧
          (∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
            (fderiv ℝ Θ x (0, 0, 1))) ∧
          D.figure = ((RibbonDiagramB.boundary X).tubeFigure
            fun t => Block.spin 1 (φ t)).map Θ := by
  have hX := RibbonDiagramB.isCentred_boundary X
  obtain ⟨T, hT, h0', hv⟩ := presentedVal_spun k hθ hX h h0 h1
  obtain ⟨D, -, hD, Θ, K, hK, hKo, hfix, hdet, hfig⟩ :=
    BordismPresentation.ModularFunctor.exists_drawn_carry hθ T h0'
  refine ⟨D, ?_, Θ, K, hK, hKo, hfix, hdet, hT ▸ hfig⟩
  rw [hv] at hD
  have hn : θ.hom.app (RibbonDiagramB.boundary X).evalObj ≫ (RibbonDiagramB.rowEval X).hom =
      (RibbonDiagramB.rowEval X).hom ≫ θ.hom.app (RibbonDiagramB.obj X) :=
    (θ.hom.naturality (RibbonDiagramB.rowEval X).hom).symm
  rw [hD, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] at hn
  exact (cancel_epi _).1 hn

end FieldTheoryResults.DGGPR

end
