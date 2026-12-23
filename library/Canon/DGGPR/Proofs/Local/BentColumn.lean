/-
The figure of a column squeezed into a small box.
-/
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.UprightFigure
import Canon.Lemmas.RibbonGraph.RowArcs
import Canon.Lemmas.RibbonGraph.RowSqueeze

/-!
# The figure of a column squeezed into a small box

A squeeze of space carries the figure of an expression between two copies of a row, continued to
the column, to the bent lines of the row outside a small box and the small copy of the expression
in it.  The bent lines are also the image of the straight column under a diffeomorphism supported
near the segment across the lines.

## Main definitions

* `DGGPR.Spanning.rowLines`: the curves over the points of a row.

## Main results

* `DGGPR.Spanning.exists_columnSqueeze`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The framed curves `u ↦ (1 / 2, γ a u, u)` for `u` in `S` over the points of the row. -/
def rowLines (X : FreeMonoidalCategory (C × Bool)) (γ : ℝ → ℝ → ℝ) (S : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ a ∈ (RibbonDiagramB.boundary X).pts, ∃ u ∈ S, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
    z = ((1 / 2, γ a.1.2 u, u),
      (x * outward a.2.2.2) • ((0, deriv (γ a.1.2) u, 1) : ℝ × ℝ × ℝ),
      y • ((1, 0, 0) : ℝ × ℝ × ℝ) + k • ((0, deriv (γ a.1.2) u, 1) : ℝ × ℝ × ℝ), a.2.2.1)}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The straight lines are the lines of the cylinder. -/
theorem mem_rowLines_straight {X : FreeMonoidalCategory (C × Bool)} {S : Set ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ rowLines X (fun a _ => a) S ↔ ∃ a ∈ (RibbonDiagramB.boundary X).pts, ∃ t ∈ S,
      ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ, z = ((a.1.1, a.1.2, t),
        (0, 0, x * outward a.2.2.2), (y * a.2.1.1, y * a.2.1.2, k), a.2.2.1) := by
  refine exists_congr fun a => and_congr_right fun ha => exists_congr fun t => and_congr_right
    fun _ => exists_congr fun x => and_congr_right fun _ => exists_congr fun y => and_congr_right
    fun _ => exists_congr fun k => ?_
  obtain ⟨h1, h2, -⟩ := RibbonDiagramB.boundary_point_shape ha
  simp [h1, h2]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A map that bends lines carries straight lines to the curves. -/
theorem image_rowLines {X : FreeMonoidalCategory (C × Bool)} {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {τ : ℝ → ℝ} {γ : ℝ → ℝ → ℝ} {L : Set ℝ} (hf : BendsLines f τ γ L)
    (hL : ∀ a ∈ (RibbonDiagramB.boundary X).pts, a.1.2 ∈ L) (S : Set ℝ) :
    (fun z => (f z.1, fderiv ℝ f z.1 z.2.1, fderiv ℝ f z.1 z.2.2.1, z.2.2.2)) ''
        rowLines X (fun a _ => a) S = rowLines X γ (τ '' S) := by
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩, rfl⟩
    obtain ⟨h1, ⟨d, hd, h2⟩, μ, hμ, h3⟩ := hf a.1.2 (hL a ha) t
    refine ⟨a, ha, τ t, mem_image_of_mem τ ht, x * d, mul_pos hx hd, y * μ, mul_pos hy hμ,
      k * d, ?_⟩
    simp only [deriv_const', map_smul, map_add, h1, h2, h3, smul_smul]
    rw [show x * outward a.2.2.2 * d = x * d * outward a.2.2.2 by ring]
  · rintro ⟨a, ha, _, ⟨t, ht, rfl⟩, x, hx, y, hy, k, rfl⟩
    obtain ⟨h1, ⟨d, hd, h2⟩, μ, hμ, h3⟩ := hf a.1.2 (hL a ha) t
    refine ⟨_, ⟨a, ha, t, ht, x / d, div_pos hx hd, y / μ, div_pos hy hμ, k / d, rfl⟩, ?_⟩
    simp only [deriv_const', map_smul, map_add, h1, h2, h3, smul_smul]
    rw [show x / d * outward a.2.2.2 * d = x * outward a.2.2.2 by field_simp,
      div_mul_cancel₀ y hμ.ne', div_mul_cancel₀ k hd.ne']

/-- The straight column of a row. -/
theorem columnFigure_id (X : FreeMonoidalCategory (C × Bool)) :
    columnFigure (RibbonDiagramB.id X) = (rowLines X (fun a _ => a) (Ioo (-1) 2), ∅) := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  have hd : ∀ (a : ℝ) (p : ℝ × ℝ × ℝ),
      fderiv ℝ (shift a) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := fun a p => by
    have e : shift a = fun q => q + (0, 0, a) := funext fun q => by simp [shift, Prod.ext_iff]
    rw [e, fderiv_add_const, fderiv_fun_id]
  simp only [columnFigure, RibbonDiagramB.figure, Figure.map, mem_ofPred_eq, mem_union, mem_image,
    hd, ContinuousLinearMap.id_apply, mem_rowLines_straight]
  have hsq : ∀ a ∈ (RibbonDiagramB.boundary X).pts, ∀ t,
      ((a.1.1, a.1.2, t) ∈ columnSlab ↔ t ∈ Ioo (-1 : ℝ) 2) := fun a ha t =>
    ⟨fun h => h.2, fun h => ⟨⟨Ioo_subset_Icc_self ((RibbonDiagramB.boundary X).mem_openSquare
      a ha).1,
      Ioo_subset_Icc_self ((RibbonDiagramB.boundary X).mem_openSquare a ha).2⟩, h⟩⟩
  constructor
  · rintro ⟨(⟨_, ⟨a, ha, t, -, x, hx, y, hy, w, rfl⟩, rfl⟩ | ⟨a, ha, t, -, x, hx, y, hy, w, rfl⟩) |
      ⟨_, ⟨a, ha, t, -, x, hx, y, hy, w, rfl⟩, rfl⟩, hz⟩
    · exact ⟨a, ha, t + -1, (hsq a ha _).1 hz, x, hx, y, hy, w, rfl⟩
    · exact ⟨a, ha, t, (hsq a ha _).1 hz, x, hx, y, hy, w, rfl⟩
    · exact ⟨a, ha, t + 1, (hsq a ha _).1 hz, x, hx, y, hy, w, rfl⟩
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨?_, (hsq a ha t).2 ht⟩
    rcases le_or_gt t 0 with h | h
    · exact .inl (.inl ⟨_, ⟨a, ha, t + 1, ⟨by linarith [ht.1], by linarith⟩, x, hx, y, hy, w, rfl⟩,
        by simp [shift]⟩)
    · rcases le_or_gt t 1 with h' | h'
      · exact .inl (.inr ⟨a, ha, t, ⟨h.le, h'⟩, x, hx, y, hy, w, rfl⟩)
      · exact .inr ⟨_, ⟨a, ha, t - 1, ⟨by linarith, by linarith [ht.2]⟩, x, hx, y, hy, w, rfl⟩,
          by simp [shift]⟩

/-- What an expression draws lies over a compact part of the open square. -/
theorem exists_margin {X Y : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X Y) :
    ∃ η > (0 : ℝ), η < 1 / 2 ∧ ∀ p : ℝ × ℝ × ℝ,
      ((∃ z ∈ E.figure.1, z.1 = p) ∨ ∃ w ∈ E.figure.2, ∃ q, w.1 q = p) →
        p.1 ∈ Ioo η (1 - η) ∧ p.2.1 ∈ Ioo η (1 - η) ∧ p.2.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn E
  have hin : ∀ p ∈ D.support, (p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.1 ∈ Ioo (0 : ℝ) 1) ∧
      p.2.2 ∈ Icc (0 : ℝ) 1 := fun p hp => by
    rcases mem_openCube_or_face D hp with h | ⟨top, a, ha, rfl⟩
    · exact ⟨h.1, Ioo_subset_Icc_self h.2⟩
    · refine ⟨?_, level_mem_Icc top⟩
      cases top <;> exact Boundary.mem_openSquare _ a ha
  have hc : IsCompact D.support :=
    (isCompact_iUnion fun r => isCompact_Icc.image (D.strand_contDiff r).continuous).union
      (isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image
        (D.plaque_contDiff c).continuous)
  set g : ℝ × ℝ × ℝ → ℝ := fun p => min (min p.1 (1 - p.1)) (min p.2.1 (1 - p.2.1)) with hg
  have hgc : Continuous g := ((continuous_fst.min (continuous_const.sub continuous_fst)).min
    (continuous_snd.fst.min (continuous_const.sub continuous_snd.fst)))
  obtain ⟨η₀, hη₀, hη⟩ : ∃ η₀ > 0, ∀ p ∈ D.support, η₀ ≤ g p := by
    rcases D.support.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun p hp => absurd hp (h ▸ notMem_empty p)⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := hc.exists_isMinOn h hgc.continuousOn
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hin p₀ hp₀
      exact ⟨g p₀, lt_min (lt_min h1 (sub_pos.2 h2)) (lt_min h3 (sub_pos.2 h4)), hmin⟩
  refine ⟨min η₀ (1 / 2) / 2, by positivity, by linarith [min_le_right η₀ (1 / 2)], fun p hp => ?_⟩
  have hps : p ∈ D.support := by
    rw [← hD] at hp
    rcases hp with ⟨z, ⟨r, s, hs, a, -, b, -, c, rfl⟩, rfl⟩ | ⟨w, ⟨c, rfl⟩, q, rfl⟩
    · exact D.strand_mem_support r hs
    · exact D.plaque_mem_support c q.2
  have h := hη p hps
  simp only [hg, le_min_iff] at h
  have := min_le_left η₀ (1 / 2)
  exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ⟨by linarith [h.2.1], by linarith [h.2.2]⟩,
    (hin p hps).2⟩

/-- A column is its expression and the straight lines below and above. -/
theorem columnFigure_fst {X : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X X) :
    (columnFigure E).1 = rowLines X (fun a _ => a) (Ioc (-1) 0 ∪ Ico 1 2) ∪ E.figure.1 := by
  obtain ⟨η, hη, -, hm⟩ := exists_margin E
  have hd : ∀ (a : ℝ) (p : ℝ × ℝ × ℝ),
      fderiv ℝ (shift a) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := fun a p => by
    have e : shift a = fun q => q + (0, 0, a) := funext fun q => by simp [shift, Prod.ext_iff]
    rw [e, fderiv_add_const, fderiv_fun_id]
  ext z
  simp only [columnFigure, Figure.map, mem_ofPred_eq, mem_union, mem_image, hd,
    ContinuousLinearMap.id_apply, mem_rowLines_straight]
  constructor
  · rintro ⟨(⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩ | hz) |
      ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩, hs⟩
    · exact .inl ⟨a, ha, t + -1, .inl ⟨hs.2.1, by linarith [ht.2]⟩, x, hx, y, hy, w, rfl⟩
    · exact .inr hz
    · exact .inl ⟨a, ha, t + 1, .inr ⟨by linarith [ht.1], hs.2.2⟩, x, hx, y, hy, w, rfl⟩
  · rintro (⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩ | hz)
    · have hsq := (RibbonDiagramB.boundary X).mem_openSquare a ha
      refine ⟨?_, ⟨⟨Ioo_subset_Icc_self hsq.1, Ioo_subset_Icc_self hsq.2⟩, ?_⟩⟩
      · rcases ht with ht | ht
        · exact .inl (.inl ⟨_, ⟨a, ha, t + 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, x,
            hx, y, hy, w, rfl⟩, by simp [shift]⟩)
        · exact .inr ⟨_, ⟨a, ha, t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, x, hx, y, hy,
            w, rfl⟩, by simp [shift]⟩
      · rcases ht with ht | ht <;> constructor <;> linarith [ht.1, ht.2]
    · obtain ⟨h1, h2, h3⟩ := hm z.1 (.inl ⟨z, hz, rfl⟩)
      exact ⟨.inl (.inr hz), ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1],
        by linarith [h2.2]⟩, by linarith [h3.1], by linarith [h3.2]⟩

/-- **The squeezed column.** -/
theorem exists_columnSqueeze {X : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X X)
    {l δ e : ℝ} (hl : 0 ≤ l) (hl' : l < 1 / 2)
    (hlX : ∀ a ∈ (RibbonDiagramB.boundary X).pts, a.1.2 ∈ Icc (1 / 2 - l) (1 / 2 + l))
    (hδ' : δ < 1 / 2) (he : 0 < e) (he' : 4 * e < δ) :
    ∃ (A A' : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (K : Set (ℝ × ℝ × ℝ)),
      (IsCompact K ∧ K ⊆ columnSlab ∧ (∀ x ∉ K, A x = x) ∧ ∀ x ∉ rowBox l δ, A' x = x) ∧
      ((∀ x, 0 < det3 (fderiv ℝ A x (1, 0, 0)) (fderiv ℝ A x (0, 1, 0)) (fderiv ℝ A x (0, 0, 1))) ∧
        ∀ x, 0 < det3 (fderiv ℝ A' x (1, 0, 0)) (fderiv ℝ A' x (0, 1, 0))
          (fderiv ℝ A' x (0, 0, 1))) ∧
      ((columnFigure E).map A).1 =
          {z ∈ ((columnFigure (RibbonDiagramB.id X)).map A').1 |
            z.1 ∉ cubeScale e '' openCube} ∪ (E.figure.map (cubeScale e)).1 ∧
      ((columnFigure E).map A).2 = (E.figure.map (cubeScale e)).2 ∧
      ∀ z, (z ∈ ((columnFigure (RibbonDiagramB.id X)).map A').1 ∧
          z.1 ∈ cubeScale e '' boxColumn) ↔
        ∃ a ∈ (RibbonDiagramB.boundary X).pts, ∃ t ∈ Icc (-(1 / 2) : ℝ) (3 / 2),
          ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
            z = (cubeScale e (a.1.1, a.1.2, t), (0, 0, x * outward a.2.2.2), (y, 0, k),
              a.2.2.1) := by
  obtain ⟨η₀, hη₀, -, hm⟩ := exists_margin E
  set η := min η₀ ((1 / 2 - l) / 2) with hη
  have hηpos : 0 < η := lt_min hη₀ (by linarith)
  obtain ⟨A, A', K, τ, γ, ⟨hK, hKs, hA, hA'⟩, hdet, hhom, ⟨hbA, hbA'⟩,
      ⟨hmono, hcont, hneg, htwo, hzero, hone⟩, hγ⟩ :=
    exists_rowSqueeze hηpos hl ((min_le_right _ _).trans_lt (by linarith)) hδ' he he'
  refine ⟨A, A', K, ⟨hK, fun p hp => ?_, hA, hA'⟩, hdet, ?_⟩
  · exact ⟨⟨Ioo_subset_Icc_self (hKs hp).1, Ioo_subset_Icc_self (hKs hp).2.1⟩, (hKs hp).2.2⟩
  have hnear : ∀ p, ((∃ z ∈ E.figure.1, z.1 = p) ∨ ∃ w ∈ E.figure.2, ∃ q, w.1 q = p) →
      (A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) =ᶠ[nhds p] cubeScale e := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hm p hp
    have := min_le_left η₀ ((1 / 2 - l) / 2)
    exact hhom p ⟨by linarith [h1.1], by linarith [h1.2]⟩ ⟨by linarith [h2.1], by linarith [h2.2]⟩
      h3
  have himg : τ '' (Ioc (-1) 0 ∪ Ico 1 2) = Ioc (-1) (τ 0) ∪ Ico (τ 1) 2 := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, ht | ht, rfl⟩
      · exact .inl ⟨hneg ▸ hmono ht.1, hmono.monotone ht.2⟩
      · exact .inr ⟨hmono.monotone ht.1, htwo ▸ hmono ht.2⟩
    · rintro u (hu | hu)
      · obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioc (by norm_num : (-1 : ℝ) ≤ 0)
          hcont.continuousOn (by rw [hneg]; exact hu)
        exact ⟨t, .inl ht, rfl⟩
      · obtain ⟨t, ht, rfl⟩ := intermediate_value_Ico (by norm_num : (1 : ℝ) ≤ 2)
          hcont.continuousOn (by rw [htwo]; exact hu)
        exact ⟨t, .inr ht, rfl⟩
  have hid : ((columnFigure (RibbonDiagramB.id X)).map A').1 = rowLines X γ (Ioo (-1) 2) := by
    rw [columnFigure_id]
    exact (image_rowLines hbA' hlX _).trans (by rw [image_id])
  have hbox : ∀ a u, u ∈ Ioo (1 / 2 - 2 * e) (1 / 2 + 2 * e) →
      cubeScale e (1 / 2, a, (u - 1 / 2) / e + 1 / 2) = (1 / 2, γ a u, u) := fun a u hu => by
    rw [(hγ a u hu).1]
    ext <;> simp [cubeScale]
    field_simp
    ring
  refine ⟨?_, ?_, fun z => ?_⟩
  · rw [hid, Figure.map, columnFigure_fst, image_union, image_rowLines hbA hlX, himg]
    refine congrArg₂ (· ∪ ·) (Set.ext fun z => ⟨?_, ?_⟩) (image_congr fun z hz => ?_)
    · rintro ⟨a, ha, u, hu, x, hx, y, hy, k, rfl⟩
      refine ⟨⟨a, ha, u, ?_, x, hx, y, hy, k, rfl⟩, ?_⟩
      · rcases hu with hu | hu
        · exact ⟨hu.1, by linarith [hu.2]⟩
        · exact ⟨by linarith [hu.1], hu.2⟩
      · rintro ⟨p, hp, hpe⟩
        have h3 : 1 / 2 + e * (p.2.2 - 1 / 2) = u := congrArg (fun q => q.2.2) hpe
        rcases hu with hu | hu
        · nlinarith [hu.2, hp.2.1]
        · nlinarith [hu.1, hp.2.2]
    · rintro ⟨⟨a, ha, u, hu, x, hx, y, hy, k, rfl⟩, hout⟩
      refine ⟨a, ha, u, ?_, x, hx, y, hy, k, rfl⟩
      rcases le_or_gt u (τ 0) with h | h
      · exact .inl ⟨hu.1, h⟩
      · rcases le_or_gt (τ 1) u with h' | h'
        · exact .inr ⟨h', hu.2⟩
        · refine absurd ⟨(1 / 2, a.1.2, (u - 1 / 2) / e + 1 / 2),
            ⟨⟨⟨by norm_num, by norm_num⟩, ((RibbonDiagramB.boundary X).mem_openSquare a ha).2⟩,
              ?_⟩,
            hbox _ u ⟨by linarith, by linarith⟩⟩ hout
          · simp only [mem_Ioo]
            constructor
            · linarith [show -(1 / 2) < (u - 1 / 2) / e by rw [lt_div_iff₀ he]; linarith]
            · linarith [show (u - 1 / 2) / e < 1 / 2 by rw [div_lt_iff₀ he]; linarith]
    · have h := hnear z.1 (.inl ⟨z, hz, rfl⟩)
      simp only [h.self_of_nhds, h.fderiv_eq]
  · refine image_congr fun w hw => Prod.ext (funext fun q => ?_) rfl
    exact (hnear _ (.inr ⟨w, hw, q, rfl⟩)).self_of_nhds
  · rw [hid]
    constructor
    · rintro ⟨⟨a, ha, u, -, x, hx, y, hy, k, rfl⟩, p, hp, hpe⟩
      have h3 : 1 / 2 + e * (p.2.2 - 1 / 2) = u := congrArg (fun q => q.2.2) hpe
      have hu : u ∈ Ioo (1 / 2 - 2 * e) (1 / 2 + 2 * e) := by
        obtain ⟨h1, h2⟩ := hp.2
        constructor <;> nlinarith
      refine ⟨a, ha, p.2.2, hp.2, x, hx, y, hy, k, ?_⟩
      have e1 := hbox a.1.2 u hu
      rw [show (u - 1 / 2) / e + 1 / 2 = p.2.2 by rw [← h3]; field_simp; ring] at e1
      rw [(RibbonDiagramB.boundary_point_shape ha).1, (hγ a.1.2 u hu).2, ← e1]
      simp
    · rintro ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩
      obtain ⟨h1, h2, h4⟩ := RibbonDiagramB.boundary_point_shape ha
      set u := 1 / 2 + e * (t - 1 / 2) with hu'
      have hu : u ∈ Ioo (1 / 2 - 2 * e) (1 / 2 + 2 * e) := by
        obtain ⟨h1, h2⟩ := ht
        constructor <;> nlinarith
      refine ⟨⟨a, ha, u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, x, hx, y, hy, k, ?_⟩,
        mem_image_of_mem _ ⟨⟨by rw [h1]; norm_num, Ioo_subset_Icc_self h4⟩, ht⟩⟩
      have e1 := hbox a.1.2 u hu
      rw [show (u - 1 / 2) / e + 1 / 2 = t by rw [hu']; field_simp; ring] at e1
      rw [h1, (hγ a.1.2 u hu).2, e1]
      simp

end DGGPR.Spanning

end
