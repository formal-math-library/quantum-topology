/-
The figures of a vertical ribbon and of a local modification as bands along a vector field.
-/
import Canon.Lemmas.CGP.Modification.Bigon
import Canon.Lemmas.CGP.Modification.UnknotShape
import Canon.Lemmas.RibbonGraph.BandFigure

/-!
# Bands

A figure of space whose points lie on curves tangent to a vector field, with the first
coordinate direction as framing, is a band.  The vertical ribbon and the graph of a local
modification, drawn in the cube, consist of bands along the field of the lines
`y = 1 / 2 + c w(t)`; carried by `CGP.StandingUnknot.tube` they become bands along
`CGP.StandingUnknot.velocity`.

## Main definitions and results

* `RibbonGraphB.image_bandFigure`: the image of a band under a map of points and vectors.
* `CGP.StandingUnknot.figure_id_map_tube`, `CGP.StandingUnknot.figure_bigon_map_tube_fst`,
  `CGP.StandingUnknot.figure_bigon_map_tube_snd`: the two figures carried by the tube.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonSkein RibbonDiagramB
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

variable {C : Type u}

theorem bandFigure_union (S S' : Set (ℝ × ℝ × ℝ)) (v : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (X : C) :
    bandFigure (S ∪ S') v X = bandFigure S v X ∪ bandFigure S' v X := by
  ext z
  simp only [bandFigure, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp | hp, h⟩
    exacts [Or.inl ⟨p, hp, h⟩, Or.inr ⟨p, hp, h⟩]
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    exacts [⟨p, Or.inl hp, h⟩, ⟨p, Or.inr hp, h⟩]

/-- The part of a band in a set is the band over the intersection. -/
theorem bandFigure_sep (S K : Set (ℝ × ℝ × ℝ)) (v : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (X : C) :
    {z ∈ bandFigure S v X | z.1 ∈ K} = bandFigure (S ∩ K) v X := by
  ext z
  constructor
  · rintro ⟨⟨p, hp, a, ha, b, hb, c, rfl⟩, hK⟩
    exact ⟨p, ⟨hp, hK⟩, a, ha, b, hb, c, rfl⟩
  · rintro ⟨p, ⟨hp, hK⟩, a, ha, b, hb, c, rfl⟩
    exact ⟨⟨p, hp, a, ha, b, hb, c, rfl⟩, hK⟩

/-- The image of a band under a map of points and vectors is a band, when the field and the
framing direction go to positive multiples of the new field and of the framing direction. -/
theorem image_bandFigure {S : Set (ℝ × ℝ × ℝ)} {v v' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : C}
    (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ)
    (hL : ∀ p ∈ S, ∃ k > (0 : ℝ), ∃ m > (0 : ℝ), L p (v p) = k • v' (h p) ∧
      L p ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = m • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) :
    (fun z => (h z.1, L z.1 z.2.1, L z.1 z.2.2.1, z.2.2.2)) '' bandFigure S v X =
      bandFigure (h '' S) v' X := by
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, a, ha, b, hb, c, rfl⟩, rfl⟩
    obtain ⟨k, hk, m, hm, hv, he⟩ := hL p hp
    refine ⟨h p, mem_image_of_mem h hp, a * k, mul_pos ha hk, b * m, mul_pos hb hm, c * k, ?_⟩
    simp only [map_smul, map_add, hv, he, smul_smul]
  · rintro ⟨_, ⟨p, hp, rfl⟩, a, ha, b, hb, c, rfl⟩
    obtain ⟨k, hk, m, hm, hv, he⟩ := hL p hp
    refine ⟨_, ⟨p, hp, a / k, div_pos ha hk, b / m, div_pos hb hm, c / k, rfl⟩, ?_⟩
    simp only [map_smul, map_add, hv, he, smul_smul, div_mul_cancel₀ _ hk.ne',
      div_mul_cancel₀ _ hm.ne']

end RibbonGraphB

namespace CGP.StandingUnknot

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The field of the lines `y = 1 / 2 + c w(t)` of the cube. -/
def lineField (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, c * bigonSlope p.2.2, 1)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A band over a line, carried by the tube map, is a band along the velocity. -/
theorem map_tube_bandFigure_line {c : ℝ} (hc : |c| ≤ 1) {J : Set ℝ} (hJ : J ⊆ Icc 0 1) (X : C) :
    (fun z => (tube z.1, fderiv ℝ tube z.1 z.2.1, fderiv ℝ tube z.1 z.2.2.1, z.2.2.2)) ''
        bandFigure (line c '' J) (lineField c) X =
      bandFigure (tube '' (line c '' J)) (velocity c) X := by
  refine image_bandFigure tube (fderiv ℝ tube) ?_
  rintro _ ⟨t, ht, rfl⟩
  have hd := line_mem_tubeDom hc (hJ ht)
  refine ⟨_, tube_line_scale_pos hc (hJ ht), 1 / 8, by norm_num, ?_, ?_⟩
  · rw [fderiv_tube hd]
    exact tubeDeriv_line hc (hJ ht)
  · rw [fderiv_tube hd, tubeDeriv_fst]
    simp

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A leg of a coupon, retracted to a half of the cube, is a band over a piece of a line. -/
theorem image_legFigure_eq_bandFigure {b top : Bool} {m : Block} {X : C} {c t₀ : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1,
      squeeze b (leg top (m.app (1 / 2, 1 / 2)).2 s) = line c (t₀ + s / 6) ∧
        squeezeL (deriv (leg top (m.app (1 / 2, 1 / 2)).2) s) =
          (1 / 6 : ℝ) • lineField c (line c (t₀ + s / 6))) :
    (fun z => (squeeze b z.1, squeezeL z.2.1, squeezeL z.2.2.1, z.2.2.2)) ''
        (legFigure top m (X, true)).1 =
      bandFigure (line c '' Icc t₀ (t₀ + 1 / 6)) (lineField c) X := by
  set y := (m.app (1 / 2, 1 / 2)).2 with hy
  have himg : (fun s => squeeze b (leg top y s)) '' Icc (0 : ℝ) 1 =
      line c '' Icc t₀ (t₀ + 1 / 6) := by
    ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨t₀ + s / 6, ⟨by linarith [hs.1], by linarith [hs.2]⟩, (h s hs).1.symm⟩
    · rintro ⟨t, ht, rfl⟩
      have hs : 6 * (t - t₀) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨6 * (t - t₀), hs, (h _ hs).1.trans ?_⟩
      congr 1
      ring
  rw [← himg]
  refine Eq.trans ?_ (curve_eq_bandFigure (γ := fun s => squeeze b (leg top y s))
    (τ := fun s => squeezeL (deriv (leg top y) s)) (J := Icc 0 1) fun s hs => ?_)
  · ext z
    constructor
    · rintro ⟨_, ⟨s, hs, a, ha, d, hd, e, rfl⟩, rfl⟩
      refine ⟨s, hs, a, ha, d, hd, e, ?_⟩
      simp only [outward, if_true, mul_one, map_smul, map_add, squeezeL_apply,
        Prod.smul_mk, smul_eq_mul, mul_zero, zero_div, ← hy]
    · rintro ⟨s, hs, a, ha, d, hd, e, rfl⟩
      refine ⟨_, ⟨s, hs, a, ha, d, hd, e, rfl⟩, ?_⟩
      simp only [outward, if_true, mul_one, map_smul, map_add, squeezeL_apply,
        Prod.smul_mk, smul_eq_mul, mul_zero, zero_div, ← hy]
  · exact ⟨1 / 6, by norm_num, by
      show squeezeL (deriv (leg top y) s) = _ • lineField c (squeeze b (leg top y s))
      rw [(h s hs).1]
      exact (h s hs).2⟩

/-- The ribbon of the identity of a point is the band over the axis. -/
theorem figure_id_fst (P : C) :
    (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))).figure.1 =
      bandFigure (line 0 '' Icc 0 1) (lineField 0) P := by
  ext z
  constructor
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    rw [show a = ((1 / 2, 1 / 2), (1, 0), P, true) from ha]
    refine ⟨_, ⟨t, ht, rfl⟩, x, hx, y, hy, w, ?_⟩
    simp [lineField, line, outward]
  · rintro ⟨_, ⟨t, ht, rfl⟩, a, ha, b, hb, c, rfl⟩
    refine ⟨((1 / 2, 1 / 2), (1, 0), P, true), rfl, t, ht, a, ha, b, hb, c, ?_⟩
    simp [lineField, line, outward]

variable {P V W : C} (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P)

/-- The ribbons of the graph of a local modification are bands over the two ends of the axis and
over the two middle curves. -/
theorem figure_bigon_fst_eq_band :
    (RibbonDiagramB.bigon f g).figure.1 =
      bandFigure (line 0 '' (Icc 0 (1 / 6) ∪ Icc (5 / 6) 1)) (lineField 0) P ∪
        (bandFigure (line (-1) '' Icc (1 / 3) (2 / 3)) (lineField (-1)) V ∪
          bandFigure (line 1 '' Icc (1 / 3) (2 / 3)) (lineField 1) W) := by
  have hmid : Icc (1 / 3 : ℝ) (2 / 3) =
      Icc (1 / 3) (1 / 3 + 1 / 6) ∪ Icc (1 / 2) (1 / 2 + 1 / 6) := by
    rw [show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) + 1 / 6 = 2 / 3 by norm_num,
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have hend : Icc (0 : ℝ) (1 / 6) ∪ Icc (5 / 6) 1 =
      Icc 0 (0 + 1 / 6) ∪ Icc (5 / 6) (5 / 6 + 1 / 6) := by
    norm_num
  have e1 := image_legFigure_eq_bandFigure (X := P) (b := false) (top := false) (m := Block.one)
    (c := 0) (t₀ := 0) fun s hs => by
    rw [one_app]
    constructor
    · rw [leg_apply]
      simp only [squeeze, level, Bool.false_eq_true, if_false, line, Prod.mk.injEq, true_and]
      constructor <;> ring
    · rw [deriv_leg, squeezeL_apply]
      simp only [lineField, Prod.smul_mk, smul_eq_mul, mul_zero, zero_mul, Prod.mk.injEq, true_and]
      constructor <;> ring
  have e2 := image_legFigure_eq_bandFigure (X := P) (b := true) (top := true) (m := Block.one)
    (c := 0) (t₀ := 5 / 6) fun s hs => by
    rw [one_app]
    constructor
    · rw [leg_apply]
      simp only [squeeze, level, if_true, line, Prod.mk.injEq, true_and]
      constructor <;> ring
    · rw [deriv_leg, squeezeL_apply]
      simp only [lineField, Prod.smul_mk, smul_eq_mul, mul_zero, zero_mul, Prod.mk.injEq, true_and]
      constructor <;> ring
  have e3 := image_legFigure_eq_bandFigure (X := V) (b := false) (top := true)
    (m := Block.lHalf.comp Block.one) (c := -1) (t₀ := 1 / 3) fun s hs => by
    rw [lHalf_one_app]
    constructor
    · rw [leg_apply]
      simp only [squeeze, level, legStep, Bool.false_eq_true, if_false, if_true, line,
        Prod.mk.injEq, true_and]
      rw [bigonWidth_of_le (by linarith [hs.2]), show 6 * (1 / 3 + s / 6) - 2 = s by ring]
      constructor <;> ring
    · rw [deriv_leg, squeezeL_apply, deriv_legStep_true]
      simp only [lineField, line]
      rw [bigonSlope_of_le (by linarith [hs.2]), show 6 * (1 / 3 + s / 6) - 2 = s by ring]
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, true_and]
      constructor <;> ring
  have e4 := image_legFigure_eq_bandFigure (X := W) (b := false) (top := true)
    (m := Block.rHalf.comp Block.one) (c := 1) (t₀ := 1 / 3) fun s hs => by
    rw [rHalf_one_app]
    constructor
    · rw [leg_apply]
      simp only [squeeze, level, legStep, Bool.false_eq_true, if_false, if_true, line,
        Prod.mk.injEq, true_and]
      rw [bigonWidth_of_le (by linarith [hs.2]), show 6 * (1 / 3 + s / 6) - 2 = s by ring]
      constructor <;> ring
    · rw [deriv_leg, squeezeL_apply, deriv_legStep_true]
      simp only [lineField, line]
      rw [bigonSlope_of_le (by linarith [hs.2]), show 6 * (1 / 3 + s / 6) - 2 = s by ring]
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, true_and]
      constructor <;> ring
  have e5 := image_legFigure_eq_bandFigure (X := V) (b := true) (top := false)
    (m := Block.lHalf.comp Block.one) (c := -1) (t₀ := 1 / 2) fun s hs => by
    rw [lHalf_one_app]
    constructor
    · rw [leg_apply]
      simp only [squeeze, level, legStep, Bool.false_eq_true, if_false, if_true, line,
        Prod.mk.injEq, true_and]
      rw [bigonWidth_of_ge (by linarith [hs.1]), show 6 * (1 / 2 + s / 6) - 3 = s by ring]
      constructor <;> ring
    · rw [deriv_leg, squeezeL_apply, deriv_legStep_false]
      simp only [lineField, line]
      rw [bigonSlope_of_ge (by linarith [hs.1]), show 6 * (1 / 2 + s / 6) - 3 = s by ring]
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, true_and]
      constructor <;> ring
  have e6 := image_legFigure_eq_bandFigure (X := W) (b := true) (top := false)
    (m := Block.rHalf.comp Block.one) (c := 1) (t₀ := 1 / 2) fun s hs => by
    rw [rHalf_one_app]
    constructor
    · rw [leg_apply]
      simp only [squeeze, level, legStep, Bool.false_eq_true, if_false, if_true, line,
        Prod.mk.injEq, true_and]
      rw [bigonWidth_of_ge (by linarith [hs.1]), show 6 * (1 / 2 + s / 6) - 3 = s by ring]
      constructor <;> ring
    · rw [deriv_leg, squeezeL_apply, deriv_legStep_false]
      simp only [lineField, line]
      rw [bigonSlope_of_ge (by linarith [hs.1]), show 6 * (1 / 2 + s / 6) - 3 = s by ring]
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, true_and]
      constructor <;> ring
  rw [figure_bigon_fst, image_union, image_union, image_union, image_union, e1, e2, e3, e4, e5,
    e6, hend, hmid, image_union, image_union, image_union, bandFigure_union, bandFigure_union,
    bandFigure_union]
  ac_rfl

/-- The axis of the cube, carried by the tube map, is the band over the arc of the circle in
the image of the cube. -/
theorem figure_id_map_tube (P : C) :
    ((RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))).figure.map tube).1 =
      bandFigure (tube '' (line 0 '' Icc 0 1)) (velocity 0) P := by
  simp only [Figure.map]
  rw [figure_id_fst, map_tube_bandFigure_line (by simp) subset_rfl]

/-- The ribbons of the graph of a local modification, carried by the tube map. -/
theorem figure_bigon_map_tube_fst :
    ((RibbonDiagramB.bigon f g).figure.map tube).1 =
      bandFigure (tube '' (line 0 '' (Icc 0 (1 / 6) ∪ Icc (5 / 6) 1))) (velocity 0) P ∪
        (bandFigure (tube '' (line (-1) '' Icc (1 / 3) (2 / 3))) (velocity (-1)) V ∪
          bandFigure (tube '' (line 1 '' Icc (1 / 3) (2 / 3))) (velocity 1) W) := by
  have h1 : Icc (1 / 3 : ℝ) (2 / 3) ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  simp only [Figure.map]
  rw [figure_bigon_fst_eq_band]
  exact (image_union ..).trans (congrArg₂ _
    (map_tube_bandFigure_line (by simp) (union_subset (Icc_subset_Icc le_rfl (by norm_num))
      (Icc_subset_Icc (by norm_num) le_rfl)) P)
    ((image_union ..).trans (congrArg₂ _ (map_tube_bandFigure_line (by simp) h1 V)
      (map_tube_bandFigure_line (by simp) h1 W))))

/-- The coupons of the graph of a local modification, carried by the tube map. -/
theorem figure_bigon_map_tube_snd :
    ((RibbonDiagramB.bigon f g).figure.map tube).2 =
      {(tube ∘ squeeze false ∘ unitSquare.domRestrict square, Arrow.mk f),
        (tube ∘ squeeze true ∘ unitSquare.domRestrict square, Arrow.mk g)} := by
  have hf : Arrow.mk ((rowIso (FreeMonoidalCategory.of (P, true))).hom ≫ f ≫
      (rowIso ((FreeMonoidalCategory.of (V, true)).tensor
        (FreeMonoidalCategory.of (W, true)))).inv) = Arrow.mk f := by
    refine congrArg Arrow.mk ?_
    simp [rowIso, tensorListAppend, endObjs, signedObj]
    show 𝟙 P ≫ f ≫ (Iso.refl (V ⊗ W) ≪≫ (Iso.refl V ⊗ᵢ Iso.refl W)).inv = f
    simp
  have hg : Arrow.mk ((rowIso ((FreeMonoidalCategory.of (V, true)).tensor
      (FreeMonoidalCategory.of (W, true)))).hom ≫ g ≫
        (rowIso (FreeMonoidalCategory.of (P, true))).inv) = Arrow.mk g := by
    refine congrArg Arrow.mk ?_
    simp [rowIso, tensorListAppend, endObjs, signedObj]
    show (Iso.refl (V ⊗ W) ≪≫ (Iso.refl V ⊗ᵢ Iso.refl W)).hom ≫ g ≫ 𝟙 P = g
    simp
  show (fun w => (tube ∘ w.1, w.2)) '' ((Figure.map (squeeze false) _).2 ∪
    (Figure.map (squeeze true) _).2) = _
  simp only [Figure.map, RibbonDiagramB.figure, Prod.snd_sup, iSup_legFigure_snd, union_empty,
    empty_union, sup_eq_union, image_singleton, singleton_union, image_insert_eq]
  exact congrArg₂ (fun a b => ({a, b} : Set _)) (congrArg _ hf) (congrArg _ hg)

end CGP.StandingUnknot
