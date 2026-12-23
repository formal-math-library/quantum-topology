/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Loops.Tracks
import Canon.Homfly.GraphBasis.Proofs.Spanning.RegionPart

/-!
# A coupon over the sector completes the windows to the loops

When a figure near the loops is straight in every window, replacing what the column over the
sector shows by a coupon with legs gives exactly the arcs of the loops and one square, that of
their coupon up to parametrisation.

## Main results

* `ShortProofs.SurgeryHQFT.coupon_mem_sector`: all coupons lie over the sector.
* `ShortProofs.SurgeryHQFT.outside_sup_coupon`: the figure with one coupon.
* `ShortProofs.SurgeryHQFT.isSameCoupon_loopSquare`: its square.
-/

open scoped ContDiff Topology
open Set Filter CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB
open FieldTheoryResults.SurgeryHQFT SkeinStructure.GraphBasis

noncomputable section

universe v u

namespace ShortProofs.SurgeryHQFT

variable {C : Type u} [Category.{v} C] {g : ℕ} {G : Figure C} {τ : ℝ → ℝ}

/-- The two ends of the column over the sector cover the angles up to the square. -/
theorem image_sectorTurn_ends : sectorTurn '' (Ioc (-1) (1 / 3) ∪ Ico (2 / 3) 2) =
    Ioc (Real.pi / 2) (3 * Real.pi / 4) ∪ Ico (5 * Real.pi / 4) (3 * Real.pi / 2) := by
  obtain ⟨h₀, -, -, h₁, h₂, -, -, h₃⟩ := sectorTurn_values
  have hc := contDiff_sectorTurn.continuous.continuousOn (s := (univ : Set ℝ))
  rw [image_union]
  congr 1
  · rw [show Real.pi / 2 = sectorTurn (-1) by rw [h₀]; ring,
      show 3 * Real.pi / 4 = sectorTurn (1 / 3) by rw [h₁]; ring]
    exact Subset.antisymm (image_subset_iff.2 fun t ht =>
      ⟨strictMono_sectorTurn ht.1, strictMono_sectorTurn.monotone ht.2⟩)
      (intermediate_value_Ioc (by norm_num) (hc.mono (subset_univ _)))
  · rw [show 5 * Real.pi / 4 = sectorTurn (2 / 3) by rw [h₂]; ring,
      show 3 * Real.pi / 2 = sectorTurn 2 by rw [h₃]; ring]
    exact Subset.antisymm (image_subset_iff.2 fun t ht =>
      ⟨strictMono_sectorTurn.monotone ht.1, strictMono_sectorTurn ht.2⟩)
      (intermediate_value_Ico (by norm_num) (hc.mono (subset_univ _)))

variable [MonoidalCategory C] [RightRigidCategory C] {a : Fin g → C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **All coupons lie over the sector.** -/
theorem coupon_mem_sector (hg : 0 < g) (hτ : IsPortMap g (rowPort a) τ)
    (hGN : PointsIn G (loopNear g))
    (hwin : ∀ i : Fin g, IsStraightOver (windowColumn g i) midHeights (some (a i)) G)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ G.2) (q : unitSquare) :
    w.1 q ∈ sectorColumn g τ '' column := by
  rcases loopNear_cases hg hτ (hGN.2 w hw q) with ⟨i, hi, h⟩ | ⟨p, hp, ht, e⟩
  · exact absurd h ((hwin ⟨i, hi⟩).2 w hw q)
  · exact ⟨p, ⟨⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩,
      by linarith [ht.1], by linarith [ht.2]⟩, e⟩

/-- **The figure with one coupon.**  Outside the column over the sector, together with a coupon
shown there, the figure is the arcs of the loops and one square. -/
theorem outside_sup_coupon (hg : 0 < g) (hτ : IsPortMap g (rowPort a) τ)
    (hGN : PointsIn G (loopNear g))
    (hwin : ∀ i : Fin g, IsStraightOver (windowColumn g i) midHeights (some (a i)) G)
    (e : RibbonDiagramB.obj (loopRow a) ⟶ RibbonDiagramB.obj (loopRow a)) :
    (outsidePart G (fun _ : Unit => sectorColumn g τ) ⊔
        (columnFigure (RibbonDiagramB.coupon (loopRow a) (loopRow a) e)).map (sectorColumn g τ)).1 =
      loopArcs g a ∧
    (outsidePart G (fun _ : Unit => sectorColumn g τ) ⊔
        (columnFigure (RibbonDiagramB.coupon (loopRow a) (loopRow a) e)).map (sectorColumn g τ)).2 =
      {(sectorColumn g τ ∘ unitSquare.domRestrict RibbonDiagramB.square,
        Arrow.mk ((RibbonDiagramB.rowIso (loopRow a)).hom ≫ e ≫
          (RibbonDiagramB.rowIso (loopRow a)).inv))} := by
  have hpi := Real.pi_pos
  constructor
  · have himage : ((columnFigure (RibbonDiagramB.coupon (loopRow a) (loopRow a) e)).map
        (sectorColumn g τ)).1 = ⋃ i : Fin g, loopTrack g i (a i)
          (Ioc (Real.pi / 2) (3 * Real.pi / 4) ∪ Ico (5 * Real.pi / 4) (3 * Real.pi / 2)) := by
      rw [← image_sectorTurn_ends, ← map_rowLines_sector hτ,
        ← columnFigure_coupon_fst_legPath (loopRow a) e]
      rfl
    rw [Prod.fst_sup, himage, loopArcs_eq_iUnion]
    show _ ∪ _ = _
    ext z
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨hz, hout⟩ | ⟨i, φ, hφ, r⟩)
      · rcases loopNear_cases hg hτ (hGN.1 z hz) with ⟨i, hi, h⟩ | ⟨p, hp, ht, he⟩
        · obtain ⟨φ, hφ, r⟩ := (window_track (hwin ⟨i, hi⟩)).subset ⟨hz, h⟩
          exact ⟨⟨i, hi⟩, φ, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, r⟩
        · exact absurd ⟨p, ⟨⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩,
            by linarith [ht.1], by linarith [ht.2]⟩, he⟩ (hout ())
      · refine ⟨i, ?_⟩
        rcases hφ with h | h
        · exact ⟨φ, ⟨by linarith [h.1], h.2⟩, r⟩
        · rw [← loopTrack_shift g i (a i) _ 1]
          exact ⟨φ, ⟨φ - 2 * Real.pi, ⟨by linarith [h.1], by linarith [h.2]⟩,
            by push_cast; ring⟩, r⟩
    · rintro ⟨i, φ, hφ, r⟩
      by_cases h₀ : Real.pi / 2 < φ
      · exact Or.inr ⟨i, φ, Or.inl ⟨h₀, hφ.2⟩, r⟩
      by_cases h₁ : φ < -(Real.pi / 2)
      · refine Or.inr ⟨i, ?_⟩
        rw [← loopTrack_shift g i (a i) _ (-1)]
        exact ⟨φ, ⟨φ + 2 * Real.pi, Or.inr ⟨by linarith [hφ.1], by linarith⟩,
          by push_cast; ring⟩, r⟩
      rw [not_lt] at h₀ h₁
      obtain ⟨hz, -⟩ :=
        (window_track (hwin i)).superset ⟨φ, ⟨by linarith, by linarith⟩, r⟩
      refine Or.inl ⟨hz, fun _ ⟨p, hp, hpe⟩ => ?_⟩
      obtain ⟨α, hα, β, hβ, ε, rfl⟩ := r
      have hpos : 0 < sectorSpan g τ p.2 := by
        have := (sectorSpan_mem hg hτ hp.1.2 p.2.2).1
        simp only [innerRadius] at this
        linarith
      obtain ⟨-, -, m, hm⟩ := (loopPlace_eq_iff (q := (0, loopRadius i, φ)) hpos
        (show (0 : ℝ) < loopRadius i by
          simp only [loopRadius]
          linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)])).1 hpe
      simp only at hm
      obtain ⟨v₀, -, -, -, -, -, -, v₁⟩ := sectorTurn_values
      have t₀ := strictMono_sectorTurn hp.2.1
      have t₁ := strictMono_sectorTurn hp.2.2
      rw [v₀] at t₀
      rw [v₁] at t₁
      have m₁ : (m : ℝ) < 1 := by nlinarith
      have m₀ : (0 : ℝ) < m := by nlinarith
      have m₁' : m < 1 := by exact_mod_cast m₁
      have m₀' : 0 < m := by exact_mod_cast m₀
      omega
  · rw [Prod.snd_sup]
    show _ ∪ _ = _
    have hnone : (outsidePart G (fun _ : Unit => sectorColumn g τ)).2 = ∅ :=
      eq_empty_iff_forall_notMem.2 fun w hw =>
        hw.2 () ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
          (coupon_mem_sector hg hτ hGN hwin hw.1 _)
    rw [hnone, empty_union]
    show _ '' ((⨆ w ∈ (RibbonDiagramB.places (loopRow a)).zip (RibbonDiagramB.ends (loopRow a)),
        RibbonDiagramB.legFigure false w.1 w.2).2 ∪
      (⨆ w ∈ (RibbonDiagramB.places (loopRow a)).zip (RibbonDiagramB.ends (loopRow a)),
        RibbonDiagramB.legFigure true w.1 w.2).2 ∪ {_}) = _
    rw [RibbonDiagramB.iSup_legFigure_snd, RibbonDiagramB.iSup_legFigure_snd, union_empty,
      empty_union, image_singleton]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A continuous increasing map of the unit interval onto itself is a homeomorphism of it. -/
theorem exists_homeomorph_Icc {f : ℝ → ℝ} (hf : Continuous f) (hm : StrictMono f) (h₀ : f 0 = 0)
    (h₁ : f 1 = 1) : ∃ e : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1, ∀ x, (e x : ℝ) = f x := by
  have hmaps : ∀ x : Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨h₀.ge.trans (hm.monotone x.2.1), (hm.monotone x.2.2).trans h₁.le⟩
  let F : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun x => ⟨f x, hmaps x⟩
  have hb : Function.Bijective F :=
    ⟨fun x y h => Subtype.ext (hm.injective (congrArg Subtype.val h)),
    fun y => by
      obtain ⟨x, hx, e⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
        (show (y : ℝ) ∈ Icc (f 0) (f 1) by rw [h₀, h₁]; exact y.2)
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩⟩
  have hcont : Continuous (Equiv.ofBijective F hb) :=
    (hf.comp continuous_subtype_val).subtype_mk _
  exact ⟨hcont.homeoOfEquivCompactToT2, fun x => rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **The square shown over the sector is that of the coupon of the loops**, with another
parameter. -/
theorem isSameCoupon_loopSquare {y : Fin g → ℝ} (hτ : IsPortMap g y τ) :
    IsSameCoupon (unitSquare.domRestrict (loopSquare g))
      (sectorColumn g τ ∘ unitSquare.domRestrict RibbonDiagramB.square) := by
  have hpi := Real.pi_pos
  obtain ⟨-, -, -, v₀, v₁, -, -, -⟩ := sectorTurn_values
  obtain ⟨e₁, he₁⟩ := exists_homeomorph_Icc hτ.smooth.continuous
    (strictMono_of_deriv_pos hτ.deriv_pos) hτ.left hτ.right
  obtain ⟨e₂, he₂⟩ := exists_homeomorph_Icc
    (f := fun t => (sectorTurn (1 / 3 + t / 3) - 3 * Real.pi / 4) / (Real.pi / 2))
    (((contDiff_sectorTurn.continuous.comp (by fun_prop)).sub continuous_const).div_const _)
    (fun s t h => (div_lt_div_iff_of_pos_right (by positivity)).2
      (sub_lt_sub_right (strictMono_sectorTurn (by linarith)) _))
    (by norm_num; rw [v₀]; ring)
    (by
      show (sectorTurn (1 / 3 + 1 / 3) - _) / _ = _
      rw [show (1 / 3 + 1 / 3 : ℝ) = 2 / 3 by norm_num, v₁]
      field_simp
      ring)
  let ρ : unitSquare ≃ₜ unitSquare :=
    (Homeomorph.Set.prod _ _).trans ((e₁.prodCongr e₂).trans (Homeomorph.Set.prod _ _).symm)
  have hρ : ∀ q : unitSquare, (ρ q : ℝ × ℝ) = (τ (q : ℝ × ℝ).1,
      (sectorTurn (1 / 3 + (q : ℝ × ℝ).2 / 3) - 3 * Real.pi / 4) / (Real.pi / 2)) :=
    fun q => Prod.ext (he₁ _) (he₂ _)
  refine ⟨ρ, fun q => ?_, fun q => ?_, fun q q' _ _ h => ?_⟩
  · show sectorColumn g τ (RibbonDiagramB.square (q : ℝ × ℝ)) = loopSquare g (ρ q : ℝ × ℝ)
    rw [sectorColumn_square _ q.2, hρ]
  · have hinj : StrictMono
        fun t => (sectorTurn (1 / 3 + t / 3) - 3 * Real.pi / 4) / (Real.pi / 2) :=
      fun s t h => (div_lt_div_iff_of_pos_right (by positivity)).2
        (sub_lt_sub_right (strictMono_sectorTurn (by linarith)) _)
    rw [hρ]
    refine ⟨⟨fun h => hinj.injective (h.trans ?_), fun h => ?_⟩,
      fun h => hinj.injective (h.trans ?_), fun h => ?_⟩
    · norm_num
      rw [v₀]
      ring
    · simp only [h]
      norm_num
      rw [v₀]
      ring
    · show _ = (sectorTurn (1 / 3 + 1 / 3) - _) / _
      rw [show (1 / 3 + 1 / 3 : ℝ) = 2 / 3 by norm_num, v₁]
      field_simp
      ring
    · simp only [h]
      rw [show (1 / 3 + 1 / 3 : ℝ) = 2 / 3 by norm_num, v₁]
      field_simp
      ring
  · rw [hρ, hρ]
    exact (strictMono_of_deriv_pos hτ.deriv_pos).monotone h

end ShortProofs.SurgeryHQFT

end
