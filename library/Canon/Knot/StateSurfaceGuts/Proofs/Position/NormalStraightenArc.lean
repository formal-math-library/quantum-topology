/-
A spanning arc of the annulus is a fibre in suitable coordinates.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalSpanningArcs
import Canon.Lemmas.Jordan.Annulus

/-!
# Straightening a spanning arc

The annulus is the round annulus between the circles of radius one and two.  A spanning arc and a
second one disjoint from it cut it in two Jordan domains, so a homeomorphism that keeps each
circle carries a fibre onto the arc.

## Main results

* `SkeinStructure.Guts.exists_straighten_spanning`: the homeomorphism.
-/

open Set Metric Topology Jordan
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- The round model of a point of the annulus. -/
private def roundPoint (p : Circle × I) : ℂ :=
  ((1 + (p.2 : ℝ) : ℝ) : ℂ) * p.1

private theorem continuous_roundPoint : Continuous roundPoint :=
  (Complex.continuous_ofReal.comp (by fun_prop)).mul
    (continuous_subtype_val.comp continuous_fst)

private theorem norm_roundPoint (p : Circle × I) : ‖roundPoint p‖ = 1 + (p.2 : ℝ) := by
  rw [roundPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (add_pos_of_pos_of_nonneg zero_lt_one p.2.2.1)]

private theorem injective_roundPoint : Function.Injective roundPoint := fun p q h => by
  have h2 := congrArg (fun z => ‖z‖) h
  simp only [norm_roundPoint, add_right_inj] at h2
  have hne : ((1 + (p.2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 ((add_pos_of_pos_of_nonneg zero_lt_one p.2.2.1).ne')
  simp only [roundPoint, ← h2] at h
  exact Prod.ext (Circle.coe_injective (mul_left_cancel₀ hne h)) (Subtype.ext h2)

/-- A spanning arc in the round annulus. -/
private theorem isArc_round {u : C(I, Circle × I)} (hu : IsSpanningArc u) :
    IsArc (roundPoint '' range u) ((u 0).1 : ℂ) (roundPoint (u 1)) ∧
      roundPoint '' range u ⊆ inside (sphere (0 : ℂ) 2) ∩ outside (range fun z : Circle => (z : ℂ))
        ∪ {((u 0).1 : ℂ), roundPoint (u 1)} := by
  have h0 : roundPoint (u 0) = (u 0).1 := by
    simp [roundPoint, (hu.zero_iff 0).2 rfl]
  refine ⟨⟨fun t => roundPoint (u (projIcc 0 1 zero_le_one t)),
    (continuous_roundPoint.comp (u.continuous.comp continuous_projIcc)).continuousOn, ?_, ?_,
    by simp [h0], by simp⟩, ?_⟩
  · intro s hs t ht h
    have := congrArg Subtype.val (hu.isEmbedding.injective (injective_roundPoint h))
    rwa [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at this
  · ext w
    constructor
    · rintro ⟨t, -, rfl⟩
      exact mem_image_of_mem _ (mem_range_self _)
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, s.2, by simp [projIcc_val]⟩
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    by_cases hs0 : s = 0
    · exact Or.inr (Or.inl (hs0 ▸ h0))
    by_cases hs1 : s = 1
    · exact Or.inr (Or.inr (by rw [hs1]; rfl))
    have h0' : (0 : ℝ) < (u s).2 := lt_of_le_of_ne (u s).2.2.1 fun e =>
      hs0 ((hu.zero_iff s).1 (Subtype.ext e.symm))
    have h1' : ((u s).2 : ℝ) < 1 := lt_of_le_of_ne (u s).2.2.2 fun e =>
      hs1 ((hu.one_iff s).1 (Subtype.ext e))
    refine Or.inl ⟨?_, ?_⟩
    · rw [inside_sphere two_pos, mem_ball_zero_iff, norm_roundPoint]
      exact lt_sub_iff_add_lt'.1 (h1'.trans_le (by norm_num))
    · have hcirc : IsCompact (range fun z : Circle => (z : ℂ)) :=
        isCompact_range (f := fun z : Circle => (z : ℂ)) continuous_induced_dom
      refine compl_ball_subset_outside (b := 1 + (u s).2) hcirc
        (range_subset_iff.2 fun z => ?_) ?_
      · rw [mem_ball_zero_iff, Circle.norm_coe]
        exact lt_add_of_pos_right _ h0'
      · rw [mem_compl_iff, mem_ball_zero_iff, norm_roundPoint]
        exact lt_irrefl _

/-- **A spanning arc is a fibre** after a homeomorphism of the annulus that keeps each circle. -/
theorem exists_straighten_spanning {u : C(I, Circle × I)} (hu : IsSpanningArc u) :
    ∃ e : Circle × I ≃ₜ Circle × I, (∀ p, (e p).2 = 0 ↔ p.2 = 0) ∧ (∀ p, (e p).2 = 1 ↔ p.2 = 1) ∧
      e '' {p | p.1 = 1} = range u := by
  -- a second arc
  obtain ⟨θ, hθ⟩ := exists_turnLift u
  obtain ⟨B, hB⟩ := (isCompact_range θ.continuous).isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have hr : ∀ s, θ s ∈ Ioo (((-(N : ℤ) : ℤ)) : ℝ) ((-(N : ℤ) : ℤ) + (2 * N + 1 : ℕ) + 1) := by
    intro s
    have h := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hB _ (mem_range_self s)))
    push_cast
    constructor <;> linarith [h.1, h.2]
  obtain ⟨v, -, hv, -, huv, -⟩ := exists_disjoint_spanning hu hθ (by omega) hr
  obtain ⟨hu₁, hu₂⟩ := isArc_round hu
  obtain ⟨hv₁, hv₂⟩ := isArc_round hv
  have hend : ∀ {w : C(I, Circle × I)}, IsSpanningArc w → roundPoint (w 1) ∈ sphere (0 : ℂ) 2 :=
    fun {w} hw => by
      rw [mem_sphere_zero_iff_norm, norm_roundPoint, (hw.one_iff 1).2 rfl]
      norm_num
  obtain ⟨G, hGc, hGi, hGim, hG0, hG1, hGu⟩ := exists_annulus_map_cut
    (γ₀ := fun z : Circle => (z : ℂ)) continuous_subtype_val Circle.coe_injective
    (isJordanCurve_sphere two_pos) (range_subset_iff.2 fun z => by
      rw [inside_sphere two_pos, mem_ball_zero_iff, Circle.norm_coe]; norm_num)
    (hend hu) (hend hv) hu₁ hv₁ ((disjoint_image_iff injective_roundPoint).2 huv) hu₂ hv₂
  -- the region is the round annulus
  have hin : inside (range fun z : Circle => (z : ℂ)) = ball 0 1 := by
    rw [show (range fun z : Circle => (z : ℂ)) = sphere 0 1 from Subtype.range_coe,
      inside_sphere one_pos]
  have hreg : (inside (sphere (0 : ℂ) 2) ∪ sphere 0 2) \ inside (range fun z : Circle => (z : ℂ)) =
      range roundPoint := by
    rw [inside_sphere two_pos, ball_union_sphere, hin]
    ext w
    constructor
    · rintro ⟨h2, h1⟩
      rw [mem_closedBall_zero_iff] at h2
      rw [mem_ball_zero_iff, not_lt] at h1
      have hw : w ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le h1)
      refine ⟨(⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.2 ?_⟩,
        ⟨‖w‖ - 1, sub_nonneg.2 h1, sub_le_iff_le_add.2 (h2.trans (by norm_num))⟩), ?_⟩
      · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw)]
      · show ((1 + (‖w‖ - 1) : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) = w
        rw [add_sub_cancel, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))]
    · rintro ⟨p, rfl⟩
      rw [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, norm_roundPoint]
      exact ⟨le_sub_iff_add_le'.1 (p.2.2.2.trans (by norm_num)),
          (le_add_of_nonneg_right p.2.2.1).not_gt⟩
  rw [hreg] at hGc hGi hGim
  -- the map of the cylinder
  have hGm : ∀ p, G (roundPoint p) ∈ univ ×ˢ Icc (0 : ℝ) 1 := fun p =>
    hGim ▸ mem_image_of_mem G (mem_range_self p)
  let F : Circle × I → Circle × I := fun p =>
    (((u 0).1)⁻¹ * (G (roundPoint p)).1, ⟨(G (roundPoint p)).2, (hGm p).2⟩)
  have hFc : Continuous F := by
    have hc := hGc.comp_continuous continuous_roundPoint fun p => mem_range_self p
    exact (continuous_const.mul hc.fst).prodMk (hc.snd.subtype_mk _)
  have hFi : Function.Injective F := fun p q h => injective_roundPoint (hGi (mem_range_self p)
    (mem_range_self q) (Prod.ext (mul_left_cancel (congrArg Prod.fst h))
      (congrArg Subtype.val (congrArg Prod.snd h))))
  have hFs : Function.Surjective F := fun ⟨ζ, s⟩ => by
    have hm : ((u 0).1 * ζ, (s : ℝ)) ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, s.2⟩
    rw [← hGim] at hm
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hm
    refine ⟨p, Prod.ext ?_ (Subtype.ext (congrArg Prod.snd hp))⟩
    show ((u 0).1)⁻¹ * (G (roundPoint p)).1 = ζ
    rw [show (G (roundPoint p)).1 = (u 0).1 * ζ from congrArg Prod.fst hp, inv_mul_cancel_left]
  let f : Circle × I ≃ₜ Circle × I :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hFi, hFs⟩) hFc
  have hf0 : ∀ p : Circle × I, (F p).2 = 0 ↔ p.2 = 0 := by
    intro p
    constructor
    · intro h
      obtain ⟨z, hz⟩ : ∃ z : Circle, G (roundPoint p) = (z, 0) :=
        ⟨_, Prod.ext rfl (congrArg Subtype.val h)⟩
      rw [← hG0 z, show ((z : ℂ)) = roundPoint (z, 0) by simp [roundPoint]] at hz
      exact (congrArg Prod.snd (injective_roundPoint
        (hGi (mem_range_self p) (mem_range_self _) hz)))
    · intro h
      have e : roundPoint p = p.1 := by simp [roundPoint, h]
      exact Subtype.ext (by
        show (G (roundPoint p)).2 = 0
        rw [e, hG0])
  have hf1 : ∀ p : Circle × I, (F p).2 = 1 ↔ p.2 = 1 := by
    intro p
    have key : roundPoint p ∈ sphere (0 : ℂ) 2 ↔ p.2 = 1 := by
      rw [mem_sphere_zero_iff_norm, norm_roundPoint, ← Subtype.coe_inj]
      constructor <;> intro h
      · show (p.2 : ℝ) = 1
        linarith
      · rw [show (p.2 : ℝ) = 1 from h]
        norm_num
    constructor
    · intro h
      have hm : G (roundPoint p) ∈ univ ×ˢ ({1} : Set ℝ) :=
        ⟨mem_univ _, congrArg Subtype.val h⟩
      rw [← hG1] at hm
      obtain ⟨w, hw, hwp⟩ := hm
      have hwr : w ∈ range roundPoint := hreg.subset ⟨Or.inr hw, by
        rw [hin, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hw]; norm_num⟩
      exact key.1 (hGi hwr (mem_range_self p) hwp ▸ hw)
    · intro h
      have := hG1.subset (mem_image_of_mem G (key.2 h))
      exact Subtype.ext this.2
  have hfu : f '' range u = {p | p.1 = 1} := by
    ext ⟨ζ, s⟩
    constructor
    · rintro ⟨p, hp, hpe⟩
      have := hGu.subset (mem_image_of_mem G (mem_image_of_mem roundPoint hp))
      rw [← hpe]
      show ((u 0).1)⁻¹ * (G (roundPoint p)).1 = 1
      rw [show (G (roundPoint p)).1 = (u 0).1 from this.1, inv_mul_cancel]
    · rintro (rfl : ζ = 1)
      have hm : ((u 0).1, (s : ℝ)) ∈ ({(u 0).1} : Set Circle) ×ˢ Icc (0 : ℝ) 1 := ⟨rfl, s.2⟩
      rw [← hGu] at hm
      obtain ⟨_, ⟨p, hp, rfl⟩, hpe⟩ := hm
      refine ⟨p, hp, Prod.ext ?_ (Subtype.ext (congrArg Prod.snd hpe))⟩
      show ((u 0).1)⁻¹ * (G (roundPoint p)).1 = 1
      rw [show (G (roundPoint p)).1 = (u 0).1 from congrArg Prod.fst hpe, inv_mul_cancel]
  refine ⟨f.symm, fun p => ?_, fun p => ?_, ?_⟩
  · conv_rhs => rw [← f.apply_symm_apply p]
    exact (hf0 (f.symm p)).symm
  · conv_rhs => rw [← f.apply_symm_apply p]
    exact (hf1 (f.symm p)).symm
  · rw [← hfu, ← image_comp, f.symm_comp_self, image_id]

end SkeinStructure.Guts

end
