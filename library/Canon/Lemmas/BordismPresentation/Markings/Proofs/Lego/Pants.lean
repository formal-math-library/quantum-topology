/-
Standard markings which agree outside a pair of pants are joined by elementary moves.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Generation
import Canon.Lemmas.BordismPresentation.Markings.Lego.PieceCases
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.ChartSeams
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.CurveTwist
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.PantsChange

/-!
# One pair of pants

The standard seams of two charts of one pair of pants differ by a homeomorphism of the model with
two holes, which is isotopic to a word in the half twist and the twists of the holes.  The half
twist is a braiding move, the twist of a hole is a twist about the curve under it, and an isotopy
of the model pushed into the surface keeps the class.

Route: the mapping class group of the pair of pants is not computed; only its generation by these
twists is used.

## Main results

* `BordismPresentation.Markings.isJoined_chartSeamMarking_word`: words keep the component.
* `BordismPresentation.Markings.exists_word`: standard markings differ by words.
* `BordismPresentation.Markings.isLocallyJoined_pants`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function
open Surface hiding holeCentre
open Surface.Planar BordismPresentation.GenusZero

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {M : Marking X} {φ : ℂ → S}

/-- The half twist is a braiding move. -/
theorem isJoined_chartSeamMarking_halfTwist (hM : M.IsStandard)
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ)
    (hψ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles (φ ∘ halfTwistHomeo)) :
    IsJoined (chartSeamMarking M hφ) (chartSeamMarking M hψ) := by
  refine (IsJoined.of_move (isStandard_chartSeamMarking hψ hM) (isStandard_chartSeamMarking hφ hM)
    (Or.inr (Or.inl ⟨φ, isStandardChart_chartSeamMarking hφ, rfl, rfl, ?_⟩))).symm
  have he : (φ ∘ halfTwistHomeo) '' openHoledDisc 2 pantsHoles =
      φ '' openHoledDisc 2 pantsHoles := by
    rw [image_comp, coe_halfTwistHomeo, halfTwist_image_open]
  rw [seams_sdiff_chartSeamMarking]
  show (M.seams \ _) ∪ _ = _
  rw [he]
  simp only [image_comp, coe_halfTwistHomeo]

/-- The twist of a hole is a twist about the curve or boundary circle under it. -/
theorem isJoined_chartSeamMarking_holeTwist (hM : M.IsStandard)
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ) {j : ℕ} (hj : j < 2)
    (hψ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles
      (φ ∘ turnHomeo (holeCentre 2 j) (2 * Real.pi) (1 / 2) (3 / 5)))
    (he : (φ ∘ turnHomeo (holeCentre 2 j) (2 * Real.pi) (1 / 2) (3 / 5)) ''
      openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles) :
    IsJoined (chartSeamMarking M hφ) (chartSeamMarking M hψ) := by
  have hmem : holeCentre 2 j ∈ pantsHoles := holeCentres_two ▸ mem_holeCentres.2 ⟨j, hj, rfl⟩
  have hC : sphere (holeCentre 2 j) (1 / 2) ∈ circles 2 pantsHoles :=
    mem_insert_of_mem _ (mem_image_of_mem _ hmem)
  have hO : Twist.annulus (holeCentre 2 j) (1 / 2) (3 / 5) \ sphere (holeCentre 2 j) (1 / 2) ⊆
      openHoledDisc 2 pantsHoles := by
    rintro z ⟨⟨h1, h2⟩, h3⟩
    have h4 : 1 / 2 < ‖z - holeCentre 2 j‖ :=
      lt_of_le_of_ne h1 fun e => h3 (mem_sphere_iff_norm.2 e.symm)
    rw [← holeCentres_two]
    simp only [openHoledDisc, Set.mem_sdiff, mem_ball, mem_iUnion,
      mem_closedBall, dist_eq_norm, sub_zero, exists_prop, not_exists, not_and, not_le,
      mem_holeCentres]
    refine ⟨?_, ?_⟩
    · have := norm_le_norm_sub_add z (holeCentre 2 j)
      rw [norm_holeCentre_two hj] at this
      linarith
    · rintro _ ⟨i, hi, rfl⟩
      rcases eq_or_ne i j with rfl | hij
      · exact h4
      · have h5 := two_le_norm_holeCentre_sub (k := 2) hij
        have h6 := norm_sub_le_norm_sub_add_norm_sub (holeCentre 2 i) z (holeCentre 2 j)
        rw [norm_sub_rev (holeCentre 2 i) z] at h6
        linarith
  obtain ⟨t, ht, -, h2, h3⟩ := exists_mem_joinGroup_collarTwist hφ (a := holeCentre 2 j)
    one_half_pos (show (1 : ℝ) / 2 < 3 / 5 by norm_num) (Or.inl rfl) hC hO
    (isStandard_chartSeamMarking hφ hM) (hφ.2.2.2.2.1 _ hC).2
  rw [← imageMarking_chartSeamMarking hφ t⁻¹ hψ he (fun x hx => ?_) h2]
  · exact mem_joinGroup.1 (inv_mem ht)
  · show (t : S ≃ₜ S).symm x = x
    rw [(t : S ≃ₜ S).symm_apply_eq, h3 x fun h => hx (image_mono hO h)]

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The marking of a chart depends on the function only. -/
theorem chartSeamMarking_eq_of_eq {ψ : ℂ → S}
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ)
    (hψ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles ψ) (h : φ = ψ) :
    chartSeamMarking M hφ = chartSeamMarking M hψ := by
  subst h
  rfl

/-- **Words keep the component.** -/
theorem isJoined_chartSeamMarking_word (hM : M.IsStandard) {w : ℂ ≃ₜ ℂ}
    (hw : w ∈ Subgroup.closure (elementaryHomeos 2))
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ)
    (hψ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles (φ ∘ pantsConj w)) :
    IsJoined (chartSeamMarking M hφ) (chartSeamMarking M hψ) := by
  induction hw using Subgroup.closure_induction generalizing φ with
  | mem x hx =>
    rcases hx with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · obtain rfl : i = 0 := by omega
      have e : φ ∘ pantsConj (adjacentTwist 2 0) = φ ∘ halfTwistHomeo := by
        rw [pantsConj_adjacentTwist]
      rw [chartSeamMarking_eq_of_eq hψ (e ▸ hψ) e]
      exact isJoined_chartSeamMarking_halfTwist hM hφ _
    · have he := (isPieceChart_comp_pantsConj hφ (isModelHomeo_holeTwist le_rfl hj)).2
      rw [pantsConj_holeTwist hj] at he
      have e : φ ∘ pantsConj (holeTwist 2 j) =
          φ ∘ turnHomeo (holeCentre 2 j) (2 * Real.pi) (1 / 2) (3 / 5) := by
        rw [pantsConj_holeTwist hj]
      rw [chartSeamMarking_eq_of_eq hψ (e ▸ hψ) e]
      exact isJoined_chartSeamMarking_holeTwist hM hφ hj _ he
  | one =>
    rw [chartSeamMarking_eq_of_eq hψ hφ (by rw [map_one]; rfl)]
    exact .refl (isStandard_chartSeamMarking hφ hM)
  | mul x y hx _ ihx ihy =>
    have h1 := (isPieceChart_comp_pantsConj hφ (isModelHomeo_of_mem_closure le_rfl hx)).1
    have e : φ ∘ pantsConj (x * y) = (φ ∘ pantsConj x) ∘ pantsConj y := by
      rw [map_mul]
      rfl
    rw [chartSeamMarking_eq_of_eq hψ (e ▸ hψ) e]
    exact (ihx hφ h1).trans (ihy h1 _)
  | inv x _ ih =>
    have e : (φ ∘ pantsConj x⁻¹) ∘ pantsConj x = φ := by
      funext z
      show φ ((pantsConj x⁻¹ * pantsConj x) z) = φ z
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    have h := ih hψ (e.symm ▸ hφ)
    rw [chartSeamMarking_eq_of_eq _ hφ e] at h
    exact h.symm

/-- Standard markings which agree outside a pair of pants differ by a word, up to isotopy. -/
theorem exists_word {N : Marking X} {U : Set S} (hT : IsOfType U 0 0 3) (hM : M.IsStandard)
    (hN : N.IsStandard) (h : Marking.AgreeOutside U M N) :
    ∃ χ : ℂ → S, M.IsStandardChart χ ∧ ∃ w ∈ Subgroup.closure (elementaryHomeos 2),
      ∃ hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles (χ ∘ pantsConj w),
        (chartSeamMarking M hφ).toClass = N.toClass := by
  have hUM : IsPants M U := isPants_of_isOfType h.1 hT
  have hUN : IsPants N U := isPants_of_isOfType h.2.1 hT
  have hall : ∀ {M' : Marking X}, IsPants M' U →
      {c ∈ M'.curves | ¬ c ⊆ U} = M'.curves ∧ M'.points \ U = M'.points := by
    intro M' hU
    have hd : ∀ c ∈ M'.curves, Disjoint c U := fun c hc =>
      disjoint_right.2 fun x hx hxc => (mem_region.1 (subset_region hU hx)).2 c hc hxc
    refine ⟨sep_eq_self_iff_mem_true.2 fun c hc hcU => ?_, sdiff_eq_left.2 ?_⟩
    · obtain ⟨p, hp⟩ := curve_nonempty M' hc
      exact disjoint_left.1 (hd c hc) hp (hcU hp)
    · refine disjoint_left.2 fun x hx => ?_
      obtain ⟨c, hc, hxc⟩ := M'.points_subset hx
      exact disjoint_left.1 (hd c hc) hxc
  obtain ⟨-, -, hcurves, hpoints, hseams⟩ := h
  rw [(hall hUM).1, (hall hUN).1] at hcurves
  rw [(hall hUM).2, (hall hUN).2] at hpoints
  obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hUM).nonempty
  obtain ⟨χ, hχ, hyχ⟩ := hM y (subset_region hUM hy)
  obtain ⟨ψ, hψ, hyψ⟩ := hN y (subset_region hUN hy)
  have hχU : χ '' openHoledDisc 2 pantsHoles = U :=
    (eq_or_disjoint hUM hχ.1.2.2.1).resolve_right fun hd => disjoint_left.1 hd hyχ hy
  have hψU : ψ '' openHoledDisc 2 pantsHoles = U :=
    (eq_or_disjoint hUN hψ.1.2.2.1).resolve_right fun hd => disjoint_left.1 hd hyψ hy
  have hψM : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles ψ := by
    rw [hcurves, hpoints]
    exact hψ.1
  have hNψ : N = chartSeamMarking M hψM := eq_chartSeamMarking hψM hcurves.symm hpoints.symm
    (by rw [hψU]; exact hseams.symm) hψ.2
  obtain ⟨χ', hχ', hχ'U, G, hG, hGs⟩ := exists_modelHomeo_seams hχ hψM (hχU.trans hψU.symm)
  obtain ⟨w, hw, hiso⟩ := exists_mem_closure_modelIsotopic le_rfl hG
  have hwm := isModelHomeo_of_mem_closure le_rfl hw
  obtain ⟨hφ₁, he₁⟩ := isPieceChart_comp_pantsConj hχ'.1 hwm
  obtain ⟨hφ₂, he₂⟩ := isPieceChart_comp_pantsConj hφ₁ (hwm.inv.mul hG)
  obtain ⟨f, hf, hfix, hfu⟩ :=
    exists_pushHomeo Subset.rfl hφ₁ (isotopicThrough_pantsConj hiso)
  have hN' : chartSeamMarking M hψM = chartSeamMarking M hφ₂ := by
    refine chartSeamMarking_congr hφ₂ hψM (by rw [he₂, he₁, hχ'U, hχU, hψU]) ?_
    refine image_congr fun s hs => ?_
    rw [hGs s hs]
    refine image_congr fun z _ => ?_
    show χ' (pantsConj G z) = χ' ((pantsConj w * pantsConj (w⁻¹ * G)) z)
    rw [← map_mul, mul_inv_cancel_left]
  refine ⟨χ', hχ', w, hw, hφ₁, ?_⟩
  rw [hNψ, hN', ← imageMarking_chartSeamMarking hφ₁ f hφ₂ he₂ hfix hfu, toClass_imageMarking hf]

/-- **One pair of pants.**  Standard markings which agree outside a piece of type `(0, 3)` are
joined. -/
theorem isLocallyJoined_pants : IsLocallyJoined X (fun U => IsOfType U 0 0 3) := by
  intro U M N hT hM hN h
  obtain ⟨χ, hχ, w, hw, hφ, e⟩ := exists_word hT hM hN h
  have h1 := isJoined_chartSeamMarking_word hM hw hχ.1 hφ
  rw [chartSeamMarking_self hχ] at h1
  exact h1.trans (.of_toClass_eq (isStandard_chartSeamMarking hφ hM) e)

end BordismPresentation.Markings
