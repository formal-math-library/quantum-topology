/-
The horoballs at the node between two ideal triangles.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.Pinched
import Canon.Lemmas.ComplementaryLemmas.Pinching.SpaceOrbits

/-!
# The cusp at the node

The reflections in the two vertical sides of the ideal triangle generate a group that contains a
parabolic element. Small horoballs at its fixed point go into small neighbourhoods of the node.

## Main result

* `Pinching.exists_horoball`.
-/

open Set Topology UpperHalfPlane Matrix Hyperboloid
open scoped MatrixGroups

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- Folding the plane onto the triangle does not take a point away from the vertex at infinity. -/
theorem im_le_im_fold (z : ℍ) : z.im ≤ (triangle.fold z : ℍ).im := by
  obtain ⟨g, hg, h⟩ := triangle.exists_fold_eq z
  have hz : g⁻¹ • (triangle.fold z : ℍ) = z := by rw [h, inv_smul_smul]
  have ha := (triangle.fold z : ℍ).im_pos
  have hb := z.im_pos
  by_contra! hlt
  have key : ∀ s : ℝ, 1 ≤ s → s ^ 2 * (z.im - (triangle.fold z : ℍ).im) ≤
      (triangle.fold z : ℍ).im * (z.re ^ 2 + z.im ^ 2) := fun s hs => by
    have hs0 : 0 < s := by linarith
    have hq : planePoint 0 s hs0 ∈ triangle.chamber :=
      mem_chamber_triangle_iff.2 ⟨by simp, by rw [planePoint_re, planePoint_im]; nlinarith⟩
    have h1 := triangle.dist_le_dist_smul (inv_mem hg) hq (triangle.fold z).2
    rw [hz, dist_comm, dist_comm _ z] at h1
    have h2 : Real.cosh (dist (triangle.fold z : ℍ) (planePoint 0 s hs0)) ≤
        Real.cosh (dist z (planePoint 0 s hs0)) :=
      Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg])
    rw [Geodesic.cosh_dist_eq, Geodesic.cosh_dist_eq, planePoint_re, planePoint_im,
      div_le_div_iff₀ (by positivity) (by positivity)] at h2
    have h3 := sq_nonneg (triangle.fold z : ℍ).re
    have h4 := sq_nonneg (triangle.fold z : ℍ).im
    have h5 : s * (((triangle.fold z : ℍ).re ^ 2 + (triangle.fold z : ℍ).im ^ 2 + s ^ 2) * z.im) ≤
        s * ((z.re ^ 2 + z.im ^ 2 + s ^ 2) * (triangle.fold z : ℍ).im) := by linarith
    have h6 := le_of_mul_le_mul_left h5 hs0
    nlinarith [mul_nonneg (add_nonneg h3 h4) hb.le]
  have hd : 0 < z.im - (triangle.fold z : ℍ).im := sub_pos.2 hlt
  have hB : 0 ≤ (triangle.fold z : ℍ).im * (z.re ^ 2 + z.im ^ 2) := by positivity
  generalize (triangle.fold z : ℍ).im * (z.re ^ 2 + z.im ^ 2) = B at *
  generalize z.im - (triangle.fold z : ℍ).im = d at *
  have h1 := key (1 + B / d) (le_add_of_nonneg_right (by positivity))
  have h2 : (1 + B / d) * d = d + B := by field_simp
  have h3 : 1 + B / d ≤ (1 + B / d) ^ 2 := by
    have : 0 ≤ B / d := by positivity
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 hd.le
  linarith

/-- The fixed vector of the translations at the vertex at infinity. -/
def cuspVec : Fin (3 + 1) → ℝ := ![1 / 2, 1 / 2, 0, 0]

/-- The horofunction at the vertex at infinity. -/
theorem inv_im_shadow_le {v : Fin (3 + 1) → ℝ} (hv : v ∈ upperSheet 3) :
    (shadow ⟨v, upperSheet_subset_tube hv⟩).im⁻¹ ≤ -minkowskiForm v cuspVec := by
  have h := scale_smul_spaceVec ⟨v, upperSheet_subset_tube hv⟩
  have h1 := hv
  dsimp only at h
  rw [← h, smul_spaceVec_mem_upperSheet_iff] at h1
  have h2 : 1 ≤ scale v := by nlinarith [sq_nonneg (scale v * level v)]
  have h3 := (shadow ⟨v, upperSheet_subset_tube hv⟩).im_pos
  have h4 : -minkowskiForm v cuspVec = scale v / (shadow ⟨v, upperSheet_subset_tube hv⟩).im := by
    have h5 : v 0 - v 1 ≠ 0 := fun h5 => by
      have := scale_div_pos (upperSheet_subset_tube hv)
      rw [h5, div_zero] at this
      exact lt_irrefl _ this
    have h6 := scale_ne_zero (upperSheet_subset_tube hv)
    rw [minkowskiForm_eq]
    simp only [cuspVec, cons_val, shadow, planePoint_im]
    field_simp
    ring
  rw [h4, inv_eq_one_div]
  exact div_le_div_of_nonneg_right h2 h3.le

/-- The translation at the vertex at infinity. -/
def cuspTranslation : GL4 := spaceRefl leftSide * spaceRefl (rightSide 0)

/-- The matrix of the translation. -/
theorem cuspTranslation_sub_one : (cuspTranslation : Mat4) - 1 =
    !![2, -2, -2, 0; 2, -2, -2, 0; -2, 2, 0, 0; 0, 0, 0, 0] := by
  show (1 + vecMulVec (normalVec leftSide) (heightForm leftSide) : Mat4) *
    (1 + vecMulVec (normalVec (rightSide 0)) (heightForm (rightSide 0))) - 1 = _
  have h : heightForm leftSide ⬝ᵥ normalVec (rightSide 0) = 2 := by
    simp only [heightForm, normalVec, dotProduct_eq, leftSide, rightSide, cons_val]
    norm_num
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, vecMulVec_mul_vecMulVec, h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [vecMulVec_apply, normalVec, heightForm, leftSide, rightSide]

/-- The points near the segment, at any level, lie in a neighbourhood of the strip. -/
theorem exists_forall_mem_of_mem_nhdsSet {U : Set Slab} (hU : U ∈ 𝓝ˢ Slab.strip) :
    ∃ h > 0, ∀ (q : Region) (t : Icc (-1 : ℝ) 1), |q.1.2| < h → (regionHomeo q, t) ∈ U := by
  obtain ⟨V, hV, hsV, hVU⟩ := mem_nhdsSet_iff_exists.1 hU
  have h1 : IsClosed {q : ℝ × ℝ | |q.1| ≤ 1} := isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {q : ℝ × ℝ | q.2 ^ 2 * (1 - q.1 ^ 2) ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  have hR : IsClosedEmbedding (Subtype.val : Region → ℝ × ℝ) :=
    (h1.inter h2).isClosedEmbedding_subtypeVal
  have hC : IsCompact (((Subtype.val : Region → ℝ × ℝ) ⁻¹' (Icc (-1) 1 ×ˢ Icc (-1) 1)) ×ˢ
      (univ : Set (Icc (-1 : ℝ) 1))) :=
    (hR.isCompact_preimage (isCompact_Icc.prod isCompact_Icc)).prod isCompact_univ
  have hf : Continuous fun x : Region × Icc (-1 : ℝ) 1 => (regionHomeo x.1, x.2) :=
    (regionHomeo.continuous.comp continuous_fst).prodMk continuous_snd
  obtain ⟨a, ha, h⟩ := (hC.inter_right (hV.preimage hf).isClosed_compl).exists_forall_le'
    (f := fun x => |x.1.1.2|) (a := 0) (by fun_prop) fun x hx => abs_pos.2 fun h0 =>
      hx.2 (hsV (regionHomeo_mem_segment.2 h0))
  refine ⟨min a 1, lt_min ha one_pos, fun q t hq => hVU (by_contra fun hn => ?_)⟩
  have h1 := h (q, t) ⟨⟨⟨abs_le.1 q.2.1, abs_le.1 (hq.le.trans (min_le_right _ _))⟩, trivial⟩, hn⟩
  exact (hq.trans_le (min_le_left _ _)).not_ge h1

/-- **The horoballs at the node.** On both sides of the strip, small horoballs at the fixed point of
the translation go into small neighbourhoods of the strip. -/
theorem exists_horoball (s : Bool) {U : Set Slab} (hU : U ∈ 𝓝ˢ Slab.strip) :
    ∃ h > (0 : ℝ), ∀ v : kleinianCone (triangle.spaceGroup.subgroupOf (isometryGroup 3)),
      v.1 ∈ upperSheet 3 → -minkowskiForm v.1 cuspVec < h →
        (isIdealPolygon_triangle.spaceHomeo triangleHomeo ⟨s, Quot.mk _ v⟩ : Slab) ∈ U := by
  obtain ⟨h, hh, hmem⟩ := exists_forall_mem_of_mem_nhdsSet hU
  refine ⟨h, hh, fun v hv hlt =>
    hmem (toRegion s (triangle.fold (shadow ⟨v, upperSheet_subset_tube hv⟩))) _ ?_⟩
  have h1 := (triangle.fold (shadow ⟨v, upperSheet_subset_tube hv⟩) : ℍ).im_pos
  have h2 := im_le_im_fold (shadow ⟨v, upperSheet_subset_tube hv⟩)
  rw [toRegion, abs_div, abs_of_pos h1, Square.abs_sign, one_div]
  exact ((inv_anti₀ (shadow ⟨v, upperSheet_subset_tube hv⟩).im_pos h2).trans
    (inv_im_shadow_le hv)).trans_lt hlt

/-- **The translation** is a parabolic element of the group. -/
theorem cuspTranslation_spec : cuspTranslation ∈ triangle.spaceGroup ∧ cuspTranslation ≠ 1 ∧
    IsNilpotent ((cuspTranslation : Mat4) - 1) ∧ (cuspTranslation : Mat4) *ᵥ cuspVec = cuspVec ∧
      minkowskiForm cuspVec cuspVec = 0 ∧ 0 < cuspVec 0 := by
  refine ⟨⟨_, mul_mem (triangle.refl_mem_group 0) (triangle.refl_mem_group 2),
    (acts_spaceRefl leftSide).mul (acts_spaceRefl (rightSide 0))⟩, fun h => ?_, ⟨3, ?_⟩, ?_, ?_, ?_⟩
  · have h1 := cuspTranslation_sub_one
    rw [h, Units.val_one, sub_self] at h1
    have h2 := congrFun (congrFun h1 0) 0
    norm_num at h2
  · rw [cuspTranslation_sub_one, pow_succ, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  · have h1 := eq_add_of_sub_eq cuspTranslation_sub_one
    rw [h1, add_mulVec, one_mulVec]
    ext i
    fin_cases i <;> norm_num [mulVec, dotProduct_eq, cuspVec]
  · rw [minkowskiForm_eq]
    simp only [cuspVec, cons_val]
    norm_num
  · norm_num [cuspVec]

/-- The strip is connected. -/
theorem isPreconnected_strip : IsPreconnected Slab.strip := by
  have h : Slab.strip = range fun x => (Slab.annulusMap x : Slab) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := Slab.surjective_annulusMap ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact (Slab.annulusMap y).2
  rw [h]
  exact isPreconnected_range (continuous_subtype_val.comp Slab.continuous_annulusMap)

end ComplementaryLemmas.Pinching
