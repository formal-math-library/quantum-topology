import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Separation.Hausdorff

/-!
# A surface less a closed disc and less a point

The complement of an embedded closed disc is homeomorphic to the complement of its centre, by a
radial map inside twice the disc.

## Main results

* `DefectTQFT.AGS.nonempty_homeomorph_compl_disc_compl_centre`
-/

open Set Function Metric Topology

noncomputable section

namespace DefectTQFT.AGS

/-- The map of the plane that moves every ray by a map of the radius. -/
def radialMap (a : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (a ‖v‖ / ‖v‖) • v

/-- A radial map sends the radius to its value. -/
theorem norm_radialMap (a : ℝ → ℝ) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (ha : 0 ≤ a ‖v‖) :
    ‖radialMap a v‖ = a ‖v‖ := by
  rw [radialMap, norm_smul, norm_div, norm_norm, Real.norm_eq_abs, abs_of_nonneg ha,
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]

/-- Radial maps compose. -/
theorem radialMap_radialMap (a b : ℝ → ℝ) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (ha : 0 < a ‖v‖)
    (hba : b (a ‖v‖) = ‖v‖) : radialMap b (radialMap a v) = v := by
  rw [radialMap, norm_radialMap a hv ha.le, hba, radialMap, smul_smul,
    div_mul_div_cancel₀ ha.ne', div_self (norm_ne_zero_iff.2 hv), one_smul]

/-- A radial map is the identity where the map of the radius is. -/
theorem radialMap_eq_self (a : ℝ → ℝ) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (ha : a ‖v‖ = ‖v‖) :
    radialMap a v = v := by
  rw [radialMap, ha, div_self (norm_ne_zero_iff.2 hv), one_smul]

variable {Y : Type*} [TopologicalSpace Y] {D : EuclideanSpace ℝ (Fin 2) → Y}

open scoped Classical in
/-- A radial map of an embedded plane, extended by the identity. -/
def discRadialMap (D : EuclideanSpace ℝ (Fin 2) → Y) (a : ℝ → ℝ) (x : Y) : Y :=
  if x ∈ range D then D (radialMap a (invFun D x)) else x

/-- A radial map of an embedded plane on the plane. -/
theorem discRadialMap_apply (hD : IsOpenEmbedding D) (a : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    discRadialMap D a (D v) = D (radialMap a v) := by
  rw [discRadialMap, if_pos (mem_range_self v), leftInverse_invFun hD.injective v]

/-- A radial map that fixes the radii from `2` on is continuous off the centre. -/
theorem continuousOn_discRadialMap [T2Space Y] (hD : IsOpenEmbedding D) {a : ℝ → ℝ}
    (ha : Continuous a) (hfix : ∀ r, 2 ≤ r → a r = r) :
    ContinuousOn (discRadialMap D a) {D 0}ᶜ := by
  have hinv : ContinuousOn (invFun D) (range D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hD.isEmbedding.toHomeomorph.symm.continuous.congr fun x => ?_
    obtain ⟨v, hv⟩ := x.2
    rw [show x = hD.isEmbedding.toHomeomorph v from Subtype.ext hv.symm,
      Homeomorph.symm_apply_apply]
    exact (leftInverse_invFun hD.injective v).symm
  refine continuousOn_of_locally_continuousOn fun x hx => ?_
  by_cases hx' : x ∈ range D
  · refine ⟨range D, hD.isOpen_range, hx', ?_⟩
    have h1 : ContinuousOn (radialMap a) {v : EuclideanSpace ℝ (Fin 2) | v ≠ 0} :=
      ((ha.comp continuous_norm).continuousOn.div continuous_norm.continuousOn
        fun v hv => norm_ne_zero_iff.2 hv).smul continuousOn_id
    refine (hD.continuous.comp_continuousOn (h1.comp (hinv.mono inter_subset_right) ?_)).congr ?_
    · rintro _ ⟨hy, v, rfl⟩
      rw [leftInverse_invFun hD.injective v]
      exact fun h => hy (congrArg D h)
    · rintro _ ⟨-, v, rfl⟩
      exact (discRadialMap_apply hD a v).trans
        (by rw [comp_apply, comp_apply, leftInverse_invFun hD.injective v])
  · refine ⟨(D '' closedBall 0 2)ᶜ,
      ((isCompact_closedBall 0 2).image hD.continuous).isClosed.isOpen_compl,
      fun h => hx' (image_subset_range _ _ h), continuousOn_id.congr ?_⟩
    rintro y ⟨hy, hy2⟩
    by_cases hy' : y ∈ range D
    · obtain ⟨v, rfl⟩ := hy'
      rw [discRadialMap_apply hD, radialMap_eq_self a (fun h => hy (congrArg D h)) (hfix _ ?_)]
      · rfl
      · exact (not_le.1 fun h => hy2 ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩).le
    · exact if_neg hy'

/-- **The complement of a closed disc is that of its centre.** -/
theorem nonempty_homeomorph_compl_disc_compl_centre [T2Space Y] (hD : IsOpenEmbedding D) :
    Nonempty (↥(D '' closedBall 0 1)ᶜ ≃ₜ ↥({D 0}ᶜ : Set Y)) := by
  let a : ℝ → ℝ := fun r => min (2 * (r - 1)) r
  let b : ℝ → ℝ := fun r => max (1 + r / 2) r
  have ha : ∀ r, 2 ≤ r → a r = r := fun r hr => min_eq_right (by linarith)
  have hb : ∀ r, 2 ≤ r → b r = r := fun r hr => max_eq_right (by linarith)
  have hab : ∀ r, 1 < r → 0 < a r ∧ b (a r) = r := fun r hr => by
    rcases le_total r 2 with h | h
    · have e : a r = 2 * (r - 1) := min_eq_left (by linarith)
      rw [e]
      refine ⟨by linarith, ?_⟩
      show max _ _ = _
      rw [max_eq_left (by linarith)]
      ring
    · rw [ha r h, hb r h]
      exact ⟨by linarith, rfl⟩
  have hba : ∀ r, 0 < r → 1 < b r ∧ a (b r) = r := fun r hr => by
    refine ⟨lt_max_of_lt_left (by linarith), ?_⟩
    rcases le_total r 2 with h | h
    · rw [show b r = 1 + r / 2 from max_eq_left (by linarith)]
      show min _ _ = _
      rw [min_eq_left (by linarith)]
      ring
    · rw [hb r h, ha r h]
  have hsub : (D '' closedBall 0 1)ᶜ ⊆ ({D 0}ᶜ : Set Y) := fun x hx h =>
    hx ⟨0, mem_closedBall_self zero_le_one, h.symm⟩
  have hnorm : ∀ {v}, D v ∈ (D '' closedBall 0 1)ᶜ → v ≠ 0 ∧ 1 < ‖v‖ := fun {v} hv => by
    have h1 : 1 < ‖v‖ := not_le.1 fun h => hv ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩
    exact ⟨norm_pos_iff.1 (one_pos.trans h1), h1⟩
  have hto : ∀ x ∈ (D '' closedBall 0 1)ᶜ, discRadialMap D a x ∈ ({D 0}ᶜ : Set Y) ∧
      discRadialMap D b (discRadialMap D a x) = x := by
    intro x hx
    by_cases hx' : x ∈ range D
    · obtain ⟨v, rfl⟩ := hx'
      obtain ⟨h0, h1⟩ := hnorm hx
      rw [discRadialMap_apply hD, discRadialMap_apply hD,
        radialMap_radialMap a b h0 (hab _ h1).1 (hab _ h1).2]
      refine ⟨fun h => ?_, rfl⟩
      have := norm_radialMap a h0 (hab _ h1).1.le
      rw [hD.injective h, norm_zero] at this
      linarith [(hab _ h1).1]
    · have e : ∀ c, discRadialMap D c x = x := fun c => if_neg hx'
      rw [e, e]
      exact ⟨hsub hx, rfl⟩
  have hof : ∀ x ∈ ({D 0}ᶜ : Set Y), discRadialMap D b x ∈ (D '' closedBall 0 1)ᶜ ∧
      discRadialMap D a (discRadialMap D b x) = x := by
    intro x hx
    by_cases hx' : x ∈ range D
    · obtain ⟨v, rfl⟩ := hx'
      have h0 : v ≠ 0 := fun h => hx (congrArg D h)
      have h1 := hba ‖v‖ (norm_pos_iff.2 h0)
      rw [discRadialMap_apply hD, discRadialMap_apply hD,
        radialMap_radialMap b a h0 (one_pos.trans h1.1) h1.2]
      refine ⟨fun ⟨w, hw, h⟩ => ?_, rfl⟩
      rw [hD.injective h, mem_closedBall_zero_iff,
        norm_radialMap b h0 (one_pos.trans h1.1).le] at hw
      linarith [h1.1]
    · have e : ∀ c, discRadialMap D c x = x := fun c => if_neg hx'
      rw [e, e]
      exact ⟨fun h => hx' (image_subset_range _ _ h), rfl⟩
  exact ⟨{
    toFun := fun x => ⟨_, (hto x x.2).1⟩
    invFun := fun x => ⟨_, (hof x x.2).1⟩
    left_inv := fun x => Subtype.ext (hto x x.2).2
    right_inv := fun x => Subtype.ext (hof x x.2).2
    continuous_toFun := ((continuousOn_discRadialMap hD (by fun_prop) ha).comp_continuous
      continuous_subtype_val fun x => hsub x.2).subtype_mk _
    continuous_invFun := ((continuousOn_discRadialMap hD (by fun_prop) hb).comp_continuous
      continuous_subtype_val fun x => x.2).subtype_mk _ }⟩

end DefectTQFT.AGS
