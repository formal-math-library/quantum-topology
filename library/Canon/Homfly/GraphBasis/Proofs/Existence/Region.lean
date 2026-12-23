/-
The planar region under the standard handlebody.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.Radial
import Canon.Homfly.GraphBasis.Proofs.Existence.Model
import Canon.Homfly.GraphBasis.Proofs.Existence.Nodes

/-!
# The planar region of the standard handlebody

The handlebody is the solid over a disc with round holes, and on the flat part of this region its
half height is constant.

## Main definitions

* `SkeinStructure.GraphBasis.sheetProfile`, `SkeinStructure.GraphBasis.sheetHeight`.
* `SkeinStructure.GraphBasis.rimGap`, `discSq`, `holeSq`: the squared radii of the circles.

## Main results

* `SkeinStructure.GraphBasis.sheetProfile_nonneg_iff`,
  `SkeinStructure.GraphBasis.sheetProfile_pos_iff`.
-/

open Set
open Canon.HandlebodyProfile (profile edge factor bump)
open Canon.DoubleModel (edgeFun)

noncomputable section

namespace SkeinStructure.GraphBasis

variable (G : ℕ)

/-- The squared half height of the handlebody over a point of the plane. -/
def sheetProfile (q : ℝ × ℝ) : ℝ :=
  profile G !₂[q.1, q.2, 0] - Canon.StandardCollar.level G / 2

/-- The squared half height is continuous. -/
theorem continuous_sheetProfile : Continuous (sheetProfile G) :=
  ((Canon.HandlebodyProfile.contDiff_profile G).continuous.comp (by fun_prop)).sub
    continuous_const

/-- The half height over the flat part. -/
def sheetHeight : ℝ := √(edge - Canon.StandardCollar.level G / 2)

/-- The half height is positive. -/
theorem sheetHeight_pos : 0 < sheetHeight G :=
  Real.sqrt_pos.2 (sub_pos.2 (Model.level_half_lt_edge G))

/-- The squared half height over the flat part. -/
theorem sq_sheetHeight : sheetHeight G ^ 2 = edge - Canon.StandardCollar.level G / 2 :=
  Real.sq_sqrt (sub_nonneg.2 (Model.level_half_lt_edge G).le)

/-- Over the flat part the half height is constant. -/
theorem sheetProfile_of_mem_flat {q : ℝ × ℝ} (hq : q ∈ Model.flat G) :
    sheetProfile G q = sheetHeight G ^ 2 := by
  rw [sheetProfile, Model.profile_of_mem_flat G hq, sq_sheetHeight]

/-- A factor of a circle on the rim exists. -/
theorem exists_rimGap :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), edgeFun δ = Canon.StandardCollar.level G / 2 := by
  refine intermediate_value_Ioo (by norm_num)
    Canon.DoubleModel.contDiff_edgeFun.continuous.continuousOn ?_
  rw [Canon.DoubleModel.edgeFun_zero, Canon.DoubleModel.edgeFun_of_half_le le_rfl]
  exact ⟨half_pos (Canon.StandardCollar.level_spec G).1, Model.level_half_lt_edge G⟩

/-- The factor of a circle on the rim of the region. -/
def rimGap : ℝ := (exists_rimGap G).choose

/-- The factor is small. -/
theorem rimGap_mem : rimGap G ∈ Ioo (0 : ℝ) (1 / 2) := (exists_rimGap G).choose_spec.1

/-- The factor gives the rim. -/
theorem edgeFun_rimGap : edgeFun (rimGap G) = Canon.StandardCollar.level G / 2 :=
  (exists_rimGap G).choose_spec.2

/-- The inside of a rim in terms of the factor. -/
theorem edgeFun_lt_iff {f : ℝ} :
    Canon.StandardCollar.level G / 2 < edgeFun f ↔ rimGap G < f := by
  have hm := rimGap_mem G
  rw [← edgeFun_rimGap G]
  constructor
  · intro h
    by_contra hf
    linarith [Canon.DoubleModel.monotone_edgeFun (not_lt.1 hf)]
  · intro h
    rcases le_or_gt (1 / 2) f with h' | h'
    · rw [Canon.DoubleModel.edgeFun_of_half_le h', edgeFun_rimGap]
      exact Model.level_half_lt_edge G
    · refine sub_lt_sub_left ?_ _
      exact Canon.HandlebodyProfile.strictMonoOn_bump (mem_Ici.2 (by linarith))
        (mem_Ici.2 (by linarith [hm.2])) (by linarith)

/-- The closed inside of a rim in terms of the factor. -/
theorem le_edgeFun_iff {f : ℝ} :
    Canon.StandardCollar.level G / 2 ≤ edgeFun f ↔ rimGap G ≤ f := by
  have hm := rimGap_mem G
  constructor
  · intro h
    by_contra hf
    refine (lt_of_lt_of_eq ?_ (edgeFun_rimGap G)).not_ge h
    refine sub_lt_sub_left ?_ _
    rcases le_or_gt 0 (1 - 2 * f) with h' | h'
    · exact Canon.HandlebodyProfile.strictMonoOn_bump (mem_Ici.2 (by linarith [hm.2]))
        (mem_Ici.2 h') (by linarith [not_le.1 hf])
    · linarith [not_le.1 hf, hm.2]
  · exact fun h => edgeFun_rimGap G ▸ Canon.DoubleModel.monotone_edgeFun h

/-- The squared radius of the disc. -/
def discSq : ℝ := (3 * (G : ℝ) + 2) ^ 2 - rimGap G

/-- The squared radius of a hole. -/
def holeSq : ℝ := 1 + rimGap G

/-- The radius of a hole is slightly above one. -/
theorem holeSq_mem : holeSq G ∈ Ioo 1 (3 / 2) := by
  have := rimGap_mem G
  simp only [holeSq, Set.mem_Ioo] at *
  constructor <;> linarith

/-- The disc holds all holes. -/
theorem lt_discSq : (3 * (G : ℝ) + 2) ^ 2 - 1 / 2 < discSq G := by
  simp only [discSq]; linarith [(rimGap_mem G).2]

/-- In the plane the region is the disc without the holes. -/
theorem sheetProfile_nonneg_iff {q : ℝ × ℝ} :
    0 ≤ sheetProfile G q ↔
      q.1 ^ 2 + q.2 ^ 2 ≤ discSq G ∧ ∀ j < G, holeSq G ≤ (q.1 - centre j) ^ 2 + q.2 ^ 2 := by
  have key : 0 ≤ sheetProfile G q ↔ ∀ k, rimGap G ≤ factor G k !₂[q.1, q.2, 0] := by
    rw [sheetProfile, sub_nonneg]
    by_cases hs : ∀ k, 1 / 2 ≤ factor G k !₂[q.1, q.2, 0]
    · rw [Canon.HandlebodyProfile.profile_eq_edge hs]
      exact ⟨fun _ k => (rimGap_mem G).2.le.trans (hs k), fun _ => (Model.level_half_lt_edge G).le⟩
    · push Not at hs
      obtain ⟨k, hk⟩ := hs
      rw [Canon.HandlebodyProfile.profile_eq_of_factor_lt hk]
      refine (le_edgeFun_iff G).trans ⟨fun h l => ?_, fun h => h k⟩
      rcases eq_or_ne k l with rfl | hl
      · exact h
      · exact (rimGap_mem G).2.le.trans (Canon.HandlebodyProfile.half_le_factor hk hl)
  rw [key, Option.forall, Fin.forall_iff]
  simp [factor, discSq, holeSq, centre, le_sub_iff_add_le, add_comm]

/-- The profile is positive exactly inside the region. -/
theorem sheetProfile_pos_iff {q : ℝ × ℝ} :
    0 < sheetProfile G q ↔
      q.1 ^ 2 + q.2 ^ 2 < discSq G ∧ ∀ j < G, holeSq G < (q.1 - centre j) ^ 2 + q.2 ^ 2 := by
  have key : 0 < sheetProfile G q ↔ ∀ k, rimGap G < factor G k !₂[q.1, q.2, 0] := by
    rw [sheetProfile, sub_pos]
    by_cases hs : ∀ k, 1 / 2 ≤ factor G k !₂[q.1, q.2, 0]
    · rw [Canon.HandlebodyProfile.profile_eq_edge hs]
      exact ⟨fun _ k => (rimGap_mem G).2.trans_le (hs k), fun _ => Model.level_half_lt_edge G⟩
    · push Not at hs
      obtain ⟨k, hk⟩ := hs
      rw [Canon.HandlebodyProfile.profile_eq_of_factor_lt hk]
      refine (edgeFun_lt_iff G).trans ⟨fun h l => ?_, fun h => h k⟩
      rcases eq_or_ne k l with rfl | hl
      · exact h
      · exact (rimGap_mem G).2.trans_le (Canon.HandlebodyProfile.half_le_factor hk hl)
  rw [key, Option.forall, Fin.forall_iff]
  simp [factor, discSq, holeSq, centre, lt_sub_iff_add_lt, add_comm]

/-- The flat part in coordinates. -/
theorem mem_flat_iff {q : ℝ × ℝ} :
    q ∈ Model.flat G ↔ q.1 ^ 2 + q.2 ^ 2 < (3 * (G : ℝ) + 2) ^ 2 - 1 / 2 ∧
      ∀ j < G, 3 / 2 < (q.1 - centre j) ^ 2 + q.2 ^ 2 := by
  simp only [Model.flat, Set.mem_ofPred_eq, Option.forall, Fin.forall_iff]
  constructor
  · rintro ⟨h1, h2⟩
    simp [factor] at h1
    refine ⟨by linarith, fun j hj => ?_⟩
    have := h2 j hj
    simp [factor] at this
    simp only [centre]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by simp [factor]; linarith, fun j hj => ?_⟩
    have := h2 j hj
    simp only [centre] at this
    simp [factor]
    linarith

end SkeinStructure.GraphBasis

end
