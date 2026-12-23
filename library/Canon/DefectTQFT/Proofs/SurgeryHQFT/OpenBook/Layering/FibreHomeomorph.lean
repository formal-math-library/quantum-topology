/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Projection

/-!
# Homeomorphisms along the fibres of the projection of a tetrahedron

A height on a tetrahedron that is zero on the two lower faces, one on the two upper faces and
increases along the fibres of the projection to the square is the level after a homeomorphism of
the tetrahedron that keeps every fibre and every point of the boundary.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.exists_fibre_homeomorph`: the homeomorphism.
-/

open Set Function Filter Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

theorem isOpen_innerSquare : IsOpen innerSquare :=
  isOpen_lt ((continuous_fst.comp continuous_subtype_val).abs.add
    (continuous_snd.comp continuous_subtype_val).abs) continuous_const

variable (ρ : Equiv.Perm (Fin 4)) (c : Ratios)

/-- The fibre over a point on the side of the square is one point. -/
theorem eq_of_proj_eq_of_notMem {y y' : stdSimplex ℝ (Fin 4)} (h : proj ρ c y = proj ρ c y')
    (hy : proj ρ c y ∉ innerSquare) : y = y' := by
  have e := congrArg Subtype.val h
  simp only [proj, Prod.mk.injEq] at e
  have e₁ := sided_injective (c.pos _) (c.pos _) e.1
  have e₂ := sided_injective (c.pos _) (c.pos _) e.2
  have hz : ∀ z, proj ρ c z ∉ innerSquare → lowWeight ρ c z = 0 ∧ highWeight ρ c z = 0 :=
    fun z hz => by
      rw [proj_mem_innerSquare, not_lt] at hz
      exact ⟨by linarith [lowWeight_nonneg ρ c z, highWeight_nonneg ρ c z],
        by linarith [lowWeight_nonneg ρ c z, highWeight_nonneg ρ c z]⟩
  have key : ∀ a b a' b' : ℝ, a - b = a' - b' → min a b = 0 → min a' b' = 0 → a = a' ∧ b = b' :=
    fun a b a' b' h m m' => by
      rcases le_total a b with x | x <;> rcases le_total a' b' with x' | x' <;>
        simp [x, x'] at m m' <;> constructor <;> linarith
  obtain ⟨hl, hh⟩ := hz y hy
  obtain ⟨hl', hh'⟩ := hz y' (h ▸ hy)
  rw [lowWeight, min_comm] at hl hl'
  obtain ⟨h₂, h₀⟩ := key _ _ _ _ e₂ hl hl'
  obtain ⟨h₁, h₃⟩ := key _ _ _ _ e₁ hh hh'
  refine stdSimplex.ext (funext fun i => ?_)
  obtain ⟨i, rfl⟩ := ρ.surjective i
  rw [← coeff_mul_scaled ρ c y i, ← coeff_mul_scaled ρ c y' i]
  congr 1
  fin_cases i <;> assumption

/-- A point of the boundary is on a lower or on an upper face. -/
theorem weight_eq_zero_of_mem_face {y : stdSimplex ℝ (Fin 4)} (h : ∃ j, y j = 0) :
    lowWeight ρ c y = 0 ∨ highWeight ρ c y = 0 := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨i, rfl⟩ := ρ.surjective j
  have hs : scaled ρ c y i = 0 := (scaled_eq_zero_iff ρ c y).2 hj
  fin_cases i
  · exact .inl (le_antisymm ((min_le_left _ _).trans_eq hs) (lowWeight_nonneg ρ c y))
  · exact .inr (le_antisymm ((min_le_left _ _).trans_eq hs) (highWeight_nonneg ρ c y))
  · exact .inl (le_antisymm ((min_le_right _ _).trans_eq hs) (lowWeight_nonneg ρ c y))
  · exact .inr (le_antisymm ((min_le_right _ _).trans_eq hs) (highWeight_nonneg ρ c y))

/-- **A height along the fibres is the level after a homeomorphism fixing the boundary.** -/
theorem exists_fibre_homeomorph {g : stdSimplex ℝ (Fin 4) → ℝ}
    (hg : ContinuousOn g {y | proj ρ c y ∈ innerSquare})
    (h₀ : ∀ y, proj ρ c y ∈ innerSquare → lowWeight ρ c y = 0 → g y = 0)
    (h₁ : ∀ y, proj ρ c y ∈ innerSquare → highWeight ρ c y = 0 → g y = 1)
    (hlt : ∀ y y', proj ρ c y ∈ innerSquare → proj ρ c y' = proj ρ c y →
      level ρ y < level ρ y' → g y < g y') :
    ∃ φ : C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)), Bijective φ ∧
      (∀ y, (∃ j, y j = 0) → φ y = y) ∧ (∀ y, proj ρ c (φ y) = proj ρ c y) ∧
      ∀ y, proj ρ c y ∈ innerSquare → level ρ (φ y) = g y := by
  classical
  have hmem : ∀ y, proj ρ c y ∈ innerSquare → g y ∈ Icc (0 : ℝ) 1 := fun y hy => by
    obtain ⟨z, hz, hzl⟩ := exists_level_eq ρ c hy (left_mem_Icc.2 zero_le_one)
    obtain ⟨w, hw, hwl⟩ := exists_level_eq ρ c hy (right_mem_Icc.2 zero_le_one)
    have gz : g z = 0 := h₀ z (hz ▸ hy) ((level_eq_zero_iff ρ c z (hz ▸ hy)).1 hzl)
    have gw : g w = 1 := h₁ w (hw ▸ hy) ((level_eq_one_iff ρ c w (hw ▸ hy)).1 hwl)
    constructor
    · rcases (level_mem ρ y).1.eq_or_lt with e | e
      · rw [eq_of_proj_eq ρ c y hz.symm hy (e.symm.trans hzl.symm), gz]
      · exact gz.ge.trans (hlt z y (hz ▸ hy) hz.symm (hzl.trans_lt e)).le
    · rcases (level_mem ρ y).2.eq_or_lt with e | e
      · rw [eq_of_proj_eq ρ c y hw.symm hy (e.trans hwl.symm), gw]
      · exact (hlt y w hy hw (e.trans_eq hwl.symm)).le.trans gw.le
  let φ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun y =>
    if h : proj ρ c y ∈ innerSquare then (exists_level_eq ρ c h (hmem y h)).choose else y
  have hproj : ∀ y, proj ρ c (φ y) = proj ρ c y := fun y => by
    by_cases h : proj ρ c y ∈ innerSquare
    · simp only [φ, dif_pos h]; exact (exists_level_eq ρ c h (hmem y h)).choose_spec.1
    · simp [φ, h]
  have hlev : ∀ y, proj ρ c y ∈ innerSquare → level ρ (φ y) = g y := fun y h => by
    simp only [φ, dif_pos h]; exact (exists_level_eq ρ c h (hmem y h)).choose_spec.2
  have huniq : ∀ {y z}, proj ρ c z = proj ρ c y →
      (proj ρ c y ∈ innerSquare → level ρ z = g y) → z = φ y := fun {y z} hp hl => by
    by_cases h : proj ρ c y ∈ innerSquare
    · exact eq_of_proj_eq ρ c z (hp.trans (hproj y).symm) (hp ▸ h)
        ((hl h).trans (hlev y h).symm)
    · exact eq_of_proj_eq_of_notMem ρ c (hp.trans (hproj y).symm) (hp ▸ h)
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  have hcont : Continuous φ := continuous_iff_continuousAt.2 fun y =>
    tendsto_nhds_of_unique_mapClusterPt fun z hz => by
      have hzp : proj ρ c z = proj ρ c y := by
        have hc := hz.continuousAt_comp (continuous_proj ρ c).continuousAt
        rw [show proj ρ c ∘ φ = proj ρ c from funext hproj] at hc
        exact eq_of_nhds_neBot (ClusterPt.mono hc (continuous_proj ρ c).continuousAt)
      refine huniq hzp fun h => ?_
      have ho : {y | proj ρ c y ∈ innerSquare} ∈ 𝓝 y :=
        (isOpen_innerSquare.preimage (continuous_proj ρ c)).mem_nhds h
      have ht : Tendsto (level ρ ∘ φ) (𝓝 y) (𝓝 (g y)) :=
        (hg.continuousAt ho).tendsto.congr' (Filter.mem_of_superset ho fun y' h' => (hlev y' h').symm)
      exact eq_of_nhds_neBot
        (ClusterPt.mono (hz.continuousAt_comp (continuousAt_level ρ c z (hzp ▸ h))) ht)
  refine ⟨⟨φ, hcont⟩, ⟨fun y y' e => ?_, fun z => ?_⟩, fun y hy => (huniq rfl fun h => ?_).symm,
    hproj, hlev⟩
  · change φ y = φ y' at e
    have hp : proj ρ c y = proj ρ c y' := by rw [← hproj y, e, hproj y']
    by_cases h : proj ρ c y ∈ innerSquare
    · have hgg : g y = g y' := by rw [← hlev y h, e, hlev y' (hp ▸ h)]
      refine eq_of_proj_eq ρ c y hp h ?_
      rcases lt_trichotomy (level ρ y) (level ρ y') with hl | hl | hl
      · exact absurd hgg (hlt y y' h hp.symm hl).ne
      · exact hl
      · exact absurd hgg (hlt y' y (hp ▸ h) hp hl).ne'
    · exact eq_of_proj_eq_of_notMem ρ c hp h
  · by_cases h : proj ρ c z ∈ innerSquare
    · set x := proj ρ c z
      set G : ℝ → ℝ := fun r => g (lift ρ c x (projIcc 0 1 zero_le_one r)) with hG
      have hin : ∀ r, proj ρ c (lift ρ c x (projIcc 0 1 zero_le_one r)) ∈ innerSquare := fun r => by
        rw [(exists_proj_eq ρ c x _).1]; exact h
      have hGc : ContinuousOn G (Icc 0 1) :=
        (hg.comp_continuous ((continuous_lift ρ c x).comp continuous_projIcc) hin).continuousOn
      have g₀ : G 0 = 0 := h₀ _ (hin 0) (by rw [(exists_proj_eq ρ c x _).2.1]; simp)
      have g₁ : G 1 = 1 := h₁ _ (hin 1) (by rw [(exists_proj_eq ρ c x _).2.2]; simp)
      obtain ⟨r, -, hr⟩ := intermediate_value_Icc zero_le_one hGc
        (show level ρ z ∈ Icc (G 0) (G 1) by rw [g₀, g₁]; exact level_mem ρ z)
      exact ⟨_, (huniq (exists_proj_eq ρ c x _).1.symm fun _ => hr.symm).symm⟩
    · exact ⟨z, (huniq rfl fun h' => absurd h' h).symm⟩
  · rcases weight_eq_zero_of_mem_face ρ c hy with e | e
    · rw [h₀ y h e, (level_eq_zero_iff ρ c y h).2 e]
    · rw [h₁ y h e, (level_eq_one_iff ρ c y h).2 e]

end DefectTQFT.SurgeryHQFT.OpenBook

end
