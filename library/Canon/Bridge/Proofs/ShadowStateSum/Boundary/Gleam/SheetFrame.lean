/-
The sheets of the shadow seen in the chart of a vertex.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Setting
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SidePlanes
import Canon.Lemmas.HandleCalculus.LineField.SideRays

/-!
# The sheets in the chart of a vertex

In the chart of a vertex the shadow is a model on some scale, so finitely many linear coordinates
of positive determinant and bounded scale show it from all its sheets and keep the middle of the
chart.

## Main definitions

* `Canon.ShadowRow.IsSheetFrame`: such linear coordinates.

## Main results

* `Canon.ShadowRow.IsSetting.exists_sheetFrames`: they exist.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology
open HandleCalculus HandleCalculus.LineField
open Canon.CraneYetter (sideSign)

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E} {G : (Fin 4 → ℝ) → E}
  {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {v : E}

/-- Linear coordinates of positive determinant of the chart `G` that show `X` as the model `κ` seen
from a sheet, keep the middle and change lengths by the scale of the models at most. -/
structure IsSheetFrame (X : Set E) (G : (Fin 4 → ℝ) → E) (κ : Fin 3)
    (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) : Prop where
  /-- The coordinates are positive. -/
  det_pos : 0 < LinearMap.det A
  /-- The shadow is the model. -/
  mem_iff : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, G p ∈ X ↔ InModel κ (A p)
  /-- The middle is kept. -/
  last : ∀ p, A p 3 = 0 ↔ p 3 = 0
  /-- The lengths change by the scale of the models at most. -/
  scale : ∀ p, ‖A p‖ ≤ modelScale * ‖p‖ ∧ ‖p‖ ≤ modelScale * ‖A p‖

/-- The reflection keeps lengths. -/
theorem norm_sheetFlip (κ : Fin 3) (q : Fin 4 → ℝ) : ‖sheetFlip κ q‖ = ‖q‖ := by
  have hle : ∀ q, ‖sheetFlip κ q‖ ≤ ‖q‖ := fun q =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg q)).2 fun i => by
      rw [sheetFlip_apply]
      split_ifs <;> fin_cases i <;> simp
      all_goals exact norm_le_pi_norm q _
  refine le_antisymm (hle q) ?_
  simpa [(sheetFlip_spec κ q).1] using hle (sheetFlip κ q)

namespace IsSheetFrame

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- The coordinates are injective. -/
theorem injective (h : IsSheetFrame X G κ A) : Function.Injective A :=
  (LinearMap.equivOfDetNeZero A h.det_pos.ne').injective

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- The frame of the reflected sheet. -/
theorem flip (h : IsSheetFrame X G κ A) : IsSheetFrame X G κ ((sheetFlip κ).comp A) where
  det_pos := by rw [LinearMap.det_comp, det_sheetFlip, one_mul]; exact h.det_pos
  mem_iff p hp := by
    rw [h.mem_iff p hp]
    obtain ⟨-, -, -, e3, e⟩ := sheetFlip_spec κ (A p)
    simp [InModel, e3, e]
  last p := by
    rw [LinearMap.comp_apply, (sheetFlip_spec κ (A p)).2.2.2.1, neg_eq_zero, h.last]
  scale p := by
    rw [LinearMap.comp_apply, norm_sheetFlip]
    exact h.scale p

end IsSheetFrame

/-- In the chart of a point of the shadow finitely many frames show all the sheets. -/
theorem IsSetting.exists_sheetFrames (h : IsSetting oW X T K g) (hv : v ∈ X) :
    ∃ (κ : Fin 3) (n : ℕ) (A : Fin n → (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ),
      (∀ i, IsSheetFrame X (g v) κ (A i)) ∧
        ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, g v p ∈ X → ∃ i, InSheet κ (A i p) := by
  obtain ⟨m, hm, δ, hδ, hδ1, hX⟩ := h.exists_model v hv
  obtain ⟨κ, n, S, hS, hcov, hscale⟩ := exists_scaled_sheets hm
  have hsign : ∀ i, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      0 < s * LinearMap.det (sideLinearMap (S i).symm) := fun i => by
    have hne : LinearMap.det (sideLinearMap (S i).symm) ≠ 0 := fun h0 =>
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
        (LinearMap.ker_eq_bot.2 (injective_sideLinearMap _))
    rcases hne.lt_or_gt with h | h
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  choose s hs hdet using hsign
  have hA : ∀ i p, spacePart (lastSign (s i) (sideLinearMap (S i).symm p)) =
      (S i).symm (spacePart p) ∧
      lastSign (s i) (sideLinearMap (S i).symm p) 3 = s i * p 3 := fun i p => by
    rw [lastSign_apply]
    exact ⟨by ext j; fin_cases j <;> simp [spacePart, sideLinearMap], by simp [sideLinearMap]⟩
  have hnorm : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, ‖δ • ![p 0, p 1, p 2]‖ < 1 := fun p hp => by
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    have : ‖![p 0, p 1, p 2]‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
      fin_cases j <;> exact abs_le.2 ⟨hp.1 _, hp.2 _⟩
    exact (mul_le_of_le_one_right hδ.le this).trans_lt hδ1
  have hback : ∀ i p, S i (δ • (S i).symm (spacePart p)) = δ • ![p 0, p 1, p 2] := fun i p => by
    rw [map_smul, LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨κ, n, fun i => (lastSign (s i)).comp (sideLinearMap (S i).symm),
    fun i => ⟨?_, fun p hp => ?_, fun p => ?_, fun p => ?_⟩, fun p hp hpX => ?_⟩
  · rw [LinearMap.det_comp, det_lastSign]
    exact hdet i
  · rw [hX p hp, LinearMap.comp_apply, InModel, (hA i p).1, (hA i p).2, ← hback i p,
      hS i _ (by rw [hback]; exact hnorm p hp), smul_mem_sideModel_iff hδ, and_comm]
    rcases hs i with e | e <;> simp [e]
  · rw [LinearMap.comp_apply, (hA i p).2]
    rcases hs i with e | e <;> simp [e]
  · have hM := one_le_modelScale
    have hnn : ∀ q : Fin 4 → ℝ, ‖spacePart q‖ ≤ ‖q‖ := fun q =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg q)).2 fun j => by
        fin_cases j <;> exact norm_le_pi_norm q _
    have habs : ∀ q : Fin 4 → ℝ, |q 3| ≤ ‖q‖ := fun q => norm_le_pi_norm q 3
    have hpart : ∀ q : Fin 4 → ℝ, ∀ c, ‖spacePart q‖ ≤ c → |q 3| ≤ c → ‖q‖ ≤ c := fun q c h h' =>
      (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).2 fun j => by
        fin_cases j
        exacts [(norm_le_pi_norm (spacePart q) 0).trans h, (norm_le_pi_norm (spacePart q) 1).trans h,
          (norm_le_pi_norm (spacePart q) 2).trans h, h']
    rw [LinearMap.comp_apply]
    obtain ⟨h1, h2⟩ := hA i p
    set q := lastSign (s i) (sideLinearMap (S i).symm p)
    have h2' : |q 3| = |p 3| := by
      rw [h2, abs_mul]
      rcases hs i with e | e <;> simp [e]
    have hS' : spacePart p = S i (spacePart q) := by rw [h1, LinearEquiv.apply_symm_apply]
    constructor
    · refine hpart q _ ?_ ?_
      · rw [h1]
        exact (hscale i _).2.trans (mul_le_mul_of_nonneg_left (hnn p) (by linarith))
      · rw [h2']
        exact (habs p).trans (le_mul_of_one_le_left (norm_nonneg _) hM)
    · refine hpart p _ ?_ ?_
      · rw [hS']
        exact (hscale i _).1.trans (mul_le_mul_of_nonneg_left (hnn q) (by linarith))
      · rw [← h2']
        exact (habs q).trans (le_mul_of_one_le_left (norm_nonneg _) hM)
  · obtain ⟨hpm, hp3⟩ := (hX p hp).1 hpX
    obtain ⟨i, u, hu, e⟩ := hcov _ hpm (hnorm p hp)
    have e' : δ • (S i).symm (spacePart p) = ![u.re, u.im, 0] :=
      (S i).injective ((hback i p).trans e)
    refine ⟨i, ?_, ?_, ?_⟩
    · have := congrFun e' 2
      have h2 : ((S i).symm (spacePart p)) 2 = 0 := by simpa [hδ.ne'] using this
      rw [LinearMap.comp_apply, ← show spacePart (lastSign (s i) (sideLinearMap (S i).symm p)) 2 =
        lastSign (s i) (sideLinearMap (S i).symm p) 2 from rfl, (hA i p).1, h2]
    · rw [LinearMap.comp_apply, (hA i p).2, hp3, mul_zero]
    · rw [LinearMap.comp_apply, ← planePart_spacePart, (hA i p).1]
      have h0 : δ * ((S i).symm (spacePart p)) 0 = u.re := congrFun e' 0
      have h1 : δ * ((S i).symm (spacePart p)) 1 = u.im := congrFun e' 1
      exact (sideFun_eq_zero_iff κ _).2 (((sideFun_eq_zero_iff κ u).1 hu).imp_right
        (Or.imp (And.imp_right fun hh => (mul_nonneg_iff_of_pos_left hδ).1 (h0 ▸ hh))
          (And.imp_right fun hh => ⟨(mul_nonneg_iff_of_pos_left hδ).1 (h0 ▸ hh.1),
            (mul_nonneg_iff_of_pos_left hδ).1 (h1 ▸ hh.2)⟩)))

end Canon.ShadowRow

end
