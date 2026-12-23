import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.Bands

/-!
# Every sheet is joined to a normal one

A sheet over a point is normal at a level when it lies over the grid of bands and neither its
height nor its frame changes with the times from that level on, nor, where an earlier time is
outside the middle third, with the times from there on; the height moreover is the same in bands
of width three eighths, so that its derivative is invariant as well.  Squeezes of the times,
direction by direction, make the height invariant, and the frame is then read at the squeezed times.

## Main definitions

* `HigherFusion.Sheets.IsNormalSheet`: normal sheets.

## Main results

* `HigherFusion.Sheets.exists_isNormalSheet`: every sheet at a cell is joined to a normal one.
-/

open CategoryTheory Simplicial Opposite Set Function Filter Canon Canon.Bordism
open scoped Topology ContDiff
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion.Sheets

variable {n : ℕ}

/-- A sheet over a point on the grid of bands whose height and frame are the same at times related
at a level. -/
structure IsNormalSheet {k : Fin n → ℕ} (L : ℕ)
    (S : Sheet k (⦋0⦌ : SimplexCategory).len) : Prop where
  grid_eq : S.grid = bandGrid k 0
  height_eq : ∀ t u, StepRel (3 / 8) L L t u → S.height (t, default) = S.height (u, default)
  frame_eq : ∀ t u, NormalRel L t u → S.frame (t, default) = S.frame (u, default)

variable {v : MultiSimplex n}

/-- The height of a sheet over a point is the same at related times. -/
abbrev IsHeightInvariant (R : (Fin n → ℝ) → (Fin n → ℝ) → Prop)
    (S : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len) : Prop :=
  ∀ t u, R t u → S.height (t, default) = S.height (u, default)

/-- An invariant height has the same derivative at times related more closely. -/
theorem fibreDeriv_eq_of_stepRel {S : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len}
    {r p : ℝ} (hrp : r < p) {L : ℕ} (h : IsHeightInvariant (StepRel p L L) S)
    {t u : Fin n → ℝ} (htu : StepRel r L L t u) :
    fibreDeriv S.height (t, default) = fibreDeriv S.height (u, default) := by
  let f : (Fin n → ℝ) → ℝ := fun e ↦ S.height (e, default)
  show fderiv ℝ f t = fderiv ℝ f u
  have e₁ : fderiv ℝ (fun w ↦ f (t + w)) 0 = fderiv ℝ f t := by
    rw [fderiv_comp_add_left, add_zero]
  have e₂ : fderiv ℝ (fun w ↦ f (u + w)) 0 = fderiv ℝ f u := by
    rw [fderiv_comp_add_left, add_zero]
  rw [← e₁, ← e₂]
  exact EventuallyEq.fderiv_eq ((htu.eventually_add hrp).mono fun w hw ↦ h _ _ hw)

variable (S : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len)
  (hS : S.grid = fixedBands (fun i ↦ (v i).len) (2 / 5) (by norm_num))

/-- The box of a sheet on bands is the unit cube. -/
theorem mem_box_iff (hS : S.grid = fixedBands (fun i ↦ (v i).len) (2 / 5) (by norm_num))
    (t : Fin n → ℝ) : (t, default) ∈ S.grid.box ↔ ∀ i, t i ∈ Ioo (0 : ℝ) 1 := by
  rw [hS]
  exact mem_box_movingBands

include hS in
/-- A sheet on bands is joined to its pullback along a squeeze whose weights live over the
bands. -/
theorem exists_squeeze {m : Fin n} {a b : ℝ → ℝ} {C : Set ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hw : ∀ x, 0 ≤ a x ∧ 0 ≤ b x ∧ a x + b x ≤ 1)
    (hC : IsClosed C) (hzero : ∀ x ∉ C, a x = 0 ∧ b x = 0)
    (hstay : ∀ t u, (∀ i, t i ∈ Ioo (0 : ℝ) 1) → u ∈ Icc (0 : ℝ) 1 → t m ∈ C →
      (v m).len = 0 ∨ squeezeTime m a b u t m ≤ 2 / 5 ∨ 1 - 2 / 5 ≤ squeezeTime m a b u t m) :
    ∃ T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len,
      SSet.π₀.mk S.point = SSet.π₀.mk T.point ∧ T.grid = S.grid ∧
      ∀ t, T.height (t, default) = S.height (squeezeTime m a b 1 t, default) := by
  have hbox := mem_box_iff S hS
  have hmem : ∀ t (u : unitInterval), (∀ i, t i ∈ Ioo (0 : ℝ) 1) →
      ∀ i, squeezeTime m a b u t i ∈ Ioo (0 : ℝ) 1 := fun t u ht ↦
    squeezeTime_mem_Ioo u.2 (hw _).1 (hw _).2.1 (hw _).2.2 ht
  have hband : ∀ t (u : unitInterval), (∀ i, t i ∈ Ioo (0 : ℝ) 1) → t m ∈ C →
      ∃ j, squeezeTime m a b u t m ∈
        Icc ((S.grid m).lo j default) ((S.grid m).hi j default) := fun t u ht hm ↦ by
    rw [hS]
    exact exists_mem_band (k := fun i ↦ (v i).len) (hmem t u ht m) (hstay t u ht u.2 hm)
  obtain ⟨T, hT, hgrid, hh⟩ := exists_upperPath S m (fun x ↦ squeezeTime m a b x.2 x.1)
    (contDiff_squeezeTime ha hb) (fun t ↦ squeezeTime_zero)
    (fun t u c hc e ↦ funext fun i ↦ by
      have hne : ∀ j, m ≤ j → j ≠ c := fun j hj ↦ ((hc.trans_le hj).ne').symm ∘ Eq.symm
      rcases lt_or_ge i m with hi | hi
      · simp [squeezeTime_of_lt hi]
      · simp [squeezeTime, hne m le_rfl, hne i hi, not_lt.2 hi])
    (fun t u ht ↦ (hbox _).2 (hmem t u ((hbox t).1 ht)))
    (fun t ht ↦ by
      by_cases hm : t m ∈ C
      · exact Or.inr fun u ↦ hband t u ((hbox t).1 ht) hm
      · exact Or.inl (((continuous_apply m).continuousAt (x := t)).eventually
          (hC.isOpen_compl.mem_nhds hm) |>.mono fun y hy u ↦
            squeezeTime_of_weights_zero (hzero _ hy).1 (hzero _ hy).2))
    (fun t u ht i j hj ↦ by
      rcases lt_or_ge i m with hi | hi
      · exact ⟨i, le_rfl, j, by simpa only [squeezeTime_of_lt hi] using hj⟩
      · by_cases hm : t m ∈ C
        · exact ⟨m, hi, hband t u ((hbox t).1 ht) hm⟩
        · exact ⟨i, le_rfl, j, by
            simpa only [squeezeTime_of_weights_zero (hzero _ hm).1 (hzero _ hm).2] using hj⟩)
  exact ⟨T, hT, hgrid, fun t ↦ hh (t, default)⟩

include hS in
/-- By squeezes in the directions below `m` a sheet on bands gets a height invariant at the step
`m`. -/
theorem exists_isHeightInvariant_step (m : ℕ) (hm : m ≤ n) :
    ∃ T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len,
      SSet.π₀.mk S.point = SSet.π₀.mk T.point ∧ T.grid = S.grid ∧
        IsHeightInvariant (StepRel (3 / 8) m n) T := by
  induction m with
  | zero => exact ⟨S, rfl, rfl, fun t u h ↦ by rw [h.eq_of_zero le_rfl]⟩
  | succ m ih =>
    obtain ⟨T, hT, hgrid, hinv⟩ := ih (Nat.le_of_succ_le hm)
    let i : Fin n := ⟨m, hm⟩
    have hw := bandWeight_spec (p := 3 / 8) (q := 2 / 5) (by norm_num) (by norm_num)
    obtain ⟨T', h', hgrid', hh⟩ := exists_squeeze T (hgrid.trans hS) (m := i)
      (a := bandWeight (3 / 8) (2 / 5)) (b := fun x ↦ bandWeight (3 / 8) (2 / 5) (1 - x))
      (C := {x | x ≤ 2 / 5 ∨ 1 - 2 / 5 ≤ x}) (contDiff_bandWeight _ _)
      ((contDiff_bandWeight _ _).comp (contDiff_const.sub contDiff_id))
      (fun x ↦ ⟨(hw x).1, (hw x).2.1, (hw x).2.2.1⟩)
      ((isClosed_le continuous_id continuous_const).union
        (isClosed_le continuous_const continuous_id))
      (fun x hx ↦ ⟨not_not.1 fun h ↦ hx (Or.inl ((hw x).2.2.2.1 h).1.le),
        not_not.1 fun h ↦ hx (Or.inr ((hw x).2.2.2.2 h).1.le)⟩)
      (fun t u _ hu hC ↦ by
        refine Or.inr ?_
        by_cases h : bandWeight (3 / 8) (2 / 5) (t i) = 0 ∧
            bandWeight (3 / 8) (2 / 5) (1 - t i) = 0
        · rwa [squeezeTime_of_weights_zero h.1 (b := fun x ↦ bandWeight (3 / 8) (2 / 5) (1 - x))
            h.2]
        · exact (sameBand_squeezeTime (by norm_num) hu (hw _).1 (hw _).2.1 (hw _).2.2.1
            (fun h ↦ ⟨((hw _).2.2.2.1 h).1.le, ((hw _).2.2.2.1 h).2⟩)
            (fun h ↦ ((hw _).2.2.2.2 h).1.le) (not_and_or.1 h)).imp (·.2) (·.2))
    exact ⟨T', hT.trans h', hgrid'.trans hgrid, fun t u h ↦ by
      rw [hh, hh]
      exact hinv _ _ (h.squeezeTime_band (m := i) le_rfl (by norm_num) (by norm_num))⟩

include hS in
/-- A sheet on bands gets a height invariant at level `L`. -/
theorem exists_isHeightInvariant (L : ℕ) (hL : ∀ i : Fin n, L ≤ (i : ℕ) → (v i).len = 0) :
    ∃ T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len,
      SSet.π₀.mk S.point = SSet.π₀.mk T.point ∧ T.grid = S.grid ∧
        IsHeightInvariant (StepRel (3 / 8) L L) T := by
  rcases lt_or_ge L n with hLn | hnL
  · obtain ⟨T, hT, hgrid, hinv⟩ := exists_isHeightInvariant_step S hS L hLn.le
    let i : Fin n := ⟨L, hLn⟩
    obtain ⟨T', h', hgrid', hh⟩ := exists_squeeze T (hgrid.trans hS) (m := i) (a := 1) (b := 0)
      (C := univ) contDiff_const contDiff_const (fun _ ↦ by simp) isClosed_univ
      (fun x hx ↦ (hx trivial).elim) (fun t u _ _ _ ↦ Or.inl (hL i le_rfl))
    exact ⟨T', hT.trans h', hgrid'.trans hgrid, fun t u h ↦ by
      rw [hh, hh]
      exact hinv _ _ (StepRel.squeezeTime_collapse (L := i) h)⟩
  · obtain ⟨T, hT, hgrid, hinv⟩ := exists_isHeightInvariant_step S hS n le_rfl
    exact ⟨T, hT, hgrid, fun t u h ↦ hinv t u (h.of_le hnL)⟩

include hS in
/-- The frame of a sheet with invariant height is read at squeezed times. -/
theorem exists_frame_squeeze {L : ℕ} (hinv : IsHeightInvariant (StepRel (3 / 8) L L) S)
    {m : Fin n} {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hw : ∀ x, 0 ≤ a x ∧ 0 ≤ b x ∧ a x + b x ≤ 1)
    (hself : ∀ t u, (∀ i, t i ∈ Ioo (0 : ℝ) 1) → u ∈ Icc (0 : ℝ) 1 →
      StepRel (11 / 30) L L t (squeezeTime m a b u t))
    {R R' : (Fin n → ℝ) → (Fin n → ℝ) → Prop}
    (hR : ∀ t u, R' t u → R (squeezeTime m a b 1 t) (squeezeTime m a b 1 u))
    (hf : ∀ t u, R t u → S.frame (t, default) = S.frame (u, default)) :
    ∃ T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len,
      SSet.π₀.mk S.point = SSet.π₀.mk T.point ∧ T.grid = S.grid ∧
        IsHeightInvariant (StepRel (3 / 8) L L) T ∧
        ∀ t u, R' t u → T.frame (t, default) = T.frame (u, default) := by
  have hbox := mem_box_iff S hS
  obtain ⟨T, hT, hgrid, hh⟩ := exists_framePath S (fun x ↦ squeezeTime m a b x.2 x.1)
    (contDiff_squeezeTime ha hb).continuous (fun t ↦ squeezeTime_zero)
    (fun t u ht ↦ (hbox _).2 fun i ↦
      squeezeTime_mem_Ioo u.2 (hw _).1 (hw _).2.1 (hw _).2.2 ((hbox t).1 ht) i)
    fun t u ht ↦ ⟨(hinv _ _ ((hself t u ((hbox t).1 ht) u.2).mono (by norm_num))).symm,
      (fibreDeriv_eq_of_stepRel (by norm_num) hinv (hself t u ((hbox t).1 ht) u.2)).symm⟩
  refine ⟨T, hT, hgrid, fun t u h ↦ ?_, fun t u h ↦ ?_⟩
  · rw [(hh (t, default)).1, (hh (u, default)).1]
    exact hinv t u h
  · rw [(hh (t, default)).2, (hh (u, default)).2]
    exact hf _ _ (hR t u h)

include hS in
/-- The frame of a sheet with invariant height becomes invariant at level `L`. -/
theorem exists_isFrameInvariant (L : ℕ) (hinv : IsHeightInvariant (StepRel (3 / 8) L L) S) :
    ∃ T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len,
      SSet.π₀.mk S.point = SSet.π₀.mk T.point ∧ T.grid = S.grid ∧
        IsHeightInvariant (StepRel (3 / 8) L L) T ∧
        ∀ t u, StepRel (1 / 3) L L t u → T.frame (t, default) = T.frame (u, default) := by
  have hstep : ∀ m : ℕ, m ≤ n → m ≤ L →
      ∃ T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len,
        SSet.π₀.mk S.point = SSet.π₀.mk T.point ∧ T.grid = S.grid ∧
          IsHeightInvariant (StepRel (3 / 8) L L) T ∧
          ∀ t u, StepRel (1 / 3) m n t u → T.frame (t, default) = T.frame (u, default) := by
    intro m hmn hmL
    induction m with
    | zero => exact ⟨S, rfl, rfl, hinv, fun t u h ↦ by rw [h.eq_of_zero le_rfl]⟩
    | succ m ih =>
      obtain ⟨T, hT, hgrid, hi, hf⟩ := ih (Nat.le_of_succ_le hmn) (Nat.le_of_succ_le hmL)
      let i : Fin n := ⟨m, hmn⟩
      have hw := bandWeight_spec (p := 1 / 3) (q := 11 / 30) (by norm_num) (by norm_num)
      obtain ⟨T', h', hgrid', hi', hf'⟩ := exists_frame_squeeze T (hgrid.trans hS) hi (m := i)
        (contDiff_bandWeight _ _)
        ((contDiff_bandWeight (1 / 3) (11 / 30)).comp (contDiff_const.sub contDiff_id))
        (fun x ↦ ⟨(hw x).1, (hw x).2.1, (hw x).2.2.1⟩)
        (fun t u ht hu ↦ stepRel_squeezeTime_self (by norm_num) (by norm_num) (by norm_num)
          hmL hu ht)
        (R' := StepRel (1 / 3) (m + 1) n)
        (fun t u h ↦ h.squeezeTime_band (m := i) le_rfl (by norm_num) (by norm_num)) hf
      exact ⟨T', hT.trans h', hgrid'.trans hgrid, hi', hf'⟩
  rcases lt_or_ge L n with hLn | hnL
  · obtain ⟨T, hT, hgrid, hi, hf⟩ := hstep L hLn.le le_rfl
    let i : Fin n := ⟨L, hLn⟩
    obtain ⟨T', h', hgrid', hi', hf'⟩ := exists_frame_squeeze T (hgrid.trans hS) hi (m := i)
      (a := 1) (b := 0) contDiff_const contDiff_const (fun _ ↦ by simp)
      (fun t u ht hu ↦ stepRel_collapse_self (L := i) hu ht)
      (R' := StepRel (1 / 3) L L) (fun t u h ↦ StepRel.squeezeTime_collapse (L := i) h) hf
    exact ⟨T', hT.trans h', hgrid'.trans hgrid, hi', hf'⟩
  · obtain ⟨T, hT, hgrid, hi, hf⟩ := hstep n le_rfl hnL
    exact ⟨T, hT, hgrid, hi, fun t u h ↦ hf t u (h.of_le hnL)⟩

include hS in
/-- A sheet on bands of width two fifths is joined to the same one on the grid of bands. -/
theorem exists_grid_eq_bandGrid :
    ∃ T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len,
      SSet.π₀.mk S.point = SSet.π₀.mk T.point ∧ T.grid = bandGrid (fun i ↦ (v i).len) 0 ∧
      ∀ t, T.height (t, default) = S.height (t, default) ∧
        T.frame (t, default) = S.frame (t, default) := by
  let b : C(TopologicalSimplex (⦋1⦌ : SimplexCategory).len, ℝ) :=
    ⟨fun s ↦ 2 / 5 - 3 / 20 * (edgeTime s : ℝ),
      continuous_const.sub (continuous_const.mul
        (continuous_subtype_val.comp edgeTime.continuous))⟩
  have hb' : ∀ s, 1 / 4 ≤ b s ∧ b s ≤ 2 / 5 := fun s ↦ by
    show 1 / 4 ≤ 2 / 5 - 3 / 20 * (edgeTime s : ℝ) ∧
      2 / 5 - 3 / 20 * (edgeTime s : ℝ) ≤ (2 / 5 : ℝ)
    constructor <;> linarith [(edgeTime s).2.1, (edgeTime s).2.2]
  have hb : ∀ s, 0 < b s ∧ b s ≤ 1 := fun s ↦ by constructor <;> linarith [(hb' s).1, (hb' s).2]
  have hid : ∀ (u : unitInterval) t, blend id u t = t := fun u t ↦ by simp [blend]; ring
  obtain ⟨T, hT, hgrid, hh⟩ := exists_diagonalPath S (fun _ ↦ id) (fun _ ↦ contDiff_id)
    (fun _ _ ↦ by simp) (ContinuousMap.id _) rfl rfl (movingBands _ b hb)
    ((movingBands_reindex b hb 1 (by norm_num)
      (by norm_num [b, edgeTime_δ_one])).trans hS.symm)
    (fun s i t ht ↦ by
      rw [hS]
      show blend id (edgeTime s : ℝ) t ∈ _
      rw [hid]
      exact ⟨movingBands_ends.1.trans_lt (movingBands_ends.1.symm.trans_lt ht.1),
        (ht.2.trans_eq movingBands_ends.2).trans_eq movingBands_ends.2.symm⟩)
    (fun s i j t ht hj ↦ by
      rw [hS]
      show ∃ j', blend id (edgeTime s : ℝ) t ∈ _
      simp only [hid]
      refine exists_mem_band (k := fun i ↦ (v i).len)
        ⟨movingBands_ends.1.symm.trans_lt ht.1, ht.2.trans_eq movingBands_ends.2⟩
        ((mem_band hj).imp id (Or.imp (fun h ↦ ?_) fun h ↦ ?_))
      · exact h.trans (hb' s).2
      · exact le_trans (sub_le_sub_left (hb' s).2 1) h)
  refine ⟨T, hT, hgrid.trans ((movingBands_reindex b hb 0 (q := 1 / 4) (by norm_num)
    (by norm_num [b, edgeTime_δ_zero])).trans (fixedBands_quarter _)), fun t ↦ ?_⟩
  refine ⟨(hh (t, default)).1, ?_⟩
  funext c i
  simpa using (hh (t, default)).2 c i

/-- **Every sheet at a cell is joined to a normal one.** -/
theorem exists_isNormalSheet {L : ℕ} (hv : ∀ i, (v i).len ≤ 1)
    (hL : ∀ i : Fin n, L ≤ (i : ℕ) → (v i).len = 0) :
    ∃ T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len,
      IsNormalSheet L T ∧ SSet.π₀.mk S.point = SSet.π₀.mk T.point := by
  obtain ⟨S₁, h₁, hg₁⟩ := exists_grid_eq_bands S hv
  obtain ⟨S₂, h₂, hg₂, hinv⟩ := exists_isHeightInvariant S₁ hg₁ L hL
  obtain ⟨S₃, h₃, hg₃, hinv₃, hf⟩ := exists_isFrameInvariant S₂ (hg₂.trans hg₁) L hinv
  obtain ⟨S₄, h₄, hg₄, hh⟩ := exists_grid_eq_bandGrid S₃ ((hg₃.trans hg₂).trans hg₁)
  refine ⟨S₄, ⟨hg₄, fun t u h ↦ ?_, fun t u h ↦ ?_⟩, ((h₁.trans h₂).trans h₃).trans h₄⟩
  · rw [(hh t).1, (hh u).1]
    exact hinv₃ t u h
  · rw [(hh t).2, (hh u).2]
    exact hf t u h.stepRel

end HigherFusion.Sheets
