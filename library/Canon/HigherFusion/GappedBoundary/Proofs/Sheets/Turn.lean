import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.Normal
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarTurn

/-!
# Normal sheets turned in the plane of two times

A sheet which is normal at a level is pulled back along the change of times of a turn and its frame
is turned backwards.  Where an earlier time or the new time is outside the middle third an
earlier time changes the height as it does over the bands, and in the middle the turn is the
differential of the change of times, so the turned sheet keeps the conditions on sheets.

## Main definitions

* `HigherFusion.Sheets.IsNormalSheet.turned`: a normal sheet turned.

## Main results

* `HigherFusion.Sheets.IsNormalSheet.turned_congr`, `turned_reindex`, `turned_eq_self`.
-/

open CategoryTheory Simplicial Opposite Set Function Filter Real Canon Canon.Bordism
open scoped Topology
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion.Sheets

section Invariance

variable {n L : ℕ} {k₀ : Fin n → ℕ} {S : Sheet k₀ (⦋0⦌ : SimplexCategory).len}
  (hσ : IsNormalSheet L S) {y : Fin n → ℝ}
include hσ

/-- The box of a normal sheet is the unit cube. -/
theorem IsNormalSheet.mem_box (hy : ∀ i, y i ∈ Ioo (0 : ℝ) 1) : (y, default) ∈ S.grid.box := by
  rw [hσ.grid_eq]
  exact mem_box_bandGrid_iff.2 hy

/-- Times related at the level, with bands of a third, give one derivative of the height. -/
theorem IsNormalSheet.fibreDeriv_eq {u : Fin n → ℝ} (h : StepRel (1 / 3) L L y u) :
    fibreDeriv S.height (y, default) = fibreDeriv S.height (u, default) := by
  have e₁ : fderiv ℝ (fun w ↦ S.height (y + w, default)) 0 = fibreDeriv S.height (y, default) := by
    rw [fderiv_comp_add_left (f := fun e ↦ S.height (e, default)), add_zero]
    rfl
  have e₂ : fderiv ℝ (fun w ↦ S.height (u + w, default)) 0 = fibreDeriv S.height (u, default) := by
    rw [fderiv_comp_add_left (f := fun e ↦ S.height (e, default)), add_zero]
    rfl
  rw [← e₁, ← e₂]
  exact EventuallyEq.fderiv_eq ((h.eventually_add (by norm_num : (1 / 3 : ℝ) < 3 / 8)).mono
    fun w hw ↦ hσ.height_eq _ _ hw)

/-- The height does not change along the times from the level on, nor along those after one
outside the middle third. -/
theorem IsNormalSheet.fibreDeriv_single (hy : ∀ i, y i ∈ Ioo (0 : ℝ) 1) {m : Fin n}
    (hm : L ≤ (m : ℕ) ∨ ∃ i ≤ m, (i : ℕ) < L ∧ (y i ≤ 1 / 3 ∨ 2 / 3 ≤ y i)) :
    fibreDeriv S.height (y, default) (Pi.single m 1) = 0 := by
  have hline := (S.smooth.hasFDerivAt (hσ.mem_box hy)).hasLineDerivAt (Pi.single m (1 : ℝ))
  let g : ℝ → Fin n → ℝ := fun e ↦ y + e • Pi.single m (1 : ℝ)
  have hg : Tendsto g (𝓝 0) (𝓝 y) := by
    have h := (show Continuous g from
      continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    simpa [g] using h
  have hev : (fun e : ℝ ↦ S.height (g e, default)) =ᶠ[𝓝 0] fun _ ↦ S.height (y, default) := by
    have hcube : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, g e i ∈ Ioo (0 : ℝ) 1 :=
      eventually_all.2 fun i ↦ ((continuous_apply i).tendsto y).comp hg |>.eventually
        (isOpen_Ioo.mem_nhds (hy i))
    have hband : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, (y i ≤ 1 / 3 → g e i ≤ 3 / 8) ∧
        (2 / 3 ≤ y i → 1 - 3 / 8 ≤ g e i) := by
      refine eventually_all.2 fun i ↦ Eventually.and ?_ ?_
      · by_cases h : y i ≤ 1 / 3
        · exact (((continuous_apply i).tendsto y).comp hg |>.eventually
            (Iic_mem_nhds (by linarith))).mono fun e he _ ↦ he
        · exact .of_forall fun e h' ↦ absurd h' h
      · by_cases h : 2 / 3 ≤ y i
        · exact (((continuous_apply i).tendsto y).comp hg |>.eventually
            (Ici_mem_nhds (by linarith))).mono fun e he _ ↦ he
        · exact .of_forall fun e h' ↦ absurd h' h
    filter_upwards [hcube, hband] with e he₁ he₂
    refine (hσ.height_eq _ _ ⟨fun i ↦ ⟨hy i, he₁ i⟩, fun i ↦ ?_⟩).symm
    rcases eq_or_ne i m with rfl | hne
    · refine Or.inr (hm.imp id ?_)
      rintro ⟨i', hi', hL, h'⟩
      refine ⟨i', hi', hL, h'.imp (fun h ↦ ⟨h.trans (by norm_num), (he₂ i').1 h⟩)
        fun h ↦ ⟨le_trans (by norm_num) h, (he₂ i').2 h⟩⟩
    · exact Or.inl (by simp [g, hne])
  exact HasDerivAt.unique hline ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev)

/-- Nor along vectors of times supported on these directions. -/
theorem IsNormalSheet.fibreDeriv_time (hy : ∀ i, y i ∈ Ioo (0 : ℝ) 1) {w : Fin n → ℝ}
    (hw : ∀ m : Fin n, w m = 0 ∨ L ≤ (m : ℕ) ∨
      ∃ i ≤ m, (i : ℕ) < L ∧ (y i ≤ 1 / 3 ∨ 2 / 3 ≤ y i)) :
    fibreDeriv S.height (y, default) w = 0 := by
  rw [← Finset.univ_sum_single w, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rcases hw m with h0 | hm
  · simp [h0]
  · rw [show Pi.single (M := fun _ : Fin n ↦ ℝ) m (w m) = w m • Pi.single m 1 by
      rw [← Pi.single_smul]; simp, map_smul, hσ.fibreDeriv_single hy hm, smul_zero]

end Invariance

variable {j r : ℕ} {a b : SimplexCategory} {k₀ k k' : Fin (r + 2 + j) → ℕ}
  {S : Sheet k₀ (⦋0⦌ : SimplexCategory).len} {T : PlanarTurn j r a.len}
  {J : IntervalGrid k a.len}

/-- The constant map of parameters to a point. -/
abbrev toDefault (a : SimplexCategory) :
    C(TopologicalSimplex a.len, TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
  ContinuousMap.const _ default

/-- The frame of a sheet turned backwards. -/
def turnedFrame (S : Sheet k₀ (⦋0⦌ : SimplexCategory).len) (T : PlanarTurn j r a.len)
    (x : (Fin (r + 2 + j) → ℝ) × TopologicalSimplex a.len) :
    Fin (r + 2 + j) → Fin (r + 2 + j) → ℝ :=
  fun c ↦ (T.unturn x (0, S.frame (Sheet.movedPoint T.timeMap (toDefault a) x) c)).2

/-- A time outside the middle third below the planar ones, or the new time. -/
def IsOuter (T : PlanarTurn j r a.len) (x : (Fin (r + 2 + j) → ℝ) × TopologicalSimplex a.len)
    (m : Fin (r + 2 + j)) : Prop :=
  (m : ℕ) ≤ j ∧ (T.timeMap x m ≤ 1 / 3 ∨ 2 / 3 ≤ T.timeMap x m)

variable {x : (Fin (r + 2 + j) → ℝ) × TopologicalSimplex a.len}

/-- A lower time outside the middle third is outer. -/
theorem isOuter_of_lt {m : Fin (r + 2 + j)} (hm : (m : ℕ) < j)
    (h : x.1 m ≤ 1 / 3 ∨ 2 / 3 ≤ x.1 m) : IsOuter T x m :=
  ⟨hm.le, by rw [PlanarTurn.timeMap_of_lt hm]; exact h.imp bandClamp_le le_bandClamp⟩

/-- Out of the middle some time is outer. -/
theorem exists_isOuter_of_not_isMiddle (hM : ¬T.IsMiddle x) :
    ∃ m : Fin (r + 2 + j), IsOuter T x m := by
  rw [PlanarTurn.IsMiddle, not_and_or] at hM
  rcases hM with hM | hM
  · push Not at hM
    obtain ⟨i, hi, hi'⟩ := hM
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hi'
    exact ⟨i, isOuter_of_lt hi hi'⟩
  · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hM
    exact ⟨planarFst j r, le_rfl, by rwa [PlanarTurn.timeMap_planarFst]⟩

/-- Below an outer time that is least, a time is in the middle third and the change of times
keeps its direction. -/
theorem fibreDeriv_timeMap_single_of_lt {c : Fin (r + 2 + j)} (hc : (c : ℕ) < j)
    (h : x.1 c ∈ Ioo (1 / 3 : ℝ) (2 / 3)) :
    fibreDeriv T.timeMap x (Pi.single c 1) = Pi.single c 1 := by
  funext i
  rw [PlanarTurn.fibreDeriv_timeMap_apply]
  have h₁ : c ≠ planarFst j r := fun e ↦ by simp [e, planarFst] at hc
  have h₂ : c ≠ planarSnd j r := fun e ↦ by simp [e, planarSnd] at hc
  rcases lt_trichotomy (i : ℕ) j with hi | hi | hi
  · rw [if_pos hi]
    rcases eq_or_ne i c with rfl | hne
    · rw [deriv_bandClamp_of_mem (by linarith [h.1]) (by linarith [h.2]), one_mul]
    · simp [hne]
  · rw [if_neg hi.not_lt, if_pos hi]
    simp [h₁, h₂, show i ≠ c from fun e ↦ by omega]
  · rw [if_neg hi.not_gt, if_neg hi.ne']
    simp [show i ≠ c from fun e ↦ by omega]

namespace IsNormalSheet

variable (hσ : IsNormalSheet (j + 1) S)
include hσ

/-- The turn of a vector differs from the derivative of the change of times by a vector along
which the height does not change. -/
theorem fibreDeriv_turn (hT : T.IsTurnOn J) (hx : x ∈ J.box) (v : Ambient (r + 2 + j)) :
    fibreDeriv S.height (T.timeMap x, default) (T.turnEquiv x (hT.det_pos _ hx).ne' v).2 =
      fibreDeriv S.height (T.timeMap x, default) (fibreDeriv T.timeMap x v.2) := by
  rw [← sub_eq_zero, ← map_sub]
  refine hσ.fibreDeriv_time (fun i ↦ PlanarTurn.timeMap_mem_Ioo i) fun m ↦ ?_
  rcases lt_trichotomy (m : ℕ) j with h | h | h
  · by_cases hm : x.1 m ∈ Ioo (1 / 3 : ℝ) (2 / 3)
    · left
      have h₁ : m ≠ planarFst j r := fun e ↦ by simp [e, planarFst] at h
      have h₂ : m ≠ planarSnd j r := fun e ↦ by simp [e, planarSnd] at h
      rw [Pi.sub_apply, PlanarTurn.fibreDeriv_timeMap_apply, if_pos h,
        deriv_bandClamp_of_mem (by linarith [hm.1]) (by linarith [hm.2]), one_mul]
      simp [PlanarTurn.turnEquiv, h₁, h₂]
    · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hm
      exact Or.inr (Or.inr ⟨m, le_rfl, by omega, (isOuter_of_lt h hm).2⟩)
  · obtain rfl : m = planarFst j r := Fin.ext h
    by_cases hM : T.IsMiddle x
    · left
      rw [Pi.sub_apply, PlanarTurn.fibreDeriv_timeMap_apply, if_neg (by simp [planarFst]),
        if_pos h]
      simp [PlanarTurn.turnEquiv, PlanarTurn.entryFst, PlanarTurn.entrySnd,
        show T.weight x = 1 from hT.weight_eq_one x hx hM]
    · obtain ⟨m, hm, hm'⟩ := exists_isOuter_of_not_isMiddle hM
      exact Or.inr (Or.inr ⟨m, Fin.le_def.2 hm, Nat.lt_succ_of_le hm, hm'⟩)
  · exact Or.inr (Or.inl h)

/-- Below an outer time some time changes the height. -/
theorem exists_changes_of_isOuter (h0 : S.height (T.timeMap x, default) = 0)
    {m : Fin (r + 2 + j)} (hm : IsOuter T x m) :
    ∃ c < m, fibreDeriv S.height (T.timeMap x, default)
      (fibreDeriv T.timeMap x (Pi.single c 1)) ≠ 0 := by
  classical
  set y := T.timeMap x
  let s := (Finset.univ : Finset (Fin (r + 2 + j))).filter (IsOuter T x)
  have hs : s.Nonempty := ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩⟩
  let m₀ := s.min' hs
  obtain ⟨hm₀, hout⟩ := (Finset.mem_filter.1 (s.min'_mem hs)).2
  have hle : m₀ ≤ m := s.min'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)
  let q : ℝ := if y m₀ ≤ 1 / 3 then 1 / 8 else 7 / 8
  let y' : Fin (r + 2 + j) → ℝ := Function.update y m₀ q
  have hy : ∀ i, y i ∈ Ioo (0 : ℝ) 1 := fun i ↦ PlanarTurn.timeMap_mem_Ioo i
  have hq : q ∈ Ioo (0 : ℝ) 1 := by simp only [q]; split_ifs <;> norm_num
  have hy' : ∀ i, y' i ∈ Ioo (0 : ℝ) 1 := fun i ↦ by
    rcases eq_or_ne i m₀ with rfl | hne
    · simpa [y'] using hq
    · simpa [y', hne] using hy i
  have hsame : SameBand (1 / 3) (y m₀) (y' m₀) := by
    simp only [y', Function.update_self, q]
    split_ifs with h
    · exact Or.inl ⟨h, by norm_num⟩
    · exact Or.inr ⟨le_trans (by norm_num) (hout.resolve_left h), by norm_num⟩
  have hrel : StepRel (1 / 3) (j + 1) (j + 1) y y' :=
    ⟨fun i ↦ ⟨hy i, hy' i⟩, fun i ↦ by
      rcases eq_or_ne i m₀ with rfl | hne
      · exact Or.inr (Or.inr ⟨m₀, le_rfl, Nat.lt_succ_of_le hm₀, hsame⟩)
      · exact Or.inl (by simp [y', hne])⟩
  have hh : S.height (y', default) = 0 :=
    (hσ.height_eq _ _ (hrel.mono (by norm_num))).symm.trans h0
  obtain ⟨p, hp⟩ : ∃ p, y' m₀ ∈ Icc ((S.grid m₀).lo p default) ((S.grid m₀).hi p default) := by
    rw [hσ.grid_eq, ← fixedBands_quarter]
    refine exists_mem_band (hy' m₀) (Or.inr ?_)
    simp only [y', Function.update_self, q]
    split_ifs
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)
  obtain ⟨c, hc, hne⟩ := S.crosses _ (hσ.mem_box hy') hh m₀ p hp
  have hcj : (c : ℕ) < j := lt_of_lt_of_le hc hm₀
  have hmid : x.1 c ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
    by_contra h
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at h
    exact absurd (s.min'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, isOuter_of_lt hcj h⟩))
      (not_le.2 hc)
  refine ⟨c, hc.trans_le hle, ?_⟩
  rwa [fibreDeriv_timeMap_single_of_lt hcj hmid, hσ.fibreDeriv_eq hrel]

/-- A normal sheet turned, with its frame turned backwards. -/
def turned (hk₀ : k₀ (planarSnd j r) = 0) (T : PlanarTurn j r a.len) (J : IntervalGrid k a.len)
    (hT : T.IsTurnOn J) : Sheet k a.len :=
  S.timeChange J T.timeMap (toDefault a) (turnedFrame S T)
    (T.isSmoothAlongFibres_timeMap.mono (subset_univ _))
    (fun x _ ↦ hσ.mem_box fun i ↦ PlanarTurn.timeMap_mem_Ioo i)
    (by
      have hS : ∀ c i, ContinuousOn
          (fun x ↦ S.frame (Sheet.movedPoint T.timeMap (toDefault a) x) c i) J.box := fun c i ↦
        (continuous_apply_apply (ρ := fun _ _ ↦ ℝ) c i).comp_continuousOn
          (S.continuousOn_frame.comp (Sheet.continuousOn_movedPoint
            (T.isSmoothAlongFibres_timeMap.mono (subset_univ _)))
            fun x _ ↦ hσ.mem_box fun i ↦ PlanarTurn.timeMap_mem_Ioo i)
      refine continuousOn_pi.2 fun c ↦ continuousOn_pi.2 fun i ↦ ?_
      have hd : ∀ x ∈ J.box, T.det x ≠ 0 := fun x hx ↦ (hT.det_pos x hx).ne'
      show ContinuousOn (fun x ↦ ite _ _ _) J.box
      split_ifs
      · exact ((((Real.continuous_cos.comp T.continuous_angle).continuousOn).mul (hS c _)).sub
          (T.continuous_entrySnd.continuousOn.mul (hS c _))).div T.continuous_det.continuousOn hd
      · exact ((((Real.continuous_sin.comp T.continuous_angle).continuousOn).mul (hS c _)).add
          (T.continuous_entryFst.continuousOn.mul (hS c _))).div T.continuous_det.continuousOn hd
      · exact hS c i)
    (fun x hx ↦ by
      let e := T.turnEquiv x (hT.det_pos _ hx).ne'
      let P : (Fin (r + 2 + j) → ℝ) →ₗ[ℝ] Fin (r + 2 + j) → ℝ :=
        LinearMap.snd ℝ _ _ ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _
      refine ((S.frame_indep _ (hσ.mem_box fun i ↦ PlanarTurn.timeMap_mem_Ioo i)).map' P ?_ :)
      refine LinearMap.ker_eq_bot.2 fun v w h ↦ ?_
      have h' : e.symm (0, v) = e.symm (0, w) := Prod.ext rfl h
      exact congrArg Prod.snd (e.symm.injective h'))
    (fun x hx h0 c hc ↦ by
      refine lt_of_lt_of_eq
        (S.inward _ (hσ.mem_box fun i ↦ PlanarTurn.timeMap_mem_Ioo i) h0 c hc) ?_
      let e := T.turnEquiv x (hT.det_pos _ hx).ne'
      have h := hσ.fibreDeriv_turn hT hx (e.symm (0, S.frame (T.timeMap x, default) c))
      rw [e.apply_symm_apply] at h
      exact h)
    (fun x hx h0 i p hp ↦ by
      have outer : ∀ m, IsOuter T x m → m ≤ i → ∃ c < i, fibreDeriv S.height
          (T.timeMap x, default) (fibreDeriv T.timeMap x (Pi.single c 1)) ≠ 0 := fun m hm hmi ↦
        let ⟨c, hc, hne⟩ := hσ.exists_changes_of_isOuter h0 hm
        ⟨c, hc.trans_le hmi, hne⟩
      rcases lt_trichotomy (i : ℕ) j with hi | hi | hi
      · obtain ⟨m, hm, hm'⟩ := hT.lower _ hx i hi p hp
        exact outer m (isOuter_of_lt (lt_of_le_of_lt (Fin.le_def.1 hm) hi) hm') hm
      · obtain rfl : i = planarFst j r := Fin.ext hi
        obtain ⟨m, hm⟩ := exists_isOuter_of_not_isMiddle (hT.fst _ hx p hp)
        exact outer m hm (Fin.le_def.2 hm.1)
      by_cases hM : T.IsMiddle x
      swap
      · obtain ⟨m, hm⟩ := exists_isOuter_of_not_isMiddle hM
        exact outer m hm (Fin.le_def.2 (hm.1.trans hi.le))
      obtain ⟨p', hp'⟩ : ∃ p', T.timeMap x (planarSnd j r) ∈
          Icc ((S.grid (planarSnd j r)).lo p' default)
            ((S.grid (planarSnd j r)).hi p' default) := by
        rw [hσ.grid_eq, ← fixedBands_quarter]
        exact exists_mem_band (PlanarTurn.timeMap_mem_Ioo _) (Or.inl hk₀)
      obtain ⟨c, hc, hne⟩ := S.crosses _ (hσ.mem_box fun i ↦ PlanarTurn.timeMap_mem_Ioo i) h0
        _ p' hp'
      rcases (Nat.lt_succ_iff.1 (Fin.lt_def.1 hc)).lt_or_eq with hcj | hcj
      · refine ⟨c, Fin.lt_def.2 (hcj.trans hi), ?_⟩
        rwa [fibreDeriv_timeMap_single_of_lt hcj (hM.1 c hcj)]
      obtain rfl : c = planarFst j r := Fin.ext hcj
      have hfs : planarFst j r ≠ planarSnd j r := by simp [planarFst, planarSnd, Fin.ext_iff]
      have key : ∀ d, (d = planarFst j r ∨ d = planarSnd j r) →
          fibreDeriv T.timeMap x (Pi.single d 1) = (if d = planarFst j r then T.slopeFst x
            else T.slopeSnd x) • Pi.single (planarFst j r) 1 := by
        intro d hd
        funext e
        rw [PlanarTurn.fibreDeriv_timeMap_apply]
        rcases lt_trichotomy (e : ℕ) j with he | he | he
        · have h₁ : e ≠ planarFst j r := fun e' ↦ by simp [e', planarFst] at he
          have h₂ : e ≠ planarSnd j r := fun e' ↦ by simp [e', planarSnd] at he
          rw [if_pos he]
          rcases hd with rfl | rfl <;> simp [h₁, h₂]
        · obtain rfl : e = planarFst j r := Fin.ext he
          rw [if_neg (by simp [planarFst]), if_pos he]
          rcases hd with rfl | rfl <;> simp [hfs, hfs.symm]
        · rw [if_neg he.not_gt, if_neg he.ne']
          have h₁ : e ≠ planarFst j r := fun e' ↦ by simp [e', planarFst] at he
          simp [h₁]
      by_cases hs : T.slopeFst x = 0
      · refine ⟨planarSnd j r, Fin.lt_def.2 ?_, ?_⟩
        · have hne' : i ≠ planarSnd j r := fun e ↦ by
            subst e
            exact hT.snd _ hx p hp hM hs
          have := Fin.val_ne_iff.2 hne'
          show j + 1 < (i : ℕ)
          simp only [planarSnd] at this
          omega
        · rw [key _ (Or.inr rfl), map_smul, if_neg hfs.symm]
          refine smul_ne_zero ?_ hne
          intro hs'
          have := hT.det_pos _ hx
          rw [PlanarTurn.det_eq, hT.weight_eq_one _ hx hM, hs, hs'] at this
          simp at this
      · refine ⟨planarFst j r, Fin.lt_def.2 hi, ?_⟩
        rw [key _ (Or.inl rfl), map_smul, if_pos rfl]
        exact smul_ne_zero hs hne)

/-- The height of a turned sheet. -/
theorem height_turned (hk₀ : k₀ (planarSnd j r) = 0) (hT : T.IsTurnOn J) :
    (hσ.turned hk₀ T J hT).height x = S.height (T.timeMap x, default) := rfl

/-- Turns with indistinguishable changes of times and the same turn of vectors give the same. -/
theorem turned_congr (hk₀ : k₀ (planarSnd j r) = 0) {T' : PlanarTurn j r a.len}
    (hT : T.IsTurnOn J) (hT' : T'.IsTurnOn J)
    (hrel : ∀ x ∈ J.box, NormalRel (j + 1) (T.timeMap x) (T'.timeMap x))
    (hun : ∀ x ∈ J.box, ∀ v, T.unturn x v = T'.unturn x v) :
    (hσ.turned hk₀ T J hT).family = (hσ.turned hk₀ T' J hT').family := by
  refine Sheet.family_congr rfl (fun x hx ↦ hσ.height_eq _ _ ((hrel x hx).stepRel.mono
    (by norm_num))) fun x hx ↦ funext fun c ↦ ?_
  show (T.unturn x (0, _)).2 = (T'.unturn x (0, _)).2
  rw [hun x hx]
  exact congrArg (fun f ↦ (T'.unturn x (0, f c)).2) (hσ.frame_eq _ _ (hrel x hx))

/-- A normal sheet turned by a turn which it does not see is itself. -/
theorem turned_eq_self (hk₀ : k₀ (planarSnd j r) = 0)
    {T : PlanarTurn j r (⦋0⦌ : SimplexCategory).len} (hT : T.IsTurnOn (bandGrid k₀ 0))
    (hrel : ∀ x ∈ (bandGrid k₀ 0).box, NormalRel (j + 1) (T.timeMap x) x.1)
    (hun : ∀ x ∈ (bandGrid k₀ 0).box, ∀ v, T.unturn x v = v) :
    (hσ.turned hk₀ T (bandGrid k₀ 0) hT).family = S.family := by
  refine Sheet.family_congr hσ.grid_eq.symm (fun x hx ↦ ?_) fun x hx ↦ funext fun c ↦ ?_
  · show S.height (T.timeMap x, default) = S.height x
    rw [hσ.height_eq _ _ ((hrel x hx).stepRel.mono (by norm_num))]
    exact congrArg S.height (Prod.ext rfl (Subsingleton.elim _ _))
  · show (T.unturn x (0, _)).2 = S.frame x c
    rw [hun x hx]
    show S.frame (T.timeMap x, default) c = _
    rw [hσ.frame_eq _ _ (hrel x hx)]
    exact congrArg (fun y ↦ S.frame y c) (Prod.ext rfl (Subsingleton.elim _ _))

/-- Turning commutes with reading along maps. -/
theorem turned_reindex (hk₀ : k₀ (planarSnd j r) = 0) {T : PlanarTurn j r b.len}
    {J : IntervalGrid k b.len} (hT : T.IsTurnOn J)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (u : a ⟶ b) :
    (hσ.turned hk₀ (T.comap u) (J.reindex g u) (hT.comap g u)).family =
      (hσ.turned hk₀ T J hT).family.reindex some g u :=
  Eq.trans (Sheet.family_congr rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl)
    ((hσ.turned hk₀ T J hT).family_reindex g u)

end IsNormalSheet

end HigherFusion.Sheets
