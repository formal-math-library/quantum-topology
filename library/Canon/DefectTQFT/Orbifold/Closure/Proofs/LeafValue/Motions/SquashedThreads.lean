/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedVerticals

/-!
# The strands of a squashed region as threads

Off the band of its crossing the strand of a triangle is one thread on each side of the middle:
the end of the old leg with the stem towards the middle, the end of the fresh leg with the line
near the end away from it.  A slot is one thread.  In its band a triangle has the beginnings of
its two legs at the strand.

## Main results

* `FurtherProofs.Orbifold.SquashedPicture.exists_strandLine`: the strand of a triangle.
* `FurtherProofs.Orbifold.SquashedPicture.exists_slotLine`: the strand of a slot.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  {A B : Boundary C} {E : Diagram A B} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
  {coupon : RegionIndex g → Bool → Arrow C}

/-- Between two times in distance from the middle is between them. -/
theorem mem_uIcc_of_sheet {c : Bool} {p q z : ℝ}
    (h : sheetTime c z ∈ uIcc (sheetTime c p) (sheetTime c q)) : z ∈ uIcc p q := by
  cases c
  · simp only [sheetTime, outward, Bool.false_eq_true, if_false, mem_uIcc] at h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)
  · simp only [sheetTime, outward, if_true, mem_uIcc] at h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩)

/-- Two threads over neighbouring distances from the middle that meet are one. -/
theorem exists_glued_sheet {col : C × Bool} {δ₁ δ₂ : ℝ → ℝ × ℝ × ℝ} (c : Bool) {a b e : ℝ}
    (hab : a < b) (hbe : b < e)
    (h₁ : ShowsThread E.figure col δ₁ {z | sheetTime c z ∈ Icc a b})
    (h₂ : ShowsThread E.figure col δ₂ {z | sheetTime c z ∈ Icc b e})
    (hm : δ₁ (1 / 2 + outward c * b) = δ₂ (1 / 2 + outward c * b))
    (hf : IsFree E (δ₁ (1 / 2 + outward c * b))) :
    ∃ δ, ShowsThread E.figure col δ {z | sheetTime c z ∈ Icc a e} ∧
      EqOn δ δ₁ {z | sheetTime c z ∈ Icc a b} ∧ EqOn δ δ₂ {z | sheetTime c z ∈ Icc b e} := by
  have hset : ∀ p q : ℝ, {z | sheetTime c z ∈ Icc p q} =
      if c then Icc (1 / 2 + p) (1 / 2 + q) else Icc (1 / 2 - q) (1 / 2 - p) := fun p q => by
    ext z
    cases c <;> simp [sheetTime, outward] <;> constructor <;> rintro ⟨h, h'⟩ <;>
      constructor <;> linarith
  simp only [hset] at h₁ h₂ ⊢
  cases c
  · simp only [Bool.false_eq_true, if_false, outward, neg_one_mul, ← sub_eq_add_neg] at *
    obtain ⟨δ, h, e₂, e₁⟩ := exists_glued (by linarith) (by linarith) h₂ h₁ hm.symm (hm ▸ hf)
    exact ⟨δ, h, e₁, e₂⟩
  · simp only [if_true, outward, one_mul] at *
    exact exists_glued (by linarith) (by linarith) h₁ h₂ hm hf

namespace SquashedPicture

variable (P : SquashedPicture E.figure T sl R N coupon)

/-- The cut of the lower layer is the nearer one. -/
theorem cutTime_zero_le (i : Fin 2) : P.cutTime 0 ≤ P.cutTime i := by
  fin_cases i
  · exact le_rfl
  · exact (((P.times 0).1.trans (P.times 0).2.1).trans P.high_lt).le

/-- **The lines near the ends are in ribbons with two ends.** -/
theorem endLine_free (s : RegionStrand g) (c : Bool) {z : ℝ}
    (hz : sheetTime c z ∈ Ico P.fin (1 / 2)) : IsFree E (P.endLine s c z) := by
  intro r v hv e
  refine annular_eq_false_of_low fun ε hε => ?_
  obtain ⟨e', he', he''⟩ : ∃ e', max (sheetTime c z) (1 / 2 - ε) < e' ∧ e' < 1 / 2 :=
    exists_between (max_lt hz.2 (by linarith))
  obtain ⟨he₁, he₂⟩ := max_lt_iff.1 he'
  set z' := 1 / 2 + outward c * e' with hz'
  have hsub : Icc (min z z') (max z z') ⊆ {w | sheetTime c w ∈ Ico P.fin (1 / 2)} := fun w hw => by
    have h1 := hz.1; have h2 := hz.2
    cases c <;> simp [sheetTime, outward, hz'] at hw h1 h2 he₁ ⊢ <;>
      constructor <;> rcases hw with ⟨hw₁ | hw₁, hw₂ | hw₂⟩ <;> linarith
  obtain ⟨Q, -, hQ⟩ := exists_pathRibbon min_le_max ((P.end_shows s c).1.mono hsub)
  obtain ⟨v', hv', ev'⟩ := hQ z ⟨min_le_left _ _, le_max_left _ _⟩
  obtain rfl : r = Q := (E.strand_injective r Q v v' hv hv' (e.trans ev'.symm)).1
  obtain ⟨w, hw, ew⟩ := hQ z' ⟨min_le_right _ _, le_max_right _ _⟩
  refine ⟨w, hw, ?_⟩
  rw [ew, (P.end_shows s c).2 z' (hsub ⟨min_le_right _ _, le_max_right _ _⟩), hz']
  cases c <;> simp only [outward, Bool.false_eq_true, if_false, if_true]
  · left; linarith
  · right; linarith

/-- **A thread up to the described end goes on as the line near the end.** -/
theorem exists_outer (s : RegionStrand g) (c : Bool) {e₀ : ℝ} (he : e₀ < P.fin)
    {δ₀ : ℝ → ℝ × ℝ × ℝ}
    (h : ShowsThread E.figure (regionFactor T sl s) δ₀ {z | sheetTime c z ∈ Icc e₀ P.fin})
    (hm : δ₀ (1 / 2 + outward c * P.fin) = P.endLine s c (1 / 2 + outward c * P.fin)) :
    ∃ δ, ShowsThread E.figure (regionFactor T sl s) δ {z | sheetTime c z ∈ Ico e₀ (1 / 2)} ∧
      EqOn δ δ₀ {z | sheetTime c z ∈ Icc e₀ P.fin} ∧
      EqOn δ (P.endLine s c) {z | sheetTime c z ∈ Ico P.fin (1 / 2)} := by
  have hfin := P.fin_lt
  set e₁ := (P.fin + 1 / 2) / 2 with he₁
  set e₂ := (P.fin + e₁) / 2 with he₂
  have h12 : P.fin < e₂ ∧ e₂ < e₁ ∧ e₁ < 1 / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [he₁, he₂] <;> linarith
  have hsub : {z | sheetTime c z ∈ Icc P.fin e₁} ⊆ {z | sheetTime c z ∈ Ico P.fin (1 / 2)} :=
    fun z hz => ⟨hz.1, hz.2.trans_lt h12.2.2⟩
  obtain ⟨δ₁, hδ₁, h₀, hE⟩ := exists_glued_sheet c he (h12.1.trans h12.2.1) h
    ⟨(P.end_shows s c).1.mono hsub, fun z hz => (P.end_shows s c).2 z (hsub hz)⟩ hm
    (hm ▸ P.endLine_free s c (by rw [sheetTime_half_add]; exact ⟨le_rfl, hfin⟩))
  have hcont : Continuous fun z => sheetTime c z := by unfold sheetTime; fun_prop
  refine ⟨fun z => if sheetTime c z < e₂ then δ₁ z else P.endLine s c z,
    ShowsThread.of_local fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rcases lt_or_ge (sheetTime c z) e₂ with hlt | hge
    · refine ⟨δ₁, _, ?_, hδ₁, ?_⟩
      · exact ⟨hz.1, (hlt.trans h12.2.1).le⟩
      filter_upwards [(isOpen_Iio.preimage hcont).mem_nhds hlt] with w hw
      exact if_pos hw
    · refine ⟨P.endLine s c, _, ?_, P.end_shows s c, ?_⟩
      · exact ⟨h12.1.le.trans hge, hz.2⟩
      filter_upwards [(isOpen_Ioi.preimage hcont).mem_nhds (h12.1.trans_le hge)] with w hw
      split_ifs with hw'
      · exact hE ⟨le_of_lt hw, (hw'.trans h12.2.1).le⟩
      · rfl
  · simp only [if_pos (hz.2.trans_lt h12.1), h₀ hz]
  · simp only
    split_ifs with hz'
    · exact hE ⟨hz.1, (hz'.trans h12.2.1).le⟩
    · rfl

/-- **The strand of a slot.** -/
theorem exists_slotLine (k : Fin g) (c : Bool) :
    ∃ δ, ShowsThread E.figure (regionFactor T sl (.inr k)) δ
        {z | sheetTime c z ∈ Ico (P.cutTime 0) (1 / 2)} ∧
      (∀ z, sheetTime c z ∈ Ico (P.cutTime 0) (1 / 2) → |(δ z).2.1 - rayPlace (.inr k)| < P.gap) ∧
      EqOn δ (P.slot k) {z | sheetTime c z ∈ Icc (P.cutTime 0) P.fin} ∧
      EqOn δ (P.endLine (.inr k) c) {z | sheetTime c z ∈ Ico P.fin (1 / 2)} := by
  have hlt : P.cutTime 0 < P.fin := by linarith [(P.times 0).1, (P.times 0).2.1, (P.times 0).2.2]
  have hsub : {z | sheetTime c z ∈ Icc (P.cutTime 0) P.fin} ⊆
      Icc (1 / 2 - P.fin) (1 / 2 + P.fin) :=
    fun z hz => P.window_of_sheet ((P.lev_pos.trans P.lev_lt).le.trans hz.1) hz.2
  obtain ⟨δ, hδ, h₀, hE⟩ := P.exists_outer (.inr k) c hlt
    ⟨(P.slot_shows k).1.mono hsub, fun z hz => (P.slot_shows k).2 z (hsub hz)⟩
    (P.slot_join k c).symm
  refine ⟨δ, hδ, fun z hz => ?_, h₀, hE⟩
  rcases lt_or_ge (sheetTime c z) P.fin with h | h
  · rw [h₀ ⟨hz.1, h.le⟩, P.slot_eq]
    simpa using P.gap_pos
  · rw [hE ⟨h, hz.2⟩]
    exact P.end_place _ c z ⟨h, hz.2⟩

/-- **The two beginnings of the legs at the strand in the band of a triangle**, from the coupon to
the edges of the band. -/
structure IsBandLeg (c : Bool) (x : RegionIndex g) (m : ℕ) (up : Bool)
    (K : ℝ → ℝ × ℝ × ℝ) : Prop where
  shows : ShowsPath E.figure T (legCorner x c (strandLeg x up)).1 K (Icc 0 1)
  start : K 0 = P.leg x c (strandLeg x up) 0
  stop : sheetTime c (K 1).2.2 = P.levelSheet c (layerOf x) (if up then m + 1 else m)
  inside : ∀ u ∈ Ico (0 : ℝ) 1, P.levelSheet c (layerOf x) m < sheetTime c (K u).2.2 ∧
    sheetTime c (K u).2.2 < P.levelSheet c (layerOf x) (m + 1)
  place : ∀ u ∈ Icc (0 : ℝ) 1, |(K u).2.1 - rayPlace (.inl x)| < P.room
  off_box : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ a, (P.box x c a).2 ≠ (K u).2
  straight : cornerBent T sl c x (legCorner x c (strandLeg x up)) = false →
    ∀ u ∈ Icc (0 : ℝ) 1, 0 < outward (legCorner x c (strandLeg x up)).1 * (deriv K u).2.2
  bent : cornerBent T sl c x (legCorner x c (strandLeg x up)) = true → ∃ t₀ ∈ Ioo (0 : ℝ) 1,
    (∀ u ∈ Ico 0 t₀, 0 < outward (legCorner x c (strandLeg x up)).1 * (deriv K u).2.2) ∧
    (∀ u ∈ Ioc t₀ 1, outward (legCorner x c (strandLeg x up)).1 * (deriv K u).2.2 < 0) ∧
    iteratedDeriv 2 (fun u => (K u).2.2) t₀ ≠ 0 ∧
    ∀ u ∈ Ioc t₀ 1,
      (∀ u' ∈ Icc 0 t₀, (K u').2.2 = (K u).2.2 →
        outward (legCorner x c (strandLeg x up)).2 * (K u').2.1 <
          outward (legCorner x c (strandLeg x up)).2 * (K u).2.1) ∧
      ∀ t' ∈ Icc (0 : ℝ) 1,
        let j' := outLeg x !(legCorner x c (strandLeg x up)).2
        (P.leg x c j' t').2.1 ∈ Icc P.first P.last → (P.leg x c j' t').2.2 = (K u).2.2 →
          outward (legCorner x c (strandLeg x up)).2 * (P.leg x c j' t').2.1 <
            outward (legCorner x c (strandLeg x up)).2 * (K u).2.1
  order : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    (P.leg x c (outLeg x !up) t').2.1 ∈ Icc P.first P.last →
    P.room ≤ |(P.leg x c (outLeg x !up) t').2.1 - rayPlace (.inl x)| →
      0 < outward (!up) *
        (sheetTime c (P.leg x c (outLeg x !up) t').2.2 - sheetTime c (K u).2.2)
  fresh : up = true → ∀ u ∈ Icc (0 : ℝ) 1,
    ∃ t ∈ Icc (0 : ℝ) 1, K u = P.leg x c (strandLeg x up) t
  leg_or_below : ∀ u ∈ Icc (0 : ℝ) 1, (∃ t ∈ Icc (0 : ℝ) 1, K u = P.leg x c (strandLeg x up) t) ∨
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, j ≠ oldLeg x →
      |(P.leg x c j t).2.1 - rayPlace (.inl x)| ≤ P.room →
        sheetTime c (K u).2.2 < sheetTime c (P.leg x c j t).2.2

/-- The times of the strand of a triangle on a side, outside the band of its crossing. -/
def strandSpan (c : Bool) (i : Fin 2) (m : ℕ) : Set ℝ :=
  {z | sheetTime c z ∈ Ico (P.cutTime 0) (1 / 2) ∧
    sheetTime c z ∉ Ioo (P.levelSheet c i m) (P.levelSheet c i (m + 1))}

/-- **The strand of a triangle on a side**: a thread off the band and two paths in it, which take
up all of the legs at the strand, the stem and the line near the end. -/
theorem exists_strandLine (c : Bool) {x : RegionIndex g} (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) :
    ∃ (δ : ℝ → ℝ × ℝ × ℝ) (K : Bool → ℝ → ℝ × ℝ × ℝ),
      ShowsThread E.figure (regionFactor T sl (.inl x)) δ (P.strandSpan c (layerOf x) m) ∧
      (∀ z ∈ P.strandSpan c (layerOf x) m, |(δ z).2.1 - rayPlace (.inl x)| < P.gap ∧
        (sheetTime c z < P.fin →
          layerSide (layerOf x) * (1 / 2 - (δ z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10))) ∧
      (∀ up, P.IsBandLeg c x m up (K up) ∧ K up 1 = δ (K up 1).2.2) ∧
      (∀ z, sheetTime c z ∈ Ico P.fin (1 / 2) → δ z = P.endLine (.inl x) c z) ∧
      ∀ up, ∀ p : ℝ × ℝ × ℝ, P.cutTime 0 ≤ sheetTime c p.2.2 →
        ((∃ t ∈ Icc (0 : ℝ) 1, p = P.leg x c (strandLeg x up) t ∧
            p.2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin)) ∨
          up = false ∧ ∃ z, sheetTime c z ∈
            Icc P.lev (sheetTime c (P.leg x c (oldLeg x) 1).2.2) ∧ p = P.stem x c z) →
        (∃ u ∈ Icc (0 : ℝ) 1, p = K up u) ∨
          p.2.2 ∈ P.strandSpan c (layerOf x) m ∧ p = δ p.2.2 := by
  set i := layerOf x with hi
  have hcutm : P.cutTime 0 ≤ P.levelSheet c i m :=
    (P.cutTime_zero_le i).trans (P.levelSheet_mem c i m.2.le).1
  have hlev : P.lev < P.cutTime 0 := P.lev_lt
  have hlev₀ := P.lev_pos
  have hmm := P.levelSheet_lt c i m
  have hmf : P.levelSheet c i ((m : ℕ) + 1) < P.fin :=
    (P.levelSheet_mem c i (m := (m : ℕ) + 1) m.2).2.trans (P.times i).2.2
  have hfin := P.fin_lt
  choose γ t₀ hγ using P.exists_chain c m hm
  choose θ hθ hexit hband hbeyond using fun up => (hγ up).exists_exit
  -- the parts of the paths outside the band, as threads
  have outer : ∀ up, ∃ δ, ShowsThread E.figure (regionFactor T sl (.inl x)) δ
      {z | sheetTime c z ∈ uIcc (P.levelSheet c i (if up then (m : ℕ) + 1 else m))
        (if up then P.fin else P.lev)} ∧
      ∀ u ∈ Icc (θ up) 1, δ (γ up u).2.2 = γ up u := fun up => by
    have h01 : Icc (θ up) 1 ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc ((hγ up).turn_mem.1.trans (hθ up).1.le) le_rfl
    obtain ⟨hp, hv⟩ := (hγ up).shows.restrict (hθ up).2 h01
    have hrise : ∀ u ∈ Icc (0 : ℝ) 1,
        0 < outward (up == c) * (deriv (fun u => γ up (θ up + (1 - θ up) * u)) u).2.2 := by
      intro u hu
      obtain ⟨hu', hd⟩ := hv u hu
      rw [hd, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_left_comm, outward_beq]
      exact mul_pos (sub_pos.2 (hθ up).2)
        ((hγ up).after _ ⟨(hθ up).1.trans_le hu'.1, hu'.2⟩)
    have hfree : IsFree E (γ up (θ up + (1 - θ up) * 0)) := by
      refine ShowsPath.isFree zero_le_one (hγ up).shows (left_mem_Icc.2 zero_le_one) ?_
        (h01 (hv 0 (left_mem_Icc.2 zero_le_one)).1)
      rw [(hγ up).start]
      exact P.leg_free x c _
    obtain ⟨δ, hδ, heq, -⟩ := exists_thread_of_path hp hfree hrise
    refine ⟨δ, ?_, fun u hu => ?_⟩
    · have hcol : regionFactor T sl (.inl x) =
          (T, ((up == c) == (legCorner x c (strandLeg x up)).1)) := by
        rw [(vertical_corner T sl x c).2.2 _ (strandLeg_or x up)]
        have hd := strandLeg_dir T sl x c up
        simp only at hd
        revert hd
        generalize (legCorner x c (strandLeg x up)).1 = k
        by_cases hb : cornerBent T sl c x (legCorner x c (strandLeg x up)) = true <;>
          cases k <;> cases c <;> cases up <;> simp [hb, outward] <;> norm_num
      rw [hcol]
      suffices hsub : {z | sheetTime c z ∈ uIcc _ _} ⊆ _ from
        ⟨hδ.1.mono hsub, fun z hz => hδ.2 z (hsub hz)⟩
      intro z hz
      have h0 : sheetTime c (γ up (θ up + (1 - θ up) * 0)).2.2 =
          P.levelSheet c i (if up then (m : ℕ) + 1 else m) := by
        rw [mul_zero, add_zero]; exact hexit up
      have h1 : sheetTime c (γ up (θ up + (1 - θ up) * 1)).2.2 = if up then P.fin else P.lev := by
        rw [mul_one, add_sub_cancel]; exact (hγ up).stop
      simp only [mem_ofPred_eq, ← h0, ← h1] at hz
      exact mem_uIcc_of_sheet hz
    · have hne : 1 - θ up ≠ 0 := (sub_pos.2 (hθ up).2).ne'
      have := heq ((u - θ up) / (1 - θ up)) ⟨div_nonneg (by linarith [hu.1])
        (sub_pos.2 (hθ up).2).le, (div_le_one (sub_pos.2 (hθ up).2)).2 (by linarith [hu.2])⟩
      rwa [show θ up + (1 - θ up) * ((u - θ up) / (1 - θ up)) = u by field_simp; ring] at this
  choose δ₀ hδ₀ hδeq using outer
  have hin : ShowsThread E.figure (regionFactor T sl (.inl x)) (δ₀ false)
      {z | sheetTime c z ∈ Icc P.lev (P.levelSheet c i m)} := by
    have h := hδ₀ false
    simp only [Bool.false_eq_true, if_false, uIcc_of_ge (by linarith :
      P.lev ≤ P.levelSheet c i m)] at h
    exact h
  have hout : ShowsThread E.figure (regionFactor T sl (.inl x)) (δ₀ true)
      {z | sheetTime c z ∈ Icc (P.levelSheet c i ((m : ℕ) + 1)) P.fin} := by
    have h := hδ₀ true
    simp only [if_true, uIcc_of_le hmf.le] at h
    exact h
  obtain ⟨δ₁, hδ₁, heq₀, heqE⟩ := P.exists_outer (.inl x) c hmf hout (by
    have e : 1 / 2 + outward c * P.fin = (γ true 1).2.2 := height_eq_of_sheet (c := c) (by
      rw [sheetTime_half_add]; simpa using (hγ true).stop.symm)
    rw [e, hδeq true 1 ⟨(hθ true).2.le, le_rfl⟩, (hγ true).joins rfl])
  set mid := (P.levelSheet c i m + P.levelSheet c i ((m : ℕ) + 1)) / 2 with hmid
  set δ : ℝ → ℝ × ℝ × ℝ := fun z => if sheetTime c z < mid then δ₀ false z else δ₁ z with hδ
  have hcont : Continuous fun z => sheetTime c z := by unfold sheetTime; fun_prop
  have hlow : ∀ {z}, sheetTime c z ≤ P.levelSheet c i m → δ z = δ₀ false z := fun {z} hz => by
    simp only [hδ]
    rw [if_pos (by simp only [hmid]; linarith)]
  have hupp : ∀ {z}, P.levelSheet c i ((m : ℕ) + 1) ≤ sheetTime c z → δ z = δ₁ z := fun {z} hz => by
    simp only [hδ]
    rw [if_neg (not_lt.2 (by simp only [hmid]; linarith))]
  -- a thread point short of the described end is a point of a path
  have hback : ∀ z ∈ P.strandSpan c i m, sheetTime c z < P.fin →
      ∃ up, ∃ u ∈ Icc (θ up) 1, δ z = γ up u ∧ z = (γ up u).2.2 := fun z hz hzf => by
    obtain ⟨up, hside, hd⟩ : ∃ up, sheetTime c z ∈
        uIcc (sheetTime c (γ up (θ up)).2.2) (sheetTime c (γ up 1).2.2) ∧ δ z = δ₀ up z := by
      rcases le_or_gt (sheetTime c z) (P.levelSheet c i m) with h | h
      · refine ⟨false, ?_, hlow h⟩
        rw [hexit, (hγ false).stop]
        simp only [Bool.false_eq_true, if_false, ← hi]
        rw [uIcc_of_ge (by linarith)]
        exact ⟨hlev.le.trans hz.1.1, h⟩
      · have h' : P.levelSheet c i ((m : ℕ) + 1) ≤ sheetTime c z :=
          not_lt.1 fun hh => hz.2 ⟨h, hh⟩
        refine ⟨true, ?_, (hupp h').trans (heq₀ ⟨h', hzf.le⟩)⟩
        rw [hexit, (hγ true).stop]
        simp only [if_true, ← hi]
        rw [uIcc_of_le hmf.le]
        exact ⟨h', hzf.le⟩
    have hθ0 : 0 ≤ θ up := (hγ up).turn_mem.1.trans (hθ up).1.le
    have hc : ContinuousOn (fun u => sheetTime c (γ up u).2.2) (Icc (θ up) 1) :=
      hcont.comp_continuousOn fun u hu => (((hγ up).shows u ⟨hθ0.trans hu.1, hu.2⟩).1
        |>.continuousAt.continuousWithinAt).snd.snd
    obtain ⟨u, hu, eu⟩ := exists_mem_of_lift (hθ up).2.le hc hside
    refine ⟨up, u, hu, ?_, (height_eq_of_sheet eu).symm⟩
    rw [hd, ← height_eq_of_sheet eu]
    exact hδeq up u hu
  have hplace : ∀ up, ∀ u ∈ Icc (0 : ℝ) 1, |(γ up u).2.1 - rayPlace (.inl x)| < P.room := by
    intro up u hu
    rcases (hγ up).points u hu with ⟨t, ht, e⟩ | ⟨-, z, hz, e⟩
    · rw [e]; exact P.vertical_place x c _ (strandLeg_or x up) t ht
    · rw [e]; exact (P.stem_place x c z hz).1
  -- the paths in the band
  have hmem : ∀ up, ∀ u ∈ Icc (0 : ℝ) 1, θ up * u ∈ Icc 0 (θ up) ∧ θ up * u ∈ Icc (0 : ℝ) 1 := by
    intro up u hu
    have h0 : 0 ≤ θ up := (hγ up).turn_mem.1.trans (hθ up).1.le
    have h1 := (hθ up).2
    exact ⟨⟨mul_nonneg h0 hu.1, mul_le_of_le_one_right h0 hu.2⟩, mul_nonneg h0 hu.1,
      (mul_le_of_le_one_right h0 hu.2).trans h1.le⟩
  have hθpos : ∀ up, 0 < θ up := fun up => (hγ up).turn_mem.1.trans_lt (hθ up).1
  have hd : ∀ up, ∀ u ∈ Icc (0 : ℝ) 1,
      deriv (fun u => γ up (θ up * u)) u = θ up • deriv (γ up) (θ up * u) := fun up u hu => by
    have hd : HasDerivAt (fun u : ℝ => θ up * u) (θ up) u := by
      simpa using (hasDerivAt_id u).const_mul (θ up)
    exact ((((hγ up).shows _ (hmem up u hu).2).1.differentiableAt (by simp)).hasDerivAt.scomp u
      hd).deriv
  have scale : ∀ {up a u}, u ∈ Icc (0 : ℝ) 1 → 0 < a * (deriv (γ up) (θ up * u)).2.2 →
      0 < a * (deriv (fun u => γ up (θ up * u)) u).2.2 := fun {up a u} hu h => by
    rw [hd up u hu, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_left_comm]
    exact mul_pos (hθpos up) h
  have hleg : ∀ up, P.IsBandLeg c x m up (fun u => γ up (θ up * u)) := fun up => by
    have hne := (hθpos up).ne'
    have hcancel : θ up * (t₀ up / θ up) = t₀ up := mul_div_cancel₀ _ hne
    refine ⟨?_, by simp [(hγ up).start], by simp only [mul_one]; exact hexit up, fun u hu => ?_,
      fun u hu => hplace up _ (hmem up u hu).2,
      fun u hu => (hγ up).off_box _ ⟨mul_pos (hθpos up) hu.1,
        (hmem up u (Ioc_subset_Icc_self hu)).2.2⟩,
      fun hb u hu => scale hu ((hγ up).straight hb _ (hmem up u hu).2), fun hb => ?_,
      fun u hu => (hγ up).order _ (hmem up u hu).2,
      fun h u hu => ((hγ up).points _ (hmem up u hu).2).resolve_right
        fun h' => absurd (h.symm.trans h'.1) (by simp),
      fun u hu => ?_⟩
    · refine (hγ up).shows.comp (θ := fun u => θ up * u) fun u hu =>
        ⟨by fun_prop, (hmem up u hu).2, ?_⟩
      rw [outward_mul_self, one_mul, deriv_const_mul _ differentiableAt_fun_id, deriv_id'', mul_one]
      exact hθpos up
    · exact hband up _ ⟨(hmem up u (Ico_subset_Icc_self hu)).1.1,
        mul_lt_of_lt_one_right (hθpos up) hu.2⟩
    · obtain ⟨hpos, hit, hcl⟩ := (hγ up).bent hb
      refine ⟨t₀ up / θ up, ⟨div_pos hpos (hθpos up), (div_lt_one (hθpos up)).2 (hθ up).1⟩,
        fun u hu => ?_, fun u hu => ?_, ?_, fun u hu => ⟨fun u' hu' e => ?_, fun t' ht' => ?_⟩⟩
      · have hu' : θ up * u < t₀ up := by
          rw [← hcancel]
          exact mul_lt_mul_of_pos_left hu.2 (hθpos up)
        refine scale ⟨hu.1, hu.2.le.trans ((div_lt_one (hθpos up)).2 (hθ up).1).le⟩ ?_
        exact (hγ up).before _ ⟨mul_nonneg (hθpos up).le hu.1, hu'⟩
      · have hu₀ : u ∈ Icc (0 : ℝ) 1 := ⟨(div_pos hpos (hθpos up)).le.trans hu.1.le, hu.2⟩
        have hu' : t₀ up < θ up * u := by
          rw [← hcancel]
          exact mul_lt_mul_of_pos_left hu.1 (hθpos up)
        have := scale hu₀ ((hγ up).after _ ⟨hu', (hmem up u hu₀).2.2⟩)
        rw [strandLeg_dir T sl x c up, if_pos hb]
        linarith
      · have := iteratedDeriv_two_affine (fun u => (γ up u).2.2) 0 (θ up) (t₀ up / θ up)
        simp only [zero_add] at this
        rw [this, hcancel]
        exact mul_ne_zero (by positivity) hit
      · have hu₀ : u ∈ Icc (0 : ℝ) 1 := ⟨(div_pos hpos (hθpos up)).le.trans hu.1.le, hu.2⟩
        refine (hcl _ ⟨?_, (hmem up u hu₀).2.2⟩).1 _ ⟨mul_nonneg (hθpos up).le hu'.1, ?_⟩ e
        · rw [← hcancel]; exact mul_lt_mul_of_pos_left hu.1 (hθpos up)
        · rw [← hcancel]; exact mul_le_mul_of_nonneg_left hu'.2 (hθpos up).le
      · have hu₀ : u ∈ Icc (0 : ℝ) 1 := ⟨(div_pos hpos (hθpos up)).le.trans hu.1.le, hu.2⟩
        refine (hcl _ ⟨?_, (hmem up u hu₀).2.2⟩).2 t' ht'
        rw [← hcancel]; exact mul_lt_mul_of_pos_left hu.1 (hθpos up)
    · rcases (hγ up).points _ (hmem up u hu).2 with h | ⟨-, z, hz, e⟩
      · exact .inl h
      · refine .inr fun t ht j hj hroom => ?_
        rw [e, (P.stem_shows x c).2 z hz]
        exact hz.2.trans_lt (P.stem_inner x c j hj t ht hroom)
  refine ⟨δ, fun up u => γ up (θ up * u), ShowsThread.of_local fun z hz => ?_,
    fun z hz => ⟨?_, fun hzf => ?_⟩, fun up => ⟨hleg up, ?_⟩, fun z hz => ?_,
    fun up p hp hor => ?_⟩
  · rcases le_or_gt (sheetTime c z) (P.levelSheet c i m) with h | h
    · refine ⟨δ₀ false, _, ?_, hin, ?_⟩
      · exact ⟨hlev.le.trans hz.1.1, h⟩
      filter_upwards [(isOpen_Iio.preimage hcont).mem_nhds
        (show sheetTime c z < mid by simp only [hmid]; linarith)] with w hw
      exact if_pos hw
    · have h' : P.levelSheet c i ((m : ℕ) + 1) ≤ sheetTime c z :=
        not_lt.1 fun hh => hz.2 ⟨h, hh⟩
      refine ⟨δ₁, _, ?_, hδ₁, ?_⟩
      · exact ⟨h', hz.1.2⟩
      filter_upwards [(isOpen_Ioi.preimage hcont).mem_nhds
        (show mid < sheetTime c z by simp only [hmid]; linarith)] with w hw
      exact if_neg (not_lt.2 (le_of_lt hw))
  · rcases lt_or_ge (sheetTime c z) P.fin with h | h
    · obtain ⟨up, u, hu, e, -⟩ := hback z hz h
      rw [e]
      exact (hplace up u ⟨(hθpos up).le.trans hu.1, hu.2⟩).trans P.room_lt
    · rw [hupp (hmf.le.trans h), heqE ⟨h, hz.1.2⟩]
      exact P.end_place _ c z ⟨h, hz.1.2⟩
  · obtain ⟨up, u, hu, e, ez⟩ := hback z hz hzf
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨(hθpos up).le.trans hu.1, hu.2⟩
    rw [e]
    rcases (hγ up).points u hu' with ⟨t, ht, et⟩ | ⟨-, w, hw, ew⟩
    · rw [et]
      refine (P.leg_depth x c _ t ht).resolve_right fun h => hz.2 ?_
      have := P.band_of_between c m hm hi.symm
        (s := sheetTime c (P.leg x c (strandLeg x up) t).2.2)
        (.inl fun out t' ht' hr hf => by
          have := h.2 out t' ht' hr hf
          simp only [sheetTime]
          linarith)
      rw [← et, ← ez] at this
      exact this
    · rw [ew]
      exact (P.stem_place x c w hw).2
  · simp only [mul_one]
    have hs := hexit up
    cases up
    · rw [hlow (le_of_eq (by simpa using hs)), hδeq false _ ⟨le_rfl, (hθ false).2.le⟩]
    · simp only [if_true, ← hi] at hs
      rw [hupp hs.ge, heq₀ ⟨hs.ge, hs.le.trans hmf.le⟩, hδeq true _ ⟨le_rfl, (hθ true).2.le⟩]
  · rw [hupp (hmf.le.trans hz.1)]
    exact heqE hz
  · obtain ⟨v, hv, ev⟩ : ∃ v ∈ Icc (0 : ℝ) 1, p = γ up v := by
      rcases hor with ⟨t, ht, e, hw⟩ | ⟨hup, z, hz, e⟩
      · obtain ⟨v, hv, ev⟩ := (hγ up).covers.1 t ht (e ▸ hw)
        exact ⟨v, hv, e.trans ev.symm⟩
      · obtain ⟨v, hv, ev⟩ := (hγ up).covers.2 hup z hz
        exact ⟨v, hv, e.trans ev.symm⟩
    subst ev
    rcases le_or_gt v (θ up) with h | h
    · refine .inl ⟨v / θ up, ⟨div_nonneg hv.1 (hθpos up).le, (div_le_one (hθpos up)).2 h⟩, ?_⟩
      simp only
      rw [mul_div_cancel₀ _ (hθpos up).ne']
    · have hb := hbeyond up v ⟨h.le, hv.2⟩
      rw [hexit up] at hb
      have hle : sheetTime c (γ up v).2.2 ≤ P.fin ∧ (up = true → P.levelSheet c i ((m : ℕ) + 1) ≤
          sheetTime c (γ up v).2.2) ∧ (up = false →
            sheetTime c (γ up v).2.2 ≤ P.levelSheet c i m) := by
        cases up
        · simp [outward, ← hi] at hb ⊢
          exact ⟨by linarith, hb⟩
        · simp [outward, ← hi] at hb ⊢
          refine ⟨?_, hb⟩
          rcases hv.2.eq_or_lt with e | e
          · rw [e]; simpa using ((hγ true).stop).le
          · have := sheet_lt_of_rises (c := c) (γ := fun u => γ true (θ true + (1 - θ true) * u))
              (fun u hu => ?_) (u := (v - θ true) / (1 - θ true)) (u' := 1) ⟨?_, ?_⟩
              (right_mem_Icc.2 zero_le_one) ?_
            · have hne : 1 - θ true ≠ 0 := (sub_pos.2 (hθ true).2).ne'
              rw [show θ true + (1 - θ true) * ((v - θ true) / (1 - θ true)) = v by
                field_simp; ring, mul_one, add_sub_cancel, (hγ true).stop, if_pos rfl] at this
              exact this.le
            · obtain ⟨hu', hd'⟩ := ((hγ true).shows.restrict (hθ true).2
                (Icc_subset_Icc (hθpos true).le le_rfl)).2 u hu
              rw [hd', Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_left_comm]
              have ha := (hγ true).after _ ⟨(hθ true).1.trans_le hu'.1, hu'.2⟩
              simp only [outward, if_true, one_mul] at ha
              exact mul_pos (sub_pos.2 (hθ true).2) ha
            · exact div_nonneg (by linarith) (sub_pos.2 (hθ true).2).le
            · exact (div_le_one (sub_pos.2 (hθ true).2)).2 (by linarith [hv.2])
            · exact (div_lt_one (sub_pos.2 (hθ true).2)).2 (by linarith)
      refine .inr ⟨⟨⟨hp, hle.1.trans_lt hfin⟩, fun hh => ?_⟩, ?_⟩
      · cases up
        · linarith [hle.2.2 rfl, hh.1]
        · linarith [hle.2.1 rfl, hh.2]
      · cases up
        · rw [hlow (hle.2.2 rfl), hδeq false v ⟨h.le, hv.2⟩]
        · rw [hupp (hle.2.1 rfl), heq₀ ⟨hle.2.1 rfl, hle.1⟩, hδeq true v ⟨h.le, hv.2⟩]

end SquashedPicture

end FurtherProofs.Orbifold

end
