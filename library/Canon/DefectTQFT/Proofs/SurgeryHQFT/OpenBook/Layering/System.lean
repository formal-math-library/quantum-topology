/-
The system of tetrahedra of a layering.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Basic

/-!
# The system of a layering

The tetrahedra of a layering cover the open book, and the faces next to one triangle of a stage
are glued: they form a system without free faces.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.partner`: the glued face.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.system`: the system.
-/

open Set Function Filter Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

namespace Layering

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {U : Set Y} {μ : Y → Y}
  (L : Layering Y U μ) {f : C(Y × Icc (0 : ℝ) 1, M)} (hf : IsBookMap U μ f)

/-- The stage and the triangle of a face of a flip. -/
def stageOf (a : Fin L.flips × Fin 4) : ℕ × Fin L.size :=
  open scoped Classical in
  if h : ∃ b, a.2 = lowerFace (L.order a.1) b then (a.1, L.pair a.1 h.choose)
  else if h : ∃ b, a.2 = upperFace (L.order a.1) b then (a.1 + 1, L.pair a.1 h.choose)
  else (a.1, L.pair a.1 false)

theorem stageOf_lowerFace (k : Fin L.flips) (b : Bool) :
    L.stageOf (k, lowerFace (L.order k) b) = ((k : ℕ), L.pair k b) := by
  have h : ∃ b', lowerFace (L.order k) b = lowerFace (L.order k) b' := ⟨b, rfl⟩
  rw [stageOf, dif_pos h, ← lowerFace_injective _ h.choose_spec]

theorem stageOf_upperFace (k : Fin L.flips) (b : Bool) :
    L.stageOf (k, upperFace (L.order k) b) = ((k : ℕ) + 1, L.pair k b) := by
  have h : ∃ b', upperFace (L.order k) b = upperFace (L.order k) b' := ⟨b, rfl⟩
  have h' : ¬ ∃ b', upperFace (L.order k) b = lowerFace (L.order k) b' := fun ⟨b', e⟩ =>
    lowerFace_ne_upperFace _ _ _ e.symm
  rw [stageOf, dif_neg h', dif_pos h, ← upperFace_injective _ h.choose_spec]

theorem stageOf_le (a : Fin L.flips × Fin 4) : (L.stageOf a).1 ≤ L.flips := by
  rcases eq_lowerFace_or_eq_upperFace (L.order a.1) a.2 with ⟨b, e⟩ | ⟨b, e⟩
  · rw [show a = (a.1, lowerFace (L.order a.1) b) from Prod.ext rfl e, stageOf_lowerFace]
    exact a.1.isLt.le
  · rw [show a = (a.1, upperFace (L.order a.1) b) from Prod.ext rfl e, stageOf_upperFace]
    exact a.1.isLt

theorem atFace_stageOf (a : Fin L.flips × Fin 4) :
    L.AtFace (L.stageOf a).1 (L.stageOf a).2 a := by
  rcases eq_lowerFace_or_eq_upperFace (L.order a.1) a.2 with ⟨b, e⟩ | ⟨b, e⟩
  · rw [show a = (a.1, lowerFace (L.order a.1) b) from Prod.ext rfl e, stageOf_lowerFace]
    exact Or.inl (Or.inl ⟨b, rfl, rfl, le_rfl, fun l h h' => absurd h' (not_lt.2 h)⟩)
  · rw [show a = (a.1, upperFace (L.order a.1) b) from Prod.ext rfl e, stageOf_upperFace]
    exact Or.inl (Or.inr ⟨b, rfl, rfl, Nat.lt_succ_self _, fun l h h' =>
      absurd h (not_lt.2 (Nat.lt_succ_iff.1 h'))⟩)

/-- The point of the open book over a point of a triangle of a stage. -/
def stagePoint (f : C(Y × Icc (0 : ℝ) 1, M)) (k : ℕ) (i : Fin L.size)
    (q : stdSimplex ℝ (Fin 3)) : M :=
  f (L.tri k i q, L.stageHeight k (L.tri k i q))

include hf in
theorem cellMap_face (a : Fin L.flips × Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    L.cellMap hf a.1 (stdSimplex.map a.2.succAbove q) =
      L.stagePoint f (L.stageOf a).1 (L.stageOf a).2 q := by
  rcases eq_lowerFace_or_eq_upperFace (L.order a.1) a.2 with ⟨b, e⟩ | ⟨b, e⟩
  · rw [show a = (a.1, lowerFace (L.order a.1) b) from Prod.ext rfl e, stageOf_lowerFace]
    exact L.cellMap_lowerFace hf _ b q
  · rw [show a = (a.1, upperFace (L.order a.1) b) from Prod.ext rfl e, stageOf_upperFace]
    exact L.cellMap_upperFace hf _ b q

theorem stagePoint_eq_of_keeps (f : C(Y × Icc (0 : ℝ) 1, M)) {j k : ℕ} {i : Fin L.size}
    (hjk : j ≤ k) (hk : k ≤ L.flips) (hkeep : ∀ l : Fin L.flips, j ≤ l → (l : ℕ) < k → L.Keeps l i)
    {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) :
    L.stagePoint f j i q = L.stagePoint f k i q := by
  obtain ⟨e, -, eh⟩ := L.stable_of_keeps hjk hk hkeep
  refine congrArg f (Prod.ext (congrArg (fun g : C(stdSimplex ℝ (Fin 3), Y) => g q) e)
    (Subtype.ext ?_))
  rw [L.stageHeight_coe (hjk.trans hk), L.stageHeight_coe hk]
  exact eh q hq

include hf in
theorem stagePoint_closing (i : Fin L.size) {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) :
    L.stagePoint f L.flips i q = L.stagePoint f 0 (L.closing i) q := by
  have hU := L.tri_mem _ le_rfl i q hq
  exact (hf.eq_iff _ hU _ _ _).2 (Or.inr (Or.inl
    ⟨(L.stageHeight_coe le_rfl _).trans (L.height_flips _ hU),
      (L.stageHeight_coe (Nat.zero_le _) _).trans (L.height_zero _), L.tri_closing i q⟩))

include hf in
theorem stagePoint_atStage {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size} {a : Fin L.flips × Fin 4}
    (ha : L.AtStage k i a) {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) :
    L.cellMap hf a.1 (stdSimplex.map a.2.succAbove q) = L.stagePoint f k i q := by
  obtain ⟨j, l⟩ := a
  dsimp only [AtStage] at ha
  rcases ha with ⟨b, rfl, rfl, hkj, hkeep⟩ | ⟨b, rfl, rfl, hjk, hkeep⟩
  · rw [L.cellMap_face hf, stageOf_lowerFace]
    exact (L.stagePoint_eq_of_keeps f hkj j.isLt.le (fun l h h' => hkeep l h h') hq).symm
  · rw [L.cellMap_face hf, stageOf_upperFace]
    exact L.stagePoint_eq_of_keeps f hjk hk (fun l h h' => hkeep l (Fin.lt_def.2 (by omega)) h') hq

include hf in
theorem stagePoint_atFace {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size} {a : Fin L.flips × Fin 4}
    (ha : L.AtFace k i a) {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) :
    L.cellMap hf a.1 (stdSimplex.map a.2.succAbove q) = L.stagePoint f k i q := by
  rcases ha with ha | ⟨hkeep, ha⟩ | ⟨hkeep, ha⟩
  · exact L.stagePoint_atStage hf hk ha hq
  · rw [L.stagePoint_atStage hf (Nat.zero_le _) ha hq, ← L.stagePoint_closing hf i hq,
      L.stagePoint_eq_of_keeps f hk le_rfl (fun l h _ => hkeep l h) hq]
  · rw [L.stagePoint_atStage hf le_rfl ha hq, L.stagePoint_closing hf _ hq,
      L.closing.apply_symm_apply,
      L.stagePoint_eq_of_keeps f (Nat.zero_le k) hk (fun l _ h => hkeep l h) hq]

theorem rising_atFace {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size} {a : Fin L.flips × Fin 4}
    (ha : L.AtFace k i a) : L.rising (L.stageOf a).1 (L.stageOf a).2 = L.rising k i := by
  have stage : ∀ {k : ℕ} {i : Fin L.size}, k ≤ L.flips → L.AtStage k i a →
      L.rising (L.stageOf a).1 (L.stageOf a).2 = L.rising k i := by
    obtain ⟨j, l⟩ := a
    intro k i hk hs
    dsimp only [AtStage] at hs
    rcases hs with ⟨b, rfl, rfl, hkj, hkeep⟩ | ⟨b, rfl, rfl, hjk, hkeep⟩
    · rw [stageOf_lowerFace]
      exact (L.stable_of_keeps hkj j.isLt.le fun l h h' => hkeep l h h').2.1.symm
    · rw [stageOf_upperFace]
      exact (L.stable_of_keeps hjk hk fun l h h' => hkeep l (Fin.lt_def.2 (by omega)) h').2.1
  rcases ha with ha | ⟨hkeep, ha⟩ | ⟨hkeep, ha⟩
  · exact stage hk ha
  · rw [stage (Nat.zero_le _) ha, L.rising_closing,
      (L.stable_of_keeps hk le_rfl fun l h _ => hkeep l h).2.1]
  · rw [stage le_rfl ha, ← L.rising_closing, L.closing.apply_symm_apply,
      (L.stable_of_keeps (Nat.zero_le k) hk fun l _ h => hkeep l h).2.1]

theorem exists_pos_simplex : ∃ c : stdSimplex ℝ (Fin 3), ∀ l, 0 < c l :=
  ⟨⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩, fun _ => one_div_pos.2 three_pos⟩

theorem dense_pos_simplex : Dense {q : stdSimplex ℝ (Fin 3) | ∀ l, 0 < q l} := by
  intro q
  obtain ⟨c, hc⟩ := exists_pos_simplex
  let u : ℕ → ℝ := fun n => 1 / (n + 1)
  have hu : ∀ n, u n ∈ Ioc (0 : ℝ) 1 := fun n => ⟨by positivity,
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  let z : ℕ → stdSimplex ℝ (Fin 3) := fun n => ⟨u n • c.1 + (1 - u n) • q.1,
    convex_stdSimplex ℝ (Fin 3) c.2 q.2 (hu n).1.le (sub_nonneg.2 (hu n).2) (by ring)⟩
  refine mem_closure_of_tendsto (f := z) (b := atTop) ?_ (Eventually.of_forall fun n l => ?_)
  · have h0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_subtype_rng.2 ?_
    simpa using (h0.smul_const c.1).add ((h0.const_sub 1).smul_const q.1)
  · show 0 < u n * c.1 l + (1 - u n) * q.1 l
    exact add_pos_of_pos_of_nonneg (mul_pos (hu n).1 (hc l))
      (mul_nonneg (sub_nonneg.2 (hu n).2) (q.2.1 l))

/-- Some flip changes every triangle. -/
theorem exists_not_keeps (i : Fin L.size) : ∃ k : Fin L.flips, ¬ L.Keeps k i := by
  by_contra h
  simp only [not_exists, not_not] at h
  obtain ⟨c, hc⟩ := exists_pos_simplex
  obtain ⟨k, hk⟩ := L.exists_mem_quad (L.tri_mem 0 (Nat.zero_le _) i c hc)
  rw [(L.stable_of_keeps (Nat.zero_le k.val) k.isLt.le fun l _ _ => h l).1] at hk
  exact (L.mem_quad_iff k hc).1 hk (h k)

/-- Whether a face of a flip is a lower one. -/
def IsLower (a : Fin L.flips × Fin 4) : Prop :=
  ∃ b, a.2 = lowerFace (L.order a.1) b

theorem exists_lower (k : ℕ) (i : Fin L.size) :
    ∃ a, L.AtFace k i a ∧ L.IsLower a := by
  have first : ∀ (k : ℕ) (i : Fin L.size), (∃ l : Fin L.flips, k ≤ l ∧ ¬ L.Keeps l i) →
      ∃ a, L.AtStage k i a ∧ L.IsLower a := by
    classical
    intro k i ⟨l, hl⟩
    set s := Finset.univ.filter fun l : Fin L.flips => k ≤ l ∧ ¬ L.Keeps l i
    have hs : s.Nonempty := ⟨l, by simpa [s] using hl⟩
    have hm := Finset.min'_mem s hs
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨b, hb⟩ := not_forall_not.1 hm.2
    exact ⟨(s.min' hs, lowerFace (L.order (s.min' hs)) b), Or.inl ⟨b, rfl, hb, hm.1,
      fun l h h' => by
      by_contra hn
      exact (not_le.2 h') (Finset.min'_le s l (by simp [s, h, hn]))⟩, b, rfl⟩
  by_cases h : ∃ l : Fin L.flips, k ≤ l ∧ ¬ L.Keeps l i
  · obtain ⟨a, ha, hl⟩ := first k i h
    exact ⟨a, Or.inl ha, hl⟩
  · simp only [not_exists, not_and, not_not] at h
    obtain ⟨a, ha, hl⟩ := first 0 (L.closing i)
      ((L.exists_not_keeps _).imp fun l hl => ⟨Nat.zero_le _, hl⟩)
    exact ⟨a, Or.inr (Or.inl ⟨h, ha⟩), hl⟩

theorem exists_upper (k : ℕ) (i : Fin L.size) :
    ∃ a, L.AtFace k i a ∧ ¬ L.IsLower a := by
  have last : ∀ (k : ℕ) (i : Fin L.size), (∃ l : Fin L.flips, (l : ℕ) < k ∧ ¬ L.Keeps l i) →
      ∃ a, L.AtStage k i a ∧ ¬ L.IsLower a := by
    classical
    intro k i ⟨l, hl⟩
    set s := Finset.univ.filter fun l : Fin L.flips => (l : ℕ) < k ∧ ¬ L.Keeps l i
    have hs : s.Nonempty := ⟨l, by simpa [s] using hl⟩
    have hm := Finset.max'_mem s hs
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨b, hb⟩ := not_forall_not.1 hm.2
    exact ⟨(s.max' hs, upperFace (L.order (s.max' hs)) b), Or.inr ⟨b, rfl, hb, hm.1,
      fun l h h' => by
      by_contra hn
      exact (not_le.2 h) (Finset.le_max' s l (by simp [s, h', hn]))⟩,
      fun ⟨b', e⟩ => lowerFace_ne_upperFace _ _ _ e.symm⟩
  by_cases h : ∃ l : Fin L.flips, (l : ℕ) < k ∧ ¬ L.Keeps l i
  · obtain ⟨a, ha, hl⟩ := last k i h
    exact ⟨a, Or.inl ha, hl⟩
  · simp only [not_exists, not_and, not_not] at h
    obtain ⟨a, ha, hl⟩ := last L.flips (L.closing.symm i)
      ((L.exists_not_keeps _).imp fun l hl => ⟨l.isLt, hl⟩)
    exact ⟨a, Or.inr (Or.inr ⟨h, ha⟩), hl⟩

/-- **There is at most one face on each side.** -/
theorem atFace_unique {k : ℕ} {i : Fin L.size} {a a' : Fin L.flips × Fin 4}
    (ha : L.AtFace k i a) (ha' : L.AtFace k i a') (h : L.IsLower a ↔ L.IsLower a') : a = a' := by
  have low : ∀ {k : ℕ} {i : Fin L.size} {a : Fin L.flips × Fin 4}, L.AtStage k i a →
      L.IsLower a → k ≤ a.1 ∧ ¬ L.Keeps a.1 i ∧ ∃ b, a.2 = lowerFace (L.order a.1) b ∧
        L.pair a.1 b = i ∧ ∀ l : Fin L.flips, k ≤ l → l < a.1 → L.Keeps l i := by
    rintro k i a (⟨b, e, e', hk, hkeep⟩ | ⟨b, e, -⟩) ⟨b', hb'⟩
    · exact ⟨hk, fun h => h b e', b, e, e', hkeep⟩
    · exact absurd (e.symm.trans hb').symm (lowerFace_ne_upperFace _ _ _)
  have up : ∀ {k : ℕ} {i : Fin L.size} {a : Fin L.flips × Fin 4}, L.AtStage k i a →
      ¬ L.IsLower a → (a.1 : ℕ) < k ∧ ¬ L.Keeps a.1 i ∧ ∃ b, a.2 = upperFace (L.order a.1) b ∧
        L.pair a.1 b = i ∧ ∀ l : Fin L.flips, a.1 < l → (l : ℕ) < k → L.Keeps l i := by
    rintro k i a (⟨b, e, -⟩ | ⟨b, e, e', hk, hkeep⟩) hn
    · exact absurd ⟨b, e⟩ hn
    · exact ⟨hk, fun h => h b e', b, e, e', hkeep⟩
  have pair_eq : ∀ (j : Fin L.flips) (b b' : Bool), L.pair j b = L.pair j b' → b = b' := by
    intro j b b' e
    cases b <;> cases b'
    exacts [rfl, absurd e (L.pair_ne j), absurd e.symm (L.pair_ne j), rfl]
  by_cases hl : L.IsLower a
  · have hl' := h.1 hl
    have same : ∀ {k : ℕ} {i : Fin L.size}, L.AtStage k i a → L.AtStage k i a' → a = a' := by
      intro k i h₁ h₂
      obtain ⟨hk, hn, b, e, e', hkeep⟩ := low h₁ hl
      obtain ⟨hk', hn', b', f, f', hkeep'⟩ := low h₂ hl'
      rcases lt_trichotomy a.1 a'.1 with hlt | heq | hlt
      · exact absurd (hkeep' _ hk hlt) hn
      · refine Prod.ext heq ?_
        rw [e, f, heq, pair_eq a'.1 b b' (by rw [f', ← heq, e'])]
      · exact absurd (hkeep _ hk' hlt) hn'
    rcases ha with ha | ⟨hK, ha⟩ | ⟨-, ha⟩ <;> rcases ha' with ha' | ⟨hK', ha'⟩ | ⟨-, ha'⟩
    case inl.inl => exact same ha ha'
    case inr.inl.inr.inl => exact same ha ha'
    case inl.inr.inl => exact absurd (hK' _ (low ha hl).1) (low ha hl).2.1
    case inr.inl.inl => exact absurd (hK _ (low ha' hl').1) (low ha' hl').2.1
    all_goals
      first
      | exact absurd (low ha hl).1 (not_le.2 a.1.isLt)
      | exact absurd (low ha' hl').1 (not_le.2 a'.1.isLt)
  · have hl' := mt h.2 hl
    have same : ∀ {k : ℕ} {i : Fin L.size}, L.AtStage k i a → L.AtStage k i a' → a = a' := by
      intro k i h₁ h₂
      obtain ⟨hk, hn, b, e, e', hkeep⟩ := up h₁ hl
      obtain ⟨hk', hn', b', f, f', hkeep'⟩ := up h₂ hl'
      rcases lt_trichotomy a.1 a'.1 with hlt | heq | hlt
      · exact absurd (hkeep _ hlt hk') hn'
      · refine Prod.ext heq ?_
        rw [e, f, heq, pair_eq a'.1 b b' (by rw [f', ← heq, e'])]
      · exact absurd (hkeep' _ hlt hk) hn
    rcases ha with ha | ⟨-, ha⟩ | ⟨hK, ha⟩ <;> rcases ha' with ha' | ⟨-, ha'⟩ | ⟨hK', ha'⟩
    case inl.inl => exact same ha ha'
    case inr.inr.inr.inr => exact same ha ha'
    case inl.inr.inr => exact absurd (hK' _ (up ha hl).1) (up ha hl).2.1
    case inr.inr.inl => exact absurd (hK _ (up ha' hl').1) (up ha' hl').2.1
    all_goals
      first
      | exact absurd (up ha hl).1 (Nat.not_lt_zero _)
      | exact absurd (up ha' hl').1 (Nat.not_lt_zero _)

open scoped Classical in
/-- The face glued to a face of a flip. -/
def partner (a : Fin L.flips × Fin 4) : Fin L.flips × Fin 4 :=
  if h : ∃ b, b ≠ a ∧ L.AtFace (L.stageOf a).1 (L.stageOf a).2 b then h.choose else a

theorem partner_spec (a : Fin L.flips × Fin 4) :
    L.partner a ≠ a ∧ L.AtFace (L.stageOf a).1 (L.stageOf a).2 (L.partner a) ∧
      (L.IsLower (L.partner a) ↔ ¬ L.IsLower a) := by
  have h : ∃ b, b ≠ a ∧ L.AtFace (L.stageOf a).1 (L.stageOf a).2 b := by
    by_cases hl : L.IsLower a
    · obtain ⟨b, hb, hn⟩ := L.exists_upper (L.stageOf a).1 (L.stageOf a).2
      exact ⟨b, fun e => hn (e ▸ hl), hb⟩
    · obtain ⟨b, hb, hn⟩ := L.exists_lower (L.stageOf a).1 (L.stageOf a).2
      exact ⟨b, fun e => hl (e ▸ hn), hb⟩
  rw [partner, dif_pos h]
  refine ⟨h.choose_spec.1, h.choose_spec.2, ?_⟩
  have hne := fun e => h.choose_spec.1
    (L.atFace_unique h.choose_spec.2 (L.atFace_stageOf a) e)
  tauto

/-- A point with one zero coordinate at most is an open point of that face. -/
theorem exists_open_face {y : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) {j : Fin 4} (hj : y j = 0) :
    ∃ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) ∧ stdSimplex.map j.succAbove q = y := by
  obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq j y hj
  refine ⟨q, fun l => lt_of_le_of_ne (q.2.1 l) fun e => ?_, rfl⟩
  refine Fin.succAbove_ne j l (Finset.card_le_one.1 hy _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (stdSimplex.map_succAbove_apply j q l).trans e.symm⟩) _
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))

theorem face_eq_face {j j' : Fin 4} {q q' : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l)
    (h : stdSimplex.map j.succAbove q = stdSimplex.map j'.succAbove q') : j = j' ∧ q = q' := by
  obtain rfl : j = j' := by
    by_contra hne
    obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    have := stdSimplex.map_succAbove_apply j q m
    rw [hm, h, stdSimplex.map_succAbove_apply_self] at this
    exact (hq m).ne this
  refine ⟨rfl, stdSimplex.ext (funext fun l => ?_)⟩
  exact (stdSimplex.map_succAbove_apply j q l).symm.trans
    ((congrArg (fun z : stdSimplex ℝ (Fin 4) => z (j.succAbove l)) h).trans
      (stdSimplex.map_succAbove_apply j q' l))

include hf in
theorem partner_partner (a : Fin L.flips × Fin 4) : L.partner (L.partner a) = a := by
  obtain ⟨-, hb, hl⟩ := L.partner_spec a
  obtain ⟨-, hc, hl'⟩ := L.partner_spec (L.partner a)
  obtain ⟨q, hq⟩ := exists_pos_simplex
  set b := L.partner a
  have e : L.cellMap hf a.1 (stdSimplex.map a.2.succAbove q) =
      L.stagePoint f (L.stageOf b).1 (L.stageOf b).2 q := by
    rw [← L.cellMap_face hf b, L.cellMap_face hf a,
      L.stagePoint_atFace hf (L.stageOf_le a) hb hq]
  obtain ⟨a', ha', hj, hy⟩ := L.exists_atFace hf (L.stageOf_le b) (i := (L.stageOf b).2) hq e
  obtain rfl : a = a' := Prod.ext hj.symm (face_eq_face hq hy).1
  exact L.atFace_unique hc ha' (hl'.trans ((not_congr hl).trans not_not))

include hf in
theorem cellMap_partner [T2Space M] (a : Fin L.flips × Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    L.cellMap hf a.1 (stdSimplex.map a.2.succAbove q) =
      L.cellMap hf (L.partner a).1 (stdSimplex.map (L.partner a).2.succAbove q) := by
  have hd := dense_pos_simplex
  refine congrFun (Continuous.ext_on (f := fun q =>
      L.cellMap hf a.1 (stdSimplex.map a.2.succAbove q))
    (g := fun q => L.cellMap hf (L.partner a).1 (stdSimplex.map (L.partner a).2.succAbove q))
    hd ?_ ?_ fun q hq => ?_) q
  · exact (L.cellMap hf a.1).continuous.comp (stdSimplex.continuous_map _)
  · exact (L.cellMap hf _).continuous.comp (stdSimplex.continuous_map _)
  · simp only []
    rw [L.cellMap_face hf a, ← L.stagePoint_atFace hf (L.stageOf_le a) (L.partner_spec a).2.1 hq]

theorem outgoing_stageOf (a : Fin L.flips × Fin 4) :
    (L.positive a.1 == DualModel.isUpper a.2) = true ↔
      (L.IsLower a ↔ L.rising (L.stageOf a).1 (L.stageOf a).2 = false) := by
  rcases eq_lowerFace_or_eq_upperFace (L.order a.1) a.2 with ⟨b, e⟩ | ⟨b, e⟩
  · have hl : L.IsLower a := ⟨b, e⟩
    rw [show a = (a.1, lowerFace (L.order a.1) b) from Prod.ext rfl e] at hl ⊢
    rw [stageOf_lowerFace, L.rising_lower]
    simp [hl]
  · have hl : ¬ L.IsLower a := fun ⟨b', e'⟩ => lowerFace_ne_upperFace _ _ _ (e.symm.trans e').symm
    rw [show a = (a.1, upperFace (L.order a.1) b) from Prod.ext rfl e] at hl ⊢
    rw [stageOf_upperFace, L.rising_upper]
    simp [hl]

include hf in
theorem eq_of_level_cellMap {k j : Fin L.flips} {y y' : stdSimplex ℝ (Fin 4)}
    (hx : proj (L.order k) (L.ratios k) y ∈ innerSquare) (hl0 : 0 < level (L.order k) y)
    (hl1 : level (L.order k) y < 1) (h : L.cellMap hf k y = L.cellMap hf j y') :
    k = j ∧ y = y' := by
  set p := L.quad k (proj (L.order k) (L.ratios k) y) with hp
  have hU := L.quad_mem k _ hx
  have hlt := (L.height_lt_succ_iff k _ hU).2 ⟨_, hx, rfl⟩
  have ht0 : L.height k p < L.cellHeight k y := by
    show _ < _ + _ * _
    nlinarith
  have ht1 : (L.cellHeight k y : ℝ) < L.height (k + 1) p := by
    show _ + _ * _ < _
    nlinarith
  rcases (hf.eq_iff p hU _ _ _).1 h with ⟨e₁, e₂⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩
  · have e₂' : (L.cellHeight k y : ℝ) = L.height j p +
        level (L.order j) y' * (L.height (j + 1) p - L.height j p) := by
      rw [e₂, e₁]
      rfl
    have hl := level_mem (L.order j) y'
    have hm : L.height j p ≤ L.height (j + 1) p := L.height_le_succ j p
    obtain rfl : k = j := by
      rcases lt_trichotomy k j with hkj | hkj | hkj
      · have := L.height_mono (show k.val + 1 ≤ j from hkj) j.isLt.le p
        nlinarith [mul_nonneg hl.1 (sub_nonneg.2 hm)]
      · exact hkj
      · have := L.height_mono (show j.val + 1 ≤ k from hkj) k.isLt.le p
        nlinarith [mul_nonneg (sub_nonneg.2 hl.2) (sub_nonneg.2 hm)]
    have e := L.quad_eq k _ _ hx e₁
    refine ⟨rfl, eq_of_proj_eq _ _ _ e hx ?_⟩
    refine mul_right_cancel₀ (sub_ne_zero.2 hlt.ne') ?_
    have e₃ : (L.cellHeight k y : ℝ) =
        L.height k p + level (L.order k) y * (L.height (k + 1) p - L.height k p) := rfl
    linarith
  · have := (L.height_mem (show k.val + 1 ≤ L.flips from k.isLt) p).2
    linarith
  · have := (L.height_mem k.isLt.le p).1
    linarith

include hf in
theorem eq_of_open_cellMap {k j : Fin L.flips} {y y' : stdSimplex ℝ (Fin 4)} (hy : ∀ i, y i ≠ 0)
    (h : L.cellMap hf k y = L.cellMap hf j y') : k = j ∧ y = y' := by
  have hscaled : ∀ i, 0 < scaled (L.order k) (L.ratios k) y i := fun i =>
    div_pos ((y.2.1 _).lt_of_ne' (hy _)) ((L.ratios k).pos i)
  have hlow := lt_min (hscaled 0) (hscaled 2)
  have hhigh := lt_min (hscaled 1) (hscaled 3)
  have hx : proj (L.order k) (L.ratios k) y ∈ innerSquare :=
    (proj_mem_innerSquare _ _ _).2 (add_pos hlow hhigh)
  exact L.eq_of_level_cellMap hf hx
    ((level_mem _ _).1.lt_of_ne' fun e => hlow.ne' ((level_eq_zero_iff _ _ _ hx).1 e))
    ((level_mem _ _).2.lt_of_ne fun e => hhigh.ne' ((level_eq_one_iff _ _ _ hx).1 e)) h

include hf in
theorem cellMap_injective (k j : Fin L.flips) (y y' : stdSimplex ℝ (Fin 4))
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1)
    (h : L.cellMap hf k y = L.cellMap hf j y') :
    (k = j ∧ y = y') ∨ ∃ l l', some (L.partner (k, l)) = some (j, l') ∧ y l = 0 ∧ y' l' = 0 ∧
      ∀ i, y (l.succAbove i) = y' (l'.succAbove i) := by
  by_cases h0 : ∀ i, y i ≠ 0
  · exact Or.inl (L.eq_of_open_cellMap hf h0 h)
  simp only [ne_eq, not_forall, not_not] at h0
  obtain ⟨l, hl⟩ := h0
  obtain ⟨q, hq, rfl⟩ := exists_open_face hy hl
  rw [L.cellMap_face hf (k, l)] at h
  obtain ⟨a, ha, rfl, rfl⟩ := L.exists_atFace hf (L.stageOf_le (k, l)) hq h.symm
  obtain ⟨-, hb, hb'⟩ := L.partner_spec (k, l)
  by_cases hlow : L.IsLower a ↔ L.IsLower (k, l)
  · obtain rfl := L.atFace_unique ha (L.atFace_stageOf _) hlow
    exact Or.inl ⟨rfl, rfl⟩
  · obtain rfl := L.atFace_unique ha hb (by tauto)
    exact Or.inr ⟨l, _, rfl, hl, stdSimplex.map_succAbove_apply_self _ q, fun i =>
      (stdSimplex.map_succAbove_apply l q i).trans (stdSimplex.map_succAbove_apply _ q i).symm⟩

include hf in
/-- **The tetrahedra cover the open book.** -/
theorem exists_cellMap_eq [T2Space M] (m : M) : ∃ k y, L.cellMap hf k y = m := by
  obtain ⟨⟨p, t⟩, rfl⟩ := hf.surjective m
  set Z := ⋃ k, range (L.cellMap hf k)
  suffices h : f (p, t) ∈ Z by simpa [Z] using h
  have hZ : IsClosed (f ⁻¹' Z) :=
    (isClosed_iUnion_of_finite fun k => (isCompact_range (L.cellMap hf k).continuous).isClosed
      ).preimage f.continuous
  refine hZ.closure_subset_iff.2 (fun x (hx : x ∈ U ×ˢ (univ : Set (Icc (0 : ℝ) 1))) => ?_)
    ((hf.dense.prod dense_univ) (p, t))
  obtain ⟨p', t'⟩ := x
  have hp : p' ∈ U := hx.1
  have key : ∃ k : Fin L.flips, L.height k p' ≤ t' ∧ (t' : ℝ) ≤ L.height (k + 1) p' ∧
      L.height k p' < L.height (k + 1) p' := by
    classical
    have hne : ∃ k, (t' : ℝ) ≤ L.height k p' ∧ 0 < L.height k p' :=
      ⟨L.flips, by rw [L.height_flips _ hp]; exact ⟨t'.2.2, one_pos⟩⟩
    have hm := Nat.find_spec hne
    have hle : Nat.find hne ≤ L.flips :=
      Nat.find_min' hne (by rw [L.height_flips _ hp]; exact ⟨t'.2.2, one_pos⟩)
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hne = k + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by
      have := hm.2
      rw [e, L.height_zero] at this
      exact lt_irrefl _ this
    have hlt := Nat.find_min hne (show k < Nat.find hne by omega)
    rw [hk] at hm
    refine ⟨⟨k, by omega⟩, ?_, hm.1, ?_⟩ <;>
      rcases le_or_gt (t' : ℝ) (L.height k p') with h | h
    · have h0 : L.height k p' ≤ 0 := not_lt.1 fun h' => hlt ⟨h, h'⟩
      exact h0.trans t'.2.1
    · exact h.le
    · exact (not_lt.1 fun h' => hlt ⟨h, h'⟩).trans_lt hm.2
    · exact h.trans_le hm.1
  obtain ⟨k, h1, h2, h3⟩ := key
  obtain ⟨x, hx', rfl⟩ := (L.height_lt_succ_iff k _ hp).1 h3
  set p' := L.quad k x
  obtain ⟨y, rfl, hl⟩ := exists_level_eq (L.order k) (L.ratios k) hx'
    (s := ((t' : ℝ) - L.height k p') / (L.height (k + 1) p' - L.height k p'))
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  refine mem_iUnion.2 ⟨k, y, congrArg f (Prod.ext rfl (Subtype.ext ?_))⟩
  show L.height k p' + level _ y * _ = (t' : ℝ)
  rw [hl, div_mul_cancel₀ _ (by linarith), add_sub_cancel]

/-- **The system of a layering.** -/
def system [T2Space M] : TetraSystem M ∅ where
  card := L.flips
  cell := L.cellMap hf
  positive := L.positive
  mate a := some (L.partner a)
  mate_symm a b h := by
    obtain rfl := Option.some.inj h
    rw [L.partner_partner hf]
  mate_ne a h := (L.partner_spec a).1 (Option.some.inj h)
  cell_face a b h q := by
    obtain rfl := Option.some.inj h
    exact L.cellMap_partner hf a q
  direction a b h := by
    obtain rfl := Option.some.inj h
    have ha := L.outgoing_stageOf a
    have hb := L.outgoing_stageOf (L.partner a)
    obtain ⟨-, hat, hl⟩ := L.partner_spec a
    rw [L.rising_atFace (L.stageOf_le a) hat, hl] at hb
    cases hr : L.rising (L.stageOf a).1 (L.stageOf a).2 <;> simp only [hr] at ha hb <;>
      cases hA : (L.positive a.1 == DualModel.isUpper a.2) <;>
      cases hB : (L.positive (L.partner a).1 == DualModel.isUpper (L.partner a).2) <;>
      simp_all
  cell_injective := L.cellMap_injective hf
  cell_surjective := L.exists_cellMap_eq hf
  mem_boundary t y _ := by simp

end Layering

end DefectTQFT.SurgeryHQFT.OpenBook

end
