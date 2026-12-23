/-
The small colourings of a lollipop tree are its admissible colourings with small loops.
-/
import Canon.WRT.LollipopTree

/-!
# Small colourings by admissibility

At `p = 2 d + 1` a colouring of a graph is admissible when at each trivalent vertex the three
colours `i, j, k` have an even sum of at most `2 p - 4 = 4 d - 2` and satisfy the triangle
inequalities.  The small colourings of a lollipop tree are the admissible ones with colours at most
`d - 1` on the loops: at the vertex of a loop of colour `a` admissibility alone makes the colour of
the stick even and at most `2 a`.

## Main results

* `Checks.BandedGraph.mem_lollipopColourings_iff`: small colourings by admissibility;
* `Checks.BandedGraph.ncard_lollipopColourings`: there are as many as admissible colourings with
  even colours on the loops, which number the usual basis of the state space.
-/

open Set Function

namespace Checks.BandedGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- The three colours at a vertex are admissible at `p = 2 d + 1`. -/
def AdmissibleAt (d i j k : ℕ) : Prop :=
  Even (i + j + k) ∧ |(i : ℤ) - j| ≤ k ∧ k ≤ i + j ∧ ((i + j + k : ℕ) : ℤ) ≤ 4 * d - 2

/-- These are the admissible triples of the library: the colours are then at most `p - 2`. -/
theorem admissible_iff (d i j k : ℕ) :
    TuraevViro.Admissible (2 * d + 1) i j k ↔ AdmissibleAt d i j k := by
  rw [AdmissibleAt, abs_le, TuraevViro.Admissible]
  constructor
  · rintro ⟨-, -, -, h1, h2, h3, h4, h5⟩
    exact ⟨h4, ⟨by omega, by omega⟩, h1, by omega⟩
  · rintro ⟨h4, ⟨h1, h2⟩, h3, h5⟩
    exact ⟨by omega, by omega, by omega, h3, by omega, by omega, h4, by omega⟩

/-- At the vertex of a loop there is one more half-edge, its stick. -/
theorem exists_stick (he : ∀ e, G.ends e false = G.ends e true ↔ e ∈ range loop)
    (hv : ∀ v, (G.halfEdges v).card = 3 ∨ (G.halfEdges v).card = 1) (i : Fin g) :
    ∃ k : Fin nE × Bool, k.1 ≠ loop i ∧
      G.halfEdges (G.ends (loop i) false) = {(loop i, false), (loop i, true), k} := by
  classical
  set S := G.halfEdges (G.ends (loop i) false) with hS
  have hsub : ({(loop i, false), (loop i, true)} : Finset (Fin nE × Bool)) ⊆ S := by
    simp [hS, Skein.StripGraph.halfEdges, Finset.insert_subset_iff, ((he (loop i)).2 ⟨i, rfl⟩).symm]
  have h2 : ({(loop i, false), (loop i, true)} : Finset (Fin nE × Bool)).card = 2 := by simp
  have h3 : S.card = 3 := (hv _).resolve_right fun h1 => by
    have := Finset.card_le_card hsub
    rw [h2, h1] at this
    omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 (show (S \ {(loop i, false), (loop i, true)}).card = 1 by
    rw [Finset.card_sdiff_of_subset hsub, h2, h3])
  have hmem : k ∈ S \ {(loop i, false), (loop i, true)} := hk ▸ Finset.mem_singleton_self k
  refine ⟨k, fun h => ?_, ?_⟩
  · obtain ⟨e, b⟩ := k
    obtain rfl : e = loop i := h
    cases b <;> simp at hmem
  · rw [← Finset.union_sdiff_of_subset hsub, hk]
    ext x
    simp

/-- The colour of the stick. -/
theorem stickColour_eq {i : Fin g} {k : Fin nE × Bool} (hk : k.1 ≠ loop i)
    (h : G.halfEdges (G.ends (loop i) false) = {(loop i, false), (loop i, true), k})
    (σ : Fin nE → ℕ) : WRT.stickColour G loop σ i = σ k.1 := by
  classical
  rw [WRT.stickColour, h, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  simp [hk]

/-- **Small colourings by admissibility.**  The small colourings of a lollipop tree that extend
given colours of the points are the colourings, with these colours at the univalent vertices, that
are admissible at each trivalent vertex and have colours in `[0, d - 1]` on the loops. -/
theorem mem_lollipopColourings_iff (hG : WRT.IsLollipopShape G loop) {d : ℕ} (hd : 1 ≤ d)
    (point : Fin nV → ℕ) (σ : Fin nE → ℕ) :
    σ ∈ WRT.lollipopColourings G loop (2 * d + 1) point ↔
      (∀ v a b c, a ≠ b → b ≠ c → c ≠ a → G.halfEdges v = {a, b, c} →
        AdmissibleAt d (σ a.1) (σ b.1) (σ c.1)) ∧
      (∀ v a, G.halfEdges v = {a} → σ a.1 = point v) ∧ ∀ i, σ (loop i) ≤ d - 1 := by
  classical
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun v a b c hab hbc hca hv => (admissible_iff d _ _ _).1 ?_, fun v a hv => ?_,
      fun i => ?_⟩
    · exact h3 v (by rw [hv]; exact Finset.card_eq_three.2 ⟨a, b, c, hab, hca.symm, hbc, rfl⟩)
        a (by simp [hv]) b (by simp [hv]) c (by simp [hv]) hab hbc hca
    · exact h2 v (by rw [hv, Finset.card_singleton]) a (by simp [hv])
    · obtain ⟨c, -, -, h⟩ := h1 i
      omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => ?_, fun v hv a ha => ?_, fun v hv a ha b hb c hc hab hbc hca => ?_⟩
    · have hi := h3 i
      rcases hG.2.2.1 with ⟨rfl, rfl, rfl⟩ | ⟨-, hv⟩
      · have h0 : WRT.stickColour G loop σ i = 0 := Finset.sum_eq_zero fun h hh =>
          absurd (Subsingleton.elim h.1 (loop i)) (Finset.mem_filter.1 hh).2
        exact ⟨0, h0, Nat.zero_le _, by omega⟩
      · obtain ⟨k, hk, hS⟩ := exists_stick hG.2.1 hv i
        obtain ⟨he, -, hle, -⟩ := h1 _ _ _ k (by simp) (fun h => hk (h ▸ rfl))
          (fun h => hk (h ▸ rfl)) hS
        rw [stickColour_eq hk hS]
        simp only at he hle
        obtain ⟨r, hr⟩ := he
        exact ⟨r - σ (loop i), by omega, by omega, by omega⟩
    · obtain ⟨a', ha'⟩ := Finset.card_eq_one.1 hv
      rw [ha', Finset.mem_singleton] at ha
      exact ha ▸ h2 v a' ha'
    · refine (admissible_iff d _ _ _).2 (h1 v a b c hab hbc hca ?_)
      refine (Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, ha, hb, hc]) ?_).symm
      rw [hv, Finset.card_eq_three.2 ⟨a, b, c, hab, hca.symm, hbc, rfl⟩]

/-- The colours at a trivalent vertex are admissible, in terms of their sum. -/
theorem admissibleAt_iff_sum {d : ℕ} {S : Finset (Fin nE × Bool)} {a b c : Fin nE × Bool}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hS : S = {a, b, c}) (σ : Fin nE → ℕ) :
    AdmissibleAt d (σ a.1) (σ b.1) (σ c.1) ↔ Even (∑ h ∈ S, σ h.1) ∧
      (∀ h ∈ S, 2 * σ h.1 ≤ ∑ h ∈ S, σ h.1) ∧ ∑ h ∈ S, σ h.1 + 2 ≤ 4 * d := by
  classical
  have hs : ∑ h ∈ S, σ h.1 = σ a.1 + σ b.1 + σ c.1 := by
    rw [hS, Finset.sum_insert (by simp [hab, hca.symm]), Finset.sum_pair hbc, add_assoc]
  rw [hs, hS, AdmissibleAt, abs_le]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
    exact ⟨h1, ⟨by omega, by omega, by omega⟩, by omega⟩
  · rintro ⟨h1, ⟨h2, h3, h4⟩, h5⟩
    exact ⟨h1, ⟨by omega, by omega⟩, by omega, by omega⟩

/-- The colouring `σ'` arises from `σ` by replacing the colours `a` of some loops by
`p - 2 - a = 2 d - 1 - a`. -/
def IsLoopReflection (loop : Fin g → Fin nE) (d : ℕ) (σ σ' : Fin nE → ℕ) : Prop :=
  (∀ e ∉ range loop, σ' e = σ e) ∧
    ∀ i, σ' (loop i) = σ (loop i) ∨ σ' (loop i) + σ (loop i) + 1 = 2 * d

/-- Reflecting the colours of loops keeps the colours at every vertex admissible. -/
theorem IsLoopReflection.admissibleAt (he : ∀ e, G.ends e false = G.ends e true ↔ e ∈ range loop)
    (hv : ∀ v, (G.halfEdges v).card = 3 ∨ (G.halfEdges v).card = 1) {d : ℕ}
    {σ σ' : Fin nE → ℕ} (h : IsLoopReflection loop d σ σ') {v : Fin nV} {a b c : Fin nE × Bool}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hS : G.halfEdges v = {a, b, c})
    (hσ : AdmissibleAt d (σ a.1) (σ b.1) (σ c.1)) :
    AdmissibleAt d (σ' a.1) (σ' b.1) (σ' c.1) := by
  classical
  by_cases hloop : ∃ i, G.ends (loop i) false = v
  · obtain ⟨i, rfl⟩ := hloop
    obtain ⟨k, hk, hk'⟩ := exists_stick he hv i
    have h1 : (loop i, false) ≠ (loop i, true) := by simp
    have h2 : (loop i, true) ≠ k := fun h => hk (h ▸ rfl)
    have h3 : k ≠ (loop i, false) := fun h => hk (h ▸ rfl)
    have hkl : k.1 ∉ range loop := by
      rintro ⟨j, hj⟩
      have hji : loop j ≠ loop i := fun h => hk (hj.symm.trans h)
      have hkm : k ∈ G.halfEdges (G.ends (loop i) false) := by simp [hk']
      have hm : ∀ b, (loop j, b) ∈ G.halfEdges (G.ends (loop i) false) := fun b => by
        have h4 : G.ends k.1 k.2 = G.ends (loop i) false := (Finset.mem_filter.1 hkm).2
        have h5 := (he (loop j)).2 ⟨j, rfl⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [← h4, ← hj]
        cases b <;> cases k.2 <;> simp [h5]
      have hb : ∀ b, (loop j, b) = k := fun b => by
        have := hm b
        rw [hk'] at this
        simpa [hji] using this
      simpa using (hb false).trans (hb true).symm
    rw [admissibleAt_iff_sum hab hbc hca hS, ← admissibleAt_iff_sum h1 h2 h3 hk'] at hσ ⊢
    simp only [AdmissibleAt, h.1 _ hkl, abs_le] at hσ ⊢
    obtain ⟨⟨r, hr⟩, ⟨h4, h5⟩, h6, h7⟩ := hσ
    rcases h.2 i with h8 | h8
    · rw [h8]
      exact ⟨⟨r, hr⟩, ⟨h4, h5⟩, h6, h7⟩
    · exact ⟨⟨r + σ' (loop i) - σ (loop i), by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩
  · have hn : ∀ k ∈ G.halfEdges v, σ' k.1 = σ k.1 := fun k hk => h.1 _ (by
      rintro ⟨i, hi⟩
      refine hloop ⟨i, ?_⟩
      have h4 : G.ends k.1 k.2 = v := (Finset.mem_filter.1 hk).2
      have h5 := (he (loop i)).2 ⟨i, rfl⟩
      rw [← h4, ← hi]
      cases k.2 <;> simp [h5])
    rwa [hn a (by simp [hS]), hn b (by simp [hS]), hn c (by simp [hS])]

/-- The colourings that are admissible at every trivalent vertex at `p = 2 d + 1`, with colours at
most `p - 2` on the loops, and extend given colours of the points. -/
def admissibleColourings (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE) (d : ℕ)
    (point : Fin nV → ℕ) : Set (Fin nE → ℕ) :=
  {σ | (∀ v a b c, a ≠ b → b ≠ c → c ≠ a → G.halfEdges v = {a, b, c} →
      AdmissibleAt d (σ a.1) (σ b.1) (σ c.1)) ∧
    (∀ v a, G.halfEdges v = {a} → σ a.1 = point v) ∧ ∀ i, σ (loop i) + 1 ≤ 2 * d}

/-- Reflecting the colours of loops keeps a colouring admissible. -/
theorem IsLoopReflection.mem (hG : WRT.IsLollipopShape G loop) {d : ℕ} {point : Fin nV → ℕ}
    {σ σ' : Fin nE → ℕ} (h : IsLoopReflection loop d σ σ')
    (hσ : σ ∈ admissibleColourings G loop d point) :
    σ' ∈ admissibleColourings G loop d point := by
  classical
  obtain ⟨h1, h2, h3⟩ := hσ
  refine ⟨fun v a b c hab hbc hca hS => ?_, fun v a hS => ?_, fun i => ?_⟩
  · rcases hG.2.2.1 with ⟨rfl, rfl, rfl⟩ | ⟨-, hv⟩
    · have := Finset.card_le_univ (G.halfEdges v)
      rw [hS, Finset.card_eq_three.2 ⟨a, b, c, hab, hca.symm, hbc, rfl⟩] at this
      simp at this
    · exact h.admissibleAt hG.2.1 hv hab hbc hca hS (h1 v a b c hab hbc hca hS)
  · rw [h.1 a.1 ?_, h2 v a hS]
    intro hr
    have h4 : G.ends a.1 a.2 = v :=
      (Finset.mem_filter.1 (show a ∈ G.halfEdges v by simp [hS])).2
    have h5 : (a.1, !a.2) ∈ G.halfEdges v := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      have := (hG.2.1 a.1).2 hr
      rw [← h4]
      cases a.2 <;> simp [this]⟩
    rw [hS, Finset.mem_singleton, Prod.ext_iff] at h5
    simpa using h5.2
  · have := h3 i
    rcases h.2 i with h | h <;> omega

/-- **As many small colourings as even ones.**  The small colourings of a lollipop tree are as many
as its admissible colourings with even colours on the loops: a loop keeps an even colour and gets
`p - 2 - a` for an odd colour `a`. -/
theorem ncard_lollipopColourings (hG : WRT.IsLollipopShape G loop) {d : ℕ} (hd : 1 ≤ d)
    (point : Fin nV → ℕ) :
    (WRT.lollipopColourings G loop (2 * d + 1) point).ncard =
      {σ ∈ admissibleColourings G loop d point | ∀ i, Even (σ (loop i))}.ncard := by
  classical
  have hsmall : ∀ σ, σ ∈ WRT.lollipopColourings G loop (2 * d + 1) point ↔
      σ ∈ admissibleColourings G loop d point ∧ ∀ i, σ (loop i) + 1 ≤ d := fun σ => by
    rw [mem_lollipopColourings_iff hG hd]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, fun i => by have := h3 i; omega⟩, fun i => by have := h3 i; omega⟩
    · rintro ⟨⟨h1, h2, -⟩, h3⟩
      exact ⟨h1, h2, fun i => by have := h3 i; omega⟩
  let T : (ℕ → Prop) → (Fin nE → ℕ) → Fin nE → ℕ := fun q σ e =>
    if e ∈ range loop ∧ q (σ e) then 2 * d - 1 - σ e else σ e
  have hT : ∀ q, ∀ σ ∈ admissibleColourings G loop d point, IsLoopReflection loop d σ (T q σ) :=
    fun q σ hσ => ⟨fun e he => if_neg fun h => he h.1, fun i => by
      have := hσ.2.2 i
      by_cases hq : q (σ (loop i))
      · right
        simp only [T, mem_range_self, hq, and_self, if_true]
        omega
      · left
        exact if_neg fun h => hq h.2⟩
  refine (Set.InvOn.bijOn (f := T Odd) (f' := T (d ≤ ·)) ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
    (fun σ hσ => ?_) fun σ hσ => ?_).ncard_eq
  · have h := (hsmall σ).1 hσ
    funext e
    by_cases he : e ∈ range loop
    · obtain ⟨i, rfl⟩ := he
      have := h.2 i
      by_cases ho : Odd (σ (loop i))
      · simp only [T, mem_range_self, ho, true_and, if_true]
        rw [if_pos (by omega)]
        omega
      · simp only [T, mem_range_self, ho, true_and, if_false]
        rw [if_neg (by omega)]
    · simp only [T, he, false_and, if_false]
  · funext e
    by_cases he : e ∈ range loop
    · obtain ⟨i, rfl⟩ := he
      have h1 := hσ.1.2.2 i
      obtain ⟨r, hr⟩ := hσ.2 i
      by_cases ho : d ≤ σ (loop i)
      · simp only [T, mem_range_self, ho, true_and, if_true]
        rw [if_pos ⟨d - 1 - r, by omega⟩]
        omega
      · simp only [T, mem_range_self, ho, true_and, if_false]
        rw [if_neg (by rintro ⟨k, hk⟩; omega)]
    · simp only [T, he, false_and, if_false]
  · have h := (hsmall σ).1 hσ
    refine ⟨(hT Odd σ h.1).mem hG h.1, fun i => ?_⟩
    have := h.2 i
    by_cases ho : Odd (σ (loop i))
    · simp only [T, mem_range_self, ho, true_and, if_true]
      obtain ⟨k, hk⟩ := ho
      exact ⟨d - 1 - k, by omega⟩
    · simp only [T, mem_range_self, ho, true_and, if_false]
      exact Nat.not_odd_iff_even.1 ho
  · refine (hsmall _).2 ⟨(hT (d ≤ ·) σ hσ.1).mem hG hσ.1, fun i => ?_⟩
    have := hσ.1.2.2 i
    by_cases ho : d ≤ σ (loop i)
    · simp only [T, mem_range_self, ho, true_and, if_true]
      omega
    · simp only [T, mem_range_self, ho, true_and, if_false]
      omega

end Checks.BandedGraph
