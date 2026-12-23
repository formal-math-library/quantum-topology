import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Levels that follow each other from above to below

A sequence of objects on a line is near a label far up. If each object leaves a label downwards only
through a level with a limit and with energy, then a subsequence has finitely many levels whose
distances tend to infinity, and between and below them the objects are near labels
(`EmbeddedContact.exists_levels_of_forall_exists`).

The main step is the quantum of energy (`EmbeddedContact.exists_le_sub_of_exit`): a diagonal
sequence shows that each exit costs at least a fixed amount. So the number of levels is bounded.
-/

open Filter Set Topology

namespace EmbeddedContact

variable {W Q : Type*} {lim : (ℕ → ℕ) → (ℕ → ℝ) → W → Prop} {near : Q → ℕ → ℝ → Prop}
  {e : ℕ → ℝ → ℝ} {D : ℝ} {p : Q} (he : ∀ n, Monotone (e n)) (hD : ∀ n s, e n s ∈ Icc 0 D)
  (hsub : ∀ φ a w, lim φ a w → ∀ ψ : ℕ → ℕ, StrictMono ψ → lim (φ ∘ ψ) (a ∘ ψ) w)
  (hopen : ∀ q n, IsOpen {s | near q n s})
  (hlevel : ∀ (φ : ℕ → ℕ) (a R : ℕ → ℝ) (q : Q), StrictMono φ → Tendsto R atTop atTop →
    (∀ n, ∀ s ∈ Ioo (a n) (a n + R n), near q (φ n) s) → (∀ n, ¬ near q (φ n) (a n)) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w q', lim (φ ∘ ψ) (a ∘ ψ) w ∧
        (∃ S, ¬ Tendsto (fun n => e (φ (ψ n)) (a (ψ n) + S) - e (φ (ψ n)) (a (ψ n) - S))
          atTop (𝓝 0)) ∧
        ∃ (S : ℝ) (R' : ℕ → ℝ), Tendsto R' atTop atTop ∧
          ∀ n, ∀ s ∈ Ioo (a (ψ n) - R' n) (a (ψ n) - S), near q' (φ (ψ n)) s)

include hopen in
/-- Below a long interval near a label there is a highest point that is not near the label. -/
theorem exists_isHighest {q : Q} {n : ℕ} {b R s : ℝ} (hb : ∀ t ∈ Ioo (b - R) b, near q n t)
    (hs : s < b) (h : ¬ near q n s) :
    ∃ x ≤ b - R, ¬ near q n x ∧ ∀ t ∈ Ioo x b, near q n t := by
  have hle (t) (ht : t < b) (ht' : ¬ near q n t) : t ≤ b - R := not_lt.1 fun h => ht' (hb t ⟨h, ht⟩)
  have hc : IsClosed {t | t ≤ b - R ∧ ¬ near q n t} := isClosed_Iic.inter (hopen q n).isClosed_compl
  have hB : BddAbove {t | t ≤ b - R ∧ ¬ near q n t} := ⟨_, fun t ht => ht.1⟩
  obtain ⟨h1, h2⟩ := hc.csSup_mem ⟨s, hle s hs h, h⟩ hB
  refine ⟨_, h1, h2, fun t ht => ?_⟩
  by_contra h3
  exact (le_csSup hB ⟨hle t ht.2 h3, h3⟩).not_gt ht.1

include he hlevel in
/-- **The quantum of energy**: to leave a label costs at least a fixed amount. -/
theorem exists_le_sub_of_exit [Finite Q] : ∃ ε > 0, ∃ T, 0 ≤ T ∧ ∀ᶠ n in atTop, ∀ q a,
    (∀ s ∈ Ioo a (a + T), near q n s) → ¬ near q n a → ε ≤ e n (a + T) - e n (a - T) := by
  by_contra! h
  have h1 (i : ℕ) : ∃ᶠ n in atTop, ∃ q, ∃ a : ℝ, (∀ s ∈ Ioo a (a + i), near q n s) ∧
      ¬ near q n a ∧ e n (a + i) - e n (a - i) < 1 / ((i : ℝ) + 1) :=
    h (1 / ((i : ℝ) + 1)) (by positivity) i i.cast_nonneg
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_frequently h1
  choose q a ha ha' hlt using h1
  obtain ⟨q₀, hq⟩ : ∃ q₀, ∃ᶠ i in atTop, q i = q₀ := by
    by_contra! h2
    obtain ⟨i, hi⟩ := (eventually_all.2 h2).exists
    exact hi (q i) rfl
  obtain ⟨χ, hχ, hq⟩ := extraction_of_frequently_atTop hq
  obtain ⟨ψ, hψ, w, q', -, ⟨S, hS⟩, -⟩ := hlevel (φ ∘ χ) (a ∘ χ) (fun n => χ n) q₀ (hφ.comp hχ)
    (tendsto_natCast_atTop_atTop.comp hχ.tendsto_atTop) (fun n s hs => hq n ▸ ha (χ n) s hs)
    fun n => hq n ▸ ha' (χ n)
  refine hS (squeeze_zero_norm' (E := ℝ) ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp
    (hχ.comp hψ).tendsto_atTop))
  obtain ⟨N, hN⟩ := exists_nat_ge |S|
  filter_upwards [eventually_ge_atTop N] with n hn
  have h2 : |S| ≤ χ (ψ n) := hN.trans (Nat.cast_le.2 (hn.trans (hχ.comp hψ).le_apply))
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  have h5 (t : ℝ) (ht : -(χ (ψ n) : ℝ) ≤ t) (ht' : t ≤ χ (ψ n)) :=
    And.intro (he (φ (χ (ψ n))) (show a (χ (ψ n)) - χ (ψ n) ≤ a (χ (ψ n)) + t by linarith))
      (he (φ (χ (ψ n))) (show a (χ (ψ n)) + t ≤ a (χ (ψ n)) + χ (ψ n) by linarith))
  have h6 := h5 S h3 h4
  have h7 := h5 (-S) (by linarith) (by linarith)
  rw [← sub_eq_add_neg] at h7
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hlt (χ (ψ n))]

include he hD hsub hopen hlevel in
/-- **The levels below** a long interval near a label, with a bound for the energy. -/
theorem exists_levels_below {ε T : ℝ} {N : ℕ} (hT : 0 ≤ T)
    (hexit : ∀ n, N ≤ n → ∀ q a, (∀ s ∈ Ioo a (a + T), near q n s) → ¬ near q n a →
      ε ≤ e n (a + T) - e n (a - T)) (M : ℕ) :
    ∀ (q : Q) (φ : ℕ → ℕ) (b R : ℕ → ℝ), StrictMono φ → Tendsto R atTop atTop →
    (∀ n, ∀ s ∈ Ioo (b n - R n) (b n), near q (φ n) s) → (∀ n, e (φ n) (b n) < M * ε) →
    ∃ (ψ : ℕ → ℕ) (k : ℕ) (a : ℕ → Fin k → ℝ) (w : Fin k → W) (c : Fin (k + 1) → Q) (S : ℝ),
      StrictMono ψ ∧ c (Fin.last k) = q ∧
      (∀ i, lim (φ ∘ ψ) (fun n => a n i) (w i)) ∧
      (∀ i j, i < j → Tendsto (fun n => a n j - a n i) atTop atTop) ∧
      (∀ i, Tendsto (fun n => b (ψ n) - a n i) atTop atTop) ∧
      ∀ᶠ n in atTop, ∀ (j : Fin (k + 1)) (s : ℝ), s < b (ψ n) →
        (∀ i : Fin k, i.castSucc < j → a n i + S < s) →
        (∀ i : Fin k, j ≤ i.castSucc → s + S < a n i) → near (c j) (φ (ψ n)) s := by
  induction M with
  | zero =>
    intro q φ b R hφ hR hb hM
    exact absurd (hM 0) (by simpa using (hD _ _).1)
  | succ M ih =>
  intro q φ b R hφ hR hb hM
  by_cases h : ∃ᶠ n in atTop, ∀ s < b n, near q (φ n) s
  · obtain ⟨ψ, hψ, h⟩ := extraction_of_frequently_atTop h
    exact ⟨ψ, 0, fun _ => Fin.elim0, Fin.elim0, fun _ => q, 0, hψ, rfl, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, .of_forall fun n j s hs _ _ => h n s hs⟩
  rw [not_frequently] at h
  obtain ⟨N', hN'⟩ := eventually_atTop.1 ((h.and (hR.eventually_ge_atTop T)).and
    (eventually_ge_atTop N))
  have hx (n : ℕ) : ∃ x ≤ b (n + N') - R (n + N'), ¬ near q (φ (n + N')) x ∧
      ∀ t ∈ Ioo x (b (n + N')), near q (φ (n + N')) t := by
    have h1 := (hN' (n + N') (Nat.le_add_left N' n)).1.1
    push Not at h1
    obtain ⟨s, hs, hs'⟩ := h1
    exact exists_isHighest hopen (hb _) hs hs'
  choose x hx using hx
  have hN : StrictMono (· + N') := fun i j hij => Nat.add_lt_add_right hij N'
  have hR' : Tendsto (fun n => b (n + N') - x n) atTop atTop :=
    tendsto_atTop_mono (f := fun n => R (n + N')) (fun n => by linarith [(hx n).1])
      (hR.comp hN.tendsto_atTop)
  obtain ⟨ψ₁, hψ₁, w₀, q₁, hw₀, -, S₁, R₁, hR₁, h₁⟩ := hlevel (fun n => φ (n + N')) x _ q
    (hφ.comp hN) hR' (fun n s hs => (hx n).2.2 s ⟨hs.1, by linarith [hs.2]⟩) fun n => (hx n).2.1
  have hM' (n : ℕ) : e (φ (ψ₁ n + N')) (x (ψ₁ n) - max S₁ T) < M * ε := by
    obtain ⟨⟨-, h2⟩, h3⟩ := hN' (ψ₁ n + N') (Nat.le_add_left N' _)
    obtain ⟨h4, h5, h6⟩ := hx (ψ₁ n)
    have h7 := hexit _ (h3.trans hφ.le_apply) q (x (ψ₁ n))
      (fun s hs => h6 s ⟨hs.1, by linarith [hs.2]⟩) h5
    have h8 := he (φ (ψ₁ n + N')) (show x (ψ₁ n) + T ≤ b (ψ₁ n + N') by linarith)
    have h9 := he (φ (ψ₁ n + N')) (sub_le_sub_left (le_max_right S₁ T) (x (ψ₁ n)))
    have h10 := hM (ψ₁ n + N')
    push_cast at h10
    linarith
  obtain ⟨ψ₂, k, a, w, c, S₂, hψ₂, hc1, hw, ha, hb', h₂⟩ := ih q₁ (fun n => φ (ψ₁ n + N'))
    (fun n => x (ψ₁ n) - max S₁ T) (fun n => R₁ n - max S₁ T) ((hφ.comp hN).comp hψ₁)
    (tendsto_atTop_add_const_right _ _ hR₁)
    (fun n s hs => h₁ n s ⟨by linarith [hs.1], by linarith [hs.2, le_max_left S₁ T]⟩) hM'
  have hψ : StrictMono fun n => ψ₁ (ψ₂ n) + N' := hN.comp (hψ₁.comp hψ₂)
  have hxb : Tendsto (fun n => b (ψ₁ (ψ₂ n) + N') - x (ψ₁ (ψ₂ n))) atTop atTop :=
    hR'.comp (hψ₁.comp hψ₂).tendsto_atTop
  have hxa (i : Fin k) : Tendsto (fun n => x (ψ₁ (ψ₂ n)) - a n i) atTop atTop :=
    (tendsto_atTop_add_const_right _ (max S₁ T) (hb' i)).congr fun n => by ring
  refine ⟨fun n => ψ₁ (ψ₂ n) + N', k + 1,
    fun n => Fin.snoc (α := fun _ => ℝ) (a n) (x (ψ₁ (ψ₂ n))), Fin.snoc (α := fun _ => W) w w₀,
    Fin.snoc (α := fun _ => Q) c q, max (max S₁ T) S₂, hψ, Fin.snoc_last _ _, ?_, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact hsub _ _ _ hw₀ ψ₂ hψ₂
    | cast i => simp only [Fin.snoc_castSucc]; exact hw i
  · intro i j hij
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hij.ne
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hxa i
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (hij.trans (Fin.castSucc_lt_last j)).ne
      simpa only [Fin.snoc_castSucc] using ha i j (Fin.castSucc_lt_castSucc_iff.1 hij)
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hxb
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (hxb.atTop_add_atTop (hxa i)).congr fun n => by ring
  · filter_upwards [h₂] with n hn j s hs hlow hup
    have hS₁ : max S₁ T ≤ max (max S₁ T) S₂ := le_max_left _ _
    have hS₂ : S₂ ≤ max (max S₁ T) S₂ := le_max_right _ _
    have hS₀ : T ≤ max S₁ T := le_max_right _ _
    induction j using Fin.lastCases with
    | last =>
      have := hlow (Fin.last k) (Fin.castSucc_lt_last _)
      rw [Fin.snoc_last] at this
      rw [Fin.snoc_last]
      exact (hx _).2.2 s ⟨by linarith, hs⟩
    | cast j =>
      have := hup (Fin.last k) (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j))
      rw [Fin.snoc_last] at this
      rw [Fin.snoc_castSucc]
      refine hn j s (by linarith) (fun i hi => ?_) fun i hi => ?_
      · have := hlow i.castSucc (Fin.castSucc_lt_castSucc_iff.2 hi)
        rw [Fin.snoc_castSucc] at this
        linarith
      · have := hup i.castSucc (Fin.castSucc_le_castSucc_iff.2 hi)
        rw [Fin.snoc_castSucc] at this
        linarith

include he hD hsub hopen hlevel in
/-- **The levels** of a sequence of paths: if each path leaves a label downwards only through a
level with a limit and with energy, then there are finitely many levels. -/
theorem exists_levels_of_forall_exists [Finite Q] (hp : ∀ n, ∀ᶠ s in atTop, near p n s) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (a : ℕ → Fin k → ℝ) (w : Fin k → W) (q : Fin (k + 1) → Q) (S : ℝ),
      StrictMono φ ∧ q (Fin.last k) = p ∧ (∀ i, lim φ (fun n => a n i) (w i)) ∧
      (∀ i j, i < j → Tendsto (fun n => a n j - a n i) atTop atTop) ∧
      ∀ᶠ n in atTop, ∀ (j : Fin (k + 1)) (s : ℝ), (∀ i : Fin k, i.castSucc < j → a n i + S < s) →
        (∀ i : Fin k, j ≤ i.castSucc → s + S < a n i) → near (q j) (φ n) s := by
  obtain ⟨ε, hε, T, hT, hexit⟩ := exists_le_sub_of_exit he hlevel
  obtain ⟨N, hexit⟩ := eventually_atTop.1 hexit
  obtain ⟨M, hM⟩ := exists_nat_gt (D / ε)
  choose t ht using fun n => eventually_atTop.1 (hp n)
  obtain ⟨φ, k, a, w, q, S, hφ, h1, hw, ha, hb, h⟩ := exists_levels_below he hD hsub hopen hlevel hT
    hexit M p id (fun n => t n + n) (fun n => n) strictMono_id
    tendsto_natCast_atTop_atTop (fun n s hs => ht n s (by linarith [hs.1]))
    fun n => (hD _ _).2.trans_lt ((div_lt_iff₀ hε).1 hM)
  refine ⟨φ, k, a, w, q, S, hφ, h1, hw, ha, ?_⟩
  filter_upwards [h, eventually_all.2 fun i => (hb i).eventually_gt_atTop (-S)] with n hn hn' j s
    hlow hup
  by_cases hs : s < t (φ n) + φ n
  · exact hn j s hs hlow hup
  · induction j using Fin.lastCases with
    | last =>
      rw [h1]
      exact ht _ _ (by linarith [(φ n).cast_nonneg (α := ℝ)])
    | cast j => linarith [hup j le_rfl, hn' j]

end EmbeddedContact
