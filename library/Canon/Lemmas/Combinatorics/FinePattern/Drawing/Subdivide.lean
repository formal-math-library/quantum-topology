/-
The fine subdivision has the weights of the complex.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Weights

/-!
# The fine subdivision fills the complex

The ten small triangles fill their triangle without overlapping: a weight determines the weight on
each node, by one formula for each kind of node, and every weight on a triangle comes from a small
triangle: the one in the middle if all three are at least one quarter, one at a corner if one is at
least one half, one at an edge otherwise.

## Main results

* `FinePattern.injOn_fineWeights`: the linear extension is injective on the subdivision.
* `FinePattern.image_fineWeights_body`: it is onto the complex.
-/

universe u

noncomputable section

open Set

namespace FinePattern

variable {V : Type u} [DecidableEq V]

private def oldShare (p : ℝ) : ℝ := max 0 (2 * p - 1)

private def midShare (p q : ℝ) : ℝ :=
  max 0 (min (2 * p - 2 * (1 - (p + q))) (min (2 * q - 2 * (1 - (p + q))) (4 * (p + q) - 3)))

private def innerShare (p q r : ℝ) : ℝ :=
  max 0 (min (min (4 * q) (2 - 4 * q)) (min (min (4 * r) (2 - 4 * r)) (4 * p - 1)))

/-- The weight of a node read from a weight on the complex. -/
private def share (y : V → ℝ) : Node V → ℝ
  | .old a => oldShare (y a)
  | .mid e => max 0 (e.fold min (4 * (∑ v ∈ e, y v) - 3) fun v =>
      2 * y v - 2 * (1 - ∑ w ∈ e, y w))
  | .inner t a =>
      max 0 ((t.erase a).fold min (4 * y a - 1) fun v => min (4 * y v) (2 - 4 * y v))

private theorem share_mid (y : V → ℝ) {a b : V} (h : a ≠ b) :
    share y (.mid {a, b}) = midShare (y a) (y b) := by
  simp [share, midShare, h]

private theorem share_inner (y : V → ℝ) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    share y (.inner {a, b, c} a) = innerShare (y a) (y b) (y c) := by
  rw [share, Finset.erase_insert (by simp [hab, hac]), Finset.fold_insert (by simp [hbc]),
    Finset.fold_singleton]
  rfl

private theorem share_eq_zero {n : Node V} (hn : n.IsValid (univ : Set (Finset V)))
    {t : Finset V} {y : V → ℝ} (hy : y ∈ weights t) {v : V} (hv : nodeWeight n v ≠ 0)
    (h0 : y v = 0) : share y n = 0 := by
  have hS : ∀ s : Finset V, ∑ w ∈ s, y w ≤ 1 := fun s => by
    rw [← hy.2.2]
    calc ∑ w ∈ s, y w ≤ ∑ w ∈ s ∪ t, y w :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => hy.1 w
      _ = ∑ w ∈ t, y w :=
          (Finset.sum_subset Finset.subset_union_right fun w _ hw => hy.2.1 w hw).symm
  cases n with
  | old a =>
    obtain rfl : v = a := by simpa [nodeWeight] using hv
    simp [share, oldShare, h0]
  | mid e =>
    have hve : v ∈ e := by simpa [nodeWeight] using hv
    refine max_eq_left ((Finset.fold_min_le 0).2 (.inr ⟨v, hve, ?_⟩))
    have := hS e
    linarith
  | inner s a =>
    refine max_eq_left ((Finset.fold_min_le 0).2 ?_)
    rcases eq_or_ne v a with rfl | hne
    · exact .inl (by linarith)
    · refine .inr ⟨v, Finset.mem_erase.2 ⟨hne, ?_⟩, min_le_of_left_le (by linarith)⟩
      simpa [nodeWeight, hne] using hv

/-- The nodes `s` give back their weights. -/
private def Recovers (s : Finset (Node V)) : Prop :=
  ∀ x ∈ weights s, ∀ n : Node V, n.IsValid univ →
    share (fun v => ∑ m ∈ s, x m * nodeWeight m v) n = x n

private theorem Recovers.mono {s s' : Finset (Node V)} (h : Recovers s') (hs : s ⊆ s') :
    Recovers s := fun x hx n hn => by
  convert h x (weights_mono hs hx) n hn using 2
  funext v
  exact Finset.sum_subset hs fun m _ hm => by simp [hx.2.1 m hm]

/-- Enough for three nodes of one triangle: the nine nodes there. -/
private theorem recovers_of_forall {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {p q r : Node V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hmem : ∀ m ∈ [p, q, r], m.IsValid univ ∧
      ∀ v, nodeWeight m v ≠ 0 → v = a ∨ v = b ∨ v = c)
    (h : ∀ (α β γ : ℝ), 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      ∀ x : Node V → ℝ, x p = α → x q = β → x r = γ → (∀ m, m ≠ p → m ≠ q → m ≠ r → x m = 0) →
      ∀ A B C : ℝ, A = α * nodeWeight p a + β * nodeWeight q a + γ * nodeWeight r a →
        B = α * nodeWeight p b + β * nodeWeight q b + γ * nodeWeight r b →
        C = α * nodeWeight p c + β * nodeWeight q c + γ * nodeWeight r c →
        (oldShare A = x (.old a) ∧ oldShare B = x (.old b) ∧ oldShare C = x (.old c)) ∧
        (midShare A B = x (.mid {a, b}) ∧ midShare A C = x (.mid {a, c}) ∧
          midShare B C = x (.mid {b, c})) ∧
        innerShare A B C = x (.inner {a, b, c} a) ∧ innerShare B A C = x (.inner {a, b, c} b) ∧
          innerShare C A B = x (.inner {a, b, c} c)) :
    Recovers {p, q, r} := by
  intro x hx n hn
  have hsum : x p + x q + x r = 1 := by
    simpa [hpq, hpr, hqr, add_assoc] using hx.2.2
  have h0 : ∀ m, m ≠ p → m ≠ q → m ≠ r → x m = 0 := fun m h₁ h₂ h₃ =>
    hx.2.1 m (by simp [h₁, h₂, h₃])
  set y : V → ℝ := fun v => ∑ m ∈ ({p, q, r} : Finset (Node V)), x m * nodeWeight m v with hy_def
  have hsupp : ∀ m ∈ ({p, q, r} : Finset (Node V)), nodeWeight m ∈ weights {a, b, c} :=
    fun m hm => nodeWeight_mem (K := univ) (hmem m (by simpa using hm)).1 fun v hv => by
      simpa using (hmem m (by simpa using hm)).2 v hv
  have hy : y ∈ weights {a, b, c} := by
    refine ⟨fun v => Finset.sum_nonneg fun m hm => mul_nonneg (hx.1 m) ((hsupp m hm).1 v),
      fun v hv => Finset.sum_eq_zero fun m hm => by rw [(hsupp m hm).2.1 v hv, mul_zero], ?_⟩
    simp only [hy_def]
    rw [Finset.sum_comm, ← hx.2.2]
    exact Finset.sum_congr rfl fun m hm => by rw [← Finset.mul_sum, (hsupp m hm).2.2, mul_one]
  have hval : ∀ v, y v = x p * nodeWeight p v + x q * nodeWeight q v + x r * nodeWeight r v :=
    fun v => by simp [hy_def, hpq, hpr, hqr, add_assoc]
  obtain ⟨⟨hA, hB, hC⟩, ⟨hAB, hAC, hBC⟩, hIA, hIB, hIC⟩ :=
    h _ _ _ (hx.1 p) (hx.1 q) (hx.1 r) hsum x rfl rfl rfl h0 _ _ _ (hval a) (hval b) (hval c)
  have hout : ∀ v, nodeWeight n v ≠ 0 → v ∉ ({a, b, c} : Finset V) → share y n = x n := by
    intro v hv hvt
    rw [share_eq_zero hn hy hv (hy.2.1 v hvt), h0 n] <;>
      rintro rfl <;> exact hvt (by simpa using (hmem _ (by simp)).2 v hv)
  cases n with
  | old d =>
    by_cases hd : d ∈ ({a, b, c} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl <;> assumption
    · exact hout d (by simp [nodeWeight]) hd
  | mid e =>
    by_cases he : e ⊆ {a, b, c}
    · obtain ⟨-, he2⟩ := hn
      obtain ⟨d, d', hdd, rfl⟩ := Finset.card_eq_two.1 he2
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton] at he
      obtain ⟨hd | hd | hd, hd' | hd' | hd'⟩ := he <;> subst hd <;> subst hd'
      all_goals first
        | exact absurd rfl hdd
        | (rw [share_mid y hdd]; assumption)
        | (rw [Finset.pair_comm, share_mid y (Ne.symm hdd)]; assumption)
    · obtain ⟨v, hv, hv'⟩ := Finset.not_subset.1 he
      exact hout v (by simp [nodeWeight, hv]) hv'
  | inner s d =>
    obtain ⟨-, hs, hd⟩ := hn
    by_cases he : s ⊆ {a, b, c}
    · obtain rfl : s = {a, b, c} := Finset.eq_of_subset_of_card_le he (Finset.card_le_three.trans
        hs.ge)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · rw [share_inner y hab hac hbc]
        exact hIA
      · rw [show ({a, d, c} : Finset V) = {d, a, c} by grind] at hIB ⊢
        rw [share_inner y hab.symm hbc hac]
        exact hIB
      · rw [show ({a, b, d} : Finset V) = {d, a, b} by grind] at hIC ⊢
        rw [share_inner y hac.symm hbc.symm hab]
        exact hIC
    · obtain ⟨v, hv, hv'⟩ := Finset.not_subset.1 he
      refine hout v ?_ hv'
      simp only [nodeWeight, hv, if_true]
      split_ifs <;> norm_num

private theorem oldShare_eq_iff {l p : ℝ} :
    oldShare p = l ↔ (0 ≤ l ∧ 2 * p - 1 ≤ l) ∧ (l ≤ 0 ∨ l ≤ 2 * p - 1) := by
  simp only [oldShare, le_antisymm_iff, max_le_iff, le_max_iff]

private theorem midShare_eq_iff {l p q : ℝ} :
    midShare p q = l ↔ (0 ≤ l ∧ (2 * p - 2 * (1 - (p + q)) ≤ l ∨ 2 * q - 2 * (1 - (p + q)) ≤ l ∨
        4 * (p + q) - 3 ≤ l)) ∧
      (l ≤ 0 ∨ l ≤ 2 * p - 2 * (1 - (p + q)) ∧ l ≤ 2 * q - 2 * (1 - (p + q)) ∧
        l ≤ 4 * (p + q) - 3) := by
  simp only [midShare, le_antisymm_iff, max_le_iff, min_le_iff, le_max_iff, le_min_iff]

private theorem innerShare_eq_iff {l p q r : ℝ} :
    innerShare p q r = l ↔ (0 ≤ l ∧ ((4 * q ≤ l ∨ 2 - 4 * q ≤ l) ∨
        ((4 * r ≤ l ∨ 2 - 4 * r ≤ l) ∨ 4 * p - 1 ≤ l))) ∧
      (l ≤ 0 ∨ (l ≤ 4 * q ∧ l ≤ 2 - 4 * q) ∧ (l ≤ 4 * r ∧ l ≤ 2 - 4 * r) ∧ l ≤ 4 * p - 1) := by
  simp only [innerShare, le_antisymm_iff, max_le_iff, min_le_iff, le_max_iff, le_min_iff]

private theorem pairs_ne {a b c : V} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, c} : Finset V) ≠ {a, b} ∧ ({b, c} : Finset V) ≠ {a, b} := by
  constructor <;> intro h <;> have := Finset.ext_iff.1 h c <;>
    simp [hac.symm, hbc.symm] at this

private theorem recovers_corner {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Recovers {.old a, .mid {a, b}, .inner {a, b, c} a} := by
  refine recovers_of_forall hab hac hbc (by simp) (by simp) (by simp) ?_ ?_
  · simp [Node.IsValid, nodeWeight, hab, hac, hbc]
    grind
  intro α β γ hα hβ hγ hsum x hp hq hr h0 A B C hA hB hC
  simp [nodeWeight, hab.symm, hac.symm, hbc.symm] at hA hB hC
  have z := fun m h₁ h₂ h₃ => h0 m h₁ h₂ h₃
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hp]
    simp only [oldShare_eq_iff]
    constructor <;> grind
  · rw [z _ (by simp [hab.symm]) (by simp) (by simp)]
    simp only [oldShare_eq_iff]
    constructor <;> grind
  · rw [z _ (by simp [hac.symm]) (by simp) (by simp)]
    simp only [oldShare_eq_iff]
    constructor <;> grind
  · rw [hq]
    simp only [midShare_eq_iff]
    constructor <;> grind
  · rw [z _ (by simp) (by simp [(pairs_ne hac hbc).1]) (by simp)]
    simp only [midShare_eq_iff]
    constructor <;> grind
  · rw [z _ (by simp) (by simp [(pairs_ne hac hbc).2]) (by simp)]
    simp only [midShare_eq_iff]
    constructor <;> grind
  · rw [hr]
    simp only [innerShare_eq_iff]
    constructor <;> grind
  · rw [z _ (by simp) (by simp) (by simp [hab.symm])]
    simp only [innerShare_eq_iff]
    constructor <;> grind
  · rw [z _ (by simp) (by simp) (by simp [hac.symm])]
    simp only [innerShare_eq_iff]
    constructor <;> grind

private theorem recovers_side {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Recovers {.mid {a, b}, .inner {a, b, c} a, .inner {a, b, c} b} := by
  refine recovers_of_forall hab hac hbc (by simp) (by simp) (by simp [hab]) ?_ ?_
  · simp [Node.IsValid, nodeWeight, hab, hac, hbc]
    grind
  intro α β γ hα hβ hγ hsum x hp hq hr h0 A B C hA hB hC
  simp [nodeWeight, hab, hab.symm, hac.symm, hbc.symm] at hA hB hC
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [h0 _ (by simp) (by simp) (by simp)]
    simp only [oldShare_eq_iff]
    constructor <;> grind
  · rw [h0 _ (by simp) (by simp) (by simp)]
    simp only [oldShare_eq_iff]
    constructor <;> grind
  · rw [h0 _ (by simp) (by simp) (by simp)]
    simp only [oldShare_eq_iff]
    constructor <;> grind
  · rw [hp]
    simp only [midShare_eq_iff]
    constructor <;> grind
  · rw [h0 _ (by simp [(pairs_ne hac hbc).1]) (by simp) (by simp)]
    simp only [midShare_eq_iff]
    constructor <;> grind
  · rw [h0 _ (by simp [(pairs_ne hac hbc).2]) (by simp) (by simp)]
    simp only [midShare_eq_iff]
    constructor <;> grind
  · rw [hq]
    simp only [innerShare_eq_iff]
    constructor <;> grind
  · rw [hr]
    simp only [innerShare_eq_iff]
    constructor <;> grind
  · rw [h0 _ (by simp) (by simp [hac.symm]) (by simp [hbc.symm])]
    simp only [innerShare_eq_iff]
    constructor <;> grind

private theorem recovers_middle {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Recovers {.inner {a, b, c} a, .inner {a, b, c} b, .inner {a, b, c} c} := by
  refine recovers_of_forall hab hac hbc (by simp [hab]) (by simp [hac]) (by simp [hbc]) ?_ ?_
  · simp [Node.IsValid, nodeWeight, hab, hac, hbc]
    grind
  intro α β γ hα hβ hγ hsum x hp hq hr h0 A B C hA hB hC
  simp [nodeWeight, hab, hac, hbc, hab.symm, hac.symm, hbc.symm] at hA hB hC
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [h0 _ (by simp) (by simp) (by simp)]
    simp only [oldShare_eq_iff]
    constructor <;> grind
  · rw [h0 _ (by simp) (by simp) (by simp)]
    simp only [oldShare_eq_iff]
    constructor <;> grind
  · rw [h0 _ (by simp) (by simp) (by simp)]
    simp only [oldShare_eq_iff]
    constructor <;> grind
  · rw [h0 _ (by simp) (by simp) (by simp)]
    simp only [midShare_eq_iff]
    constructor <;> grind
  · rw [h0 _ (by simp) (by simp) (by simp)]
    simp only [midShare_eq_iff]
    constructor <;> grind
  · rw [h0 _ (by simp) (by simp) (by simp)]
    simp only [midShare_eq_iff]
    constructor <;> grind
  · rw [hp]
    simp only [innerShare_eq_iff]
    constructor <;> grind
  · rw [hq]
    simp only [innerShare_eq_iff]
    constructor <;> grind
  · rw [hr]
    simp only [innerShare_eq_iff]
    constructor <;> grind

/-- Half an edge, with or without a triangle. -/
private theorem recovers_half {a b : V} (hab : a ≠ b) : Recovers {.old a, .mid {a, b}} := by
  intro x hx n hn
  have hsum : x (.old a) + x (.mid {a, b}) = 1 := by simpa using hx.2.2
  have h0 : ∀ m, m ≠ .old a → m ≠ .mid {a, b} → x m = 0 := fun m h₁ h₂ =>
    hx.2.1 m (by simp [h₁, h₂])
  set y : V → ℝ := fun v => ∑ m ∈ ({.old a, .mid {a, b}} : Finset (Node V)), x m * nodeWeight m v
    with hy_def
  have hA : y a = x (.old a) + x (.mid {a, b}) / 2 := by simp [hy_def, nodeWeight]; ring
  have hB : y b = x (.mid {a, b}) / 2 := by simp [hy_def, nodeWeight, hab.symm]; ring
  have hout : ∀ v, v ≠ a → v ≠ b → y v = 0 := fun v h₁ h₂ => by
    simp [hy_def, nodeWeight, h₁, h₂]
  have hy : y ∈ weights {a, b} := by
    refine ⟨fun v => Finset.sum_nonneg fun m _ => mul_nonneg (hx.1 m) ?_, fun v hv => ?_, ?_⟩
    · cases m <;> simp only [nodeWeight] <;> split_ifs <;> norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact hout v hv.1 hv.2
    · rw [Finset.sum_pair hab, hA, hB]; linarith
  have hα := hx.1 (.old a)
  have hβ := hx.1 (.mid {a, b})
  cases n with
  | old d =>
    show oldShare (y d) = x (.old d)
    rcases eq_or_ne d a with rfl | hda
    · rw [hA]
      simp only [oldShare_eq_iff]
      constructor <;> grind
    rw [h0 _ (by simp [hda]) (by simp)]
    rcases eq_or_ne d b with rfl | hdb
    · rw [hB]
      simp only [oldShare_eq_iff]
      constructor <;> grind
    · rw [hout d hda hdb]
      simp only [oldShare_eq_iff]
      constructor <;> grind
  | mid e =>
    by_cases he : e ⊆ {a, b}
    · obtain rfl : e = {a, b} :=
        Finset.eq_of_subset_of_card_le he (Finset.card_le_two.trans hn.2.ge)
      rw [share_mid y hab, hA, hB]
      simp only [midShare_eq_iff]
      constructor <;> grind
    · obtain ⟨v, hv, hv'⟩ := Finset.not_subset.1 he
      rw [share_eq_zero hn hy (v := v) (by simp [nodeWeight, hv]) (hy.2.1 v hv'),
        h0 _ (by simp) (by simp; rintro rfl; exact he subset_rfl)]
  | inner s d =>
    obtain ⟨v, hv, hv'⟩ := Finset.not_subset.1 (show ¬ s ⊆ {a, b} from fun h => by
      have := Finset.card_le_card h
      have := Finset.card_le_two (a := a) (b := b)
      have := hn.2.1
      omega)
    rw [share_eq_zero hn hy (v := v)
      (by simp only [nodeWeight, hv, if_true]; split_ifs <;> norm_num)
      (hy.2.1 v hv'), h0 _ (by simp) (by simp)]

private theorem recovers_single (a : V) : Recovers {Node.old a} := by
  intro x hx n hn
  have h1 : x (.old a) = 1 := by simpa using hx.2.2
  have hy : (fun v => ∑ m ∈ ({.old a} : Finset (Node V)), x m * nodeWeight m v) =
      nodeWeight (.old a) := by funext v; simp [h1]
  rw [hy]
  have hw : nodeWeight (.old a) ∈ weights ({a} : Finset V) :=
    nodeWeight_mem (K := univ) (show Node.IsValid univ (.old a) from trivial)
      fun v => by simp [nodeWeight]
  by_cases hna : n = .old a
  · subst hna
    simp [share, nodeWeight, oldShare, h1]
    norm_num
  obtain ⟨v, hv, hne⟩ : ∃ v, nodeWeight n v ≠ 0 ∧ v ≠ a := by
    cases n with
    | old d => exact ⟨d, by simp [nodeWeight], fun h => hna (h ▸ rfl)⟩
    | mid e =>
      obtain ⟨d, hd, hne⟩ := Finset.exists_mem_ne (by rw [hn.2]; norm_num) a
      exact ⟨d, by simp [nodeWeight, hd], hne⟩
    | inner s d =>
      obtain ⟨d', hd, hne⟩ := Finset.exists_mem_ne (s := s) (by rw [hn.2.1]; norm_num) a
      exact ⟨d', by simp only [nodeWeight, hd, if_true]; split_ifs <;> norm_num, hne⟩
  rw [share_eq_zero hn hw hv (hw.2.1 v (by simpa using hne)), hx.2.1 n (by simpa using hna)]

variable {K : Set (Finset V)}

private theorem exists_third {t e : Finset V} (ht : t.card = 3) (he : e.card = 2) (hsub : e ⊆ t)
    {a : V} (ha : a ∈ e) :
    ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ e = {a, b} ∧ t = {a, b, c} := by
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by rw [he]; norm_num) a
  obtain rfl : e = {a, b} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, ha, hb])
    (by rw [he, Finset.card_pair hba.symm])).symm
  obtain ⟨c, hc⟩ : ∃ c, t \ {a, b} = {c} :=
    Finset.card_eq_one.1 (by rw [Finset.card_sdiff_of_subset hsub, ht, he])
  have hc' : c ∈ t \ ({a, b} : Finset V) := hc ▸ Finset.mem_singleton_self c
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc'
  refine ⟨b, c, hba.symm, Ne.symm hc'.2.1, Ne.symm hc'.2.2, rfl, ?_⟩
  rw [← Finset.union_sdiff_of_subset hsub, hc]
  grind

private theorem recovers_of_isSmallTriangle {p q r : Node V} (h : IsSmallTriangle p q r)
    (hp : p.IsValid K) (hq : q.IsValid K) (hr : r.IsValid K) : Recovers {p, q, r} := by
  induction h with
  | corner a e t ha he =>
    obtain ⟨b, c, hab, hac, hbc, rfl, rfl⟩ := exists_third hr.2.1 hq.2 he ha
    exact recovers_corner hab hac hbc
  | side e t a b hab ha hb he =>
    obtain ⟨b', c, hab', hac, hbc, rfl, rfl⟩ := exists_third hq.2.1 hp.2 he ha
    obtain rfl : b = b' := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      exact hb.resolve_left hab.symm
    exact recovers_side hab hac hbc
  | middle t a b c hab hac hbc =>
    obtain rfl : t = {a, b, c} := (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hp.2.2, hq.2.2, hr.2.2])
      (by rw [hp.2.1]; simp [hab, hac, hbc])).symm
    exact recovers_middle hab hac hbc
  | @rotate x y z _ ih =>
    exact (ih hr hp hq).mono fun m hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
  | @swap x y z _ ih =>
    exact (ih hq hp hr).mono fun m hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto

private theorem recovers_pair {p q : FineVertex K} (h : (fineGraph K).Adj p q) :
    Recovers {p.1, q.1} := by
  have old_inner : ∀ {a : V} {t : Finset V}, t.card = 3 → a ∈ t →
      Recovers {Node.old a, .inner t a} := fun {a t} ht ha => by
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by rw [ht]; norm_num) a
    obtain ⟨b', c, h₁, h₂, h₃, -, rfl⟩ := exists_third (e := {a, b}) ht (Finset.card_pair hba.symm)
      (by simp [Finset.insert_subset_iff, ha, hb]) (Finset.mem_insert_self a _)
    exact (recovers_corner h₁ h₂ h₃).mono (by simp [Finset.insert_subset_iff])
  have mid_inner : ∀ {e t : Finset V} {a : V}, e.card = 2 → t.card = 3 → e ⊆ t → a ∈ e →
      Recovers {Node.mid e, .inner t a} := fun he ht hsub ha => by
    obtain ⟨b, c, h₁, h₂, h₃, rfl, rfl⟩ := exists_third ht he hsub ha
    exact (recovers_corner h₁ h₂ h₃).mono (by simp)
  have old_mid : ∀ {e : Finset V} {a : V}, e.card = 2 → a ∈ e →
      Recovers {Node.old a, .mid e} := fun {e a} he ha => by
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by rw [he]; norm_num) a
    rw [← Finset.eq_of_subset_of_card_le (s := {a, b}) (t := e)
      (by simp [Finset.insert_subset_iff, ha, hb]) (by rw [he, Finset.card_pair hba.symm])]
    exact recovers_half hba.symm
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  simp only [fineGraph_adj] at h
  cases p <;> cases q <;> simp only [Node.Adjacent] at h
  · exact old_mid hq.2 h
  · subst h; exact old_inner hq.2.1 hq.2.2
  · rw [Finset.pair_comm]; exact old_mid hp.2 h
  · exact mid_inner hp.2 hq.2.1 h.1 h.2
  · subst h; rw [Finset.pair_comm]; exact old_inner hp.2.1 hp.2.2
  · rw [Finset.pair_comm]; exact mid_inner hq.2 hp.2.1 h.1 h.2
  · obtain ⟨rfl, hne⟩ := h
    obtain ⟨b', c, h₁, h₂, h₃, he, rfl⟩ := exists_third hp.2.1 (e := {_, _})
      (Finset.card_pair hne) (by simp [Finset.insert_subset_iff, hp.2.2, hq.2.2])
      (Finset.mem_insert_self _ _)
    obtain rfl := (Finset.ext_iff.1 he b').2 (by simp) |> fun h => by
      simpa [h₁.symm] using h
    exact (recovers_middle h₁ h₂ h₃).mono (by simp [Finset.insert_subset_iff])

private theorem recovers_clique {τ : Finset (FineVertex K)}
    (hτ : τ ∈ simplices (cliques (fineGraph K))) :
    Recovers (τ.image Subtype.val) := by
  classical
  have single : ∀ p : FineVertex K, Recovers {p.1} := by
    rintro ⟨_ | e | ⟨t, a⟩, hp⟩
    · exact recovers_single _
    · obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [hp.2]; norm_num : 0 < (Finset.card _))
      obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by rw [hp.2]; norm_num) a
      obtain rfl : ({a, b} : Finset V) = e := Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, ha, hb]) (by rw [hp.2, Finset.card_pair hba.symm])
      exact (recovers_half hba.symm).mono (by simp)
    · obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (s := t) (by rw [hp.2.1]; norm_num) a
      obtain ⟨b', c, h₁, h₂, h₃, -, rfl⟩ := exists_third (e := {a, b}) hp.2.1
        (Finset.card_pair hba.symm) (by simp [Finset.insert_subset_iff, hp.2.2, hb])
        (Finset.mem_insert_self _ _)
      exact (recovers_corner h₁ h₂ h₃).mono (by simp)
  have hcard : τ.card ≤ 3 := hτ.elim (fun h => h.1) fun h => by omega
  have hadj : ∀ {p q}, p ∈ τ → q ∈ τ → p ≠ q → (fineGraph K).Adj p q := fun {p q} hp hq hne =>
    hτ.elim (fun h => h.2 hp hq hne) fun h => absurd (Finset.card_le_one.1 h.le p hp q hq) hne
  obtain h | h | h | h : τ.card = 0 ∨ τ.card = 1 ∨ τ.card = 2 ∨ τ.card = 3 := by omega
  · intro x hx
    simp [Finset.card_eq_zero.1 h, weights] at hx
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h
    simpa using single p
  · obtain ⟨p, q, hne, rfl⟩ := Finset.card_eq_two.1 h
    simpa using recovers_pair (hadj (by simp) (by simp) hne)
  · obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 h
    simpa using recovers_of_isSmallTriangle
      (isSmallTriangle_of_adj (hadj (by simp) (by simp) hpq) (hadj (by simp) (by simp) hqr)
        (hadj (by simp) (by simp) hpr)) p.2 q.2 r.2

/-- A weight gives the weight of each node of the simplex it lies on. -/
private theorem share_fineWeights {x : FineVertex K → ℝ} (hx : x ∈ body (cliques (fineGraph K)))
    (n : FineVertex K) : share (fineWeights x) n.1 = x n := by
  classical
  obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 hx
  let z : Node V → ℝ := Function.extend Subtype.val x 0
  have hz : ∀ m : FineVertex K, z m.1 = x m := fun m => Subtype.val_injective.extend_apply _ _ m
  have hzw : z ∈ weights (τ.image Subtype.val) := by
    refine ⟨fun m => ?_, fun m hm => ?_, ?_⟩
    · by_cases h : ∃ p : FineVertex K, p.1 = m
      · obtain ⟨p, rfl⟩ := h
        exact hz p ▸ hxτ.1 p
      · exact (Function.extend_apply' x (0 : Node V → ℝ) m h).ge
    · by_cases h : ∃ p : FineVertex K, p.1 = m
      · obtain ⟨p, rfl⟩ := h
        exact (hz p).trans (hxτ.2.1 p fun hp => hm (Finset.mem_image_of_mem _ hp))
      · exact Function.extend_apply' _ _ _ h
    · rw [Finset.sum_image Subtype.val_injective.injOn]
      exact (Finset.sum_congr rfl fun p _ => hz p).trans hxτ.2.2
  have := recovers_clique hτ z hzw n.1 (by
    obtain ⟨m, hm⟩ := n
    cases m <;> first | trivial | exact ⟨mem_univ _, hm.2⟩)
  rw [hz] at this
  convert this using 2
  funext v
  rw [fineWeights_eq_sum hxτ, Finset.sum_image Subtype.val_injective.injOn]
  exact Finset.sum_congr rfl fun p _ => by rw [hz]

/-- **The small triangles do not overlap.** -/
theorem injOn_fineWeights : InjOn (fineWeights (K := K)) (body (cliques (fineGraph K))) :=
  fun x hx y hy h => funext fun n => by
    rw [← share_fineWeights hx n, ← share_fineWeights hy n, h]

private theorem mem_of_nodeWeight {n : Node V} (hn : n.IsValid K) {v : V}
    (h : nodeWeight n v ≠ 0) :
    match n with | .old a => v = a | .mid e => v ∈ e | .inner t _ => v ∈ t := by
  cases n with
  | old a => simpa [nodeWeight] using h
  | mid e => simpa [nodeWeight] using h
  | inner t a =>
    obtain ⟨-, -, ha⟩ := hn
    show v ∈ t
    by_contra hv
    have hva : v ≠ a := fun e => hv (e ▸ ha)
    simp [nodeWeight, hv, hva] at h

/-- The nodes of a simplex of the subdivision lie in one simplex of the complex. -/
theorem exists_carrier {τ : Finset (FineVertex K)}
    (hτ : τ ∈ simplices (cliques (fineGraph K))) (hne : τ.Nonempty) :
    ∃ t, t ∈ simplices K ∧ ∀ n ∈ τ, ∀ v, nodeWeight n.1 v ≠ 0 → v ∈ t := by
  have hadj : ∀ {p q}, p ∈ τ → q ∈ τ → p ≠ q → p.1.Adjacent q.1 := fun {p q} hp hq hne =>
    hτ.elim (fun h => h.2 hp hq hne) fun h => absurd (Finset.card_le_one.1 h.le p hp q hq) hne
  by_cases hi : ∃ t a, ∃ p ∈ τ, p.1 = Node.inner t a
  · obtain ⟨t, a, ⟨_, hv⟩, hp, rfl⟩ := hi
    refine ⟨t, .inl hv.1, fun q hq v hw => ?_⟩
    by_cases e : q = ⟨_, hv⟩
    · subst e; exact mem_of_nodeWeight hv hw
    have hA := hadj hp hq (Ne.symm e)
    obtain ⟨q, hq'⟩ := q
    have hw' := mem_of_nodeWeight hq' hw
    cases q with
    | old d => simp only [Node.Adjacent] at hA hw'; subst hA hw'; exact hv.2.2
    | mid e => simp only [Node.Adjacent] at hA hw'; exact hA.1 hw'
    | inner s d => simp only [Node.Adjacent] at hA hw'; obtain ⟨rfl, -⟩ := hA; exact hw'
  by_cases hm : ∃ e, ∃ p ∈ τ, p.1 = Node.mid e
  · obtain ⟨e, ⟨_, hv⟩, hp, rfl⟩ := hm
    refine ⟨e, .inl hv.1, fun q hq v hw => ?_⟩
    by_cases e' : q = ⟨_, hv⟩
    · subst e'; exact mem_of_nodeWeight hv hw
    have hA := hadj hp hq (Ne.symm e')
    obtain ⟨q, hq'⟩ := q
    have hw' := mem_of_nodeWeight hq' hw
    cases q with
    | old d => simp only [Node.Adjacent] at hA hw'; subst hw'; exact hA
    | mid f => exact absurd hA id
    | inner s d => exact absurd ⟨s, d, _, hq, rfl⟩ hi
  obtain ⟨⟨p, hv⟩, hp⟩ := hne
  cases p with
  | old a =>
    refine ⟨{a}, .inr (Finset.card_singleton a), fun q hq v hw => Finset.mem_singleton.2 ?_⟩
    by_cases e : q = ⟨_, hv⟩
    · subst e; exact mem_of_nodeWeight hv hw
    have hA := hadj hp hq (Ne.symm e)
    obtain ⟨q, hq'⟩ := q
    cases q with
    | old d => exact absurd hA id
    | mid f => exact absurd ⟨f, _, hq, rfl⟩ hm
    | inner s d => exact absurd ⟨s, d, _, hq, rfl⟩ hi
  | mid e => exact absurd ⟨e, _, hp, rfl⟩ hm
  | inner t a => exact absurd ⟨t, a, _, hp, rfl⟩ hi

/-- The subdivision stays in the complex. -/
theorem mapsTo_fineWeights_body :
    MapsTo (fineWeights (K := K)) (body (cliques (fineGraph K))) (body K) := by
  intro x hx
  obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 hx
  obtain ⟨t, ht, hτt⟩ := exists_carrier hτ (Finset.nonempty_iff_ne_empty.2 fun h => by
    simp [h, weights] at hxτ)
  exact mem_biUnion ht (fineWeights_mem hxτ hτt)

private theorem mem_image_of_three {p q r : FineVertex K} (hpq : (fineGraph K).Adj p q)
    (hqr : (fineGraph K).Adj q r) (hpr : (fineGraph K).Adj p r) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1) {y : V → ℝ}
    (hy : ∀ v, y v = α * nodeWeight p.1 v + β * nodeWeight q.1 v + γ * nodeWeight r.1 v) :
    y ∈ fineWeights (K := K) '' body (cliques (fineGraph K)) := by
  classical
  let x : FineVertex K → ℝ := fun n => if n = p then α else if n = q then β else
    if n = r then γ else 0
  have hx : x ∈ weights {p, q, r} := by
    refine ⟨fun n => ?_, fun n hn => ?_, ?_⟩
    · simp only [x]; split_ifs <;> first | assumption | rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [x, hn.1, hn.2.1, hn.2.2]
    · simp [x, hpq.ne, hpr.ne, hqr.ne, hpq.ne', hpr.ne', hqr.ne', ← add_assoc, hsum]
  refine ⟨x, mem_biUnion (show _ ∈ simplices (cliques (fineGraph K)) from .inl
    ⟨Finset.card_le_three, ?_⟩) hx, funext fun v => ?_⟩
  · simp [SimpleGraph.isClique_insert, hpq, hpr, hqr]
  · rw [fineWeights_eq_sum hx, hy]
    simp [x, hpq.ne, hpr.ne, hqr.ne, hpq.ne', hpr.ne', hqr.ne', ← add_assoc]

/-- Each point of a triangle is on one of its small triangles. -/
private theorem mem_image_of_triangle (hK : IsClosedComplex K) {t : Finset V} (ht : t ∈ K)
    (h3 : t.card = 3) {y : V → ℝ} (hy : y ∈ weights t) :
    y ∈ fineWeights (K := K) '' body (cliques (fineGraph K)) := by
  -- the corners in an order in which the first is the largest and the third the smallest
  obtain ⟨a, b, c, hab, hac, hbc, rfl, hBA, hCB⟩ : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      t = {a, b, c} ∧ y b ≤ y a ∧ y c ≤ y b := by
    obtain ⟨a, ha, hmax⟩ := t.exists_max_image y (Finset.card_pos.1 (by omega))
    obtain ⟨c, hc, hmin⟩ := (t.erase a).exists_min_image y (Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem ha]; omega))
    obtain ⟨hca, hct⟩ := Finset.mem_erase.1 hc
    obtain ⟨b, hb⟩ : ∃ b, (t.erase a).erase c = {b} := Finset.card_eq_one.1 (by
      rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem ha]; omega)
    obtain ⟨hbc, hb'⟩ := Finset.mem_erase.1 (hb ▸ Finset.mem_singleton_self b)
    obtain ⟨hba, hbt⟩ := Finset.mem_erase.1 hb'
    refine ⟨a, b, c, Ne.symm hba, Ne.symm hca, hbc, ?_, hmax b hbt, hmin b hb'⟩
    exact (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha, hbt, hct])
      (by rw [h3, Finset.card_eq_three.2 ⟨a, b, c, Ne.symm hba, Ne.symm hca, hbc, rfl⟩])).symm
  have hsum : y a + y b + y c = 1 := by simpa [hab, hac, hbc, add_assoc] using hy.2.2
  have hout : ∀ v, v ≠ a → v ≠ b → v ≠ c → y v = 0 := fun v h₁ h₂ h₃ =>
    hy.2.1 v (by simp [h₁, h₂, h₃])
  have hC := hy.1 c
  let oldA : FineVertex K := ⟨.old a, trivial⟩
  let midAB : FineVertex K := ⟨.mid {a, b}, hK _ ht h3 _ (by simp [Finset.insert_subset_iff])
    (Finset.card_pair hab), Finset.card_pair hab⟩
  let innA : FineVertex K := ⟨.inner {a, b, c} a, ht, h3, by simp⟩
  let innB : FineVertex K := ⟨.inner {a, b, c} b, ht, h3, by simp⟩
  let innC : FineVertex K := ⟨.inner {a, b, c} c, ht, h3, by simp⟩
  have sub : ({a, b} : Finset V) ⊆ {a, b, c} := by simp [Finset.insert_subset_iff]
  have hA_AB : (fineGraph K).Adj oldA midAB := show a ∈ ({a, b} : Finset V) by simp
  have hAB_IA : (fineGraph K).Adj midAB innA := ⟨sub, by simp⟩
  have hA_IA : (fineGraph K).Adj oldA innA := show a = a from rfl
  have hAB_IB : (fineGraph K).Adj midAB innB := ⟨sub, by simp⟩
  have hIA_IB : (fineGraph K).Adj innA innB := ⟨rfl, hab⟩
  have hIB_IC : (fineGraph K).Adj innB innC := ⟨rfl, hbc⟩
  have hIA_IC : (fineGraph K).Adj innA innC := ⟨rfl, hac⟩
  by_cases h2 : (1 : ℝ) / 2 ≤ y a
  · refine mem_image_of_three hA_AB hAB_IA hA_IA (α := 2 * y a - 1) (β := 2 * y b - 2 * y c)
      (γ := 4 * y c) (by linarith) (by linarith) (by linarith) (by linarith) fun v => ?_
    by_cases h₁ : v = a
    · subst h₁; simp [oldA, midAB, innA, nodeWeight]; linarith
    by_cases h₂ : v = b
    · subst h₂; simp [oldA, midAB, innA, nodeWeight, hab.symm]; linarith
    by_cases h₃ : v = c
    · subst h₃; simp [oldA, midAB, innA, nodeWeight, hac.symm, hbc.symm]; linarith
    · simp [oldA, midAB, innA, nodeWeight, h₁, h₂, h₃, hout v h₁ h₂ h₃]
  by_cases h4 : y c < 1 / 4
  · refine mem_image_of_three hAB_IA hIA_IB hAB_IB (α := 1 - 4 * y c) (β := 2 - 4 * y b)
      (γ := 2 - 4 * y a) (by linarith) (by linarith) (by linarith) (by linarith) fun v => ?_
    by_cases h₁ : v = a
    · subst h₁; simp [innB, midAB, innA, nodeWeight, hab]; linarith
    by_cases h₂ : v = b
    · subst h₂; simp [innB, midAB, innA, nodeWeight, hab.symm]; linarith
    by_cases h₃ : v = c
    · subst h₃; simp [innB, midAB, innA, nodeWeight, hac.symm, hbc.symm]; linarith
    · simp [innB, midAB, innA, nodeWeight, h₁, h₂, h₃, hout v h₁ h₂ h₃]
  · refine mem_image_of_three hIA_IB hIB_IC hIA_IC (α := 4 * y a - 1) (β := 4 * y b - 1)
      (γ := 4 * y c - 1) (by linarith) (by linarith) (by linarith) (by linarith) fun v => ?_
    by_cases h₁ : v = a
    · subst h₁; simp [innA, innB, innC, nodeWeight, hab, hac]; linarith
    by_cases h₂ : v = b
    · subst h₂; simp [innA, innB, innC, nodeWeight, hab.symm, hbc]; linarith
    by_cases h₃ : v = c
    · subst h₃; simp [innA, innB, innC, nodeWeight, hac.symm, hbc.symm]; linarith
    · simp [innA, innB, innC, nodeWeight, h₁, h₂, h₃, hout v h₁ h₂ h₃]

/-- **The small triangles fill the complex.** -/
theorem image_fineWeights_body (hK : IsClosedComplex K) (hcard : ∀ t ∈ K, t.card ≤ 3) :
    fineWeights (K := K) '' body (cliques (fineGraph K)) = body K := by
  classical
  refine mapsTo_fineWeights_body.image_subset.antisymm fun y hy => ?_
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
  have ht3 : t.card ≤ 3 := ht.elim (hcard t) fun h => by omega
  have single : ∀ a, y ∈ weights ({a} : Finset V) →
      y ∈ fineWeights (K := K) '' body (cliques (fineGraph K)) := fun a hya => by
    let n : FineVertex K := ⟨.old a, trivial⟩
    have hx : (fun m => if m = n then (1 : ℝ) else 0) ∈ weights {n} :=
      ⟨fun m => by simp only; split_ifs <;> norm_num, fun m hm => if_neg (by simpa using hm),
        by simp⟩
    refine ⟨_, mem_biUnion (show _ ∈ simplices (cliques (fineGraph K)) from .inr
      (Finset.card_singleton n)) hx, funext fun v => ?_⟩
    rw [fineWeights_eq_sum hx]
    by_cases h : v = a
    · subst h; simpa [n, nodeWeight] using hya.2.2.symm
    · simp [n, nodeWeight, h, hya.2.1 v (by simpa using h)]
  have edge : ∀ a b, a ≠ b → ({a, b} : Finset V) ∈ K → y ∈ weights {a, b} → y b ≤ y a →
      y ∈ fineWeights (K := K) '' body (cliques (fineGraph K)) := fun a b hab he hye hle => by
    let oldA : FineVertex K := ⟨.old a, trivial⟩
    let midAB : FineVertex K := ⟨.mid {a, b}, he, Finset.card_pair hab⟩
    have hne : oldA ≠ midAB := fun h => by
      have h' : (oldA.1 : Node V) = midAB.1 := congrArg Subtype.val h
      simp [oldA, midAB] at h'
    have hsum : y a + y b = 1 := by simpa [hab] using hye.2.2
    let x : FineVertex K → ℝ := fun m =>
      if m = oldA then 2 * y a - 1 else if m = midAB then 2 * y b else 0
    have hx : x ∈ weights {oldA, midAB} := by
      refine ⟨fun m => ?_, fun m hm => ?_, ?_⟩
      · have := hye.1 b
        simp only [x]; split_ifs <;> linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [x, hm.1, hm.2]
      · rw [Finset.sum_pair hne]; simp [x, hne.symm]; linarith
    refine ⟨x, mem_biUnion (show _ ∈ simplices (cliques (fineGraph K)) from .inl
      (pair_mem_cliques (show (fineGraph K).Adj oldA midAB from Finset.mem_insert_self a _))) hx,
      funext fun v => ?_⟩
    rw [fineWeights_eq_sum hx]
    simp only [Finset.sum_pair hne, show x oldA = 2 * y a - 1 from if_pos rfl,
      show x midAB = 2 * y b from (if_neg hne.symm).trans (if_pos rfl)]
    by_cases h₁ : v = a
    · subst h₁; simp [oldA, midAB, nodeWeight]; linarith
    by_cases h₂ : v = b
    · subst h₂; simp [oldA, midAB, nodeWeight, hab.symm]; linarith
    · simp [oldA, midAB, nodeWeight, h₁, h₂, hye.2.1 v (by simp [h₁, h₂])]
  obtain h | h | h | h : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  · simp [Finset.card_eq_zero.1 h, weights] at hyt
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
    exact single a hyt
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
    have he : ({a, b} : Finset V) ∈ K := ht.resolve_right (by omega)
    rcases le_total (y b) (y a) with hle | hle
    · exact edge a b hab he hyt hle
    · exact edge b a hab.symm (Finset.pair_comm a b ▸ he) (Finset.pair_comm a b ▸ hyt) hle
  · exact mem_image_of_triangle hK (ht.resolve_right (by omega)) h hyt

end FinePattern

end
