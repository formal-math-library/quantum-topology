/-
Crossingless grids of degrees: an induction principle and stability under destabilisation.
-/
import Canon.Lemmas.Dowlin.Commute

/-!
# Crossingless grids of degrees

Give every cell of the grid of size `n` a degree such that every row and every column has total
degree two, and call the grid crossingless if no horizontal segment between two cells of positive
degree of one row strictly crosses a vertical one (`Grid.IsCrossingless`).  Such a grid has two
cells of degree one side by side in a row, or a cell of degree two, unless two adjacent columns
with disjoint spans can be exchanged to make a U-turn narrower.

* `Grid.IsCrossingless.induction_on`: the induction principle.
* `Grid.IsCrossingless.deleteRowDegree`: deleting a row whose total degree lies in two adjacent
  columns and merging these columns keeps the grid crossingless.
* `Grid.deleteRowDegree_apply`: the merged degrees, read on the fibres of the merge as for
  `Grid.mergeWeight`.
-/

open Finset

namespace Grid

/-- Every row and column has total degree two and no horizontal segment between cells of positive
degree strictly crosses a vertical one. -/
structure IsCrossingless {n : ℕ} (d : Fin n × Fin n → ℕ) : Prop where
  /-- The total degree of a row. -/
  row_sum : ∀ j, ∑ x, d (x, j) = 2
  /-- The total degree of a column. -/
  col_sum : ∀ x, ∑ j, d (x, j) = 2
  /-- Segments do not cross. -/
  noCrossing : ∀ a b c s j t, 0 < d (a, j) → 0 < d (b, j) → 0 < d (c, s) → 0 < d (c, t) →
    a < c → c < b → s < j → j < t → False

/-- The degrees with the row `r` deleted and the columns over the column `c` merged. -/
def deleteRowDegree {n : ℕ} (c : Fin n) (r : Fin (n + 1))
    (d : Fin (n + 1) × Fin (n + 1) → ℕ) (q : Fin n × Fin n) : ℕ :=
  ∑ l ∈ univ.filter (fun l => c.predAbove l = q.1), d (l, r.succAbove q.2)

/-- The two columns merged into the column `k`. -/
theorem predAbove_eq_self_iff {m : ℕ} (k : Fin m) (l : Fin (m + 1)) :
    k.predAbove l = k ↔ l = k.castSucc ∨ l = k.succ := by
  constructor
  · intro e
    simp only [Fin.predAbove, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at e ⊢
    split_ifs at e with hl <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred,
      Fin.coe_castPred] at hl e <;> omega
  · rintro (rfl | rfl) <;> simp

/-- Away from the two merged columns the merge is injective. -/
theorem eq_of_predAbove_eq_of_ne {m : ℕ} {k : Fin m} {l l' : Fin (m + 1)}
    (h : k.predAbove l = k.predAbove l') (hk : k.predAbove l ≠ k) : l = l' := by
  have h' : k.predAbove l' ≠ k := fun e => hk (h.trans e)
  rw [Ne, predAbove_eq_self_iff, not_or] at hk h'
  by_cases h1 : k.castSucc < l <;> by_cases h2 : k.castSucc < l' <;>
    simp only [Fin.predAbove, h1, h2, dif_pos, dif_neg, not_false_eq_true, Fin.ext_iff,
      Fin.val_pred, Fin.coe_castPred] at h <;>
    simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega

namespace IsCrossingless

variable {n : ℕ} {d : Fin n × Fin n → ℕ}

/-- Two positive values that add up to at most two exclude a third. -/
private theorem eq_or_eq {f : Fin n → ℕ} (hf : ∑ x, f x = 2) {a b x : Fin n} (ha : 0 < f a)
    (hb : 0 < f b) (hab : a ≠ b) (hx : 0 < f x) : x = a ∨ x = b := by
  by_contra h
  simp only [not_or] at h
  have hs : ∑ y ∈ ({a, b, x} : Finset (Fin n)), f y ≤ ∑ y, f y :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert (by simp [hab, Ne.symm h.1]), sum_insert (by simp [Ne.symm h.2]),
    sum_singleton, hf] at hs
  omega

/-- A positive value other than two has a companion. -/
private theorem exists_ne_pos {f : Fin n → ℕ} (hf : ∑ x, f x = 2) {a : Fin n} (h2 : f a ≠ 2) :
    ∃ b, b ≠ a ∧ 0 < f b := by
  by_contra h
  simp only [not_exists, not_and, not_lt, Nat.le_zero] at h
  exact h2 ((Fintype.sum_eq_single a h).symm.trans hf)

/-- A U-turn: two cells of positive degree of one row whose columns continue upwards. -/
private def UTurn (d : Fin n × Fin n → ℕ) (k : ℕ) : Prop :=
  ∃ a b r ea eb : Fin n, a < b ∧ (b : ℕ) ≤ a + k ∧ 0 < d (a, r) ∧ 0 < d (b, r) ∧ 0 < d (a, ea) ∧
    0 < d (b, eb) ∧ r < ea ∧ r < eb

/-- The lowest row of a grid without double cells is a U-turn. -/
private theorem exists_uTurn {d : Fin (n + 1) × Fin (n + 1) → ℕ} (h : IsCrossingless d)
    (h2 : ∀ p, d p ≠ 2) : ∃ k, UTurn d k := by
  obtain ⟨a, -, ha⟩ := exists_ne_pos (h.row_sum 0) (a := 0) (h2 _)
  obtain ⟨b, hba, hb⟩ := exists_ne_pos (h.row_sum 0) (a := a) (h2 _)
  obtain ⟨ea, hea, hea'⟩ := exists_ne_pos (h.col_sum a) (a := 0) (h2 _)
  obtain ⟨eb, heb, heb'⟩ := exists_ne_pos (h.col_sum b) (a := 0) (h2 _)
  rcases lt_or_gt_of_ne hba with hlt | hlt
  · exact ⟨n + 1, b, a, 0, eb, ea, hlt, by omega, hb, ha, heb', hea', Fin.pos_iff_ne_zero.2 heb,
      Fin.pos_iff_ne_zero.2 hea⟩
  · exact ⟨n + 1, a, b, 0, ea, eb, hlt, by omega, ha, hb, hea', heb', Fin.pos_iff_ne_zero.2 hea,
      Fin.pos_iff_ne_zero.2 heb⟩

/-- Inside a U-turn of minimal width, below its shorter side, there is no mark. -/
private theorem box_empty (h : IsCrossingless d) (h2 : ∀ p, d p ≠ 2) {a b r ea eb : Fin n}
    (ha : 0 < d (a, r)) (hb : 0 < d (b, r)) (hea : 0 < d (a, ea)) (heb : 0 < d (b, eb))
    (hra : r < ea) (hrb : r < eb)
    (hmin : ∀ k, UTurn d k → (b : ℕ) ≤ a + k) {x j : Fin n} (hax : a < x) (hxb : x < b)
    (hrj : r < j) (hja : j < ea) (hjb : j < eb) : d (x, j) = 0 := by
  by_contra hd
  let S : Finset (Fin n × Fin n) := univ.filter fun p =>
    a < p.1 ∧ p.1 < b ∧ r < p.2 ∧ p.2 < ea ∧ p.2 < eb ∧ 0 < d p
  have hS : S.Nonempty := ⟨(x, j), by simp [S, hax, hxb, hrj, hja, hjb, Nat.pos_of_ne_zero hd]⟩
  obtain ⟨⟨y, m⟩, hy, hlow⟩ := S.exists_min_image (fun p => p.2) hS
  simp only [S, mem_filter, mem_univ, true_and, Prod.forall] at hy hlow
  obtain ⟨hay, hyb, hrm, hma, hmb, hdy⟩ := hy
  -- marks of the lowest row continue upwards
  have up : ∀ z, a < z → z < b → 0 < d (z, m) → ∃ e, m < e ∧ 0 < d (z, e) := by
    intro z haz hzb hz
    obtain ⟨e, hem, he⟩ := exists_ne_pos (h.col_sum z) (a := m) (h2 _)
    refine ⟨e, lt_of_le_of_ne (le_of_not_gt fun hlt => ?_) hem.symm, he⟩
    rcases lt_trichotomy e r with her | her | her
    · exact h.noCrossing a b z e r m ha hb he hz haz hzb her hrm
    · subst her
      rcases eq_or_eq (h.row_sum e) ha hb (ne_of_lt (haz.trans hzb)) he with rfl | rfl
      · exact lt_irrefl _ haz
      · exact lt_irrefl _ hzb
    · exact absurd (hlow z e ⟨haz, hzb, her, hlt.trans hma, hlt.trans hmb, he⟩) (not_le.2 hlt)
  obtain ⟨z, hzy, hz⟩ := exists_ne_pos (h.row_sum m) (a := y) (h2 _)
  have haz : a < z := by
    rcases lt_trichotomy z a with hlt | hlt | hlt
    · exact (h.noCrossing z y a r m ea hz hdy ha hea hlt hay hrm hma).elim
    · subst hlt
      rcases eq_or_eq (h.col_sum z) ha hea (ne_of_lt hra) hz with e | e
      · exact absurd e (ne_of_gt hrm)
      · exact absurd e (ne_of_lt hma)
    · exact hlt
  have hzb : z < b := by
    rcases lt_trichotomy z b with hlt | hlt | hlt
    · exact hlt
    · subst hlt
      rcases eq_or_eq (h.col_sum z) hb heb (ne_of_lt hrb) hz with e | e
      · exact absurd e (ne_of_gt hrm)
      · exact absurd e (ne_of_lt hmb)
    · exact (h.noCrossing y z b r m eb hdy hz hb heb hyb hlt hrm hmb).elim
  obtain ⟨ey, hey, hey'⟩ := up y hay hyb hdy
  obtain ⟨ez, hez, hez'⟩ := up z haz hzb hz
  rcases lt_or_gt_of_ne hzy with hlt | hlt
  · have := hmin ((y : ℕ) - z) ⟨z, y, m, ez, ey, hlt, by omega, hz, hdy, hez', hey', hez, hey⟩
    omega
  · have := hmin ((z : ℕ) - y) ⟨y, z, m, ey, ez, hlt, by omega, hdy, hz, hey', hez', hey, hez⟩
    omega

/-- Exchanging two adjacent columns with disjoint spans keeps a grid crossingless. -/
theorem swapWeight (h : IsCrossingless d) {i j : Fin n} (hij : (i : ℕ) + 1 = j)
    (hsep : (∀ s t, 0 < d (i, s) → 0 < d (j, t) → s < t) ∨
      ∀ s t, 0 < d (i, s) → 0 < d (j, t) → t < s) :
    IsCrossingless (swapWeight i j d) := by
  refine ⟨fun m => ?_, fun x => by simpa [Grid.swapWeight] using h.col_sum (Equiv.swap i j x), ?_⟩
  · rw [← h.row_sum m, ← Equiv.sum_comp (Equiv.swap i j)]
    simp [Grid.swapWeight]
  · intro a b c s m t ha hb hs ht hac hcb hsm hmt
    simp only [Grid.swapWeight] at ha hb hs ht
    have hord : ∀ u v : Fin n, u < v → ¬(u = i ∧ v = j) → Equiv.swap i j u < Equiv.swap i j v := by
      intro u v huv hne
      simp only [Equiv.swap_apply_def, Fin.lt_def] at huv ⊢
      simp only [Fin.ext_iff] at hne ⊢
      split_ifs <;> omega
    by_cases h1 : a = i ∧ c = j
    · obtain ⟨rfl, rfl⟩ := h1
      rw [Equiv.swap_apply_left] at ha
      rw [Equiv.swap_apply_right] at hs ht
      rcases hsep with hs' | hs'
      · exact absurd (hs' t m ht ha) (lt_asymm hmt)
      · exact absurd (hs' s m hs ha) (lt_asymm hsm)
    by_cases h2 : c = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h2
      rw [Equiv.swap_apply_right] at hb
      rw [Equiv.swap_apply_left] at hs ht
      rcases hsep with hs' | hs'
      · exact absurd (hs' m s hb hs) (lt_asymm hsm)
      · exact absurd (hs' m t hb ht) (lt_asymm hmt)
    exact h.noCrossing _ _ _ s m t ha hb hs ht (hord a c hac h1) (hord c b hcb h2) hsm hmt

/-- An adjacent pair of columns carrying the whole degree of a row. -/
private theorem destabilisable_of_adjacent {d : Fin (n + 2) × Fin (n + 2) → ℕ}
    {x y r : Fin (n + 2)} (hxy : (x : ℕ) + 1 = y) (hsum : d (x, r) + d (y, r) = 2) :
    ∃ c j : Fin (n + 1), d (c.castSucc, j.castSucc) + d (c.succ, j.castSucc) = 2 ∨
      d (c.castSucc, j.succ) + d (c.succ, j.succ) = 2 := by
  have hy := y.isLt
  have hx : (x : ℕ) < n + 1 := by omega
  obtain rfl : y = (⟨x, hx⟩ : Fin (n + 1)).succ := Fin.ext hxy.symm
  induction r using Fin.lastCases with
  | last =>
    refine ⟨⟨x, hx⟩, Fin.last n, Or.inr ?_⟩
    rw [Fin.succ_last]
    exact hsum
  | cast j => exact ⟨⟨x, hx⟩, j, Or.inl hsum⟩

/-- One step: destabilisation, or a commutation that makes a U-turn narrower. -/
private theorem step {d : Fin (n + 2) × Fin (n + 2) → ℕ} (h : IsCrossingless d) (k : ℕ)
    (hk : UTurn d k) (h2 : ∀ p, d p ≠ 2) :
    (∃ c j : Fin (n + 1), d (c.castSucc, j.castSucc) + d (c.succ, j.castSucc) = 2 ∨
      d (c.castSucc, j.succ) + d (c.succ, j.succ) = 2) ∨
    ∃ i j ra rb : Fin (n + 2), (i : ℕ) + 1 = j ∧ ra ≠ rb ∧
      (∀ ρ, InArc ra rb ρ → d (i, ρ) = 0) ∧ (∀ ρ, InArc rb ra ρ → d (j, ρ) = 0) ∧
      IsCrossingless (Grid.swapWeight i j d) ∧ ∃ k' < k, UTurn (Grid.swapWeight i j d) k' := by
  classical
  let w := Nat.find (⟨k, hk⟩ : ∃ k, UTurn d k)
  obtain ⟨a, b, r, ea, eb, hab, hle, ha, hb, hea, heb, hra, hrb⟩ :=
    Nat.find_spec (⟨k, hk⟩ : ∃ k, UTurn d k)
  have hwk : w ≤ k := Nat.find_min' _ hk
  have hmin : ∀ k', UTurn d k' → (b : ℕ) ≤ a + k' := fun k' hk' =>
    hle.trans (Nat.add_le_add_left (Nat.find_min' _ hk') _)
  have box := fun {x j : Fin (n + 2)} =>
    box_empty h h2 ha hb hea heb hra hrb hmin (x := x) (j := j)
  have hwidth : (b : ℕ) - a ≤ k := by omega
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fin.lt_def.1 hab)) with hone | hwide
  · refine Or.inl (destabilisable_of_adjacent (x := a) (y := b) (r := r) hone ?_)
    have := h.row_sum r
    have h1 : d (a, r) + d (b, r) ≤ ∑ x, d (x, r) :=
      Finset.add_le_sum (f := fun x => d (x, r)) (fun x _ => Nat.zero_le _)
          (mem_univ a) (mem_univ b) (ne_of_lt hab)
    omega
  -- a column inside meets neither the row of the U-turn nor the box
  have inner : ∀ x e, a < x → x < b → r < e → e ≤ ea → e ≤ eb → d (x, e) = 0 →
      (∀ s, 0 < d (x, s) → s < r) ∨ ∀ s, 0 < d (x, s) → e < s := by
    intro x e hax hxb hre hea' heb' hd0
    have hout : ∀ s, 0 < d (x, s) → s < r ∨ e < s := by
      intro s hs
      rcases lt_trichotomy s r with hsr | hsr | hsr
      · exact Or.inl hsr
      · subst hsr
        rcases eq_or_eq (h.row_sum s) ha hb (ne_of_lt hab) hs with rfl | rfl
        · exact absurd hax (lt_irrefl _)
        · exact absurd hxb (lt_irrefl _)
      · rcases lt_trichotomy s e with hse | hse | hse
        · have := box hax hxb hsr (lt_of_lt_of_le hse hea') (lt_of_lt_of_le hse heb')
          omega
        · subst hse
          omega
        · exact Or.inr hse
    by_cases hall : ∀ s, 0 < d (x, s) → s < r
    · exact Or.inl hall
    · refine Or.inr fun s hs => ?_
      simp only [not_forall, not_lt] at hall
      obtain ⟨t, ht, htr⟩ := hall
      rcases hout s hs with hsr | hse
      · refine (h.noCrossing a b x s r t ha hb hs ht hax hxb hsr (lt_of_le_of_ne htr ?_)).elim
        rintro rfl
        rcases hout r ht with h' | h' <;> omega
      · exact hse
  -- the next row cyclically
  have hnext : ∀ e : Fin (n + 2), r < e → ∀ x, a < x → x < b →
      (∀ s, 0 < d (x, s) → s < r) ∨ (∀ s, 0 < d (x, s) → e < s) →
      ∃ q : Fin (n + 2), q ≠ r ∧ (∀ ρ, InArc r q ρ ↔ r ≤ ρ ∧ ρ ≤ e) ∧
        ∀ ρ, InArc q r ρ ↔ ¬(r ≤ ρ ∧ ρ ≤ e) := by
    intro e hre x _ _ hspan
    obtain ⟨s, -, hs⟩ := exists_ne_pos (h.col_sum x) (a := x) (h2 _)
    by_cases he : (e : ℕ) + 1 < n + 2
    · refine ⟨⟨e + 1, he⟩, fun hq => ?_, fun ρ => ?_, fun ρ => ?_⟩
      · have := Fin.ext_iff.1 hq
        simp only [Fin.lt_def] at hre
        change (e : ℕ) + 1 = r at this
        omega
      all_goals
        simp only [InArc, Fin.lt_def, Fin.le_def] at hre ⊢
        omega
    · have hr0 : 0 < (r : ℕ) := by
        rcases hspan with hl | hl
        · exact (Nat.zero_le _).trans_lt (Fin.lt_def.1 (hl s hs))
        · exact absurd (Fin.lt_def.1 (hl s hs)) (by have := s.isLt; omega)
      refine ⟨⟨0, by omega⟩, fun hq => ?_, fun ρ => ?_, fun ρ => ?_⟩
      · have := Fin.ext_iff.1 hq
        change 0 = (r : ℕ) at this
        omega
      all_goals
        have := ρ.isLt
        simp only [InArc, Fin.lt_def, Fin.le_def] at hre ⊢
        omega
  -- the marks of the two sides
  have hcola : ∀ s, 0 < d (a, s) → s = r ∨ s = ea := fun s hs =>
    eq_or_eq (h.col_sum a) ha hea (ne_of_lt hra) hs
  have hcolb : ∀ s, 0 < d (b, s) → s = r ∨ s = eb := fun s hs =>
    eq_or_eq (h.col_sum b) hb heb (ne_of_lt hrb) hs
  have hbn := b.isLt
  rcases le_total eb ea with hle' | hle'
  · -- move the right side to the left
    have hi : (b : ℕ) - 1 < n + 2 := by omega
    let i : Fin (n + 2) := ⟨b - 1, hi⟩
    have hij : (i : ℕ) + 1 = b := by simp only [i]; omega
    have hai : a < i := Fin.lt_def.2 (by simp only [i]; omega)
    have hib : i < b := Fin.lt_def.2 (by omega)
    by_cases hd0 : d (i, eb) = 0
    swap
    · refine Or.inl (destabilisable_of_adjacent (x := i) (y := b) (r := eb) hij ?_)
      have := h.row_sum eb
      have h1 : d (i, eb) + d (b, eb) ≤ ∑ x, d (x, eb) :=
        Finset.add_le_sum (f := fun x => d (x, eb)) (fun x _ => Nat.zero_le _)
          (mem_univ i) (mem_univ b) (ne_of_lt hib)
      omega
    have hspan := inner i eb hai hib hrb hle' le_rfl hd0
    obtain ⟨q, hqr, hq1, hq2⟩ := hnext eb hrb i hai hib hspan
    refine Or.inr ⟨i, b, r, q, hij, hqr.symm, fun ρ hρ => ?_, fun ρ hρ => ?_, ?_, ?_⟩
    · rw [hq1] at hρ
      by_contra hne
      rcases hspan with hl | hl <;>
        have := hl ρ (Nat.pos_of_ne_zero hne) <;> omega
    · rw [hq2] at hρ
      by_contra hne
      rcases hcolb ρ (Nat.pos_of_ne_zero hne) with rfl | rfl <;> omega
    · refine h.swapWeight hij (hspan.imp (fun hl s t hs ht => ?_) fun hl s t hs ht => ?_)
      · rcases hcolb t ht with rfl | rfl <;> have := hl s hs <;> omega
      · rcases hcolb t ht with rfl | rfl <;> have := hl s hs <;> omega
    · refine ⟨(b : ℕ) - a - 1, by omega, a, i, r, ea, eb, hai, by simp only [i]; omega, ?_, ?_, ?_,
        ?_, hra, hrb⟩ <;>
        simp only [Grid.swapWeight, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (ne_of_lt hai) (ne_of_lt hab)] <;> assumption
  · -- move the left side to the right
    let j : Fin (n + 2) := ⟨a + 1, by omega⟩
    have hij : (a : ℕ) + 1 = j := rfl
    have haj : a < j := Fin.lt_def.2 (by simp only [j]; omega)
    have hjb : j < b := Fin.lt_def.2 (by simp only [j]; omega)
    by_cases hd0 : d (j, ea) = 0
    swap
    · refine Or.inl (destabilisable_of_adjacent (x := a) (y := j) (r := ea) hij ?_)
      have := h.row_sum ea
      have h1 : d (a, ea) + d (j, ea) ≤ ∑ x, d (x, ea) :=
        Finset.add_le_sum (f := fun x => d (x, ea)) (fun x _ => Nat.zero_le _)
          (mem_univ a) (mem_univ j) (ne_of_lt haj)
      omega
    have hspan := inner j ea haj hjb hra le_rfl hle' hd0
    obtain ⟨q, hqr, hq1, hq2⟩ := hnext ea hra j haj hjb hspan
    refine Or.inr ⟨a, j, q, r, hij, hqr, fun ρ hρ => ?_, fun ρ hρ => ?_, ?_, ?_⟩
    · rw [hq2] at hρ
      by_contra hne
      rcases hcola ρ (Nat.pos_of_ne_zero hne) with rfl | rfl <;> omega
    · rw [hq1] at hρ
      by_contra hne
      rcases hspan with hl | hl <;>
        have := hl ρ (Nat.pos_of_ne_zero hne) <;> omega
    · refine h.swapWeight hij (hspan.symm.imp (fun hl s t hs ht => ?_) fun hl s t hs ht => ?_)
      · rcases hcola s hs with rfl | rfl <;> have := hl t ht <;> omega
      · rcases hcola s hs with rfl | rfl <;> have := hl t ht <;> omega
    · refine ⟨(b : ℕ) - a - 1, by omega, j, b, r, ea, eb, hjb, by simp only [j]; omega, ?_, ?_, ?_,
        ?_, hra, hrb⟩ <;>
        simp only [Grid.swapWeight, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (ne_of_gt hab) (ne_of_gt hjb)] <;> assumption

/-- **Induction on crossingless grids.**  A property holds for all crossingless grids if it holds
for those with a row whose degree lies in two adjacent columns, and passes back along the exchange
of two adjacent columns with disjoint spans. -/
theorem induction_on {n : ℕ} {P : (Fin (n + 2) × Fin (n + 2) → ℕ) → Prop}
    (base : ∀ d, IsCrossingless d →
      (∃ c j : Fin (n + 1), d (c.castSucc, j.castSucc) + d (c.succ, j.castSucc) = 2 ∨
        d (c.castSucc, j.succ) + d (c.succ, j.succ) = 2) → P d)
    (swap : ∀ (d : Fin (n + 2) × Fin (n + 2) → ℕ) (i j ra rb : Fin (n + 2)), IsCrossingless d →
      (i : ℕ) + 1 = j → ra ≠ rb → (∀ ρ, InArc ra rb ρ → d (i, ρ) = 0) →
      (∀ ρ, InArc rb ra ρ → d (j, ρ) = 0) → IsCrossingless (Grid.swapWeight i j d) →
      P (Grid.swapWeight i j d) → P d)
    {d : Fin (n + 2) × Fin (n + 2) → ℕ} (h : IsCrossingless d) : P d := by
  have adj : ∀ d, IsCrossingless d → (∃ p, d p = 2) →
      ∃ c j : Fin (n + 1), d (c.castSucc, j.castSucc) + d (c.succ, j.castSucc) = 2 ∨
        d (c.castSucc, j.succ) + d (c.succ, j.succ) = 2 := by
    rintro d hd ⟨⟨x, r⟩, hp⟩
    have hzero : ∀ y, y ≠ x → d (y, r) = 0 := fun y hy => by
      have h1 : d (y, r) + d (x, r) ≤ ∑ z, d (z, r) :=
        Finset.add_le_sum (f := fun z => d (z, r)) (fun z _ => Nat.zero_le _) (mem_univ y)
          (mem_univ x) hy
      rw [hd.row_sum r] at h1
      omega
    by_cases hx : (x : ℕ) + 1 < n + 2
    · refine destabilisable_of_adjacent (x := x) (y := ⟨x + 1, hx⟩) (r := r) rfl ?_
      rw [hp, hzero _ fun e => by simpa using congrArg Fin.val e]
    · have hx' : (x : ℕ) - 1 < n + 2 := by omega
      refine destabilisable_of_adjacent (x := ⟨x - 1, hx'⟩) (y := x) (r := r)
        (by change (x : ℕ) - 1 + 1 = x; omega) ?_
      rw [hp, hzero _ fun e => by
        have := congrArg Fin.val e
        change (x : ℕ) - 1 = x at this
        omega]
  suffices key : ∀ k d, IsCrossingless d → UTurn d k → P d by
    by_cases hp : ∃ p, d p = 2
    · exact base d h (adj d h hp)
    · obtain ⟨k, hk⟩ := exists_uTurn h (fun p hd => hp ⟨p, hd⟩)
      exact key k d h hk
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d hd hk
    by_cases hp : ∃ p, d p = 2
    · exact base d hd (adj d hd hp)
    rcases step hd k hk (fun p h => hp ⟨p, h⟩) with
      hb | ⟨i, j, ra, rb, hij, hab, hi, hj, hd', k', hk', hu⟩
    · exact base d hd hb
    · exact swap d i j ra rb hd hij hab hi hj hd' (ih k' hk' _ hd' hu)

/-- **Destabilisation keeps a grid crossingless.** -/
theorem deleteRowDegree {n : ℕ} {d : Fin (n + 1) × Fin (n + 1) → ℕ} (h : IsCrossingless d)
    {c : Fin n} {r : Fin (n + 1)} (hr : d (c.castSucc, r) + d (c.succ, r) = 2) :
    IsCrossingless (Grid.deleteRowDegree c r d) := by
  have hne : c.castSucc ≠ c.succ := ne_of_lt Fin.castSucc_lt_succ
  have hfib := predAbove_eq_self_iff c
  have hoff : ∀ l, c.predAbove l ≠ c → d (l, r) = 0 := by
    intro l hl
    by_contra hd
    rw [Ne, hfib, not_or] at hl
    have h1 : ∑ y ∈ ({c.castSucc, c.succ, l} : Finset (Fin (n + 1))), d (y, r) ≤ ∑ y, d (y, r) :=
      sum_le_sum_of_subset (subset_univ _)
    rw [sum_insert (by simp [hne, Ne.symm hl.1]), sum_insert (by simp [Ne.symm hl.2]),
      sum_singleton, h.row_sum r] at h1
    omega
  have hpos : ∀ q, 0 < Grid.deleteRowDegree c r d q →
      ∃ l, c.predAbove l = q.1 ∧ 0 < d (l, r.succAbove q.2) := by
    intro q hq
    obtain ⟨l, hl, hne'⟩ := exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 hq)
    exact ⟨l, (mem_filter.1 hl).2, Nat.pos_of_ne_zero hne'⟩
  refine ⟨fun y => ?_, fun x => ?_, ?_⟩
  · refine Eq.trans ?_ (h.row_sum (r.succAbove y))
    exact sum_fiberwise univ c.predAbove fun l => d (l, r.succAbove y)
  · simp only [Grid.deleteRowDegree]
    rw [sum_comm]
    have hs : ∀ l, ∑ y, d (l, r.succAbove y) = 2 - d (l, r) := fun l => by
      have := Fin.sum_univ_succAbove (fun y => d (l, y)) r
      rw [h.col_sum l] at this
      omega
    simp only [hs]
    by_cases hx : x = c
    · subst hx
      rw [show (univ.filter fun l => x.predAbove l = x) = {x.castSucc, x.succ} by
        ext l; simp [hfib l], sum_pair hne]
      omega
    · obtain ⟨l, rfl⟩ : ∃ l, c.predAbove l = x :=
        ⟨c.castSucc.succAbove x, c.predAbove_succAbove x⟩
      have huniq : ∀ l', c.predAbove l' = c.predAbove l → l' = l := fun l' e =>
        eq_of_predAbove_eq_of_ne e (e ▸ hx)
      rw [show (univ.filter fun l' => c.predAbove l' = c.predAbove l) = {l} by
        ext l'; simpa using ⟨huniq l', fun e => by rw [e]⟩, sum_singleton, hoff l hx]
  · intro a b x s y t ha hb hs ht hax hxb hsy hyt
    obtain ⟨la, hla, hda⟩ := hpos (a, y) ha
    obtain ⟨lb, hlb, hdb⟩ := hpos (b, y) hb
    obtain ⟨ls, hls, hds⟩ := hpos (x, s) hs
    obtain ⟨lt', hlt, hdt⟩ := hpos (x, t) ht
    simp only at hla hlb hls hlt hda hdb hds hdt
    have hsy' : r.succAbove s < r.succAbove y := Fin.succAbove_lt_succAbove_iff.2 hsy
    have hyt' : r.succAbove y < r.succAbove t := Fin.succAbove_lt_succAbove_iff.2 hyt
    have hleft : ∀ l, c.predAbove l = x → la < l ∧ l < lb := by
      intro l hl
      refine ⟨lt_of_not_ge fun hge => ?_, lt_of_not_ge fun hge => ?_⟩
      · have := Fin.predAbove_right_monotone c hge
        rw [hl, hla] at this
        exact (not_le.2 hax) this
      · have := Fin.predAbove_right_monotone c hge
        rw [hl, hlb] at this
        exact (not_le.2 hxb) this
    by_cases hst : ls = lt'
    · subst hst
      exact h.noCrossing la lb ls _ _ _ hda hdb hds hdt (hleft ls hls).1 (hleft ls hls).2 hsy' hyt'
    · have hxc : x = c := by
        by_contra hx
        exact hst (eq_of_predAbove_eq_of_ne (hls.trans hlt.symm) (hls ▸ hx))
      subst hxc
      have hone : ∀ l y', x.predAbove l = x → y' ≠ r → 0 < d (l, y') → d (l, r) ≤ 1 := by
        intro l y' _ hy' hd
        have h1 : d (l, y') + d (l, r) ≤ ∑ z, d (l, z) :=
          Finset.add_le_sum (f := fun z => d (l, z)) (fun z _ => Nat.zero_le _)
            (mem_univ y') (mem_univ r) hy'
        rw [h.col_sum l] at h1
        omega
      have h1 := hone ls _ hls (Fin.succAbove_ne r s) hds
      have h2 := hone lt' _ hlt (Fin.succAbove_ne r t) hdt
      have hboth : 0 < d (ls, r) ∧ 0 < d (lt', r) := by
        rcases (hfib ls).1 hls with rfl | rfl <;> rcases (hfib lt').1 hlt with rfl | rfl <;>
          first
            | exact absurd rfl hst
            | omega
      rcases lt_or_gt_of_ne (Fin.succAbove_ne r y) with hr' | hr'
      · exact h.noCrossing la lb ls _ _ r hda hdb hds hboth.1 (hleft ls hls).1 (hleft ls hls).2
          hsy' hr'
      · exact h.noCrossing la lb lt' r _ _ hda hdb hboth.2 hdt (hleft lt' hlt).1 (hleft lt' hlt).2
          hr' hyt'

end IsCrossingless

/-- The merged degrees on the fibres of the merge of the four cells at the point `(c.succ,
j.succ)`, for `r` either row of the block: outside the block the cells of the fibre, and at the
centre the two cells of the block that are not in the row `r`. -/
theorem deleteRowDegree_apply {n : ℕ} {d : Fin (n + 1) × Fin (n + 1) → ℕ}
    (h : IsCrossingless d) {c j : Fin n} {r : Fin (n + 1)} (hrj : r = j.castSucc ∨ r = j.succ)
    (hr : d (c.castSucc, r) + d (c.succ, r) = 2) (q : Fin n × Fin n) :
    deleteRowDegree c r d q =
      (∑ p ∈ univ.filter (fun p : Fin (n + 1) × Fin (n + 1) =>
          (c.predAbove p.1, j.predAbove p.2) = q),
        if (p.1 = c.castSucc ∨ p.1 = c.succ) ∧ (p.2 = j.castSucc ∨ p.2 = j.succ) then 0
        else d p) +
      if q = (c, j) then
        d (c.castSucc, r.succAbove j) + d (c.succ, r.succAbove j) else 0 := by
  have hne : c.castSucc ≠ c.succ := ne_of_lt Fin.castSucc_lt_succ
  have hrow : ∀ l, l ≠ c.castSucc → l ≠ c.succ → d (l, r) = 0 := by
    intro l h1 h2
    have h3 : ∑ y ∈ ({c.castSucc, c.succ, l} : Finset (Fin (n + 1))), d (y, r) ≤ ∑ y, d (y, r) :=
      sum_le_sum_of_subset (subset_univ _)
    rw [sum_insert (by simp [hne, Ne.symm h1]), sum_insert (by simp [Ne.symm h2]),
      sum_singleton, h.row_sum r] at h3
    omega
  have hsplit : (univ.filter (fun p : Fin (n + 1) × Fin (n + 1) =>
      (c.predAbove p.1, j.predAbove p.2) = q)) =
        (univ.filter fun l => c.predAbove l = q.1) ×ˢ univ.filter fun m => j.predAbove m = q.2 := by
    ext p
    simp [Prod.ext_iff]
  rw [hsplit, sum_product, deleteRowDegree]
  obtain ⟨x, y⟩ := q
  simp only
  by_cases hy : y = j
  · subst hy
    have hcj : r.succAbove y = (if r = y.castSucc then y.succ else y.castSucc) := by
      rcases hrj with rfl | rfl
      · simp
      · simp [ne_of_gt (Fin.castSucc_lt_succ (i := y))]
    have hjj : y.castSucc ≠ y.succ := ne_of_lt Fin.castSucc_lt_succ
    rw [show (univ.filter fun m => y.predAbove m = y) = {y.castSucc, y.succ} by
      ext m; simp [predAbove_eq_self_iff y m]]
    simp only [sum_pair hjj, hcj]
    by_cases hx : x = c
    · subst hx
      rw [show (univ.filter fun l => x.predAbove l = x) = {x.castSucc, x.succ} by
        ext l; simp [predAbove_eq_self_iff x l]]
      simp [sum_pair hne]
    · rw [if_neg fun e => hx (congrArg Prod.fst e), add_zero]
      refine sum_congr rfl fun l hl => ?_
      have hl' : ¬(l = c.castSucc ∨ l = c.succ) := fun e =>
        hx ((mem_filter.1 hl).2.symm.trans ((predAbove_eq_self_iff c l).2 e))
      have h0 := hrow l (fun e => hl' (Or.inl e)) (fun e => hl' (Or.inr e))
      rcases hrj with rfl | rfl
      · simp [h0, hl']
      · simp [h0, hl', hjj.symm]
  · rw [if_neg fun e => hy (congrArg Prod.snd e), add_zero]
    obtain ⟨m, rfl⟩ : ∃ m, j.predAbove m = y :=
      ⟨j.castSucc.succAbove y, j.predAbove_succAbove y⟩
    have hm : ¬(m = j.castSucc ∨ m = j.succ) := fun e => hy ((predAbove_eq_self_iff j m).2 e)
    have hmr : r.succAbove (j.predAbove m) = m := by
      rcases hrj with rfl | rfl
      · exact Fin.succAbove_predAbove (fun e => hm (Or.inl e))
      · exact Fin.succ_succAbove_predAbove (fun e => hm (Or.inr e))
    have huniq : (univ.filter fun m' => j.predAbove m' = j.predAbove m) = {m} := by
      ext m'
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun e => eq_of_predAbove_eq_of_ne e (e ▸ hy), fun e => by rw [e]⟩
    simp only [huniq, sum_singleton, hmr]
    exact sum_congr rfl fun l _ => (if_neg fun e => hm e.2).symm

end Grid
