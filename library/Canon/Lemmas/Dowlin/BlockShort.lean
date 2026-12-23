/-
Long composites of the block operators of a weighted grid.
-/
import Canon.Lemmas.Dowlin.BlockOps
import Canon.Lemmas.Dowlin.CrossingCone
import Canon.Lemmas.Grid.GradingRect
import Mathlib.Data.Fintype.Perm

/-!
# The block algebra of a grid is short

Two facts about the block algebra at a lattice point `c` do not follow from its relations.

* `west`, `east`, `north` and `south` raise the Maslov function of a grid diagram with two `O`s
  in the cells `p`, `q` at `c`, so `bend`, `swirl` and `north ∘ south`
  are nilpotent.
* No chain of rectangles of the kinds `q`, `east`, then `west`, `east` once or more, then `r`
  exists: after each `west`, `east` some point of the state blocks the last rectangle
  (`Grid.EastChain`).

Hence `Grid.blockAlgebra_isShort`.
-/

open Finset

namespace Grid

variable {n : ℕ} {A : Type*} [CommRing A]

/-- The distance from the circle `o` to the circle `i`, going upwards. -/
def circleOffset (o i : Fin n) : ℕ :=
  if (o : ℕ) ≤ i then (i : ℕ) - o else n + i - o

/-- The offset of the origin is zero. -/
theorem circleOffset_self (o : Fin n) : circleOffset o o = 0 := by simp [circleOffset]

/-- The other offsets are positive. -/
theorem circleOffset_pos {o i : Fin n} (h : i ≠ o) : 0 < circleOffset o i := by
  have h' : (i : ℕ) ≠ o := fun e => h (Fin.ext e)
  unfold circleOffset
  split_ifs <;> omega

/-- Offsets from one origin determine the circle. -/
theorem circleOffset_injective (o : Fin n) : Function.Injective (circleOffset o) := by
  intro i j h
  apply Fin.ext
  unfold circleOffset at h
  split_ifs at h <;> omega

/-- An open arc starting at the origin. -/
theorem inOpenArc_self_left (o b i : Fin n) :
    InOpenArc o b i ↔ 0 < circleOffset o i ∧ circleOffset o i < circleOffset o b := by
  unfold InOpenArc circleOffset
  split_ifs <;> omega

/-- An open arc stopping at the origin. -/
theorem inOpenArc_self_right {o a : Fin n} (h : a ≠ o) (i : Fin n) :
    InOpenArc a o i ↔ circleOffset o a < circleOffset o i := by
  unfold InOpenArc circleOffset
  split_ifs <;> omega

/-- An open arc through the origin. -/
theorem inOpenArc_of_mem {o a b : Fin n} (h : InOpenArc a b o) (hab : a ≠ b) :
    0 < circleOffset o b ∧ circleOffset o b < circleOffset o a ∧ ∀ i, InOpenArc a b i ↔
      (circleOffset o a < circleOffset o i ∨ circleOffset o i < circleOffset o b) := by
  unfold InOpenArc circleOffset at *
  refine ⟨?_, ?_, fun i => ?_⟩ <;> split_ifs <;> omega

variable (c : Fin n × Fin n)

/-- The position of `east` rectangles: left side on the circle of `c`, `c` inside that side. -/
theorem east_position {e : EmptyRectB n} (h : blockMult c e.rect.chain = (1, 0, 0, 1)) :
    e.rect.left = c.1 ∧ InOpenArc e.rect.bottom e.rect.top c.2 := by
  have hl := inArc_and_not_inArc_pred e.rect.left_ne_right c.1
  have hw := inArc_and_inArc_pred (a := e.rect.bottom) (b := e.rect.top) c.2
  by_cases h1 : InArc e.rect.left e.rect.right c.1 <;>
    by_cases h2 : InArc e.rect.left e.rect.right (predCircle c.1) <;>
    by_cases h3 : InArc e.rect.bottom e.rect.top c.2 <;>
    by_cases h4 : InArc e.rect.bottom e.rect.top (predCircle c.2) <;>
    simp_all [blockMult, RectB.chain]

/-- The position of `west` rectangles: right side on the circle of `c`, `c` inside that side. -/
theorem west_position {e : EmptyRectB n} (h : blockMult c e.rect.chain = (0, 1, 1, 0)) :
    e.rect.right = c.1 ∧ InOpenArc e.rect.bottom e.rect.top c.2 := by
  have hr := not_inArc_and_inArc_pred e.rect.left_ne_right c.1
  have hw := inArc_and_inArc_pred (a := e.rect.bottom) (b := e.rect.top) c.2
  by_cases h1 : InArc e.rect.left e.rect.right c.1 <;>
    by_cases h2 : InArc e.rect.left e.rect.right (predCircle c.1) <;>
    by_cases h3 : InArc e.rect.bottom e.rect.top c.2 <;>
    by_cases h4 : InArc e.rect.bottom e.rect.top (predCircle c.2) <;>
    simp_all [blockMult, RectB.chain]

/-- The position of `q` rectangles: `c` is their upper right corner. -/
theorem q_position {e : EmptyRectB n} (h : blockMult c e.rect.chain = (0, 1, 0, 0)) :
    e.rect.right = c.1 ∧ e.rect.top = c.2 := by
  have hr := not_inArc_and_inArc_pred e.rect.left_ne_right c.1
  have ht := not_inArc_and_inArc_pred e.rect.bottom_ne_top c.2
  by_cases h1 : InArc e.rect.left e.rect.right c.1 <;>
    by_cases h2 : InArc e.rect.left e.rect.right (predCircle c.1) <;>
    by_cases h3 : InArc e.rect.bottom e.rect.top c.2 <;>
    by_cases h4 : InArc e.rect.bottom e.rect.top (predCircle c.2) <;>
    simp_all [blockMult, RectB.chain]

/-- The position of `r` rectangles: `c` is their lower right corner. -/
theorem r_position {e : EmptyRectB n} (h : blockMult c e.rect.chain = (0, 0, 1, 0)) :
    e.rect.right = c.1 ∧ e.rect.bottom = c.2 := by
  have hr := not_inArc_and_inArc_pred e.rect.left_ne_right c.1
  have ht := inArc_and_not_inArc_pred e.rect.bottom_ne_top c.2
  by_cases h1 : InArc e.rect.left e.rect.right c.1 <;>
    by_cases h2 : InArc e.rect.left e.rect.right (predCircle c.1) <;>
    by_cases h3 : InArc e.rect.bottom e.rect.top c.2 <;>
    by_cases h4 : InArc e.rect.bottom e.rect.top (predCircle c.2) <;>
    simp_all [blockMult, RectB.chain]

/-- The states that end a chain `q`, `east`, (`west`, `east`)*: with `a` the column of the point in
the row of `c`, `e` that of the last point moved by `west` and `b` that of the last moved by
`east`, the two rectangles between them and the column of `c` are empty. -/
structure EastChain (x : Equiv.Perm (Fin n)) (a e b : Fin n) : Prop where
  row : x a = c.2
  b_pos : 0 < circleOffset c.1 b
  b_lt : circleOffset c.1 b < circleOffset c.1 a
  a_le : circleOffset c.1 a ≤ circleOffset c.1 e
  top_pos : 0 < circleOffset c.2 (x c.1)
  top_lt : circleOffset c.2 (x c.1) < circleOffset c.2 (x b)
  e_row : e = a ∨ (0 < circleOffset c.2 (x e) ∧ circleOffset c.2 (x e) < circleOffset c.2 (x c.1))
  left_empty : ∀ i, circleOffset c.1 e < circleOffset c.1 i →
    circleOffset c.2 (x i) ≤ circleOffset c.2 (x b)
  right_empty : ∀ i, 0 < circleOffset c.1 i → circleOffset c.1 i < circleOffset c.1 b →
    circleOffset c.2 (x c.1) ≤ circleOffset c.2 (x i) ∧
      circleOffset c.2 (x i) ≤ circleOffset c.2 (x b)

/-- The chain starts with `q` and `east`. -/
theorem eastChain_start {e₁ e₂ : EmptyRectB n} (h : e₁.tgt = e₂.src)
    (h₁ : blockMult c e₁.rect.chain = (0, 1, 0, 0))
    (h₂ : blockMult c e₂.rect.chain = (1, 0, 0, 1)) :
    ∃ a e b, EastChain c e₂.tgt a e b := by
  obtain ⟨hr, ht⟩ := q_position c h₁
  obtain ⟨hl, hin⟩ := east_position c h₂
  obtain ⟨hv, hvu, harc⟩ := inOpenArc_of_mem hin e₂.rect.bottom_ne_top
  have hbne : e₂.rect.right ≠ c.1 := hl ▸ e₂.rect.left_ne_right.symm
  have hane : e₁.rect.left ≠ c.1 := hr ▸ e₁.rect.left_ne_right
  have hu : e₁.rect.bottom ≠ c.2 := ht ▸ e₁.rect.bottom_ne_top
  have hbot : e₂.rect.bottom = e₁.rect.bottom := by
    rw [← e₂.src_left, hl, ← h, ← hr, e₁.tgt_right]
  have ha : e₂.src e₁.rect.left = c.2 := by rw [← h, e₁.tgt_left, ht]
  -- the right side stops before the point in the row of `c`
  have hb : circleOffset c.1 e₂.rect.right < circleOffset c.1 e₁.rect.left := by
    rcases lt_trichotomy (circleOffset c.1 e₂.rect.right) (circleOffset c.1 e₁.rect.left) with
      hlt | heq | hgt
    · exact hlt
    · exfalso
      have := circleOffset_injective _ heq
      rw [← e₂.src_right, this, ha, circleOffset_self] at hv
      exact lt_irrefl 0 hv
    · exfalso
      refine e₂.empty e₁.rect.left ?_ ?_
      · rw [hl, inOpenArc_self_left]
        exact ⟨circleOffset_pos hane, hgt⟩
      · rw [ha, harc, circleOffset_self]
        exact Or.inr hv
  have hab : e₁.rect.left ≠ e₂.rect.right := fun h' => (h' ▸ hb).ne rfl
  have htgta : e₂.tgt e₁.rect.left = c.2 := by
    rw [e₂.agree _ (hl ▸ hane) hab, ha]
  have htop : e₂.tgt c.1 = e₂.rect.top := by rw [← hl, e₂.tgt_left]
  refine ⟨e₁.rect.left, e₁.rect.left, e₂.rect.right, htgta, circleOffset_pos hbne, hb, le_rfl, ?_,
    ?_, Or.inl rfl, ?_, ?_⟩
  · rwa [htop]
  · rwa [htop, e₂.tgt_right]
  · intro i hi
    have h1 : i ≠ e₂.rect.right := fun h' => absurd (h' ▸ hi) (by omega)
    have h2 : i ≠ e₂.rect.left := fun h' => by
      rw [h', hl, circleOffset_self] at hi; omega
    have h3 : i ≠ e₁.rect.left := fun h' => (h' ▸ hi).ne rfl
    rw [e₂.tgt_right, e₂.agree i h2 h1, ← h, e₁.agree i h3 (hr ▸ hl ▸ h2), hbot]
    by_contra hc
    refine e₁.empty i ?_ ?_
    · rw [hr, inOpenArc_self_right hane]; exact hi
    · rw [ht, inOpenArc_self_right hu]
      exact not_le.1 hc
  · intro i hi hib
    have h1 : i ≠ e₂.rect.right := fun h' => (h' ▸ hib).ne rfl
    have h2 : i ≠ e₂.rect.left := fun h' => by
      rw [h', hl, circleOffset_self] at hi; omega
    rw [htop, e₂.tgt_right, e₂.agree i h2 h1]
    by_contra hc
    refine e₂.empty i ?_ ?_
    · rw [hl, inOpenArc_self_left]; exact ⟨hi, hib⟩
    · rw [harc]; omega

/-- A `west` and an `east` continue a chain, with a new point moved by `west`. -/
theorem EastChain.step {x : Equiv.Perm (Fin n)} {a e b : Fin n} (hx : EastChain c x a e b)
    {e₁ e₂ : EmptyRectB n} (h₀ : e₁.src = x) (h : e₁.tgt = e₂.src)
    (h₁ : blockMult c e₁.rect.chain = (0, 1, 1, 0))
    (h₂ : blockMult c e₂.rect.chain = (1, 0, 0, 1)) :
    ∃ e' b', e' ≠ a ∧ EastChain c e₂.tgt a e' b' := by
  subst h₀
  obtain ⟨hr, hin₁⟩ := west_position c h₁
  obtain ⟨hl, hin⟩ := east_position c h₂
  obtain ⟨hv₁, hvu₁, harc₁⟩ := inOpenArc_of_mem hin₁ e₁.rect.bottom_ne_top
  obtain ⟨hv, hvu, harc⟩ := inOpenArc_of_mem hin e₂.rect.bottom_ne_top
  obtain ⟨hrow, hb0, hba, hae, ht0, htb, he, hleft, hright⟩ := hx
  have hbne : e₂.rect.right ≠ c.1 := hl ▸ e₂.rect.left_ne_right.symm
  have hane : e₁.rect.left ≠ c.1 := hr ▸ e₁.rect.left_ne_right
  rw [← hr, e₁.src_right] at ht0 htb he
  rw [← e₁.src_left] at hvu₁ harc₁
  -- `west` starts after the last marked point
  have hlt : circleOffset c.1 e < circleOffset c.1 e₁.rect.left := by
    have hno : ∀ i, circleOffset c.1 e₁.rect.left < circleOffset c.1 i →
        ¬ circleOffset c.2 (e₁.src i) < circleOffset c.2 e₁.rect.top := by
      intro i hi hlt
      refine e₁.empty i ?_ ?_
      · rw [hr, inOpenArc_self_right hane]; exact hi
      · rw [← e₁.src_left, harc₁]; exact Or.inr hlt
    rcases lt_trichotomy (circleOffset c.1 e) (circleOffset c.1 e₁.rect.left) with hlt | heq | hgt
    · exact hlt
    · exfalso
      have := circleOffset_injective _ heq
      rw [← this] at hvu₁
      rcases he with he | he
      · rw [he, hrow, circleOffset_self] at hvu₁; omega
      · omega
    · exfalso
      rcases he with he | he
      · refine hno e hgt ?_
        rw [he, hrow, circleOffset_self]; exact hv₁
      · exact hno e hgt he.2
  have hu : circleOffset c.2 (e₁.src e₁.rect.left) < circleOffset c.2 (e₁.src b) := by
    refine lt_of_le_of_ne (hleft _ hlt) fun heq => ?_
    have := e₁.src.injective (circleOffset_injective _ heq)
    rw [this] at hlt; omega
  have hbot : e₂.rect.bottom = e₁.src e₁.rect.left := by
    rw [← e₂.src_left, hl, ← h, ← hr, e₁.tgt_right, e₁.src_left]
  rw [hbot] at hvu harc
  have hb₁ : e₂.src b = e₁.src b := by
    rw [← h, e₁.agree b (fun h' => by rw [h'] at hba; omega)
      (fun h' => by rw [h', hr, circleOffset_self] at hb0; omega)]
  have hb : circleOffset c.1 e₂.rect.right < circleOffset c.1 b := by
    rcases lt_trichotomy (circleOffset c.1 e₂.rect.right) (circleOffset c.1 b) with
      hlt' | heq | hgt
    · exact hlt'
    · exfalso
      have := circleOffset_injective _ heq
      rw [← e₂.src_right, this, hb₁] at hvu
      omega
    · exfalso
      refine e₂.empty b ?_ ?_
      · rw [hl, inOpenArc_self_left]; exact ⟨hb0, hgt⟩
      · rw [hb₁, hbot, harc]; exact Or.inl hu
  have hne : ∀ i, circleOffset c.1 i < circleOffset c.1 e₁.rect.left → i ≠ e₁.rect.left :=
    fun i hi h' => (h' ▸ hi).ne rfl
  have hbval : e₂.rect.top = e₁.src e₂.rect.right := by
    rw [← e₂.src_right, ← h, e₁.agree _ (hne _ (by omega)) (hr ▸ hbne)]
  have hup : circleOffset c.2 e₁.rect.top < circleOffset c.2 e₂.rect.top := by
    have h1 := (hright e₂.rect.right (circleOffset_pos hbne) hb).1
    rw [← hr, e₁.src_right, ← hbval] at h1
    refine lt_of_le_of_ne h1 fun heq => ?_
    have h2 := circleOffset_injective _ heq
    rw [hbval, ← e₁.src_right] at h2
    exact hbne ((e₁.src.injective h2).symm.trans hr)
  have htop : e₂.tgt c.1 = e₂.rect.top := by rw [← hl, e₂.tgt_left]
  have hnea : a ≠ e₁.rect.left := hne a (by omega)
  have ha' : e₂.tgt a = c.2 := by
    rw [e₂.agree a (fun h' => by rw [h', hl, circleOffset_self] at hba; omega)
      (fun h' => by rw [h'] at hba; omega), ← h, e₁.agree a hnea
      (fun h' => by rw [h', hr, circleOffset_self] at hba; omega), hrow]
  have hv' : e₂.tgt e₁.rect.left = e₁.rect.top := by
    rw [e₂.agree _ (hl ▸ hane) (fun h' => by rw [h'] at hlt; omega), ← h, e₁.tgt_left]
  refine ⟨e₁.rect.left, e₂.rect.right, fun h' => hnea h'.symm, ha', circleOffset_pos hbne,
    by omega, by omega, ?_, ?_, Or.inr ?_, ?_, ?_⟩
  · rwa [htop]
  · rwa [htop, e₂.tgt_right, hbot]
  · rw [htop, hv']; exact ⟨hv₁, hup⟩
  · intro i hi
    have h1 : i ≠ e₂.rect.right := fun h' => by rw [h'] at hi; omega
    have h2 : i ≠ e₂.rect.left := fun h' => by
      rw [h', hl, circleOffset_self] at hi; omega
    have h3 : i ≠ e₁.rect.left := fun h' => (h' ▸ hi).ne rfl
    rw [e₂.tgt_right, e₂.agree i h2 h1, ← h, e₁.agree i h3 (hr ▸ hl ▸ h2), hbot]
    by_contra hc
    refine e₁.empty i ?_ ?_
    · rw [hr, inOpenArc_self_right hane]; exact hi
    · rw [← e₁.src_left, harc₁]
      exact Or.inl (not_le.1 hc)
  · intro i hi hib
    have h1 : i ≠ e₂.rect.right := fun h' => (h' ▸ hib).ne rfl
    have h2 : i ≠ e₂.rect.left := fun h' => by
      rw [h', hl, circleOffset_self] at hi; omega
    rw [htop, e₂.tgt_right, e₂.agree i h2 h1]
    by_contra hc
    refine e₂.empty i ?_ ?_
    · rw [hl, inOpenArc_self_left]; exact ⟨hi, hib⟩
    · rw [hbot, harc]
      rw [hbot] at hc
      omega

/-- No rectangle with `c` as its lower right corner starts at the end of a continued chain. -/
theorem EastChain.not_r {x : Equiv.Perm (Fin n)} {a e b : Fin n} (hx : EastChain c x a e b)
    (hea : e ≠ a) (r : EmptyRectB n) (hr₀ : r.src = x) :
    blockMult c r.rect.chain ≠ (0, 0, 1, 0) := by
  subst hr₀
  intro h
  obtain ⟨hr, hb⟩ := r_position c h
  have hane : r.rect.left ≠ c.1 := hr ▸ r.rect.left_ne_right
  have ha : r.rect.left = a := r.src.injective (by rw [r.src_left, hb, hx.row])
  obtain ⟨he₁, he₂⟩ := hx.e_row.resolve_left hea
  rw [← hr, r.src_right] at he₂
  refine r.empty e ?_ ?_
  · rw [hr, inOpenArc_self_right hane, ha]
    exact lt_of_le_of_ne hx.a_le fun h' => hea (circleOffset_injective _ h').symm
  · rw [hb, inOpenArc_self_left]
    exact ⟨he₁, he₂⟩

variable (S : SignAssignment n) (w : Fin n × Fin n → A)

/-- A non-zero entry of a block operator comes from a rectangle of its kind. -/
theorem exists_emptyRect_of_restrictStates_blockOp_ne_zero (P Q : Equiv.Perm (Fin n) → Prop)
    [DecidablePred Q] (m : ℤ × ℤ × ℤ × ℤ) (v : Subtype P →₀ A) (y : Subtype Q)
    (h : restrictStates P Q (blockOp S w c m) v y ≠ 0) :
    ∃ (x : Subtype P) (e : EmptyRectB n),
      v x ≠ 0 ∧ e.src = x.1 ∧ e.tgt = y.1 ∧ blockMult c e.rect.chain = m := by
  classical
  by_contra hno
  push Not at hno
  refine h ?_
  rw [restrictStates, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine sum_eq_zero fun x hx => ?_
  rw [Finsupp.smul_apply, Finsupp.subtypeDomain_apply, blockOp, rectCount_single,
    Finsupp.finsetSum_apply, sum_eq_zero, smul_zero]
  intro e he
  by_cases hm : blockMult c e.rect.chain = m
  · have hne : e.tgt ≠ y.1 := fun h' =>
      hno x e (Finsupp.mem_support_iff.1 hx) (mem_filter.1 he).2 h' hm
    simp [hne]
  · simp [hm]

/-- Non-zero entries of `phiR ∘ swirl ^ (k + 1) ∘ east ∘ psiQ` would continue a chain by an `r`
rectangle, so there are none. -/
theorem blockAlgebra_phiR_swirl (hn : 2 ≤ n) (k : ℕ) (z : ThroughState c →₀ A) :
    (blockAlgebra c S w hn).phiR (((blockAlgebra c S w hn).swirl ^ (k + 1))
      ((blockAlgebra c S w hn).east ((blockAlgebra c S w hn).psiQ z))) = 0 := by
  set B := blockAlgebra c S w hn
  set u := B.psiQ z with hu
  have key : ∀ (j : ℕ) (y : OffState c), (B.swirl ^ j) (B.east u) y ≠ 0 →
      ∃ a e b, EastChain c y.1 a e b ∧ (j ≠ 0 → e ≠ a) := by
    intro j
    induction j with
    | zero =>
      intro y hy
      rw [pow_zero, Module.End.one_apply] at hy
      obtain ⟨x, e₂, hx, hs, ht, h₂⟩ :=
        exists_emptyRect_of_restrictStates_blockOp_ne_zero c S w _ _ _ _ _ hy
      obtain ⟨x', e₁, -, -, ht₁, h₁⟩ :=
        exists_emptyRect_of_restrictStates_blockOp_ne_zero c S w _ _ _ _ _ hx
      obtain ⟨a, e, b, hc⟩ := eastChain_start c (ht₁.trans hs.symm) h₁ h₂
      exact ⟨a, e, b, ht ▸ hc, fun h => absurd rfl h⟩
    | succ j ih =>
      intro y hy
      have hstep : (B.swirl ^ (j + 1)) (B.east u) = B.east (B.west ((B.swirl ^ j) (B.east u))) := by
        rw [pow_succ', Module.End.mul_apply, BlockAlgebra.swirl_apply,
          B.swirl_pow_apply B.commute_swirl_east j u, B.east_east, map_zero, zero_add]
      rw [hstep] at hy
      obtain ⟨x, e₂, hx, hs, ht, h₂⟩ :=
        exists_emptyRect_of_restrictStates_blockOp_ne_zero c S w _ _ _ _ _ hy
      obtain ⟨x', e₁, hx', hs₁, ht₁, h₁⟩ :=
        exists_emptyRect_of_restrictStates_blockOp_ne_zero c S w _ _ _ _ _ hx
      obtain ⟨a, e, b, hc, -⟩ := ih x' hx'
      obtain ⟨e', b', hne, hc'⟩ := hc.step c hs₁ (ht₁.trans hs.symm) h₁ h₂
      exact ⟨a, e', b', ht ▸ hc', fun _ => hne⟩
  refine Finsupp.ext fun y => ?_
  by_contra hy
  obtain ⟨x, r, hx, hs, -, hr⟩ :=
    exists_emptyRect_of_restrictStates_blockOp_ne_zero c S w _ _ _ _ _ hy
  obtain ⟨a, e, b, hc, hne⟩ := key _ x hx
  exact hc.not_r c (hne k.succ_ne_zero) r hs hr

/-- An operator on the states off `c` raises the function `M`: each non-zero entry leads to a
state with a larger value. -/
def Raises (M : Equiv.Perm (Fin n) → ℤ) (f : Module.End A (OffState c →₀ A)) : Prop :=
  ∀ v y, f v y ≠ 0 → ∃ x : OffState c, v x ≠ 0 ∧ M x.1 < M y.1

variable {c} {M : Equiv.Perm (Fin n) → ℤ} {f g : Module.End A (OffState c →₀ A)}

/-- A sum of raising operators raises. -/
theorem Raises.add (hf : Raises c M f) (hg : Raises c M g) : Raises c M (f + g) := by
  intro v y h
  by_cases h' : f v y = 0
  · exact hg v y (by simpa [h'] using h)
  · exact hf v y h'

/-- A difference of raising operators raises. -/
theorem Raises.sub (hf : Raises c M f) (hg : Raises c M g) : Raises c M (f - g) := by
  intro v y h
  by_cases h' : f v y = 0
  · exact hg v y (by simpa [h'] using h)
  · exact hf v y h'

/-- A multiple of a raising operator raises. -/
theorem Raises.smul (hf : Raises c M f) (a : A) : Raises c M (a • f) := fun v y h =>
  hf v y fun h' => h (by simp [h'])

/-- A composite of raising operators raises. -/
theorem Raises.comp (hf : Raises c M f) (hg : Raises c M g) : Raises c M (f ∘ₗ g) := by
  intro v y h
  obtain ⟨x, hx, hxy⟩ := hf (g v) y h
  obtain ⟨z, hz, hzx⟩ := hg v x hx
  exact ⟨z, hz, hzx.trans hxy⟩

/-- A raising operator is nilpotent, with exponent the number of grid states. -/
theorem Raises.pow_eq_zero (hf : Raises c M f) :
    f ^ Fintype.card (Equiv.Perm (Fin n)) = 0 := by
  set up : Equiv.Perm (Fin n) → ℕ :=
    fun x => (univ.filter fun z => M x < M z).card with hup
  have hlt : ∀ x y, M x < M y → up y < up x := fun x y h =>
    card_lt_card ((ssubset_iff_of_subset fun z hz =>
      mem_filter.2 ⟨mem_univ z, h.trans (mem_filter.1 hz).2⟩).2 ⟨y, by simp [h], by simp⟩)
  have key : ∀ k v y, (f ^ k) v y ≠ 0 → ∃ x : OffState c, v x ≠ 0 ∧ up y.1 + k ≤ up x.1 := by
    intro k
    induction k with
    | zero => exact fun v y h => ⟨y, h, le_rfl⟩
    | succ k ih =>
      intro v y h
      rw [pow_succ', Module.End.mul_apply] at h
      obtain ⟨z, hz, hzy⟩ := hf _ y h
      obtain ⟨x, hx, hxz⟩ := ih v z hz
      have := hlt _ _ hzy
      exact ⟨x, hx, by omega⟩
  refine LinearMap.ext fun v => Finsupp.ext fun y => ?_
  by_contra h
  obtain ⟨x, -, hx⟩ := key _ v y h
  have : up x.1 < Fintype.card (Equiv.Perm (Fin n)) :=
    card_lt_card (Finset.ssubset_univ_iff.2 fun h' => by
      have := h' ▸ mem_univ x.1
      simp at this)
  omega

variable (c)

/-- A diagram with two of its `O`s in the cells `q` and `p` at `c`. -/
theorem exists_diagram_block (hn : 2 ≤ n) :
    ∃ G : Diagram n, G.O c.1 = c.2 ∧ G.O (predCircle c.1) = predCircle c.2 := by
  set σ := Equiv.swap c.1 c.2 with hσ
  set O := Equiv.swap (σ (predCircle c.1)) (predCircle c.2) * σ with hO
  have h1 : O c.1 = c.2 := by
    have hne : σ (predCircle c.1) ≠ c.2 := fun h =>
      predCircle_ne hn c.1 (σ.injective (h.trans (Equiv.swap_apply_left c.1 c.2).symm))
    rw [hO, Equiv.Perm.mul_apply, hσ, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hne.symm (predCircle_ne hn c.2).symm]
  have h2 : O (predCircle c.1) = predCircle c.2 := by
    rw [hO, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  exact ⟨⟨O, finRotate n * O, fun i h => finRotate_ne_self hn h.symm⟩, h1, h2⟩

/-- A block operator of a vector with a cell `p` or `q` raises the Maslov function of a diagram
with `O`s there. -/
theorem raises_blockOp (G : Diagram n) (hn : 2 ≤ n) (hp : G.O c.1 = c.2)
    (hq : G.O (predCircle c.1) = predCircle c.2) (m : ℤ × ℤ × ℤ × ℤ) (hm : 1 ≤ m.1 + m.2.1) :
    Raises c G.maslov (restrictStates (fun x => ¬ x c.1 = c.2) (fun x => ¬ x c.1 = c.2)
      (blockOp S w c m)) := by
  intro v y h
  obtain ⟨x, e, hx, hs, ht, he⟩ :=
    exists_emptyRect_of_restrictStates_blockOp_ne_zero c S w _ _ _ _ _ h
  refine ⟨x, hx, ?_⟩
  have hM := G.maslov_src e
  have hsum : m.1 + m.2.1 ≤ ∑ i, e.rect.chain (i, G.O i) := by
    have h2 := sum_le_sum_of_subset_of_nonneg (subset_univ ({c.1, predCircle c.1} : Finset (Fin n)))
      fun i _ _ => RectB.chain_nonneg e.rect (i, G.O i)
    rw [sum_pair (predCircle_ne hn c.1).symm, hp, hq] at h2
    rw [← he]
    exact h2
  rw [hs, ht] at hM
  omega

/-- **The block algebra of a weighted grid is short.** -/
theorem blockAlgebra_isShort (hn : 2 ≤ n) :
    (blockAlgebra c S w hn).IsShort (Fintype.card (Equiv.Perm (Fin n))) := by
  obtain ⟨G, hp, hq⟩ := exists_diagram_block c hn
  have hr := fun m hm => raises_blockOp c S w G hn hp hq m hm
  have hN := hr (1, 0, 1, 0) (by decide)
  have hS := hr (0, 1, 0, 1) (by decide)
  have hW := hr (0, 1, 1, 0) (by decide)
  have hE := hr (1, 0, 0, 1) (by decide)
  have hI := hr (1, 1, 1, 1) (by decide)
  refine ⟨Raises.pow_eq_zero (M := G.maslov) ?_, Raises.pow_eq_zero (M := G.maslov) ?_,
    Raises.pow_eq_zero (M := G.maslov) (hN.comp hS), blockAlgebra_phiR_swirl c S w hn⟩
  · exact ((((((hW.comp hN).sub (hW.comp hS)).add (hW.comp hE)).sub (hE.comp hN)).add
      (hE.comp hS)).add (hE.comp hW)).add (((hI.comp hW).sub (hI.comp hE)).smul _)
  · exact (hW.comp hE).add (hE.comp hW)

end Grid
