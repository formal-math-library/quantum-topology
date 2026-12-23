/-
The rows of intervals over a chain of monotone maps have a weakly contractible nerve.
-/
import Canon.Lemmas.Checks.PointedMorita.LineRows
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.FurtherNotions.GluedExcision.NestedGaps

/-!
# The rows of intervals of the line over a chain of monotone maps

A row of intervals of the line with the marked points `0, …, N - 1` lies over a monotone map to
`[N]`.  The rows over a chain of monotone maps are determined by the ends of their intervals, which
form a convex set.  So these rows form a preorder with weakly contractible nerve.

## Main results

* `FactorizationHomology.LineRow.isContractible_nerve_chainLift`
-/

open CategoryTheory Opposite SSet Simplicial TopologicalSpace Topology InfinityCat
open FurtherNotions.GluedExcision

namespace FactorizationHomology.LineRow

variable {N : ℕ}

instance : (toOver (N := N)).Faithful :=
  ⟨fun h => Subtype.ext (Quiver.Hom.op_inj h)⟩

/-! ### Nested rows over a chain -/

section Ends

variable {n : ℕ} (τ : ComposableArrows (Over (DeltaN.of.{0} fun _ : Fin 1 => ⦋N⦌))ᵒᵖ n)

/-- The number of steps at a time. -/
def steps (i : Fin (n + 1)) : ℕ :=
  ((τ.obj i).unop.left.shape 0).len

/-- The pieces of the line in which the gaps at a time lie. -/
def height (i : Fin (n + 1)) : Fin (steps τ i + 1) →o Fin (N + 1) :=
  ((τ.obj i).unop.hom 0).toOrderHom

/-- The place of an end of a later step among the ends of the earlier steps. -/
def around {i j : Fin (n + 1)} (h : i ⟶ j) : Fin (steps τ j + 1) →o Fin (steps τ i + 1) :=
  ((τ.map h).unop.left 0).toOrderHom

/-- A gap and the gap around it lie in one piece of the line. -/
theorem height_around {i j : Fin (n + 1)} (h : i ⟶ j) (l : Fin (steps τ j + 1)) :
    height τ i (around τ h l) = height τ j l :=
  congrArg (fun f => (f 0).toOrderHom l) (Over.w (τ.map h).unop)

/-- The lower and the upper ends of the steps. -/
abbrev Ends : Type :=
  (Σ i, Fin (steps τ i)) ⊕ (Σ i, Fin (steps τ i))

variable {τ}

/-- The function `v` describes nested rows of intervals: its values are the negatives of the lower
ends and the upper ends. -/
structure IsNested (v : Ends τ → ℝ) : Prop where
  lt : ∀ i c, 0 < v (.inl ⟨i, c⟩) + v (.inr ⟨i, c⟩)
  below : ∀ i c, ∀ k : Fin N, k.castSucc < height τ i c.castSucc → v (.inl ⟨i, c⟩) ≤ -(k : ℝ)
  inside : ∀ i c, ∀ k : Fin N, height τ i c.castSucc ≤ k.castSucc → k.castSucc < height τ i c.succ →
    -(k : ℝ) < v (.inl ⟨i, c⟩) ∧ (k : ℝ) < v (.inr ⟨i, c⟩)
  above : ∀ i c, ∀ k : Fin N, height τ i c.succ ≤ k.castSucc → v (.inr ⟨i, c⟩) ≤ k
  ordered : ∀ i c c', c < c' → v (.inr ⟨i, c⟩) + v (.inl ⟨i, c'⟩) ≤ 0
  le : ∀ ⦃i j⦄ (f : i ⟶ j) c d, around τ f d.castSucc ≤ c.castSucc → c.succ ≤ around τ f d.succ →
    v (.inl ⟨i, c⟩) ≤ v (.inl ⟨j, d⟩) ∧ v (.inr ⟨i, c⟩) ≤ v (.inr ⟨j, d⟩)

/-- The ends of nested rows form a convex set. -/
theorem convex_isNested : Convex ℝ {v | IsNested (τ := τ) v} := by
  intro v hv v' hv' a b ha hb hab
  have hle : ∀ {x y x' y' : ℝ}, x ≤ y → x' ≤ y' → a * x + b * x' ≤ a * y + b * y' := fun h h' =>
    add_le_add (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left h' hb)
  have hlt : ∀ {x y x' y' : ℝ}, x < y → x' < y' → a * x + b * x' < a * y + b * y' := fun h h' => by
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      linarith
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
        (mul_le_mul_of_nonneg_left h'.le hb)
  have hab' : ∀ x : ℝ, a * x + b * x = x := fun x => by rw [← add_mul, hab, one_mul]
  have key : ∀ x, (a • v + b • v') x = a * v x + b * v' x := fun _ => rfl
  refine ⟨fun i c => ?_, fun i c k h => ?_, fun i c k h h' => ⟨?_, ?_⟩, fun i c k h => ?_,
    fun i c c' h => ?_, fun i j f c d h h' => ⟨hle (hv.le f c d h h').1 (hv'.le f c d h h').1,
      hle (hv.le f c d h h').2 (hv'.le f c d h h').2⟩⟩
  · have := hlt (hv.lt i c) (hv'.lt i c)
    rw [key, key]
    linarith
  · have := hle (hv.below i c k h) (hv'.below i c k h)
    rwa [hab'] at this
  · have := hlt (hv.inside i c k h h').1 (hv'.inside i c k h h').1
    rwa [hab'] at this
  · have := hlt (hv.inside i c k h h').2 (hv'.inside i c k h h').2
    rwa [hab'] at this
  · have := hle (hv.above i c k h) (hv'.above i c k h)
    rwa [hab'] at this
  · have := hle (hv.ordered i c c' h) (hv'.ordered i c c' h)
    rw [key, key]
    linarith

/-- All intervals can be made a little smaller. -/
theorem IsNested.exists_smaller {v : Ends τ → ℝ} (hv : IsNested v) :
    ∃ ε > 0, IsNested (v - Function.const (Ends τ) ε) := by
  have small : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ := fun δ hδ => by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε h using h.2
  obtain ⟨ε, ⟨h₁, h₂⟩, hε⟩ := (((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun c =>
    small ((v (.inl ⟨i, c⟩) + v (.inr ⟨i, c⟩)) / 2) (half_pos (hv.lt i c))).and
    (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun c => Filter.eventually_all.2
      fun k : Fin N => Filter.eventually_all.2 fun h : height τ i c.castSucc ≤ k.castSucc =>
        Filter.eventually_all.2 fun h' : k.castSucc < height τ i c.succ =>
          (small (v (.inl ⟨i, c⟩) + k) (by linarith [(hv.inside i c k h h').1])).and
            (small (v (.inr ⟨i, c⟩) - k) (by linarith [(hv.inside i c k h h').2])))).and
    self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  have key : ∀ x, (v - Function.const (Ends τ) ε) x = v x - ε := fun _ => rfl
  refine ⟨ε, hε, ⟨fun i c => ?_, fun i c k h => ?_, fun i c k h h' => ⟨?_, ?_⟩, fun i c k h => ?_,
    fun i c c' h => ?_, fun i j f c d h h' => ⟨sub_le_sub_right (hv.le f c d h h').1 ε,
      sub_le_sub_right (hv.le f c d h h').2 ε⟩⟩⟩
  · rw [key, key]
    linarith [h₁ i c]
  · rw [key]
    linarith [hv.below i c k h]
  · rw [key]
    linarith [(h₂ i c k h h').1]
  · rw [key]
    linarith [(h₂ i c k h h').2]
  · rw [key]
    linarith [hv.above i c k h]
  · rw [key, key]
    linarith [hv.ordered i c c' h]

variable (τ) in
/-- There are nested rows of intervals: nested gaps lie between the intervals, and the gaps for the
piece number `l` lie between `l - 1` and `l`. -/
theorem exists_isNested : ∃ v : Ends τ → ℝ, IsNested v := by
  obtain ⟨z⟩ := NestedGaps.nonempty.{0} (τ ⋙ (Over.forget _).op ⋙ ULiftHom.up)
  have h₀ : ∀ i k, -1 < z.start i k := z.neg_one_lt
  have h₁ : ∀ i k, z.stop i k < 1 := z.stop_lt_one
  have h₂ : ∀ i k, z.start i k ≤ z.stop i k := z.start_le_stop
  have hstart : ∀ i, Monotone (z.start i) := fun i => StrictMono.monotone fun k l h =>
    (h₂ i k).trans_lt (z.separated i h)
  have hstop : ∀ i, Monotone (z.stop i) := fun i => StrictMono.monotone fun k l h =>
    (z.separated i h).trans_le (h₂ i l)
  let H (i : Fin (n + 1)) (k : Fin (steps τ i + 1)) : ℝ := (height τ i k : ℕ)
  have hH : ∀ i, Monotone (H i) := fun i k l h =>
    Nat.cast_le.2 (Fin.le_def.1 ((height τ i).monotone h))
  have hlt : ∀ i k, ∀ l : Fin N, l.castSucc < height τ i k → (l : ℝ) + 1 ≤ H i k := fun i k l h =>
    (Nat.cast_succ (l : ℕ)).symm.trans_le (Nat.cast_le.2 (Fin.lt_def.1 h))
  have hle : ∀ i k, ∀ l : Fin N, height τ i k ≤ l.castSucc → H i k ≤ l := fun i k l h =>
    Nat.cast_le.2 (Fin.le_def.1 h)
  have hf : ∀ {i j} (f : i ⟶ j) k, H i (around τ f k) = H j k := fun {i j} f k =>
    congrArg (fun x : Fin (N + 1) => ((x : ℕ) : ℝ)) (height_around τ f k)
  refine ⟨Sum.elim (fun x => -(H x.1 x.2.castSucc - 1 + (z.stop x.1 x.2.castSucc + 1) / 2))
    fun x => H x.1 x.2.succ - 1 + (z.start x.1 x.2.succ + 1) / 2, ⟨fun i c => ?_, fun i c k h => ?_,
      fun i c k h h' => ⟨?_, ?_⟩, fun i c k h => ?_, fun i c c' h => ?_,
        fun i j f c d h h' => ⟨?_, ?_⟩⟩⟩
  all_goals simp only [Sum.elim_inl, Sum.elim_inr]
  · linarith [hH i (Fin.castSucc_lt_succ (i := c)).le,
      z.separated i (Fin.castSucc_lt_succ (i := c))]
  · linarith [hlt i _ k h, h₀ i c.castSucc, h₂ i c.castSucc]
  · linarith [hle i _ k h, h₁ i c.castSucc]
  · linarith [hlt i _ k h', h₀ i c.succ]
  · linarith [hle i _ k h, h₁ i c.succ, h₂ i c.succ]
  · have h := show c.succ ≤ c'.castSucc from h
    linarith [hH i h, hstop i h, h₂ i c.succ]
  · have h₃ : z.stop j d.castSucc ≤ z.stop i (around τ f d.castSucc) := z.le_stop f _
    linarith [hH i h, hf f d.castSucc, hstop i h]
  · have h₃ : z.start i (around τ f d.succ) ≤ z.start j d.succ := z.start_le f _
    linarith [hH i h', hf f d.succ, hstart i h']

/-! ### The rows with given ends -/

/-- The interval of a step. -/
def interval (v : Ends τ → ℝ) (i : Fin (n + 1)) (c : Fin (steps τ i)) : Opens ℝ :=
  ⟨Set.Ioo (-v (.inl ⟨i, c⟩)) (v (.inr ⟨i, c⟩)), isOpen_Ioo⟩

/-- The row at a time. -/
def row {v : Ends τ → ℝ} (hv : IsNested v) (i : Fin (n + 1)) : LineRow N where
  cells := (τ.obj i).unop
  part c := interval v i (c 0)
  isPart c := ⟨_, _, by linarith [hv.lt i (c 0)], rfl, fun k =>
    ⟨fun h => le_neg.2 (hv.below i (c 0) k h), fun h h' =>
      ⟨neg_lt.1 (hv.inside i (c 0) k h h').1, (hv.inside i (c 0) k h h').2⟩,
        hv.above i (c 0) k⟩⟩
  lt c c' h x hx y hy := by
    have := hv.ordered i (c 0) (c' 0) h
    linarith [hx.2, hy.1]

/-- The chain of rows. -/
def rowChain {v : Ends τ → ℝ} (hv : IsNested v) : ComposableArrows (LineRow N) n where
  obj i := row hv i
  map f := ⟨(τ.map f).unop, fun c d h =>
    have h := (DeltaN.cutCell_eq_some_iff _ c d).1 h 0
    have h := hv.le f (c 0) (d 0) h.1 h.2
    Set.Ioo_subset_Ioo (neg_le_neg h.1) h.2⟩
  map_id i := Subtype.ext (congrArg Quiver.Hom.unop (τ.map_id i))
  map_comp f g := Subtype.ext (congrArg Quiver.Hom.unop (τ.map_comp f g))

/-- The lift of a chain. -/
def rowLift {v : Ends τ → ℝ} (hv : IsNested v) : ChainLift (toOver (N := N)) τ :=
  ⟨rowChain hv, rfl⟩

end Ends

/-- Rows over one monotone map are ordered by the inclusions of their parts. -/
theorem isVertical_iff {X : Over (DeltaN.of.{0} fun _ : Fin 1 => ⦋N⦌)}
    {U U' : DeltaN.Cell X.left.shape → Opens ℝ} {h₁ h₂ h₁' h₂'} :
    IsVertical toOver (⟨X, U, h₁, h₂⟩ : LineRow N) ⟨X, U', h₁', h₂'⟩ ↔ ∀ c, U c ≤ U' c := by
  constructor
  · rintro ⟨f, e, he⟩ c
    refine f.2 c c ?_
    have hf : f.1 = 𝟙 X := congrArg (fun g => g.unop) he
    rw [hf]
    exact DeltaN.cutCell_id _ c
  · intro H
    refine ⟨⟨𝟙 X, fun c d hcd => ?_⟩, rfl, rfl⟩
    obtain rfl : c = d := Option.some.inj ((DeltaN.cutCell_id _ c).symm.trans hcd)
    exact H c

/-- A step as a cell. -/
def toCell {I : Fin 1 → SimplexCategory} (c : Fin (I 0).len) : DeltaN.Cell I :=
  Fin.cases (motive := fun k => Fin (I k).len) c fun k => k.elim0

/-- A cell is the cell of its step. -/
theorem toCell_zero {I : Fin 1 → SimplexCategory} (c : DeltaN.Cell I) : toCell (c 0) = c :=
  funext fun k => by obtain rfl := Subsingleton.elim k 0; rfl

section Chains

variable {n : ℕ} {τ : ComposableArrows (Over (DeltaN.of.{0} fun _ : Fin 1 => ⦋N⦌))ᵒᵖ n}

/-- The lifts of a chain are ordered by their ends. -/
theorem rowLift_le_iff {v v' : Ends τ → ℝ} (hv : IsNested v) (hv' : IsNested v') :
    rowLift hv ≤ rowLift hv' ↔ v ≤ v' := by
  have key : rowLift hv ≤ rowLift hv' ↔ ∀ i (c : DeltaN.Cell (τ.obj i).unop.left.shape),
      interval v i (c 0) ≤ interval v' i (c 0) := forall_congr' fun i => isVertical_iff
  have key' : ∀ i c, interval v i c ≤ interval v' i c ↔
      v (.inl ⟨i, c⟩) ≤ v' (.inl ⟨i, c⟩) ∧ v (.inr ⟨i, c⟩) ≤ v' (.inr ⟨i, c⟩) := fun i c =>
    (Set.Ioo_subset_Ioo_iff (by linarith [hv.lt i c])).trans (and_congr_left' neg_le_neg_iff)
  rw [key]
  constructor
  · rintro h (⟨i, c⟩ | ⟨i, c⟩)
    · exact ((key' i c).1 (h i (toCell c))).1
    · exact ((key' i c).1 (h i (toCell c))).2
  · exact fun h i c => (key' i (c 0)).2 ⟨h _, h _⟩

/-- The ends of the parts of a chain of rows. -/
noncomputable def ends (c : ComposableArrows (LineRow N) n) : Ends (c ⋙ toOver) → ℝ :=
  Sum.elim (fun x => -sInf ((c.obj x.1).part (toCell x.2) : Set ℝ))
    fun x => sSup ((c.obj x.1).part (toCell x.2) : Set ℝ)

/-- The ends of a part, with the marked points below, inside and above it. -/
theorem exists_ends (c : ComposableArrows (LineRow N) n) (i : Fin (n + 1))
    (d : Fin (steps (c ⋙ toOver) i)) : ∃ a b : ℝ, a < b ∧
      ((c.obj i).part (toCell d) : Set ℝ) = Set.Ioo a b ∧
        ends c (.inl ⟨i, d⟩) = -a ∧ ends c (.inr ⟨i, d⟩) = b ∧ ∀ k : Fin N,
          (k.castSucc < height (c ⋙ toOver) i d.castSucc → (k : ℝ) ≤ a) ∧
            (height (c ⋙ toOver) i d.castSucc ≤ k.castSucc →
              k.castSucc < height (c ⋙ toOver) i d.succ → a < (k : ℝ) ∧ (k : ℝ) < b) ∧
                (height (c ⋙ toOver) i d.succ ≤ k.castSucc → b ≤ (k : ℝ)) := by
  obtain ⟨a, b, hab, h, hk⟩ := (c.obj i).isPart (toCell d)
  exact ⟨a, b, hab, h, congrArg Neg.neg ((congrArg sInf h).trans (csInf_Ioo hab)),
    (congrArg sSup h).trans (csSup_Ioo hab), hk⟩

/-- A part lies between its ends. -/
theorem interval_ends (c : ComposableArrows (LineRow N) n) (i : Fin (n + 1))
    (d : Fin (steps (c ⋙ toOver) i)) : interval (ends c) i d = (c.obj i).part (toCell d) := by
  obtain ⟨a, b, -, h, ha, hb, -⟩ := exists_ends c i d
  exact Opens.ext ((congrArg₂ Set.Ioo (by rw [ha, neg_neg]) hb).trans h.symm)

/-- The ends of the parts of a chain of rows describe nested rows. -/
theorem isNested_ends (c : ComposableArrows (LineRow N) n) : IsNested (ends c) := by
  have hlt : ∀ i d, 0 < ends c (.inl ⟨i, d⟩) + ends c (.inr ⟨i, d⟩) := fun i d => by
    obtain ⟨a, b, hab, -, ha, hb, -⟩ := exists_ends c i d
    linarith
  refine ⟨hlt, fun i d k h => ?_, fun i d k h h' => ?_, fun i d k h => ?_, fun i d d' h => ?_,
    fun i j f d e h h' => ?_⟩
  · obtain ⟨a, b, -, -, ha, -, hk⟩ := exists_ends c i d
    exact ha.trans_le (neg_le_neg ((hk k).1 h))
  · obtain ⟨a, b, -, -, ha, hb, hk⟩ := exists_ends c i d
    have := (hk k).2.1 h h'
    exact ⟨(neg_lt_neg this.1).trans_eq ha.symm, this.2.trans_eq hb.symm⟩
  · obtain ⟨a, b, -, -, -, hb, hk⟩ := exists_ends c i d
    exact hb.trans_le ((hk k).2.2 h)
  · obtain ⟨a, b, hab, hU, -, hb, -⟩ := exists_ends c i d
    obtain ⟨a', b', hab', hU', ha', -, -⟩ := exists_ends c i d'
    rw [hb, ha', add_neg_nonpos_iff, ← csSup_Ioo hab, ← csInf_Ioo hab']
    exact csSup_le (Set.nonempty_Ioo.2 hab) fun x hx => le_csInf (Set.nonempty_Ioo.2 hab')
      fun y hy => ((c.obj i).lt (toCell d) (toCell d') h x (hU.ge hx) y (hU'.ge hy)).le
  · have := (c.map f).2 (toCell d) (toCell e) ((DeltaN.cutCell_eq_some_iff _ _ _).2 fun k => by
      obtain rfl := Subsingleton.elim k 0
      exact ⟨h, h'⟩)
    rw [← interval_ends, ← interval_ends] at this
    exact ((Set.Ioo_subset_Ioo_iff (by linarith [hlt i d])).1 this).imp_left neg_le_neg_iff.1

/-- Every lift of a chain is given by its ends. -/
theorem exists_rowLift (x : ChainLift (toOver (N := N)) τ) :
    ∃ (v : Ends τ → ℝ) (hv : IsNested v), rowLift hv ≤ x ∧ x ≤ rowLift hv := by
  obtain ⟨c, rfl⟩ := x
  have key : ∀ i (d : DeltaN.Cell (c.obj i).cells.left.shape),
      interval (ends c) i (d 0) = (c.obj i).part d := fun i d =>
    (interval_ends c i (d 0)).trans (congrArg (c.obj i).part (toCell_zero d))
  exact ⟨ends c, isNested_ends c, fun i => isVertical_iff.2 fun d => (key i d).le,
    fun i => isVertical_iff.2 fun d => (key i d).ge⟩

/-- **The rows over a chain of monotone maps form a preorder with weakly contractible nerve.** -/
theorem isContractible_nerve_chainLift
    (τ : ComposableArrows (Over (DeltaN.of.{0} fun _ : Fin 1 => ⦋N⦌))ᵒᵖ n) :
    Nonempty (ChainLift (toOver (N := N)) τ) ∧
      IsContractible (nerve (ChainLift (toOver (N := N)) τ)) := by
  have hne : Nonempty (ChainLift (toOver (N := N)) τ) := by
    obtain ⟨v, hv⟩ := exists_isNested τ
    exact ⟨rowLift hv⟩
  refine ⟨hne, ?_⟩
  choose v hv h h' using exists_rowLift (τ := τ)
  have hle : ∀ x y, x ≤ y ↔ v x ≤ v y := fun x y =>
    ⟨fun hxy => (rowLift_le_iff (hv x) (hv y)).1 ((h x).trans (hxy.trans (h' y))),
      fun hxy => (h' x).trans (((rowLift_le_iff (hv x) (hv y)).2 hxy).trans (h y))⟩
  have hrange : Set.range v = {v | IsNested v} := by
    refine subset_antisymm (fun _ ⟨x, hx⟩ => hx ▸ hv x) fun w hw => ⟨rowLift hw, ?_⟩
    exact le_antisymm ((rowLift_le_iff (hv _) hw).1 (h _)) ((rowLift_le_iff hw (hv _)).1 (h' _))
  refine isContractible_nerve_of_convex v hle (hrange ▸ convex_isNested) fun x => ?_
  obtain ⟨ε, hε, h⟩ := (hv x).exists_smaller
  exact ⟨ε, hε, hrange ▸ h⟩

end Chains

end FactorizationHomology.LineRow
