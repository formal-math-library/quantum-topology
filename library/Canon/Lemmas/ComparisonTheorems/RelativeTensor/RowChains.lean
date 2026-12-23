import Canon.Lemmas.ComparisonTheorems.RelativeTensor.NestedEnds
import Canon.Lemmas.FactorizationHomology.Interval
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.FurtherNotions.GluedExcision.ChainLift
import Canon.FurtherNotions.IntervalModules

/-!
# The rows of intervals over a chain of cellular objects

A row of intervals of `[-1, 1]` lies over a cellular object over `[2]`, which says what kind of
interval belongs to each step.  The rows over a chain of cellular objects are determined by the ends
of their intervals, which form a convex set.  So these rows form a preorder with weakly contractible
nerve.

## Main results

* `ComparisonTheorems.IntervalModules.IntervalRow.isContractible_nerve_chainLift`
-/

universe u

open CategoryTheory Opposite SSet Simplicial Set
open InfinityCat FurtherNotions.GluedExcision FactorizationHomology

namespace ComparisonTheorems.IntervalModules.IntervalRow

open RelativeTensor

/-! ### Parts and their ends -/

/-- The points of a part are those of `[-1, 1]` between its free ends. -/
theorem IsPart.mem_iff {i j : Fin 3} {U : Set ℝ} (h : IsPart i j U) (hij : i ≤ j) {x : ℝ} :
    x ∈ U ↔ x ∈ Icc (-1 : ℝ) 1 ∧ (i = 1 ∨ j = 1) ∧ (i = 1 → sInf U < x) ∧ (j = 1 → x < sSup U) := by
  rw [IsPart] at h
  split_ifs at h with h'
  · obtain ⟨rfl, h'⟩ := h'
    subst h
    simp [h']
  · obtain ⟨hU, h₀, h₁⟩ := h
    rcases IntervalOp.isBasic_Icc_iff.1 hU with ⟨a, ha, ha', rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩ |
      ⟨b, hb, hb', rfl⟩
    · obtain rfl : i = 0 := h₀.1 ⟨le_rfl, ha⟩
      have hj : j ≠ 2 := fun h => (h₁.2 h).2.not_ge ha'
      obtain rfl : j = 1 := by omega
      rw [csSup_Ico ha]
      simp only [mem_Ico, mem_Icc]
      grind
    · have hi : i ≠ 0 := fun h => (h₀.2 h).1.not_ge ha
      have hj : j ≠ 2 := fun h => (h₁.2 h).2.not_ge hb
      obtain rfl : i = 1 := by omega
      obtain rfl : j = 1 := by omega
      rw [csSup_Ioo hab, csInf_Ioo hab]
      simp only [mem_Ioo, mem_Icc]
      grind
    · obtain rfl : j = 2 := h₁.1 ⟨hb', le_rfl⟩
      have hi : i ≠ 0 := fun h => (h₀.2 h).1.not_ge hb
      obtain rfl : i = 1 := by omega
      rw [csInf_Ioc hb']
      simp only [mem_Ioc, mem_Icc]
      grind

/-- The set of the points of `[-1, 1]` between given free ends. -/
def segment (i j : Fin 3) (a b : ℝ) : Set ℝ :=
  {x | x ∈ Icc (-1 : ℝ) 1 ∧ (i = 1 ∨ j = 1) ∧ (i = 1 → a < x) ∧ (j = 1 → x < b)}

/-- The segment with given free ends is a part. -/
theorem isPart_segment {i j : Fin 3} (hij : i ≤ j) (hij' : (j : ℕ) ≤ i + 1) {a b : ℝ}
    (ha : i = 1 → -1 ≤ a ∧ a < 1) (hb : j = 1 → -1 < b ∧ b ≤ 1) (hab : i = 1 → j = 1 → a < b) :
    IsPart i j (segment i j a b) := by
  rw [IsPart]
  split_ifs with h
  · obtain ⟨rfl, h⟩ := h
    exact eq_empty_of_forall_notMem fun x hx => hx.2.1.elim h h
  · by_cases hi : i = 1
    · subst hi
      by_cases hj : j = 1
      · subst hj
        have e : segment 1 1 a b = Ioo a b := by
          ext x
          simp only [segment, mem_Icc, mem_Ioo]
          have := ha rfl
          have := hb rfl
          grind
        rw [e]
        refine ⟨IntervalOp.isBasic_Icc_iff.2 (.inr (.inl ⟨a, b, (ha rfl).1, hab rfl rfl,
          (hb rfl).2, rfl⟩)), iff_of_false (fun h => h.1.not_ge (ha rfl).1) (by decide),
          iff_of_false (fun h => h.2.not_ge (hb rfl).2) (by decide)⟩
      · obtain rfl : j = 2 := by omega
        have e : segment 1 2 a b = Ioc a 1 := by
          ext x
          simp only [segment, mem_Icc, mem_Ioc]
          have := ha rfl
          grind
        rw [e]
        exact ⟨IntervalOp.isBasic_Icc_iff.2 (.inr (.inr ⟨a, (ha rfl).1, (ha rfl).2, rfl⟩)),
          iff_of_false (fun h => h.1.not_ge (ha rfl).1) (by decide),
          iff_of_true ⟨(ha rfl).2, le_rfl⟩ rfl⟩
    · obtain rfl : j = 1 := by omega
      obtain rfl : i = 0 := by omega
      have e : segment 0 1 a b = Ico (-1) b := by
        ext x
        simp only [segment, mem_Icc, mem_Ico]
        have := hb rfl
        grind
      rw [e]
      exact ⟨IntervalOp.isBasic_Icc_iff.2 (.inl ⟨b, (hb rfl).1, (hb rfl).2, rfl⟩),
        iff_of_true ⟨le_rfl, (hb rfl).1⟩ rfl,
        iff_of_false (fun h => h.2.not_ge (hb rfl).2) (by decide)⟩

/-- A smaller segment has larger lower ends. -/
theorem le_of_segment_subset_left {i j : Fin 3} {a b a' b' : ℝ}
    (ha : i = 1 → -1 ≤ a ∧ a < 1) (hb : j = 1 → -1 < b ∧ b ≤ 1) (hab : i = 1 → j = 1 → a < b)
    (h : segment i j a b ⊆ segment i j a' b') (hi : i = 1) : a' ≤ a := by
  subst hi
  by_contra haa'
  obtain ⟨x, hx, hx'⟩ := exists_between (show a < min a' (if j = 1 then b else 1) from
    lt_min (not_le.1 haa') (by split_ifs with hj; exacts [hab rfl hj, (ha rfl).2]))
  have := lt_min_iff.1 hx'
  refine (lt_min_iff.1 hx').1.not_ge (le_of_lt ((h ⟨⟨((ha rfl).1.trans_lt hx).le, ?_⟩, .inl rfl,
    fun _ => hx, fun hj => ?_⟩).2.2.1 rfl))
  · have := this.2
    split_ifs at this with hj
    exacts [this.le.trans (hb hj).2, this.le]
  · have := this.2
    rwa [if_pos hj] at this

/-- A smaller segment has smaller upper ends. -/
theorem le_of_segment_subset_right {i j : Fin 3} {a b a' b' : ℝ}
    (ha : i = 1 → -1 ≤ a ∧ a < 1) (hb : j = 1 → -1 < b ∧ b ≤ 1) (hab : i = 1 → j = 1 → a < b)
    (h : segment i j a b ⊆ segment i j a' b') (hj : j = 1) : b ≤ b' := by
  subst hj
  by_contra hbb'
  obtain ⟨x, hx', hx⟩ := exists_between (show max b' (if i = 1 then a else -1) < b from
    max_lt (not_le.1 hbb') (by split_ifs with hi; exacts [hab hi rfl, (hb rfl).1]))
  have := max_lt_iff.1 hx'
  refine (max_lt_iff.1 hx').1.not_ge (le_of_lt ((h ⟨⟨?_, (hx.trans_le (hb rfl).2).le⟩, .inr rfl,
    fun hi => ?_, fun _ => hx⟩).2.2.2 rfl))
  · have := this.2
    split_ifs at this with hi
    exacts [(ha hi).1.trans this.le, this.le]
  · have := this.2
    rwa [if_pos hi] at this

/-- A part with a free end is a basic interval. -/
theorem IsPart.isBasic {i j : Fin 3} {U : Set ℝ} (h : IsPart i j U) (h' : i = 1 ∨ j = 1) :
    IntervalOp.IsBasic (Icc (-1) 1) U := by
  rw [IsPart, if_neg (by rintro ⟨rfl, hi⟩; exact h'.elim hi hi)] at h
  exact h.1

/-- A part with a free end is not empty. -/
theorem IsPart.nonempty {i j : Fin 3} {U : Set ℝ} (h : IsPart i j U) (h' : i = 1 ∨ j = 1) :
    U.Nonempty :=
  (h.isBasic h').2.1

/-- A part lies in `[-1, 1]`. -/
theorem IsPart.subset {i j : Fin 3} {U : Set ℝ} (h : IsPart i j U) : U ⊆ Icc (-1) 1 := by
  rw [IsPart] at h
  split_ifs at h
  · exact h ▸ empty_subset _
  · exact h.1.1

/-- A part is bounded below. -/
theorem IsPart.bddBelow {i j : Fin 3} {U : Set ℝ} (h : IsPart i j U) : BddBelow U :=
  bddBelow_Icc.mono h.subset

/-- A part is bounded above. -/
theorem IsPart.bddAbove {i j : Fin 3} {U : Set ℝ} (h : IsPart i j U) : BddAbove U :=
  bddAbove_Icc.mono h.subset

/-- The free lower end of a part lies in `[-1, 1)`. -/
theorem IsPart.sInf_mem {i j : Fin 3} {U : Set ℝ} (h : IsPart i j U) (hij : i ≤ j) (hi : i = 1) :
    -1 ≤ sInf U ∧ sInf U < 1 := by
  obtain ⟨x, hx⟩ := h.nonempty (.inl hi)
  exact ⟨le_csInf ⟨x, hx⟩ fun y hy => (h.subset hy).1,
    (((h.mem_iff hij).1 hx).2.2.1 hi).trans_le (h.subset hx).2⟩

/-- The free upper end of a part lies in `(-1, 1]`. -/
theorem IsPart.sSup_mem {i j : Fin 3} {U : Set ℝ} (h : IsPart i j U) (hij : i ≤ j) (hj : j = 1) :
    -1 < sSup U ∧ sSup U ≤ 1 := by
  obtain ⟨x, hx⟩ := h.nonempty (.inr hj)
  exact ⟨(h.subset hx).1.trans_lt (((h.mem_iff hij).1 hx).2.2.2 hj),
    csSup_le ⟨x, hx⟩ fun y hy => (h.subset hy).2⟩

/-- The free ends of a part are in order. -/
theorem IsPart.sInf_lt_sSup {i j : Fin 3} {U : Set ℝ} (h : IsPart i j U) (hij : i ≤ j) (hi : i = 1)
    (hj : j = 1) : sInf U < sSup U := by
  obtain ⟨x, hx⟩ := h.nonempty (.inl hi)
  have := (h.mem_iff hij).1 hx
  exact (this.2.2.1 hi).trans (this.2.2.2 hj)

/-! ### Rows over a chain -/

/-- The rows with their morphisms in a large universe, over the cellular objects. -/
def liftedCells : ULiftHom.{u + 1} IntervalRow.{u} ⥤
    ULiftHom.{u + 1} (DeltaN.CellOver.{u + 1} DeltaN.two)ᵒᵖ :=
  ULiftHom.down ⋙ toCells ⋙ ULiftHom.up

/-- A morphism of rows is determined by its morphism of cellular objects. -/
instance : liftedCells.{u}.Faithful :=
  ⟨fun h => ULift.ext _ _ (Subtype.ext (Quiver.Hom.op_inj (congrArg ULift.down h)))⟩

variable {n : ℕ} {τ : ComposableArrows (ULiftHom.{u + 1} (DeltaN.CellOver.{u + 1} DeltaN.two)ᵒᵖ) n}

/-- The steps have no jumps. -/
theorem height_succ_le (i : Fin (n + 1)) (c : Fin (steps τ i)) :
    (height τ i c.succ : ℕ) ≤ height τ i c.castSucc + 1 :=
  (cell τ i).property 0 c

/-- The steps do not go down. -/
theorem height_castSucc_le (i : Fin (n + 1)) (c : Fin (steps τ i)) :
    height τ i c.castSucc ≤ height τ i c.succ :=
  (height τ i).monotone (Fin.castSucc_lt_succ (i := c)).le

/-- The lower end of an interval, if it is free. -/
noncomputable def lower (v : FreeEnd τ → ℝ) (i : Fin (n + 1)) (c : Fin (steps τ i)) : ℝ :=
  if h : height τ i c.castSucc = 1 then -v (lowerEnd h) else 0

/-- The upper end of an interval, if it is free. -/
noncomputable def upper (v : FreeEnd τ → ℝ) (i : Fin (n + 1)) (c : Fin (steps τ i)) : ℝ :=
  if h : height τ i c.succ = 1 then v (upperEnd h) else 0

/-- The lower end is the negative of the coordinate. -/
theorem lower_eq (v : FreeEnd τ → ℝ) {i : Fin (n + 1)} {c : Fin (steps τ i)}
    (h : height τ i c.castSucc = 1) : lower v i c = -v (lowerEnd h) :=
  dif_pos h

/-- The upper end is the coordinate. -/
theorem upper_eq (v : FreeEnd τ → ℝ) {i : Fin (n + 1)} {c : Fin (steps τ i)}
    (h : height τ i c.succ = 1) : upper v i c = v (upperEnd h) :=
  dif_pos h

/-- The interval of a step. -/
noncomputable def interval (v : FreeEnd τ → ℝ) (i : Fin (n + 1)) (c : Fin (steps τ i)) : Set ℝ :=
  segment (height τ i c.castSucc) (height τ i c.succ) (lower v i c) (upper v i c)

section

variable {v : FreeEnd τ → ℝ} (hv : IsNested v)

include hv

/-- A free lower end lies in `[-1, 1)`. -/
theorem lower_mem {i : Fin (n + 1)} {c : Fin (steps τ i)} (h : height τ i c.castSucc = 1) :
    -1 ≤ lower v i c ∧ lower v i c < 1 := by
  rw [lower_eq v h]
  exact ⟨neg_le_neg (hv.le_one _), neg_lt.1 (hv.neg_one_lt _)⟩

/-- A free upper end lies in `(-1, 1]`. -/
theorem upper_mem {i : Fin (n + 1)} {c : Fin (steps τ i)} (h : height τ i c.succ = 1) :
    -1 < upper v i c ∧ upper v i c ≤ 1 := by
  rw [upper_eq v h]
  exact ⟨hv.neg_one_lt _, hv.le_one _⟩

/-- Free ends are in order. -/
theorem lower_lt_upper {i : Fin (n + 1)} {c : Fin (steps τ i)} (h : height τ i c.castSucc = 1)
    (h' : height τ i c.succ = 1) : lower v i c < upper v i c := by
  rw [lower_eq v h, upper_eq v h']
  have := hv.lt h h'
  linarith

/-- The interval of a step is a part. -/
theorem isPart_interval (i : Fin (n + 1)) (c : Fin (steps τ i)) :
    IsPart (height τ i c.castSucc) (height τ i c.succ) (interval v i c) :=
  isPart_segment (height_castSucc_le i c) (height_succ_le i c) (lower_mem hv) (upper_mem hv)
    (lower_lt_upper hv)

/-- The intervals are in increasing order. -/
theorem interval_lt {i : Fin (n + 1)} {c c' : Fin (steps τ i)} (hc : c < c') {x y : ℝ}
    (hx : x ∈ interval v i c) (hy : y ∈ interval v i c') : x < y := by
  have h := (height τ i).monotone (show c.succ ≤ c'.castSucc from hc)
  have h₁ := height_castSucc_le i c
  have h₂ := height_castSucc_le i c'
  have h₃ : height τ i c.succ = 1 := by have := hx.2.1; have := hy.2.1; omega
  have h₄ : height τ i c'.castSucc = 1 := by have := hx.2.1; have := hy.2.1; omega
  have h₅ := hx.2.2.2 h₃
  have h₆ := hy.2.2.1 h₄
  rw [upper_eq v h₃] at h₅
  rw [lower_eq v h₄] at h₆
  linarith [hv.ordered hc h₃ h₄]

/-- The interval of a step lies in that of a later step that covers it. -/
theorem interval_subset {i j : Fin (n + 1)} (f : i ⟶ j) {c : Fin (steps τ i)} {d : Fin (steps τ j)}
    (h₁ : around τ f d.castSucc ≤ c.castSucc) (h₂ : c.succ ≤ around τ f d.succ) :
    interval v i c ⊆ interval v j d := by
  intro x hx
  have e₁ := (height τ i).monotone h₁
  have e₂ := (height τ i).monotone h₂
  rw [height_around] at e₁ e₂
  have e₃ := height_succ_le j d
  have e₄ := height_castSucc_le i c
  have h := hx.2.1
  refine ⟨hx.1, by omega, fun h' => ?_, fun h' => ?_⟩
  · have e : height τ i c.castSucc = 1 := by omega
    refine lt_of_le_of_lt ?_ (hx.2.2.1 e)
    rw [lower_eq v h', lower_eq v e]
    exact neg_le_neg (hv.lower_le f h₁ h₂ e h')
  · have e : height τ i c.succ = 1 := by omega
    refine lt_of_lt_of_le (hx.2.2.2 e) ?_
    rw [upper_eq v h', upper_eq v e]
    exact hv.upper_le f h₁ h₂ e h'

/-- The row at a time. -/
noncomputable def row (i : Fin (n + 1)) : IntervalRow.{u} :=
  ⟨⟨cell τ i, fun c => interval v i (c 0)⟩, fun c => isPart_interval hv i (c 0),
    fun _ _ h _ hx _ hy => interval_lt hv h hx hy⟩

/-- The chain of rows. -/
noncomputable def rowChain : ComposableArrows (ULiftHom.{u + 1} IntervalRow.{u}) n where
  obj i := ULiftHom.objUp (row hv i)
  map f := ULift.up ⟨(τ.map f).down.unop, fun c d h =>
    interval_subset hv f ((DeltaN.cutCell_eq_some_iff _ c d).1 h 0).1
      ((DeltaN.cutCell_eq_some_iff _ c d).1 h 0).2⟩
  map_id i := ULift.ext _ _ (Subtype.ext (congrArg (fun f => f.down.unop) (τ.map_id i)))
  map_comp f g := ULift.ext _ _ (Subtype.ext (congrArg (fun f => f.down.unop) (τ.map_comp f g)))

/-- The chain of rows lies over the given chain. -/
theorem rowChain_comp : rowChain hv ⋙ liftedCells = τ :=
  rfl

/-- The lift of a chain. -/
noncomputable def rowLift : ChainLift liftedCells τ :=
  ⟨rowChain hv, rowChain_comp hv⟩

end

/-- Rows over one cellular object are ordered by the inclusions of their parts. -/
theorem isVertical_iff {X : DeltaN.CellOver.{u + 1} DeltaN.two}
    {U U' : DeltaN.Cell X.obj.left.shape → Set ℝ} {h h'} :
    IsVertical liftedCells (ULiftHom.objUp (⟨⟨X, U⟩, h⟩ : IntervalRow.{u}))
      (ULiftHom.objUp (⟨⟨X, U'⟩, h'⟩ : IntervalRow.{u})) ↔ ∀ c, U c ⊆ U' c := by
  constructor
  · rintro ⟨f, e, he⟩ c
    refine f.down.2 c c ?_
    have hf : f.down.1 = 𝟙 X := congrArg (fun g => g.down.unop) he
    rw [hf]
    exact DeltaN.cutCell_id _ c
  · intro H
    refine ⟨ULift.up ⟨𝟙 X, fun c d hcd => ?_⟩, rfl, rfl⟩
    obtain rfl : c = d := Option.some.inj ((DeltaN.cutCell_id _ c).symm.trans hcd)
    exact H c

/-- A step as a cell. -/
def toCell {I : Fin 1 → SimplexCategory} (c : Fin (I 0).len) : DeltaN.Cell I :=
  Fin.cases (motive := fun k => Fin (I k).len) c fun k => k.elim0

/-- A cell is the cell of its step. -/
theorem toCell_zero {I : Fin 1 → SimplexCategory} (c : DeltaN.Cell I) : toCell (c 0) = c :=
  funext fun k => by obtain rfl := Subsingleton.elim k 0; rfl

/-- The lifts of a chain are ordered by their coordinates. -/
theorem rowLift_le_iff {v v' : FreeEnd τ → ℝ} (hv : IsNested v) (hv' : IsNested v') :
    rowLift hv ≤ rowLift hv' ↔ v ≤ v' := by
  have key : rowLift hv ≤ rowLift hv' ↔ ∀ i (c : DeltaN.Cell (cell τ i).obj.left.shape),
      interval v i (c 0) ⊆ interval v' i (c 0) := forall_congr' fun i => isVertical_iff
  rw [key]
  constructor
  · rintro h ⟨⟨i, c⟩ | ⟨i, c⟩, hc⟩
    · replace hc : height τ i c.castSucc = 1 := hc
      have : lower v' i c ≤ lower v i c := le_of_segment_subset_left (lower_mem hv) (upper_mem hv)
        (lower_lt_upper hv) (h i (toCell c)) hc
      rw [lower_eq v hc, lower_eq v' hc] at this
      exact neg_le_neg_iff.1 this
    · replace hc : height τ i c.succ = 1 := hc
      have : upper v i c ≤ upper v' i c := le_of_segment_subset_right (lower_mem hv) (upper_mem hv)
        (lower_lt_upper hv) (h i (toCell c)) hc
      rwa [upper_eq v hc, upper_eq v' hc] at this
  · intro h i c x hx
    refine ⟨hx.1, hx.2.1, fun h' => lt_of_le_of_lt ?_ (hx.2.2.1 h'), fun h' =>
      lt_of_lt_of_le (hx.2.2.2 h') ?_⟩
    · rw [lower_eq v h', lower_eq v' h']
      exact neg_le_neg (h _)
    · rw [upper_eq v h', upper_eq v' h']
      exact h _

/-- The ends of the parts of a chain of rows. -/
noncomputable def ends (c : ComposableArrows (ULiftHom.{u + 1} IntervalRow.{u}) n) :
    FreeEnd (c ⋙ liftedCells) → ℝ := fun x =>
  x.1.elim (fun x => -sInf ((ULiftHom.objDown (c.obj x.1)).part (toCell x.2)))
    fun x => sSup ((ULiftHom.objDown (c.obj x.1)).part (toCell x.2))

/-- The ends of the parts of a chain of rows describe nested rows. -/
theorem isNested_ends (c : ComposableArrows (ULiftHom.{u + 1} IntervalRow.{u}) n) :
    IsNested (ends c) := by
  have hpart : ∀ i (d : Fin (steps (c ⋙ liftedCells) i)),
      IsPart (height (c ⋙ liftedCells) i d.castSucc) (height (c ⋙ liftedCells) i d.succ)
        ((ULiftHom.objDown (c.obj i)).part (toCell d)) :=
    fun i d => (ULiftHom.objDown (c.obj i)).2.1 (toCell d)
  have hsub : ∀ {i j} (f : i ⟶ j) {d : Fin (steps (c ⋙ liftedCells) i)}
      {e : Fin (steps (c ⋙ liftedCells) j)},
      around (c ⋙ liftedCells) f e.castSucc ≤ d.castSucc →
        d.succ ≤ around (c ⋙ liftedCells) f e.succ →
          (ULiftHom.objDown (c.obj i)).part (toCell d) ⊆
            (ULiftHom.objDown (c.obj j)).part (toCell e) :=
    fun f d e h₁ h₂ => (c.map f).down.2 (toCell d) (toCell e)
      ((DeltaN.cutCell_eq_some_iff _ _ _).2 fun k => by
        obtain rfl := Subsingleton.elim k 0
        exact ⟨h₁, h₂⟩)
  refine ⟨?_, ?_, fun i d h h' => ?_, fun i d d' hd h h' => ?_,
      fun i j f d e h₁ h₂ h h' => ?_, fun i j f d e h₁ h₂ h h' => ?_⟩
  · rintro ⟨⟨i, d⟩ | ⟨i, d⟩, hd⟩
    · exact neg_lt_neg ((hpart i d).sInf_mem (height_castSucc_le i d) hd).2
    · exact ((hpart i d).sSup_mem (height_castSucc_le i d) hd).1
  · rintro ⟨⟨i, d⟩ | ⟨i, d⟩, hd⟩
    · exact neg_le.1 ((hpart i d).sInf_mem (height_castSucc_le i d) hd).1
    · exact ((hpart i d).sSup_mem (height_castSucc_le i d) hd).2
  · exact lt_neg_add_iff_lt.2 ((hpart i d).sInf_lt_sSup (height_castSucc_le i d) h h')
  · refine add_neg_nonpos_iff.2 (csSup_le ((hpart i d).nonempty (.inr h)) fun x hx =>
      le_csInf ((hpart i d').nonempty (.inl h')) fun y hy => ?_)
    exact ((ULiftHom.objDown (c.obj i)).2.2 (toCell d) (toCell d') hd x hx y hy).le
  · exact neg_le_neg (csInf_le_csInf (hpart j e).bddBelow ((hpart i d).nonempty (.inl h))
      (hsub f h₁ h₂))
  · exact csSup_le_csSup (hpart j e).bddAbove ((hpart i d).nonempty (.inr h)) (hsub f h₁ h₂)

/-- Every lift of a chain is given by its ends. -/
theorem exists_rowLift (x : ChainLift liftedCells τ) :
    ∃ (v : FreeEnd τ → ℝ) (hv : IsNested v), rowLift hv ≤ x ∧ x ≤ rowLift hv := by
  obtain ⟨c, rfl⟩ := x
  have key : ∀ i (d : DeltaN.Cell (ULiftHom.objDown (c.obj i)).shape),
      interval (ends c) i (d 0) = (ULiftHom.objDown (c.obj i)).part d := fun i d => by
    ext x
    have hp := (ULiftHom.objDown (c.obj i)).2.1 d
    rw [hp.mem_iff (height_castSucc_le (τ := c ⋙ liftedCells) i (d 0))]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr (forall_congr' fun h => ?_)
      (forall_congr' fun h => ?_)
    · rw [lower_eq (ends c) h]
      change - -sInf ((ULiftHom.objDown (c.obj i)).part (toCell (d 0))) < x ↔ _
      rw [neg_neg, toCell_zero]
    · rw [upper_eq (ends c) h]
      change x < sSup ((ULiftHom.objDown (c.obj i)).part (toCell (d 0))) ↔ _
      rw [toCell_zero]
  exact ⟨ends c, isNested_ends c, fun i => isVertical_iff.2 fun d => (key i d).subset,
    fun i => isVertical_iff.2 fun d => (key i d).superset⟩

variable (τ) in
/-- **The rows over a chain of cellular objects form a preorder with weakly contractible nerve.** -/
theorem isContractible_nerve_chainLift :
    Nonempty (ChainLift liftedCells τ) ∧ IsContractible (nerve (ChainLift liftedCells τ)) := by
  have hne : Nonempty (ChainLift liftedCells τ) := by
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

/-- The morphisms of rows over identities. -/
def keepsCells : MorphismProperty IntervalRow.{u} :=
  fun r s f => ∃ h : toCells.obj r = toCells.obj s, toCells.map f = eqToHom h

/-- The morphism of an equality does not see the universe of the morphisms. -/
theorem down_eqToHom {C : Type u} [Category.{0} C] {a b : ULiftHom.{u} C} (h : a = b) :
    (eqToHom h).down = eqToHom (congrArg ULiftHom.objDown h) := by
  subst h
  rfl

/-- The morphisms over identities are the same when the morphisms are lifted to the universe of the
objects. -/
theorem keepsCells_iff {r s : IntervalRow.{u}} (f : r ⟶ s) : keepsCells f ↔
    ∃ h : liftedCells.obj (ULiftHom.objUp r) = liftedCells.obj (ULiftHom.objUp s),
      liftedCells.map (ULiftHom.up.map f) = eqToHom h :=
  ⟨fun ⟨h, h'⟩ => ⟨congrArg ULiftHom.objUp h, ULift.ext _ _ (h'.trans (down_eqToHom _).symm)⟩,
    fun ⟨h, h'⟩ => ⟨congrArg ULiftHom.objDown h, (congrArg ULift.down h').trans (down_eqToHom h)⟩⟩

end ComparisonTheorems.IntervalModules.IntervalRow
