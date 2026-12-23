/-
The disc-like subsets of `[-1, 1]` that contain both end points, as configurations of gaps.
-/
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.FactorizationHomology.Interval
import Mathlib.Order.Category.Preord
import Mathlib.Tactic.Linarith

/-!
# Configurations of gaps in `[-1, 1]`

A configuration of gaps is a finite, nonempty, increasing family of separated closed intervals of
`(-1, 1)`, some of which may be points.  Its complement in `[-1, 1]` is a disc-like open subset
that contains both end points, every such subset arises from the configuration of its gaps, and
an inclusion that is bijective on gaps is an isotopy equivalence.

## Main definitions and results

* `FactorizationHomology.Bridge.GapData`: configurations of gaps, ordered by their complements.
* `FactorizationHomology.Bridge.EndsDisc.data`, `FactorizationHomology.Bridge.GapData.toDisc`:
  the two passages between configurations and subsets.
* `FactorizationHomology.Bridge.GapData.isIsotopyEquivalence_outside`
-/

open CategoryTheory Set

universe u

namespace FactorizationHomology.Bridge

/-- A finite, nonempty, increasing family of separated closed intervals of `(-1, 1)`. -/
structure GapData : Type where
  /-- One less than the number of gaps. -/
  deg : ℕ
  /-- The left ends. -/
  start : Fin (deg + 1) → ℝ
  /-- The right ends. -/
  stop : Fin (deg + 1) → ℝ
  start_le_stop : ∀ i, start i ≤ stop i
  neg_one_lt : ∀ i, -1 < start i
  stop_lt_one : ∀ i, stop i < 1
  separated : ∀ ⦃i j⦄, i < j → stop i < start j

namespace GapData

variable {X Y Z : GapData}

instance : Preorder GapData where
  le X Y := ∀ j, ∃ i, X.start i ≤ Y.start j ∧ Y.stop j ≤ X.stop i
  le_refl _ j := ⟨j, le_rfl, le_rfl⟩
  le_trans X Y Z h h' k := by
    obtain ⟨j, hj₁, hj₂⟩ := h' k
    obtain ⟨i, hi₁, hi₂⟩ := h j
    exact ⟨i, hi₁.trans hj₁, hj₂.trans hi₂⟩

/-- A point lies in at most one gap. -/
theorem gap_unique (X : GapData) {x : ℝ} {i i' : Fin (X.deg + 1)} (h₁ : X.start i ≤ x)
    (h₂ : x ≤ X.stop i) (h₁' : X.start i' ≤ x) (h₂' : x ≤ X.stop i') : i = i' := by
  rcases lt_trichotomy i i' with h | h | h
  · linarith [X.separated h]
  · exact h
  · linarith [X.separated h]

/-- The gap of `X` around a gap of a larger configuration. -/
noncomputable def index (h : X ≤ Y) : Fin (Y.deg + 1) →o Fin (X.deg + 1) where
  toFun j := (h j).choose
  monotone' j k hjk := le_of_not_gt fun hlt ↦ by
    rcases hjk.eq_or_lt with rfl | hlt'
    · exact lt_irrefl _ hlt
    linarith [X.separated hlt, (h j).choose_spec.1, (h k).choose_spec.2, Y.start_le_stop j,
      Y.start_le_stop k, Y.separated hlt']

theorem index_spec (h : X ≤ Y) (j : Fin (Y.deg + 1)) :
    X.start (index h j) ≤ Y.start j ∧ Y.stop j ≤ X.stop (index h j) :=
  (h j).choose_spec

theorem index_eq (h : X ≤ Y) {j : Fin (Y.deg + 1)} {i : Fin (X.deg + 1)}
    (h₁ : X.start i ≤ Y.start j) (h₂ : Y.stop j ≤ X.stop i) : index h j = i :=
  X.gap_unique (index_spec h j).1 ((Y.start_le_stop j).trans (index_spec h j).2) h₁
    ((Y.start_le_stop j).trans h₂)

theorem index_refl (X : GapData) : index (le_refl X) = OrderHom.id :=
  OrderHom.ext _ _ (funext fun _ ↦ index_eq _ le_rfl le_rfl)

theorem index_trans (h : X ≤ Y) (h' : Y ≤ Z) :
    index (h.trans h') = (index h).comp (index h') :=
  OrderHom.ext _ _ (funext fun k ↦ index_eq _
    ((index_spec h _).1.trans (index_spec h' k).1) ((index_spec h' k).2.trans (index_spec h _).2))

end GapData

/-- The disc-like open subsets of `[-1, 1]` that contain both end points. -/
abbrev EndsDisc : Type (u + 1) :=
  IntervalOp.Disc.containsEnds.{u}.FullSubcategory

instance (U V : EndsDisc.{u}) : Subsingleton (U ⟶ V) :=
  ⟨fun _ _ ↦ InducedCategory.hom_ext (ULift.ext _ _ (Subsingleton.elim _ _))⟩

namespace EndsDisc

variable {U U' : EndsDisc.{u}}

theorem ext (h : U.obj.down.1 = U'.obj.down.1) : U = U' :=
  ObjectProperty.FullSubcategory.ext (ULift.ext _ _ (Subtype.ext h))

/-- The points up to which a gap can reach. -/
def reach (U : EndsDisc.{u}) (i : Fin (IntervalOp.gapDegree U.obj.down.1 + 1)) : Set ℝ :=
  {x | x ∈ Icc (IntervalOp.gapStart U i) 1 ∧
    Disjoint (Icc (IntervalOp.gapStart U i) x) U.obj.down.1}

/-- The right end of a gap. -/
noncomputable def gapStop (U : EndsDisc.{u}) (i : Fin (IntervalOp.gapDegree U.obj.down.1 + 1)) :
    ℝ :=
  sSup (reach U i)

theorem gapStart_mem_reach (U : EndsDisc.{u})
    (i : Fin (IntervalOp.gapDegree U.obj.down.1 + 1)) :
    IntervalOp.gapStart U i ∈ reach U i := by
  obtain ⟨h₁, h₂, -⟩ := IntervalOp.gapStart_mem U i
  refine ⟨⟨le_rfl, h₁.2⟩, ?_⟩
  rw [Icc_self, disjoint_singleton_left]
  exact h₂

theorem le_gapStop {x : ℝ} {i : Fin (IntervalOp.gapDegree U.obj.down.1 + 1)}
    (hx : x ∈ reach U i) : x ≤ gapStop U i :=
  le_csSup ⟨1, fun _ hy ↦ hy.1.2⟩ hx

theorem gapStop_mem_reach (U : EndsDisc.{u}) (i : Fin (IntervalOp.gapDegree U.obj.down.1 + 1)) :
    gapStop U i ∈ reach U i := by
  have hne : (reach U i).Nonempty := ⟨_, gapStart_mem_reach U i⟩
  have h₁ := le_gapStop (gapStart_mem_reach U i)
  have h₂ : gapStop U i ≤ 1 := csSup_le hne fun _ hy ↦ hy.1.2
  have key : ∀ v ∈ U.obj.down.1, IntervalOp.gapStart U i ≤ v → ¬ v < gapStop U i := by
    intro v hv hsv hvt
    obtain ⟨y, hy, hvy⟩ := exists_lt_of_lt_csSup hne hvt
    exact Set.disjoint_left.1 hy.2 ⟨hsv, hvy.le⟩ hv
  refine ⟨⟨h₁, h₂⟩, Set.disjoint_left.2 fun v hv hvU ↦ ?_⟩
  rcases hv.2.eq_or_lt with rfl | hlt
  swap
  · exact key v hvU hv.1 hlt
  rcases hv.1.eq_or_lt with e | hlt
  · exact (IntervalOp.gapStart_mem U i).2.1 (e ▸ hvU)
  obtain ⟨O, hO, hUO⟩ := U.obj.down.2.exists_isOpen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _
    (hUO ▸ hvU : gapStop U i ∈ O ∩ Icc (-1 : ℝ) 1).1
  obtain ⟨v', hv₁, hv₂⟩ := exists_between (max_lt hlt (show gapStop U i - ε < gapStop U i by
    linarith))
  refine key v' ?_ ((le_max_left _ _).trans hv₁.le) hv₂
  rw [hUO]
  refine ⟨hball ?_, ?_, by linarith⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [(le_max_right (IntervalOp.gapStart U i) _).trans_lt hv₁]
  · linarith [(IntervalOp.gapStart_mem U i).1.1, (le_max_left _ _).trans_lt hv₁]

theorem gapStop_lt_one (U : EndsDisc.{u}) (i : Fin (IntervalOp.gapDegree U.obj.down.1 + 1)) :
    gapStop U i < 1 := by
  obtain ⟨h, hd⟩ := gapStop_mem_reach U i
  exact lt_of_le_of_ne h.2 fun e ↦
    Set.disjoint_left.1 hd (right_mem_Icc.2 h.1) (by rw [e]; exact U.property.2)

theorem neg_one_lt_gapStart (U : EndsDisc.{u})
    (i : Fin (IntervalOp.gapDegree U.obj.down.1 + 1)) : -1 < IntervalOp.gapStart U i := by
  obtain ⟨h₁, h₂, -⟩ := IntervalOp.gapStart_mem U i
  exact lt_of_le_of_ne h₁.1 fun e ↦ h₂ (e ▸ U.property.1)

theorem gapStop_lt_gapStart (U : EndsDisc.{u}) ⦃i j : Fin (IntervalOp.gapDegree U.obj.down.1 + 1)⦄
    (h : i < j) : gapStop U i < IntervalOp.gapStart U j := by
  by_contra hle
  obtain ⟨-, -, y, hy, hsub⟩ := IntervalOp.gapStart_mem U j
  obtain ⟨v, hv₁, hv₂⟩ := exists_between (max_lt ((IntervalOp.gapStart U).strictMono h) hy)
  exact Set.disjoint_left.1 (gapStop_mem_reach U i).2
    ⟨(le_max_left _ _).trans hv₁.le, hv₂.le.trans (not_lt.1 hle)⟩
    (hsub ⟨(le_max_right _ _).trans_lt hv₁, hv₂⟩)

/-- The configuration of the gaps of a subset. -/
noncomputable def data (U : EndsDisc.{u}) : GapData where
  deg := IntervalOp.gapDegree U.obj.down.1
  start := IntervalOp.gapStart U
  stop := gapStop U
  start_le_stop i := le_gapStop (gapStart_mem_reach U i)
  neg_one_lt := neg_one_lt_gapStart U
  stop_lt_one := gapStop_lt_one U
  separated := gapStop_lt_gapStart U

theorem data_gapMap (h : U.obj.down.1 ⊆ U'.obj.down.1)
    (j : Fin (IntervalOp.gapDegree U'.obj.down.1 + 1)) :
    IntervalOp.gapStart U (IntervalOp.gapMap h j) ≤ IntervalOp.gapStart U' j ∧
      gapStop U' j ≤ gapStop U (IntervalOp.gapMap h j) := by
  have hs := IntervalOp.gapStart_mem U' j
  have hi := IntervalOp.gapIndex_spec (U := U) hs.1 fun hm ↦ hs.2.1 (h hm)
  obtain ⟨ht, htd⟩ := gapStop_mem_reach U' j
  refine ⟨hi.1, le_gapStop ⟨⟨hi.1.trans ht.1, ht.2⟩, Set.disjoint_left.2 fun w hw hwU ↦ ?_⟩⟩
  rcases le_total w (IntervalOp.gapStart U' j) with hle | hle
  · exact Set.disjoint_left.1 hi.2 ⟨hw.1, hle⟩ hwU
  · exact Set.disjoint_left.1 htd ⟨hle, hw.2⟩ (h hwU)

theorem data_mono (h : U.obj.down.1 ⊆ U'.obj.down.1) : data U ≤ data U' :=
  fun j ↦ ⟨IntervalOp.gapMap h j, data_gapMap h j⟩

theorem index_data (h : U.obj.down.1 ⊆ U'.obj.down.1) (h' : data U ≤ data U') :
    GapData.index h' = IntervalOp.gapMap h :=
  OrderHom.ext _ _ (funext fun j ↦
    GapData.index_eq h' (data_gapMap h j).1 (data_gapMap h j).2)

end EndsDisc

namespace GapData

variable {X Y : GapData}

/-- The points of `[-1, 1]` outside the gaps. -/
def outside (X : GapData) : Set ℝ :=
  {x | x ∈ Icc (-1 : ℝ) 1 ∧ ∀ i, x < X.start i ∨ X.stop i < x}

theorem outside_mono (h : X ≤ Y) : X.outside ⊆ Y.outside := by
  refine fun x hx ↦ ⟨hx.1, fun j ↦ ?_⟩
  obtain ⟨i, hi₁, hi₂⟩ := h j
  exact (hx.2 i).imp (fun h ↦ h.trans_le hi₁) fun h ↦ hi₂.trans_lt h

/-- The interval below, between or above the gaps. -/
noncomputable def piece (X : GapData) : Fin (X.deg + 2) → Set ℝ :=
  Fin.cases (Ico (-1) (X.start 0)) fun j ↦
    if h : (j : ℕ) = X.deg then Ioc (X.stop j) 1
    else Ioo (X.stop j) (X.start ⟨(j : ℕ) + 1, by omega⟩)

theorem isBasic_piece (X : GapData) (i : Fin (X.deg + 2)) :
    IntervalOp.IsBasic (Icc (-1 : ℝ) 1) (X.piece i) := by
  refine IntervalOp.isBasic_Icc_iff.2 ?_
  induction i using Fin.cases with
  | zero =>
    exact .inl ⟨X.start 0, X.neg_one_lt 0,
      (X.start_le_stop 0).trans (X.stop_lt_one 0).le, rfl⟩
  | succ j =>
    have hj : -1 < X.stop j := (X.neg_one_lt j).trans_le (X.start_le_stop j)
    simp only [piece, Fin.cases_succ]
    split_ifs with h
    · exact .inr (.inr ⟨X.stop j, hj.le, X.stop_lt_one j, rfl⟩)
    · exact .inr (.inl ⟨X.stop j, X.start ⟨(j : ℕ) + 1, by omega⟩, hj.le,
        X.separated (Fin.lt_def.2 (Nat.lt_succ_self _)),
        (X.start_le_stop _).trans (X.stop_lt_one _).le, rfl⟩)

theorem lt_of_mem_piece {i i' : Fin (X.deg + 2)} (h : i < i') {x x' : ℝ} (hx : x ∈ X.piece i)
    (hx' : x' ∈ X.piece i') : x < x' := by
  obtain ⟨j', rfl⟩ : ∃ j : Fin (X.deg + 1), j.succ = i' :=
    Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h)
  have h' : X.stop j' < x' := by
    simp only [piece, Fin.cases_succ] at hx'
    split_ifs at hx' <;> exact hx'.1
  refine lt_of_le_of_lt ?_ h'
  induction i using Fin.cases with
  | zero =>
    exact hx.2.le.trans ((X.start_le_stop 0).trans
      ((Fin.zero_le j').eq_or_lt.elim (fun e ↦ le_of_eq (congrArg X.stop e)) fun e ↦
        ((X.separated e).le.trans (X.start_le_stop j'))))
  | succ j =>
    have hlt : j < j' := Fin.succ_lt_succ_iff.1 h
    simp only [piece, Fin.cases_succ] at hx
    split_ifs at hx with hj
    · exact absurd hlt (by rw [Fin.lt_def]; omega)
    · have : (⟨(j : ℕ) + 1, by omega⟩ : Fin (X.deg + 1)) ≤ j' :=
        Fin.le_def.2 (Nat.succ_le_of_lt hlt)
      rcases this.eq_or_lt with e | e
      · exact hx.2.le.trans (e ▸ X.start_le_stop _)
      · exact hx.2.le.trans ((X.start_le_stop _).trans ((X.separated e).le.trans
          (X.start_le_stop j')))

theorem mem_outside_of_mem_piece {i : Fin (X.deg + 2)} {x : ℝ} (hx : x ∈ X.piece i) :
    x ∈ X.outside := by
  refine ⟨(X.isBasic_piece i).1 hx, fun l ↦ ?_⟩
  induction i using Fin.cases with
  | zero =>
    refine .inl (hx.2.trans_le ?_)
    rcases (Fin.zero_le l).eq_or_lt with e | e
    · rw [e]
    · exact (X.start_le_stop 0).trans (X.separated e).le
  | succ j =>
    simp only [piece, Fin.cases_succ] at hx
    rcases le_or_gt l j with e | e
    · refine .inr ((?_ : X.stop l ≤ X.stop j).trans_lt ?_)
      · rcases e.eq_or_lt with e | e
        · rw [e]
        · exact (X.separated e).le.trans (X.start_le_stop j)
      · split_ifs at hx <;> exact hx.1
    · split_ifs at hx with hj
      · exact absurd e (by rw [Fin.lt_def]; omega)
      · refine .inl (hx.2.trans_le ?_)
        rcases (Fin.le_def.2 (Nat.succ_le_of_lt e) :
          (⟨(j : ℕ) + 1, by omega⟩ : Fin (X.deg + 1)) ≤ l).eq_or_lt with e | e
        · rw [e]
        · exact (X.start_le_stop _).trans (X.separated e).le

theorem iUnion_piece (X : GapData) : X.outside = ⋃ i, X.piece i := by
  refine subset_antisymm (fun x hx ↦ mem_iUnion.2 ?_)
    (iUnion_subset fun _ _ h ↦ mem_outside_of_mem_piece h)
  by_cases h : ∃ j, X.stop j < x
  · let s := Finset.univ.filter fun j ↦ X.stop j < x
    have hs : s.Nonempty := h.imp fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
    have hj := (Finset.mem_filter.1 (s.max'_mem hs)).2
    refine ⟨(s.max' hs).succ, ?_⟩
    simp only [piece, Fin.cases_succ]
    split_ifs with hl
    · exact ⟨hj, hx.1.2⟩
    · refine ⟨hj, (hx.2 _).resolve_right fun hlt ↦ ?_⟩
      have := Fin.le_def.1 (s.le_max' ⟨(s.max' hs : ℕ) + 1, by omega⟩
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩))
      simp only at this
      omega
  · exact ⟨0, hx.1.1, (hx.2 0).resolve_right fun hlt ↦ h ⟨0, hlt⟩⟩

theorem isDiscLike_outside (X : GapData) : IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) X.outside := by
  refine ⟨X.deg + 2, X.piece, X.isBasic_piece, fun i i' h ↦ ?_, X.iUnion_piece⟩
  rcases h.lt_or_gt with h | h
  · exact Set.disjoint_left.2 fun x hx hx' ↦ lt_irrefl x (lt_of_mem_piece h hx hx')
  · exact Set.disjoint_left.2 fun x hx hx' ↦ lt_irrefl x (lt_of_mem_piece h hx' hx)

/-- The subset that is the complement of the gaps. -/
def toDisc (X : GapData) : EndsDisc.{u} :=
  ⟨(⟨⟨X.outside, X.isDiscLike_outside⟩⟩ : IntervalOp.DiscSet.{u} (Icc (-1 : ℝ) 1)),
    ⟨⟨le_rfl, by norm_num⟩, fun i ↦ .inl (X.neg_one_lt i)⟩,
    ⟨⟨by norm_num, le_rfl⟩, fun i ↦ .inr (X.stop_lt_one i)⟩⟩

/-- Configurations below each other are equal. -/
theorem eq_of_le_of_le (h : X ≤ Y) (h' : Y ≤ X) : X = Y := by
  have e₁ : (index h).comp (index h') = OrderHom.id :=
    (index_trans h h').symm.trans (index_refl X)
  have e₂ : (index h').comp (index h) = OrderHom.id :=
    (index_trans h' h).symm.trans (index_refl Y)
  let e : Fin (Y.deg + 1) ≃o Fin (X.deg + 1) := OrderIso.ofHomInv (index h) (index h') e₁ e₂
  have hd : Y.deg + 1 = X.deg + 1 := Fin.equiv_iff_eq.1 ⟨e.toEquiv⟩
  obtain ⟨n, a, b, ha, hb, hc, hs⟩ := X
  obtain ⟨n', a', b', ha', hb', hc', hs'⟩ := Y
  obtain rfl : n' = n := Nat.succ.inj hd
  have he : ∀ j, index h j = j := fun j ↦
    congrArg (fun f ↦ f j) (Subsingleton.elim e (OrderIso.refl _))
  have he' : ∀ j, index h' j = j := fun j ↦
    congrArg (fun f ↦ f j) (Subsingleton.elim e.symm (OrderIso.refl _))
  have h₁ := fun j ↦ (he j) ▸ index_spec h j
  have h₂ := fun j ↦ (he' j) ▸ index_spec h' j
  obtain rfl : a = a' := funext fun j ↦ le_antisymm (h₁ j).1 (h₂ j).1
  obtain rfl : b = b' := funext fun j ↦ le_antisymm (h₂ j).2 (h₁ j).2
  rfl

theorem toDisc_data (U : EndsDisc.{u}) : toDisc (EndsDisc.data U) = U := by
  refine EndsDisc.ext (subset_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_)
  · by_contra hxU
    obtain ⟨i, hi, hd⟩ := IntervalOp.exists_gap U hx.1 hxU
    exact (hx.2 i).elim (fun h ↦ absurd hi (not_le.2 h))
      fun h ↦ absurd (EndsDisc.le_gapStop ⟨⟨hi, hx.1.2⟩, hd⟩) (not_le.2 h)
  · refine ⟨U.obj.down.2.subset hx, fun i ↦ ?_⟩
    by_contra h
    rw [not_or] at h
    exact Set.disjoint_left.1 (EndsDisc.gapStop_mem_reach U i).2 ⟨not_lt.1 h.1, not_lt.1 h.2⟩ hx

theorem data_toDisc (X : GapData) : EndsDisc.data (toDisc.{u} X) = X := by
  refine eq_of_le_of_le (fun j ↦ ?_) fun i ↦ ?_
  · have hJ : X.start j ∈ Icc (-1 : ℝ) 1 :=
      ⟨(X.neg_one_lt j).le, (X.start_le_stop j).trans (X.stop_lt_one j).le⟩
    have hU : X.start j ∉ (toDisc.{u} X).obj.down.1 := fun h ↦
      (h.2 j).elim (lt_irrefl _) (not_lt.2 (X.start_le_stop j))
    obtain ⟨i, hi, hd⟩ := IntervalOp.exists_gap (toDisc.{u} X) hJ hU
    refine ⟨i, hi, EndsDisc.le_gapStop ⟨⟨hi.trans (X.start_le_stop j), (X.stop_lt_one j).le⟩,
      Set.disjoint_left.2 fun w hw hwU ↦ ?_⟩⟩
    rcases le_total w (X.start j) with hle | hle
    · exact Set.disjoint_left.1 hd ⟨hw.1, hle⟩ hwU
    · exact (hwU.2 j).elim (fun h ↦ absurd hle (not_le.2 h)) fun h ↦ absurd hw.2 (not_le.2 h)
  · obtain ⟨⟨hst, ht⟩, hd⟩ := EndsDisc.gapStop_mem_reach (toDisc.{u} X) i
    have hs := (IntervalOp.gapStart_mem (toDisc.{u} X) i).1
    have mem : ∀ w ∈ Icc (IntervalOp.gapStart (toDisc.{u} X) i) (EndsDisc.gapStop (toDisc.{u} X) i),
        ∃ j, X.start j ≤ w ∧ w ≤ X.stop j := fun w hw ↦ by
      by_contra h
      simp only [not_exists, not_and, not_le] at h
      exact Set.disjoint_left.1 hd hw ⟨⟨hs.1.trans hw.1, hw.2.trans ht⟩,
        fun j ↦ (lt_or_ge w (X.start j)).imp_right (h j)⟩
    obtain ⟨j, hj₁, hj₂⟩ := mem _ (left_mem_Icc.2 hst)
    obtain ⟨l, hl₁, hl₂⟩ := mem _ (right_mem_Icc.2 hst)
    rcases lt_trichotomy j l with h | rfl | h
    · have hlt : (j : ℕ) + 1 < X.deg + 1 := by have := Fin.lt_def.1 h; omega
      have hstart : X.start ⟨(j : ℕ) + 1, hlt⟩ ≤ EndsDisc.gapStop (toDisc.{u} X) i := by
        rcases (Fin.le_def.2 (Nat.succ_le_of_lt h) : (⟨(j : ℕ) + 1, hlt⟩ : Fin _) ≤ l).eq_or_lt
          with e | e
        · exact e ▸ hl₁
        · exact ((X.start_le_stop _).trans (X.separated e).le).trans hl₁
      have hsep := X.separated (i := j) (j := ⟨(j : ℕ) + 1, hlt⟩)
        (Fin.lt_def.2 (Nat.lt_succ_self _))
      obtain ⟨m, hm₁, hm₂⟩ := mem ((X.stop j + X.start ⟨(j : ℕ) + 1, hlt⟩) / 2)
        ⟨by linarith, by linarith⟩
      rcases le_or_gt m j with e | e
      · rcases e.eq_or_lt with rfl | e
        · linarith
        · linarith [X.separated e, X.start_le_stop j]
      · rcases (Fin.le_def.2 (Nat.succ_le_of_lt e) : (⟨(j : ℕ) + 1, hlt⟩ : Fin _) ≤ m).eq_or_lt
          with rfl | e
        · linarith
        · linarith [X.separated e, X.start_le_stop ⟨(j : ℕ) + 1, hlt⟩]
    · exact ⟨j, hj₁, hl₂⟩
    · linarith [X.separated h, X.start_le_stop j]

/-- An inclusion bijective on gaps is an isotopy equivalence. -/
theorem isIsotopyEquivalence_outside (h : X ≤ Y) (hb : Function.Bijective (index h)) :
    IntervalOp.IsIsotopyEquivalence (Icc (-1 : ℝ) 1) X.outside Y.outside := by
  have hX := X.iUnion_piece
  have hY := Y.iUnion_piece
  have hbasic := Y.isBasic_piece
  have hd : Pairwise (Function.onFun Disjoint Y.piece) := fun i i' hii ↦ by
    rcases hii.lt_or_gt with hlt | hlt
    · exact Set.disjoint_left.2 fun x hx hx' ↦ lt_irrefl x (lt_of_mem_piece hlt hx hx')
    · exact Set.disjoint_left.2 fun x hx hx' ↦ lt_irrefl x (lt_of_mem_piece hlt hx' hx)
  obtain ⟨n, a, b, ha, hb', hc, hs⟩ := X
  obtain ⟨n', a', b', ha', hb'', hc', hs'⟩ := Y
  obtain rfl : n' = n := Nat.succ.inj (Fin.equiv_iff_eq.1 ⟨Equiv.ofBijective _ hb⟩)
  have he : ∀ j, index h j = j := fun j ↦ congrArg (fun f ↦ f j)
    (Subsingleton.elim ((index h).monotone.strictMono_of_injective hb.1 |>.orderIsoOfSurjective _
      hb.2) (OrderIso.refl _))
  let X' : GapData := ⟨n', a, b, ha, hb', hc, hs⟩
  let Y' : GapData := ⟨n', a', b', ha', hb'', hc', hs'⟩
  have hj : ∀ j, X'.start j ≤ Y'.start j ∧ Y'.stop j ≤ X'.stop j := fun j ↦ by
    have := index_spec h j
    rwa [he j] at this
  refine ⟨n' + 2, X'.piece, Y'.piece, fun i ↦ ⟨X'.isBasic_piece i, hbasic i, ?_,
      fun x hx hend ↦ ?_⟩,
    hd, hX, hY⟩
  · induction i using Fin.cases with
    | zero => exact Ico_subset_Ico_right (hj 0).1
    | succ j =>
      simp only [piece, Fin.cases_succ]
      split_ifs
      · exact Ioc_subset_Ioc_left (hj _).2
      · exact Ioo_subset_Ioo (hj _).2 (hj _).1
  · have h0 : (-1 : ℝ) ∈ X'.piece 0 ∧ (-1 : ℝ) ∈ Y'.piece 0 :=
      ⟨⟨le_rfl, X'.neg_one_lt 0⟩, le_rfl, Y'.neg_one_lt 0⟩
    have hlast : ∀ Z : GapData, (1 : ℝ) ∈ Z.piece (Fin.last (Z.deg + 1)) := fun Z ↦ by
      rw [← Fin.succ_last]
      simp only [piece, Fin.cases_succ, Fin.val_last, dite_true]
      exact ⟨Z.stop_lt_one _, le_rfl⟩
    rcases hend with hend | hend
    · obtain rfl : x = -1 := hend.unique (isLeast_Icc (by norm_num))
      obtain rfl : i = 0 := by
        by_contra hi
        exact lt_irrefl _ (lt_of_mem_piece (Fin.pos_of_ne_zero hi) h0.2 hx)
      exact h0.1
    · obtain rfl : x = 1 := hend.unique (isGreatest_Icc (by norm_num))
      obtain rfl : i = Fin.last (n' + 1) := by
        by_contra hi
        exact lt_irrefl _ (lt_of_mem_piece (lt_of_le_of_ne (Fin.le_last i) hi) hx (hlast Y'))
      exact hlast X'

end GapData

end FactorizationHomology.Bridge
