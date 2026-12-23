/-
Basic intervals and disc-like open subsets of an interval: first properties.
-/
import Canon.FactorizationHomology.IntervalOperad
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Connected.Basic

/-!
# Disc-like open subsets of an interval: first properties

Basic intervals are disc-like, the empty set is disc-like, and an increasing bijection from the
real line onto the open interval `(-1, 1)` carries the basic intervals and the disc-like open
subsets of the line to those of the interval `[-1, 1]`.
-/

open Set

namespace FactorizationHomology

namespace IntervalOp

variable {J U : Set ℝ}

/-- A basic interval of `J` is a disc-like open subset of `J`. -/
theorem IsBasic.isDiscLike (h : IsBasic J U) : IsDiscLike J U :=
  ⟨1, fun _ => U, fun _ => h, fun i j hij => absurd (Subsingleton.elim i j) hij,
    (iUnion_const U).symm⟩

/-- The empty set is a disc-like open subset of every `J`. -/
theorem isDiscLike_empty (J : Set ℝ) : IsDiscLike J ∅ :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, (iUnion_of_empty _).symm⟩

/-- A disc-like open subset of `J` is contained in `J`. -/
theorem IsDiscLike.subset (h : IsDiscLike J U) : U ⊆ J := by
  obtain ⟨k, I, hI, -, rfl⟩ := h
  exact iUnion_subset fun i => (hI i).1

/-- The map of the real line into itself given by an increasing bijection from the line onto
the open interval `(-1, 1)` is an open embedding. -/
theorem isOpenEmbedding_coe_orderIso (φ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    Topology.IsOpenEmbedding fun x : ℝ => (φ x : ℝ) :=
  (isOpen_Ioo.isOpenEmbedding_subtypeVal).comp φ.toHomeomorph.isOpenEmbedding

/-- An increasing bijection from the real line onto the open interval `(-1, 1)` carries a basic
interval of the line to a basic interval of `[-1, 1]`. -/
theorem IsBasic.image_orderIso (φ : ℝ ≃o Ioo (-1 : ℝ) 1) (h : IsBasic univ U) :
    IsBasic (Icc (-1 : ℝ) 1) ((fun x : ℝ => (φ x : ℝ)) '' U) := by
  obtain ⟨-, hne, hoc, ⟨O, hO, hUO⟩, hnc⟩ := h
  have hemb := isOpenEmbedding_coe_orderIso φ
  have hsub : (fun x : ℝ => (φ x : ℝ)) '' U ⊆ Icc (-1 : ℝ) 1 := by
    rintro _ ⟨x, -, rfl⟩
    exact Ioo_subset_Icc_self (φ x).2
  refine ⟨hsub, hne.image _, ⟨?_⟩, ⟨_, ?_, (inter_eq_left.2 hsub).symm⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z hz
    have hz' : z ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (φ a).2.1 hz.1, lt_of_le_of_lt hz.2 (φ b).2.2⟩
    refine ⟨φ.symm ⟨z, hz'⟩, hoc.out ha hb ⟨?_, ?_⟩, ?_⟩
    · rw [φ.le_symm_apply]
      exact hz.1
    · rw [φ.symm_apply_le]
      exact hz.2
    · simp
  · have hU : IsOpen U := by
      rw [hUO, inter_univ]
      exact hO
    exact hemb.isOpenMap _ hU
  · intro hc
    exact hnc (hemb.isEmbedding.isCompact_iff.2 hc)

/-- An increasing bijection from the real line onto the open interval `(-1, 1)` carries a
disc-like open subset of the line to a disc-like open subset of `[-1, 1]`. -/
theorem IsDiscLike.image_orderIso (φ : ℝ ≃o Ioo (-1 : ℝ) 1) (h : IsDiscLike univ U) :
    IsDiscLike (Icc (-1 : ℝ) 1) ((fun x : ℝ => (φ x : ℝ)) '' U) := by
  obtain ⟨k, I, hI, hd, rfl⟩ := h
  refine ⟨k, fun i => (fun x : ℝ => (φ x : ℝ)) '' I i, fun i => (hI i).image_orderIso φ,
    fun i j hij => ?_, image_iUnion⟩
  exact (disjoint_image_iff (isOpenEmbedding_coe_orderIso φ).injective).2 (hd hij)

/-- A set of real numbers that is not empty, open and compact does not exist: the real line is
connected and not compact. -/
theorem not_isCompact_of_isOpen (hne : U.Nonempty) (ho : IsOpen U) : ¬ IsCompact U := fun hc =>
  noncompact_univ ℝ ((IsClopen.eq_univ ⟨hc.isClosed, ho⟩ hne) ▸ hc)

/-- The basic intervals of the real line are the open intervals, bounded or not, that are not
empty. -/
theorem isBasic_univ_iff : IsBasic univ U ↔ U.Nonempty ∧ U.OrdConnected ∧ IsOpen U := by
  constructor
  · rintro ⟨-, hne, hoc, ⟨O, hO, rfl⟩, -⟩
    exact ⟨hne, hoc, by rwa [inter_univ]⟩
  · rintro ⟨hne, hoc, ho⟩
    exact ⟨subset_univ _, hne, hoc, ⟨U, ho, (inter_univ U).symm⟩, not_isCompact_of_isOpen hne ho⟩

/-- The basic intervals of `[-1, 1]` are the intervals `[-1, a)`, `(a, b)` and `(b, 1]`. -/
theorem isBasic_Icc_iff :
    IsBasic (Icc (-1 : ℝ) 1) U ↔
      (∃ a, -1 < a ∧ a ≤ 1 ∧ U = Ico (-1) a) ∨
        (∃ a b, -1 ≤ a ∧ a < b ∧ b ≤ 1 ∧ U = Ioo a b) ∨ ∃ b, -1 ≤ b ∧ b < 1 ∧ U = Ioc b 1 := by
  constructor
  · rintro ⟨hsub, hne, hoc, ⟨O, hO, hUO⟩, hnc⟩
    have hbb : BddBelow U := ⟨-1, fun x hx => (hsub hx).1⟩
    have hba : BddAbove U := ⟨1, fun x hx => (hsub hx).2⟩
    obtain ⟨a, ha⟩ : ∃ a, a = sInf U := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = sSup U := ⟨_, rfl⟩
    have h1 : Ioo a b ⊆ U := by
      rw [ha, hb]
      exact IsConnected.Ioo_csInf_csSup_subset ⟨hne, hoc.isPreconnected⟩ hbb hba
    have h2 : U ⊆ Icc a b := by
      rw [ha, hb]
      exact subset_Icc_csInf_csSup hbb hba
    have ha1 : -1 ≤ a := ha ▸ le_csInf hne fun x hx => (hsub hx).1
    have hb1 : b ≤ 1 := hb ▸ csSup_le hne fun x hx => (hsub hx).2
    clear ha hb
    have hab : a ≤ b := by
      obtain ⟨x, hx⟩ := hne
      exact (h2 hx).1.trans (h2 hx).2
    by_cases hau : a ∈ U <;> by_cases hbu : b ∈ U
    · refine absurd ?_ hnc
      have : U = Icc a b := subset_antisymm h2 (hoc.out hau hbu)
      rw [this]
      exact isCompact_Icc
    · have hU : U = Ico a b := by
        refine subset_antisymm (fun x hx => ⟨(h2 hx).1, lt_of_le_of_ne (h2 hx).2 ?_⟩) ?_
        · intro x hx
          rcases eq_or_lt_of_le hx.1 with rfl | hlt
          · exact hau
          · exact h1 ⟨hlt, hx.2⟩
        · rintro rfl
          exact hbu hx
      have hab' : a < b := lt_of_le_of_ne hab fun h => hbu (h ▸ hau)
      have ha' : a = -1 := by
        by_contra hne'
        have hlt : -1 < a := lt_of_le_of_ne ha1 (Ne.symm hne')
        have haO : a ∈ O := (hUO ▸ hau : a ∈ O ∩ Icc (-1 : ℝ) 1).1
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO a haO
        obtain ⟨y, hy⟩ : ∃ y, y = max (-1) (a - ε / 2) := ⟨_, rfl⟩
        have hya : y < a := hy ▸ max_lt hlt (by linarith)
        have hyO : y ∈ O := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor
          · have : a - ε / 2 ≤ y := hy ▸ le_max_right _ _
            linarith
          · linarith)
        have hyU : y ∈ U := by
          rw [hUO]
          exact ⟨hyO, hy ▸ le_max_left _ _, hya.le.trans (hab.trans hb1)⟩
        exact absurd (h2 hyU).1 (not_le.2 hya)
      exact Or.inl ⟨b, ha' ▸ hab', hb1, ha' ▸ hU⟩
    · have hU : U = Ioc a b := by
        refine subset_antisymm (fun x hx => ⟨lt_of_le_of_ne (h2 hx).1 ?_, (h2 hx).2⟩) ?_
        · intro x hx
          rcases eq_or_lt_of_le hx.2 with rfl | hlt
          · exact hbu
          · exact h1 ⟨hx.1, hlt⟩
        · rintro rfl
          exact hau hx
      have hab' : a < b := lt_of_le_of_ne hab fun h => hau (h ▸ hbu)
      have hb' : b = 1 := by
        by_contra hne'
        have hlt : b < 1 := lt_of_le_of_ne hb1 hne'
        have hbO : b ∈ O := (hUO ▸ hbu : b ∈ O ∩ Icc (-1 : ℝ) 1).1
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO b hbO
        obtain ⟨y, hy⟩ : ∃ y, y = min 1 (b + ε / 2) := ⟨_, rfl⟩
        have hyb : b < y := hy ▸ lt_min hlt (by linarith)
        have hyO : y ∈ O := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor
          · linarith
          · have : y ≤ b + ε / 2 := hy ▸ min_le_right _ _
            linarith)
        have hyU : y ∈ U := by
          rw [hUO]
          exact ⟨hyO, (ha1.trans hab).trans hyb.le, hy ▸ min_le_left _ _⟩
        exact absurd (h2 hyU).2 (not_le.2 hyb)
      exact Or.inr (Or.inr ⟨a, ha1, hb' ▸ hab', hb' ▸ hU⟩)
    · have hU : U = Ioo a b := by
        refine subset_antisymm (fun x hx => ⟨lt_of_le_of_ne (h2 hx).1 ?_,
          lt_of_le_of_ne (h2 hx).2 ?_⟩) h1
        · rintro rfl
          exact hau hx
        · rintro rfl
          exact hbu hx
      have hab' : a < b := by
        obtain ⟨x, hx⟩ := hne
        rw [hU] at hx
        exact hx.1.trans hx.2
      exact Or.inr (Or.inl ⟨a, b, ha1, hab', hb1, hU⟩)
  · rintro (⟨a, h1, h2, rfl⟩ | ⟨a, b, h1, h2, h3, rfl⟩ | ⟨b, h1, h2, rfl⟩)
    · refine ⟨fun x hx => ⟨hx.1, hx.2.le.trans h2⟩, ⟨-1, le_rfl, h1⟩, ordConnected_Ico,
        ⟨Iio a, isOpen_Iio, ?_⟩, fun hc => ?_⟩
      · ext x
        exact ⟨fun hx => ⟨hx.2, hx.1, hx.2.le.trans h2⟩, fun hx => ⟨hx.2.1, hx.1⟩⟩
      · have := hc.isClosed.closure_eq
        rw [closure_Ico h1.ne] at this
        exact absurd (this ▸ right_mem_Icc.2 h1.le : a ∈ Ico (-1 : ℝ) a) (by simp)
    · refine ⟨fun x hx => ⟨h1.trans hx.1.le, hx.2.le.trans h3⟩, nonempty_Ioo.2 h2,
        ordConnected_Ioo, ⟨Ioo a b, isOpen_Ioo, ?_⟩, not_isCompact_of_isOpen (nonempty_Ioo.2 h2)
          isOpen_Ioo⟩
      ext x
      exact ⟨fun hx => ⟨hx, h1.trans hx.1.le, hx.2.le.trans h3⟩, fun hx => hx.1⟩
    · refine ⟨fun x hx => ⟨h1.trans hx.1.le, hx.2⟩, ⟨1, h2, le_rfl⟩, ordConnected_Ioc,
        ⟨Ioi b, isOpen_Ioi, ?_⟩, fun hc => ?_⟩
      · ext x
        exact ⟨fun hx => ⟨hx.1, h1.trans hx.1.le, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
      · have := hc.isClosed.closure_eq
        rw [closure_Ioc h2.ne] at this
        exact absurd (this ▸ left_mem_Icc.2 h2.le : b ∈ Ioc b (1 : ℝ)) (by simp)

/-- The union of a finite family of pairwise disjoint disc-like open subsets of `J` is a
disc-like open subset of `J`. -/
theorem IsDiscLike.iUnion {k : ℕ} {W : Fin k → Set ℝ} (h : ∀ i, IsDiscLike J (W i))
    (hd : Pairwise (Function.onFun Disjoint W)) : IsDiscLike J (⋃ i, W i) := by
  choose n I hI hdI hW using h
  let I' : (Σ i : Fin k, Fin (n i)) → Set ℝ := fun s => I s.1 s.2
  have hI' : ∀ s s', s ≠ s' → Disjoint (I' s) (I' s') := by
    rintro ⟨i, a⟩ ⟨i', a'⟩ hne
    by_cases hii : i = i'
    · subst hii
      exact hdI i fun h : a = a' => hne (by rw [h])
    · have h1 : I i a ⊆ W i := (hW i).symm ▸ subset_iUnion (I i) a
      have h2 : I i' a' ⊆ W i' := (hW i').symm ▸ subset_iUnion (I i') a'
      exact (hd hii).mono h1 h2
  refine ⟨∑ i, n i, fun t => I' (finSigmaFinEquiv.symm t), fun t => hI _ _, fun t t' htt' =>
    hI' _ _ fun h => htt' (finSigmaFinEquiv.symm.injective h), ?_⟩
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hx⟩
    rw [hW i, mem_iUnion] at hx
    obtain ⟨a, ha⟩ := hx
    refine ⟨finSigmaFinEquiv ⟨i, a⟩, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact ha
  · rintro ⟨t, ht⟩
    exact ⟨(finSigmaFinEquiv.symm t).1, (hW _).symm ▸ mem_iUnion.2 ⟨_, ht⟩⟩

/-- For `-1 < a ≤ b < 1` the set `[-1, a) ∪ (b, 1]`, the interval `[-1, 1]` with the closed
interval `[a, b]` removed, is a disc-like open subset of `[-1, 1]`. -/
theorem isDiscLike_Ico_union_Ioc {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1) a ∪ Ioc b 1) := by
  refine ⟨2, ![Ico (-1) a, Ioc b 1], fun i => ?_, fun i j hij => ?_, ?_⟩
  · fin_cases i
    · exact isBasic_Icc_iff.2 (Or.inl ⟨a, ha, hab.trans hb.le, rfl⟩)
    · exact isBasic_Icc_iff.2 (Or.inr (Or.inr ⟨b, ha.le.trans hab, hb, rfl⟩))
  · have hd : Disjoint (Ico (-1 : ℝ) a) (Ioc b 1) :=
      Set.disjoint_left.2 fun x hx hx' => absurd (hx.2.trans_le hab) (not_lt.2 hx'.1.le)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij
  · ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi

/-- A disc-like open subset of `J` is the intersection of `J` with an open set of real
numbers. -/
theorem IsDiscLike.exists_isOpen (h : IsDiscLike J U) : ∃ O : Set ℝ, IsOpen O ∧ U = O ∩ J := by
  obtain ⟨k, I, hI, -, rfl⟩ := h
  choose O hO hIO using fun i => (hI i).2.2.2.1
  refine ⟨⋃ i, O i, isOpen_iUnion hO, ?_⟩
  rw [iUnion_inter]
  exact iUnion_congr hIO

/-- If the union of a family of pairwise disjoint basic intervals of `J` is connected, then the
family has at most one member. -/
theorem eq_of_isPreconnected_iUnion {k : ℕ} {I : Fin k → Set ℝ} (hI : ∀ i, IsBasic J (I i))
    (hd : Pairwise (Function.onFun Disjoint I)) (hc : IsPreconnected (⋃ i, I i)) (i j : Fin k) :
    i = j := by
  by_contra hij
  choose O hO hIO using fun i => (hI i).2.2.2.1
  have hsub : ∀ l, I l ⊆ J := fun l => (hI l).1
  obtain ⟨x, hx⟩ := (hI i).2.1
  obtain ⟨y, hy⟩ := (hI j).2.1
  have hcov : (⋃ l, I l) ⊆ O i ∪ ⋃ l, ⋃ (_ : l ≠ i), O l := by
    intro z hz
    obtain ⟨l, hl⟩ := mem_iUnion.1 hz
    by_cases hli : l = i
    · subst hli
      exact Or.inl ((hIO l ▸ hl : z ∈ O l ∩ J).1)
    · exact Or.inr (mem_iUnion₂.2 ⟨l, hli, (hIO l ▸ hl : z ∈ O l ∩ J).1⟩)
  obtain ⟨z, hz, hzi, hzl⟩ := hc (O i) (⋃ l, ⋃ (_ : l ≠ i), O l) (hO i)
    (isOpen_iUnion fun l => isOpen_iUnion fun _ => hO l) hcov
    ⟨x, mem_iUnion.2 ⟨i, hx⟩, (hIO i ▸ hx : x ∈ O i ∩ J).1⟩
    ⟨y, mem_iUnion.2 ⟨j, hy⟩, mem_iUnion₂.2 ⟨j, fun h => hij h.symm,
      (hIO j ▸ hy : y ∈ O j ∩ J).1⟩⟩
  obtain ⟨l, hli, hzl'⟩ := mem_iUnion₂.1 hzl
  obtain ⟨m, hm⟩ := mem_iUnion.1 hz
  have hzJ : z ∈ J := hsub m hm
  have h1 : z ∈ I i := by
    rw [hIO i]
    exact ⟨hzi, hzJ⟩
  have h2 : z ∈ I l := by
    rw [hIO l]
    exact ⟨hzl', hzJ⟩
  exact Set.disjoint_left.1 (hd hli) h2 h1

/-- A disc-like open subset of `J` that is connected and not empty is a basic interval of
`J`. -/
theorem IsDiscLike.isBasic_of_isPreconnected (h : IsDiscLike J U) (hne : U.Nonempty)
    (hc : IsPreconnected U) : IsBasic J U := by
  obtain ⟨k, I, hI, hd, rfl⟩ := h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, -⟩ := mem_iUnion.1 hx
  have : (⋃ l, I l) = I i := by
    refine subset_antisymm (iUnion_subset fun l => ?_) (subset_iUnion I i)
    rw [eq_of_isPreconnected_iUnion hI hd hc l i]
  rw [this]
  exact hI i

end IntervalOp

end FactorizationHomology
