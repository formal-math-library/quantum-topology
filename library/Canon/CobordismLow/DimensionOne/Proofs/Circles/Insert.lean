import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

/-!
# Cuts inserted among the intervals

A finite set of closed intervals, each apart from every interval of a family, is inserted among the
intervals of the family: as the parameter simplex is connected, the order of the union does not
depend on the parameter.

## Main definitions

* `CobordismLow.DimensionOne.IsApart`: cuts apart from a family of intervals.
* `CobordismLow.DimensionOne.insertedFamily`: the family with the cuts inside it inserted.
* `CobordismLow.DimensionOne.insertDelete`: the map of indices that deletes the inserted cuts.
* `CobordismLow.DimensionOne.insertMap`: the maps of indices between inserted families.
-/

open CategoryTheory Set Canon Canon.Bordism

namespace CobordismLow.DimensionOne

variable {k k' k'' l : ℕ}

/-- Cuts apart from a family of intervals: pairwise disjoint intervals, at every parameter each
disjoint from or equal to each interval of the family. -/
structure IsApart (I : IntervalFamily k l) (S : Finset (ℝ × ℝ)) : Prop where
  /-- Each cut has an interior. -/
  lt : ∀ J ∈ S, J.1 < J.2
  /-- The cuts are pairwise disjoint. -/
  disjoint : (S : Set (ℝ × ℝ)).Pairwise fun J J' ↦ Disjoint (Icc J.1 J.2) (Icc J'.1 J'.2)
  /-- A cut is disjoint from or equal to each interval. -/
  apart : ∀ J ∈ S, ∀ j s, Disjoint (Icc J.1 J.2) (Icc (I.lo j s) (I.hi j s)) ∨
    (I.lo j s = J.1 ∧ I.hi j s = J.2)

/-- The first vertex of a simplex. -/
noncomputable def baseParam (l : ℕ) : TopologicalSimplex l := stdSimplex.vertex 0

/-- Disjoint closed intervals follow one another. -/
theorem lt_or_lt_of_disjoint_Icc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : Disjoint (Icc a b) (Icc c d)) : d < a ∨ b < c := by
  by_contra! hn
  have h₁ : max a c ∈ Icc a b := ⟨le_max_left _ _, max_le hab hn.2⟩
  exact Set.disjoint_left.1 h h₁ ⟨le_max_right _ _, max_le hn.1 hcd⟩

variable {I : IntervalFamily k l} {S : Finset (ℝ × ℝ)}

/-- A cut apart from a family is at every parameter equal to, after, or before each interval,
the same at all parameters. -/
theorem IsApart.compare (h : IsApart I S) {J : ℝ × ℝ} (hJ : J ∈ S) (j : Fin (k + 1)) :
    (∀ s, I.lo j s = J.1 ∧ I.hi j s = J.2) ∨ (∀ s, I.hi j s < J.1) ∨
      ∀ s, J.2 < I.lo j s := by
  have : PreconnectedSpace (TopologicalSimplex l) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  let A : Set (TopologicalSimplex l) := {s | J.1 < I.hi j s} ∩ {s | I.lo j s < J.2}
  let B : Set (TopologicalSimplex l) := {s | I.hi j s < J.1} ∪ {s | J.2 < I.lo j s}
  have hA : ∀ s ∈ A, I.lo j s = J.1 ∧ I.hi j s = J.2 := by
    intro s hs
    refine (h.apart J hJ j s).resolve_left fun hd ↦ ?_
    obtain ⟨h1, h2⟩ : J.1 < I.hi j s ∧ I.lo j s < J.2 := hs
    rcases lt_or_lt_of_disjoint_Icc (h.lt J hJ).le (I.lo_lt_hi j s).le hd with h' | h' <;> linarith
  have hAB : A ∪ B = univ := eq_univ_of_forall fun s ↦ by
    rcases h.apart J hJ j s with hd | ⟨h1, h2⟩
    · exact Or.inr (lt_or_lt_of_disjoint_Icc (h.lt J hJ).le (I.lo_lt_hi j s).le hd)
    · exact Or.inl ⟨show J.1 < I.hi j s by rw [h2]; exact h.lt J hJ,
        show I.lo j s < J.2 by rw [h1]; exact h.lt J hJ⟩
  have hAo : IsOpen A := (isOpen_lt continuous_const (I.continuous_hi j)).inter
    (isOpen_lt (I.continuous_lo j) continuous_const)
  have hB₁ : IsOpen {s | I.hi j s < J.1} := isOpen_lt (I.continuous_hi j) continuous_const
  have hB₂ : IsOpen {s | J.2 < I.lo j s} := isOpen_lt continuous_const (I.continuous_lo j)
  have key : ∀ U V : Set (TopologicalSimplex l), IsOpen U → IsOpen V → U ∪ V = univ →
      Disjoint U V → U = univ ∨ V = univ := fun U V hU hV hUV hd ↦ by
    have hc : IsClopen U := ⟨by
      rw [(IsCompl.of_eq hd.eq_bot hUV).compl_eq.symm] at hV
      exact isOpen_compl_iff.1 hV, hU⟩
    exact (isClopen_iff.1 hc).symm.imp id fun h0 ↦ by simpa [h0] using hUV
  have hdAB : Disjoint A B := Set.disjoint_left.2 fun s hs hs' ↦
    hs'.elim (fun h' : I.hi j s < J.1 ↦ lt_asymm (hs.1 : J.1 < I.hi j s) h')
      fun h' : J.2 < I.lo j s ↦ lt_asymm (hs.2 : I.lo j s < J.2) h'
  rcases key A B hAo (hB₁.union hB₂) hAB hdAB with hu | hu
  · exact Or.inl fun s ↦ hA s (hu ▸ mem_univ s)
  · refine Or.inr ((key _ _ hB₁ hB₂ hu (Set.disjoint_left.2 fun s h1 h2 ↦ ?_)).imp
      (fun e s ↦ Set.eq_univ_iff_forall.1 e s) fun e s ↦ Set.eq_univ_iff_forall.1 e s)
    linarith [I.lo_lt_hi j s, h.lt J hJ, show I.hi j s < J.1 from h1, show J.2 < I.lo j s from h2]

variable (I S) in
/-- A cut lies inside the box of a family at every parameter. -/
def IsInside (J : ℝ × ℝ) : Prop :=
  ∀ s, I.lo 0 s ≤ J.1 ∧ J.2 ≤ I.hi (Fin.last k) s

variable (I S) in
/-- The cuts inside the box. -/
noncomputable def insideCuts : Finset (ℝ × ℝ) :=
  open Classical in S.filter (IsInside I)

/-- Membership in the cuts inside the box. -/
theorem mem_insideCuts {J : ℝ × ℝ} : J ∈ insideCuts I S ↔ J ∈ S ∧ IsInside I J :=
  open Classical in Finset.mem_filter

variable (I S) in
/-- The intervals of a family and the cuts inside its box. -/
abbrev Slot : Type := Fin (k + 1) ⊕ ↥(insideCuts I S)

/-- The left end point of a slot. -/
def slotLo : Slot I S → TopologicalSimplex l → ℝ
  | .inl j => I.lo j
  | .inr J => fun _ ↦ J.1.1

/-- The right end point of a slot. -/
def slotHi : Slot I S → TopologicalSimplex l → ℝ
  | .inl j => I.hi j
  | .inr J => fun _ ↦ J.1.2

/-- The tie breaker of a slot: an interval comes before a cut with the same left end point. -/
def slotRank : Slot I S → ℕ
  | .inl j => j
  | .inr _ => k + 1

/-- The place of a slot: left end point at the first vertex, then tie breaker. -/
noncomputable def slotKey (e : Slot I S) : ℝ ×ₗ ℕ :=
  toLex (slotLo e (baseParam l), slotRank e)

/-- Different slots have different places. -/
theorem IsApart.injective_slotKey (h : IsApart I S) :
    Function.Injective (slotKey (I := I) (S := S)) := by
  intro e e' he
  have h1 : slotLo e (baseParam l) = slotLo e' (baseParam l) := congrArg (fun p ↦ (ofLex p).1) he
  have h2 : slotRank e = slotRank e' := congrArg (fun p ↦ (ofLex p).2) he
  rcases e with j | J <;> rcases e' with j' | J'
  · exact congrArg Sum.inl (Fin.ext h2)
  · exact absurd h2 j.is_lt.ne
  · exact absurd h2.symm j'.is_lt.ne
  · refine congrArg Sum.inr (Subtype.ext ?_)
    by_contra hne
    have hm : J.1.1 ∈ Icc J.1.1 J.1.2 := ⟨le_rfl, (h.lt _ (mem_insideCuts.1 J.2).1).le⟩
    refine Set.disjoint_left.1 (h.disjoint (mem_insideCuts.1 J.2).1 (mem_insideCuts.1 J'.2).1 hne)
      hm ?_
    rw [show J.1.1 = J'.1.1 from h1]
    exact ⟨le_rfl, (h.lt _ (mem_insideCuts.1 J'.2).1).le⟩

/-- Slots in order of their places have ordered end points at every parameter. -/
theorem IsApart.slot_le (h : IsApart I S) {e e' : Slot I S} (he : slotKey e ≤ slotKey e')
    (s : TopologicalSimplex l) : slotLo e s ≤ slotLo e' s ∧ slotHi e s ≤ slotHi e' s := by
  rcases Prod.Lex.le_iff.1 he with he | ⟨he, hr⟩
  · change slotLo e (baseParam l) < slotLo e' (baseParam l) at he
    rcases e with j | J <;> rcases e' with j' | J'
    · have hjj : j ≤ j' := le_of_not_gt fun hc ↦
        not_le.2 he (I.monotone_lo (baseParam l) hc.le)
      exact ⟨I.monotone_lo s hjj, I.monotone_hi s hjj⟩
    · have hJ := (mem_insideCuts.1 J'.2).1
      have hlt := h.lt _ hJ
      have := I.lo_lt_hi j s
      rcases h.compare hJ j with hc | hc | hc
      · exact ⟨(hc s).1.le, (hc s).2.le⟩
      · exact ⟨by simp only [slotLo]; linarith [hc s], by simp only [slotHi]; linarith [hc s]⟩
      · simp only [slotLo] at he
        linarith [hc (baseParam l)]
    · have hJ := (mem_insideCuts.1 J.2).1
      have hlt := h.lt _ hJ
      have := I.lo_lt_hi j' s
      rcases h.compare hJ j' with hc | hc | hc
      · exact ⟨(hc s).1.ge, (hc s).2.ge⟩
      · simp only [slotLo] at he
        linarith [hc (baseParam l), I.lo_lt_hi j' (baseParam l)]
      · exact ⟨by simp only [slotLo]; linarith [hc s], by simp only [slotHi]; linarith [hc s]⟩
    · have hJ := (mem_insideCuts.1 J.2).1
      have hJ' := (mem_insideCuts.1 J'.2).1
      simp only [slotLo] at he
      refine ⟨he.le, ?_⟩
      have hne : J.1 ≠ J'.1 := fun hc ↦ he.ne (congrArg Prod.fst hc)
      have hd := h.disjoint hJ hJ' hne
      rcases lt_or_lt_of_disjoint_Icc (h.lt _ hJ).le (h.lt _ hJ').le hd with h' | h'
      · linarith [h.lt _ hJ']
      · simp only [slotHi]
        linarith [h.lt _ hJ']
  · change slotLo e (baseParam l) = slotLo e' (baseParam l) at he
    change slotRank e ≤ slotRank e' at hr
    rcases e with j | J <;> rcases e' with j' | J'
    · exact ⟨I.monotone_lo s hr, I.monotone_hi s hr⟩
    · have hJ := (mem_insideCuts.1 J'.2).1
      simp only [slotLo] at he
      rcases h.compare hJ j with hc | hc | hc
      · exact ⟨(hc s).1.le, (hc s).2.le⟩
      · linarith [hc (baseParam l), I.lo_lt_hi j (baseParam l)]
      · linarith [hc (baseParam l), h.lt _ hJ]
    · exact absurd hr (not_le.2 j'.is_lt)
    · have e₁ : slotKey (Sum.inr J : Slot I S) = slotKey (Sum.inr J' : Slot I S) :=
        congrArg toLex (Prod.ext he rfl)
      rw [h.injective_slotKey e₁]
      exact ⟨le_rfl, le_rfl⟩

/-- The number of new intervals, minus one. -/
noncomputable abbrev insertCount (I : IntervalFamily k l) (S : Finset (ℝ × ℝ)) : ℕ :=
  k + (insideCuts I S).card

/-- The places of all slots. -/
noncomputable def placeSet (h : IsApart I S) : Finset (ℝ ×ₗ ℕ) :=
  Finset.univ.map ⟨slotKey, h.injective_slotKey⟩

/-- There are as many places as intervals and inserted cuts. -/
theorem card_placeSet (h : IsApart I S) : (placeSet h).card = insertCount I S + 1 := by
  simp [placeSet, insertCount, Nat.add_right_comm]

/-- Slots are their places. -/
noncomputable def placeEquiv (h : IsApart I S) : Slot I S ≃ ↥(placeSet h) :=
  Equiv.ofBijective (fun e ↦ ⟨slotKey e, Finset.mem_map_of_mem _ (Finset.mem_univ e)⟩)
    ⟨fun _ _ he ↦ h.injective_slotKey (congrArg Subtype.val he), fun p ↦ by
      obtain ⟨e, -, he⟩ := Finset.mem_map.1 p.2
      exact ⟨e, Subtype.ext he⟩⟩

/-- The slots numbered in the order of their places. -/
noncomputable def insertEnum (h : IsApart I S) : Fin (insertCount I S + 1) ≃ Slot I S :=
  ((placeSet h).orderIsoOfFin (card_placeSet h)).toEquiv.trans (placeEquiv h).symm

/-- The numbering is the order of places. -/
theorem slotKey_insertEnum_le (h : IsApart I S) {i i' : Fin (insertCount I S + 1)} :
    slotKey (insertEnum h i) ≤ slotKey (insertEnum h i') ↔ i ≤ i' := by
  have key : ∀ i, slotKey (insertEnum h i) =
      ((placeSet h).orderIsoOfFin (card_placeSet h) i : ℝ ×ₗ ℕ) := fun i ↦
    congrArg Subtype.val ((placeEquiv h).apply_symm_apply _)
  rw [key, key, Subtype.coe_le_coe, OrderIso.le_iff_le]

/-- The places of slots compare as their numbers do. -/
theorem insertEnum_symm_le (h : IsApart I S) {e e' : Slot I S} :
    (insertEnum h).symm e ≤ (insertEnum h).symm e' ↔ slotKey e ≤ slotKey e' := by
  rw [← slotKey_insertEnum_le h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The family with the cuts inside it inserted as intervals. -/
noncomputable def insertedFamily (h : IsApart I S) : IntervalFamily (insertCount I S) l where
  lo i := slotLo (insertEnum h i)
  hi i := slotHi (insertEnum h i)
  continuous_lo i := by
    rcases insertEnum h i with j | J
    · exact I.continuous_lo j
    · exact continuous_const
  continuous_hi i := by
    rcases insertEnum h i with j | J
    · exact I.continuous_hi j
    · exact continuous_const
  lo_lt_hi i s := by
    rcases insertEnum h i with j | J
    · exact I.lo_lt_hi j s
    · exact h.lt _ (mem_insideCuts.1 J.2).1
  monotone_lo s _ _ hi := (h.slot_le ((slotKey_insertEnum_le h).2 hi) s).1
  monotone_hi s _ _ hi := (h.slot_le ((slotKey_insertEnum_le h).2 hi) s).2

/-- Deleting the inserted cuts: each interval goes to its place in the inserted family. -/
noncomputable def insertDelete (h : IsApart I S) :
    Fin (k + 1) →o Fin (insertCount I S + 1) where
  toFun j := (insertEnum h).symm (.inl j)
  monotone' j j' hj := by
    rw [insertEnum_symm_le]
    rcases (I.monotone_lo (baseParam l) hj).lt_or_eq with hlt | heq
    · exact Prod.Lex.le_iff.2 (Or.inl hlt)
    · exact Prod.Lex.le_iff.2 (Or.inr ⟨heq, hj⟩)

/-- The inserted family at the place of an interval is that interval. -/
theorem insertedFamily_insertDelete (h : IsApart I S) (j : Fin (k + 1)) :
    (insertedFamily h).lo (insertDelete h j) = I.lo j ∧
      (insertedFamily h).hi (insertDelete h j) = I.hi j := by
  constructor
  · exact congrArg slotLo ((insertEnum h).apply_symm_apply (.inl j))
  · exact congrArg slotHi ((insertEnum h).apply_symm_apply (.inl j))

/-- The inserted family starts with the first interval's left end point. -/
theorem insertedFamily_lo_zero (h : IsApart I S) : (insertedFamily h).lo 0 = I.lo 0 := by
  funext s
  refine le_antisymm ?_ ?_
  · exact ((insertedFamily h).monotone_lo s (Fin.zero_le (insertDelete h 0))).trans_eq
      (congrFun (insertedFamily_insertDelete h 0).1 s)
  · change I.lo 0 s ≤ slotLo (insertEnum h 0) s
    rcases insertEnum h 0 with j | J
    · exact I.monotone_lo s (Fin.zero_le j)
    · exact ((mem_insideCuts.1 J.2).2 s).1

/-- The inserted family ends with the last interval's right end point. -/
theorem insertedFamily_hi_last (h : IsApart I S) :
    (insertedFamily h).hi (Fin.last _) = I.hi (Fin.last k) := by
  funext s
  refine le_antisymm ?_ ?_
  · change slotHi (insertEnum h (Fin.last _)) s ≤ I.hi (Fin.last k) s
    rcases insertEnum h (Fin.last _) with j | J
    · exact I.monotone_hi s (Fin.le_last j)
    · exact ((mem_insideCuts.1 J.2).2 s).2
  · exact (congrFun (insertedFamily_insertDelete h (Fin.last k)).2 s).symm.trans_le
      ((insertedFamily h).monotone_hi s (Fin.le_last _))

/-- Each inserted interval is an interval of the family or a cut inside it. -/
theorem insertedFamily_cases (h : IsApart I S) (i : Fin (insertCount I S + 1)) :
    (∃ j, (insertedFamily h).lo i = I.lo j ∧ (insertedFamily h).hi i = I.hi j) ∨
      ∃ J ∈ S, ∀ s, (insertedFamily h).lo i s = J.1 ∧ (insertedFamily h).hi i s = J.2 := by
  change (∃ j, slotLo (insertEnum h i) = _ ∧ slotHi (insertEnum h i) = _) ∨
    ∃ J ∈ S, ∀ s, slotLo (insertEnum h i) s = _ ∧ slotHi (insertEnum h i) s = _
  rcases insertEnum h i with j | J
  · exact Or.inl ⟨j, rfl, rfl⟩
  · exact Or.inr ⟨J.1, (mem_insideCuts.1 J.2).1, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Each cut inside the box is an interval of the inserted family. -/
theorem exists_insertedFamily_eq (h : IsApart I S) {J : ℝ × ℝ} (hJ : J ∈ S)
    (hI : IsInside I J) :
    ∃ i, ∀ s, (insertedFamily h).lo i s = J.1 ∧ (insertedFamily h).hi i s = J.2 :=
  ⟨(insertEnum h).symm (.inr ⟨J, mem_insideCuts.2 ⟨hJ, hI⟩⟩), fun _ ↦
    ⟨congrFun (congrArg slotLo ((insertEnum h).apply_symm_apply _)) _,
      congrFun (congrArg slotHi ((insertEnum h).apply_symm_apply _)) _⟩⟩

section Map

variable {I' : IntervalFamily k' l} {S' : Finset (ℝ × ℝ)} {θ : Fin (k' + 1) →o Fin (k + 1)}

variable (I I') (θ) in
/-- A family is the pullback of another along a map of indices. -/
def IsPullback : Prop := ∀ j, I'.lo j = I.lo (θ j) ∧ I'.hi j = I.hi (θ j)

/-- A cut inside a pulled back family is inside the family. -/
theorem IsPullback.isInside (hI : IsPullback I I' θ) {J : ℝ × ℝ} (hJ : IsInside I' J) :
    IsInside I J := fun s ↦ by
  obtain ⟨h1, h2⟩ := hJ s
  rw [(hI _).1] at h1
  rw [(hI _).2] at h2
  exact ⟨(I.monotone_lo s (Fin.zero_le _)).trans h1, h2.trans (I.monotone_hi s (Fin.le_last _))⟩

/-- The map of slots over a pullback of families that forgets cuts. -/
def slotMap (hI : IsPullback I I' θ) (hS : S' ⊆ S) : Slot I' S' → Slot I S :=
  Sum.map θ fun J ↦ ⟨J.1, mem_insideCuts.2
    ⟨hS (mem_insideCuts.1 J.2).1, hI.isInside (mem_insideCuts.1 J.2).2⟩⟩

/-- The end points are kept by the map of slots. -/
theorem slotLo_slotMap (hI : IsPullback I I' θ) (hS : S' ⊆ S) (e : Slot I' S') :
    slotLo (slotMap hI hS e) = slotLo e ∧ slotHi (slotMap hI hS e) = slotHi e := by
  rcases e with j | J
  · exact ⟨(hI j).1.symm, (hI j).2.symm⟩
  · exact ⟨rfl, rfl⟩

/-- The map of slots keeps the order of places. -/
theorem slotKey_slotMap_le (hI : IsPullback I I' θ) (hS : S' ⊆ S) {e e' : Slot I' S'}
    (he : slotKey e ≤ slotKey e') :
    slotKey (slotMap hI hS e) ≤ slotKey (slotMap hI hS e') := by
  rcases Prod.Lex.le_iff.1 he with hlt | ⟨heq, hr⟩
  · refine Prod.Lex.le_iff.2 (Or.inl ?_)
    change slotLo (slotMap hI hS e) _ < slotLo (slotMap hI hS e') _
    rw [(slotLo_slotMap hI hS e).1, (slotLo_slotMap hI hS e').1]
    exact hlt
  · refine Prod.Lex.le_iff.2 (Or.inr ⟨?_, ?_⟩)
    · change slotLo (slotMap hI hS e) _ = slotLo (slotMap hI hS e') _
      rw [(slotLo_slotMap hI hS e).1, (slotLo_slotMap hI hS e').1]
      exact heq
    · change slotRank e ≤ slotRank e' at hr
      change slotRank (slotMap hI hS e) ≤ slotRank (slotMap hI hS e')
      rcases e with j | J <;> rcases e' with j' | J'
      · exact θ.monotone hr
      · exact (θ j).is_lt.le
      · exact absurd hr (not_le.2 j'.is_lt)
      · exact le_rfl

/-- The map of indices between inserted families. -/
noncomputable def insertMap (h : IsApart I S) (h' : IsApart I' S') (hI : IsPullback I I' θ)
    (hS : S' ⊆ S) : Fin (insertCount I' S' + 1) →o Fin (insertCount I S + 1) where
  toFun i := (insertEnum h).symm (slotMap hI hS (insertEnum h' i))
  monotone' _ _ hi := (insertEnum_symm_le h).2
    (slotKey_slotMap_le hI hS ((slotKey_insertEnum_le h').2 hi))

variable (h : IsApart I S) (h' : IsApart I' S') (hI : IsPullback I I' θ) (hS : S' ⊆ S)

/-- The inserted family of a pullback is a pullback of the inserted family. -/
theorem isPullback_insertMap :
    IsPullback (insertedFamily h) (insertedFamily h') (insertMap h h' hI hS) := fun i ↦ by
  constructor
  · exact ((congrArg slotLo ((insertEnum h).apply_symm_apply _)).trans
      (slotLo_slotMap hI hS _).1).symm
  · exact ((congrArg slotHi ((insertEnum h).apply_symm_apply _)).trans
      (slotLo_slotMap hI hS _).2).symm

/-- Deleting the cuts is natural. -/
theorem insertMap_comp_insertDelete :
    (insertMap h h' hI hS).comp (insertDelete h') = (insertDelete h).comp θ := by
  refine OrderHom.ext _ _ (funext fun j ↦ ?_)
  exact congrArg (insertEnum h).symm
    (congrArg (slotMap hI hS) ((insertEnum h').apply_symm_apply (.inl j)))

/-- The identity induces the identity. -/
theorem insertMap_id (hI : IsPullback I I OrderHom.id) :
    insertMap h h hI (Finset.Subset.refl S) = OrderHom.id := by
  refine OrderHom.ext _ _ (funext fun i ↦ ?_)
  have : slotMap hI (Finset.Subset.refl S) (insertEnum h i) = insertEnum h i := by
    rcases insertEnum h i with j | J <;> rfl
  exact (congrArg (insertEnum h).symm this).trans ((insertEnum h).symm_apply_apply i)

/-- Composites induce composites. -/
theorem insertMap_comp {I'' : IntervalFamily k'' l} {S'' : Finset (ℝ × ℝ)}
    {θ' : Fin (k'' + 1) →o Fin (k' + 1)} (h'' : IsApart I'' S'') (hI' : IsPullback I' I'' θ')
    (hS' : S'' ⊆ S') (hI'' : IsPullback I I'' (θ.comp θ')) :
    (insertMap h h' hI hS).comp (insertMap h' h'' hI' hS') =
      insertMap h h'' hI'' (hS'.trans hS) := by
  refine OrderHom.ext _ _ (funext fun i ↦ ?_)
  have : slotMap hI hS (slotMap hI' hS' (insertEnum h'' i)) =
      slotMap hI'' (hS'.trans hS) (insertEnum h'' i) := by
    rcases insertEnum h'' i with j | J <;> rfl
  exact congrArg (insertEnum h).symm
    ((congrArg (slotMap hI hS) ((insertEnum h').apply_symm_apply _)).trans this)

end Map

end CobordismLow.DimensionOne
