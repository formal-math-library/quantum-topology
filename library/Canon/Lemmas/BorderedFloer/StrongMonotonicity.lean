/-
Strongly boundary monotone sequences of multisets of Reeb chords.
-/
import Canon.BorderedFloer.HolomorphicCurves

/-!
# Strong boundary monotonicity for multisets of chords

The occupied arcs of a generalized generator are a multiset of pairs of a pointed matched circle,
and a sequence of multisets of Reeb chords changes it.  Strong boundary monotonicity has two forms:
the occupied arcs stay distinct and as many as the genus, and no pair is left or reached twice at
one time; and each multiset of chords leaves from occupied arcs and reaches free ones.  Both forms
together force all multisets to be sets, and are the notion for sets.  The first form implies the
second if no multiset of chords leaves a pair that it reaches, and not in general.

## Main definitions

* `BorderedFloer.occupiedArcs`: the occupied arcs with their multiplicities.

## Main results

* `BorderedFloer.exists_isStronglyBoundaryMonotone_iff`: the two forms.
* `BorderedFloer.exists_isStronglyBoundaryMonotone_iff_of_disjoint`: when the first form is enough.
-/

namespace BorderedFloer

open AnalyticBorderedDiagram

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- The arcs `M(ρ⁻)` from which the chords of a multiset `ρ` leave, with multiplicities. -/
def arcsLeft (ρ : Multiset (Fin (4 * k) × Fin (4 * k))) : Multiset (Fin (2 * k)) :=
  ρ.map fun c => Z.matching c.1

/-- The arcs `M(ρ⁺)` which the chords of a multiset `ρ` reach, with multiplicities. -/
def arcsReached (ρ : Multiset (Fin (4 * k) × Fin (4 * k))) : Multiset (Fin (2 * k)) :=
  ρ.map fun c => Z.matching c.2

/-- The occupied arcs `(o ∪ M(ρ⁺)) ∖ M(ρ⁻)` after a sequence of multisets of chords, with their
multiplicities. -/
def occupiedArcs (o : Multiset (Fin (2 * k))) (ρs : List (Multiset (Fin (4 * k) × Fin (4 * k)))) :
    Multiset (Fin (2 * k)) :=
  o + arcsReached Z ρs.sum - arcsLeft Z ρs.sum

variable {Z}

/-- The conditions on one set of chords which meets the occupied arcs `t`. -/
private theorem step_iff (t : Finset (Fin (2 * k))) (ρ : Finset (Fin (4 * k) × Fin (4 * k))) :
    (Set.InjOn (fun c : Fin (4 * k) × Fin (4 * k) => Z.matching c.1) (ρ : Set _) ∧
      Set.InjOn (fun c : Fin (4 * k) × Fin (4 * k) => Z.matching c.2) (ρ : Set _) ∧
      (∀ c ∈ ρ, Z.matching c.1 ∈ t) ∧
      ∀ c ∈ ρ, Z.matching c.2 ∈ t → ∃ d ∈ ρ, Z.matching d.1 = Z.matching c.2) ↔
    (arcsLeft Z ρ.val).Nodup ∧ (arcsReached Z ρ.val).Nodup ∧ arcsLeft Z ρ.val ≤ t.val ∧
      Disjoint (arcsReached Z ρ.val) (t.val - arcsLeft Z ρ.val) := by
  have h1 : Set.InjOn (fun c : Fin (4 * k) × Fin (4 * k) => Z.matching c.1) (ρ : Set _) ↔
      (arcsLeft Z ρ.val).Nodup := (Multiset.nodup_map_iff_inj_on ρ.nodup).symm
  have h2 : Set.InjOn (fun c : Fin (4 * k) × Fin (4 * k) => Z.matching c.2) (ρ : Set _) ↔
      (arcsReached Z ρ.val).Nodup := (Multiset.nodup_map_iff_inj_on ρ.nodup).symm
  rw [h1, h2]
  refine and_congr_right fun h => and_congr_right fun _ => and_congr ?_ ?_
  · rw [Multiset.le_iff_subset h]
    simp only [Multiset.subset_iff, arcsLeft, Multiset.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Finset.mem_val]
  · rw [Multiset.disjoint_left]
    simp only [Multiset.mem_sub_of_nodup t.nodup, arcsReached, arcsLeft, Multiset.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, not_and, not_not, Finset.mem_val]

/-- The occupied arcs after one more set of chords. -/
private theorem occupiedArcs_succ {o : Multiset (Fin (2 * k))}
    {ρs : List (Multiset (Fin (4 * k) × Fin (4 * k)))} {i : ℕ} (hi : i < ρs.length)
    (h : arcsLeft Z (ρs.take i).sum ≤ o + arcsReached Z (ρs.take i).sum)
    (h' : arcsLeft Z ρs[i] ≤ occupiedArcs Z o (ρs.take i)) :
    occupiedArcs Z o (ρs.take (i + 1)) =
        occupiedArcs Z o (ρs.take i) - arcsLeft Z ρs[i] + arcsReached Z ρs[i] ∧
      arcsLeft Z (ρs.take (i + 1)).sum ≤ o + arcsReached Z (ρs.take (i + 1)).sum := by
  have hs : (ρs.take (i + 1)).sum = (ρs.take i).sum + ρs[i] := by
    rw [← List.take_concat_get' _ _ hi, List.sum_append, List.sum_singleton]
  have hl : arcsLeft Z (ρs.take (i + 1)).sum = arcsLeft Z (ρs.take i).sum + arcsLeft Z ρs[i] := by
    rw [hs, arcsLeft, Multiset.map_add]; rfl
  have hr : arcsReached Z (ρs.take (i + 1)).sum =
      arcsReached Z (ρs.take i).sum + arcsReached Z ρs[i] := by
    rw [hs, arcsReached, Multiset.map_add]; rfl
  unfold occupiedArcs at h' ⊢
  rw [hl, hr]
  refine ⟨?_, ?_⟩
  · rw [tsub_add_eq_add_tsub h', tsub_add_eq_add_tsub h, add_assoc, tsub_add_eq_tsub_tsub]
  · have := (le_tsub_iff_left h).1 h'
    rw [← add_assoc]
    exact this.trans (Multiset.le_add_right _ _)

/-- The occupied arcs are distinct and those of the sets of chords, as long as each set leaves from
occupied arcs and reaches distinct free ones. -/
private theorem occupiedArcs_eq {s : Finset (Fin (2 * k))}
    {σs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (h : ∀ i (hi : i < σs.length), occupiedArcs Z s.val ((σs.map Finset.val).take i) =
      (occupiedAfter Z s (σs.take i)).val →
        (arcsReached Z σs[i].val).Nodup ∧
        arcsLeft Z σs[i].val ≤ (occupiedAfter Z s (σs.take i)).val ∧
        Disjoint (arcsReached Z σs[i].val)
          ((occupiedAfter Z s (σs.take i)).val - arcsLeft Z σs[i].val))
    {i : ℕ} (hi : i ≤ σs.length) :
    occupiedArcs Z s.val ((σs.map Finset.val).take i) = (occupiedAfter Z s (σs.take i)).val ∧
      arcsLeft Z ((σs.map Finset.val).take i).sum ≤
        s.val + arcsReached Z ((σs.map Finset.val).take i).sum := by
  induction i with
  | zero => simp [occupiedArcs, occupiedAfter, arcsLeft, arcsReached]
  | succ i ih =>
    obtain ⟨he, hle⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨hn, hl, hd⟩ := h i hi he
    have hi' : i < (σs.map Finset.val).length := by simpa using hi
    have hg : (σs.map Finset.val)[i] = σs[i].val := by simp
    obtain ⟨h1, h2⟩ := occupiedArcs_succ (Z := Z) hi' hle (by rwa [hg, he])
    refine ⟨?_, h2⟩
    set t := occupiedAfter Z s (σs.take i)
    have hs : occupiedAfter Z s (σs.take (i + 1)) =
        (t \ σs[i].image fun c => Z.matching c.1) ∪ σs[i].image fun c => Z.matching c.2 := by
      rw [← List.take_concat_get' _ _ hi, occupiedAfter, List.foldl_append]
      rfl
    have ht : (t.val - arcsLeft Z σs[i].val).Nodup := Multiset.nodup_of_le tsub_le_self t.nodup
    rw [h1, hg, he, hs]
    refine (Multiset.Nodup.ext ((Multiset.nodup_add).2 ⟨ht, hn, hd.symm⟩) (Finset.nodup _)).2
      fun a => ?_
    simp only [Multiset.mem_add, Multiset.mem_sub_of_nodup t.nodup, arcsLeft, arcsReached,
      Multiset.mem_map, Finset.mem_val, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]

/-- **The two forms of strong boundary monotonicity.**  A multiset `o` of arcs and a sequence of
multisets of chords which go up are strongly boundary monotone sets exactly when both of these
hold:

* after each part of the sequence `k` distinct arcs are occupied, and no multiset of chords leaves
  or reaches an arc twice;
* `o` consists of `k` distinct arcs, and each multiset of chords leaves from occupied arcs and
  reaches none of the others. -/
theorem exists_isStronglyBoundaryMonotone_iff (o : Multiset (Fin (2 * k)))
    (ρs : List (Multiset (Fin (4 * k) × Fin (4 * k)))) :
    (∃ (s : Finset (Fin (2 * k))) (σs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
      s.val = o ∧ σs.map Finset.val = ρs ∧ IsStronglyBoundaryMonotone Z s σs) ↔
    (∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2) ∧
      ((∀ i ≤ ρs.length, (occupiedArcs Z o (ρs.take i)).Nodup ∧
          (occupiedArcs Z o (ρs.take i)).card = k) ∧
        ∀ ρ ∈ ρs, (arcsLeft Z ρ).Nodup ∧ (arcsReached Z ρ).Nodup) ∧
      (o.Nodup ∧ o.card = k) ∧
        ∀ i (hi : i < ρs.length), arcsLeft Z ρs[i] ≤ occupiedArcs Z o (ρs.take i) ∧
          Disjoint (arcsReached Z ρs[i]) (occupiedArcs Z o (ρs.take i) - arcsLeft Z ρs[i]) := by
  constructor
  · rintro ⟨s, σs, rfl, rfl, hk, hup, h⟩
    have h' := fun i (hi : i < σs.length) => (step_iff _ _).1 (h ⟨i, hi⟩)
    have he := fun i (hi : i ≤ σs.length) =>
      occupiedArcs_eq (Z := Z) (s := s) (fun i hi _ => (h' i hi).2) hi
    have hc : ∀ i ≤ σs.length, (occupiedArcs Z s.val ((σs.map Finset.val).take i)).card = k := by
      intro i
      induction i with
      | zero => simpa [occupiedArcs, arcsLeft, arcsReached] using hk
      | succ i ih =>
        intro hi
        have hi' : i < (σs.map Finset.val).length := by simpa using hi
        have hl : arcsLeft Z (σs.map Finset.val)[i] ≤
            occupiedArcs Z s.val ((σs.map Finset.val).take i) := by
          rw [(he i (Nat.le_of_succ_le hi)).1, List.getElem_map]
          exact (h' i hi).2.2.1
        rw [(occupiedArcs_succ hi' (he i (Nat.le_of_succ_le hi)).2 hl).1, Multiset.card_add,
          Multiset.card_sub hl, ih (Nat.le_of_succ_le hi)]
        have := Multiset.card_le_card hl
        rw [ih (Nat.le_of_succ_le hi)] at this
        simp only [arcsLeft, arcsReached, Multiset.card_map] at this ⊢
        exact Nat.sub_add_cancel this
    refine ⟨?_, ⟨fun i hi => ?_, fun ρ hρ => ?_⟩, ⟨s.nodup, hk⟩, fun i hi => ?_⟩
    · simpa using hup
    · rw [List.length_map] at hi
      exact ⟨(he i hi).1 ▸ Finset.nodup _, hc i hi⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hρ
      rw [List.length_map] at hi
      rw [List.getElem_map]
      exact ⟨(h' i hi).1, (h' i hi).2.1⟩
    · rw [List.length_map] at hi
      rw [List.getElem_map, (he i hi.le).1]
      exact (h' i hi).2.2
  · rintro ⟨hup, ⟨-, hn⟩, ⟨ho, hk⟩, h⟩
    lift o to Finset (Fin (2 * k)) using ho
    lift ρs to List (Finset (Fin (4 * k) × Fin (4 * k))) using fun ρ hρ => (hn ρ hρ).1.of_map _
    simp only [List.length_map, List.getElem_map] at h
    have hn' : ∀ i (hi : i < ρs.length), (arcsLeft Z ρs[i].val).Nodup ∧
        (arcsReached Z ρs[i].val).Nodup := fun i hi =>
      hn _ (List.mem_map_of_mem (List.getElem_mem hi))
    have he := fun i (hi : i ≤ ρs.length) =>
      (occupiedArcs_eq (Z := Z) (fun i hi he => ⟨(hn' i hi).2, he ▸ h i hi⟩) hi).1
    exact ⟨o, ρs, rfl, rfl, hk, by simpa using hup, fun i => (step_iff _ _).2
      ⟨(hn' i i.2).1, (hn' i i.2).2, he i i.2.le ▸ h i i.2⟩⟩

/-- **The first form alone** is strong boundary monotonicity if no multiset of chords leaves an arc
that it reaches. -/
theorem exists_isStronglyBoundaryMonotone_iff_of_disjoint {o : Multiset (Fin (2 * k))}
    {ρs : List (Multiset (Fin (4 * k) × Fin (4 * k)))}
    (h : ∀ ρ ∈ ρs, Disjoint (arcsLeft Z ρ) (arcsReached Z ρ)) :
    (∃ (s : Finset (Fin (2 * k))) (σs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
      s.val = o ∧ σs.map Finset.val = ρs ∧ IsStronglyBoundaryMonotone Z s σs) ↔
    (∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2) ∧
      (∀ i ≤ ρs.length, (occupiedArcs Z o (ρs.take i)).Nodup ∧
          (occupiedArcs Z o (ρs.take i)).card = k) ∧
        ∀ ρ ∈ ρs, (arcsLeft Z ρ).Nodup ∧ (arcsReached Z ρ).Nodup := by
  rw [exists_isStronglyBoundaryMonotone_iff]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨h2, h3⟩, ?_⟩⟩
  have h0 : o.Nodup ∧ o.card = k := by
    simpa [occupiedArcs, arcsLeft, arcsReached] using h2 0 (Nat.zero_le _)
  -- the arcs left so far were occupied or reached
  have hle (i) (hi : i ≤ ρs.length) :
      arcsLeft Z (ρs.take i).sum ≤ o + arcsReached Z (ρs.take i).sum := by
    set l := arcsLeft Z (ρs.take i).sum
    set x := o + arcsReached Z (ρs.take i).sum with hx
    have hc : x.card = k + l.card := by simp [hx, l, h0.2, arcsLeft, arcsReached]
    have h4 := congrArg Multiset.card (Multiset.sub_add_inter x l)
    rw [Multiset.card_add, hc, show (x - l).card = k from (h2 i hi).2] at h4
    have h5 : x ∩ l = l := Multiset.eq_of_le_of_card_le Multiset.inter_le_right (by omega)
    exact h5 ▸ Multiset.inter_le_left
  refine ⟨h0, fun i hi => ?_⟩
  have hs : (ρs.take (i + 1)).sum = (ρs.take i).sum + ρs[i] := by
    rw [← List.take_concat_get' _ _ hi, List.sum_append, List.sum_singleton]
  have hl : arcsLeft Z ρs[i] ≤ occupiedArcs Z o (ρs.take i) := by
    refine Multiset.le_iff_count.2 fun a => ?_
    by_cases ha : a ∈ arcsLeft Z ρs[i]
    · have h4 := Multiset.count_le_of_le a (hle (i + 1) hi)
      have h5 := Multiset.count_eq_zero.2 (Multiset.disjoint_left.1 (h _ (List.getElem_mem hi)) ha)
      rw [hs, arcsLeft, arcsReached, Multiset.map_add, Multiset.map_add, Multiset.count_add,
        Multiset.count_add, Multiset.count_add] at h4
      rw [occupiedArcs, Multiset.count_sub, Multiset.count_add]
      unfold arcsLeft arcsReached at *
      omega
    · rw [Multiset.count_eq_zero.2 ha]
      exact Nat.zero_le _
  refine ⟨hl, ?_⟩
  have h7 := (h2 (i + 1) hi).1
  rw [(occupiedArcs_succ hi (hle i hi.le) hl).1, Multiset.nodup_add] at h7
  exact h7.2.2.symm

/-- The first form alone is weaker in general: it holds for a chord between the two points of a free
pair, which leaves from no occupied arc. -/
theorem nodup_occupiedArcs_and_not_isStronglyBoundaryMonotone {o : Finset (Fin (2 * k))}
    (ho : o.card = k) {c : Fin (4 * k) × Fin (4 * k)} (hc : Z.matching c.1 = Z.matching c.2)
    (hco : Z.matching c.1 ∉ o) :
    (∀ i ≤ 1, (occupiedArcs Z o.val ([{c}].take i)).Nodup ∧
        (occupiedArcs Z o.val ([{c}].take i)).card = k) ∧
      (arcsLeft Z {c}).Nodup ∧ (arcsReached Z {c}).Nodup ∧
      ¬ IsStronglyBoundaryMonotone Z o [{c}] := by
  refine ⟨fun i hi => ?_, by simp [arcsLeft], by simp [arcsReached], fun h => hco ?_⟩
  · interval_cases i <;> simp [occupiedArcs, arcsLeft, arcsReached, hc, ho, o.nodup]
  · simpa [occupiedAfter] using (h.2.2 0).2.2.1 c (by simp)

end BorderedFloer
