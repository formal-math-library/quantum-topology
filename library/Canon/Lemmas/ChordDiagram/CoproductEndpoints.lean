/-
The coproduct of the chord diagram of a configuration of chords.
-/
import Canon.Lemmas.ChordDiagram.Coproduct
import Canon.Lemmas.ChordDiagram.Endpoints
import Canon.Lemmas.ChordDiagram.SubEndpoints

/-!
# The coproduct of the chord diagram of a configuration of chords

The coproduct of the chord diagram of a configuration of `m` chords is the sum, over the sets `J`
of indices, of the tensors of the diagram of the chords in `J` and the diagram of the other
chords. This holds also if some feet coincide, because feet with equal coordinates keep the order
of the chords.

## Main results

* `List.filter_insertionSort`: leaving out elements commutes with insertion sort.
* `ChordDiagram.ofWords_restrict_endpointWords`: the diagram of the chords in `J`.
* `ChordDiagram.comul_ofEndpoints`: the coproduct.
-/

noncomputable section

open scoped TensorProduct

/-- Leaving out the elements on which `p` fails commutes with inserting an element into a sorted
list. -/
theorem List.filter_orderedInsert {α : Type*} (r : α → α → Prop) [DecidableRel r] [IsTrans α r]
    (p : α → Bool) (a : α) {l : List α} (hl : l.Pairwise r) :
    (l.orderedInsert r a).filter p =
      if p a then (l.filter p).orderedInsert r a else l.filter p := by
  induction l with
  | nil => by_cases ha : p a <;> simp [ha]
  | cons b l ih =>
    have ih' := ih hl.of_cons
    by_cases hab : r a b
    · have hall : ∀ x ∈ (b :: l).filter p, r a x := fun x hx => by
        rcases List.mem_cons.1 (List.mem_filter.1 hx).1 with rfl | hx'
        · exact hab
        · exact _root_.trans hab (List.rel_of_pairwise_cons hl hx')
      rw [List.orderedInsert_cons_of_le _ _ hab, List.filter_cons]
      refine if_congr Iff.rfl ?_ rfl
      cases hf : (b :: l).filter p with
      | nil => rfl
      | cons x t =>
        rw [List.orderedInsert_cons_of_le _ _ (hall x (by rw [hf]; exact mem_cons_self))]
    · rw [List.orderedInsert_of_not_le _ _ hab, List.filter_cons, ih', List.filter_cons]
      by_cases ha : p a <;> by_cases hb : p b <;>
        simp [ha, hb, List.orderedInsert_of_not_le _ _ hab]

/-- Leaving out the elements on which `p` fails commutes with insertion sort. -/
theorem List.filter_insertionSort {α : Type*} (r : α → α → Prop) [DecidableRel r] [IsTrans α r]
    [Std.Total r] (p : α → Bool) (l : List α) :
    (l.insertionSort r).filter p = (l.filter p).insertionSort r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.insertionSort_cons, List.filter_orderedInsert r p a (List.pairwise_insertionSort r l),
      ih, List.filter_cons]
    by_cases ha : p a <;> simp [ha]

namespace ChordDiagram

variable {k m : ℕ}

/-- The members of a set `J` of indices, in increasing order. -/
theorem map_finRange_orderEmbOfFin (J : Finset (Fin m)) :
    (List.finRange J.card).map (J.orderEmbOfFin rfl) = (List.finRange m).filter (· ∈ J) := by
  have h1 : ((List.finRange J.card).map (J.orderEmbOfFin rfl)).Pairwise (· < ·) :=
    List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun h =>
      (J.orderEmbOfFin rfl).strictMono h)
  have h2 : ((List.finRange m).filter (· ∈ J)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange m).filter _
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab (not_lt_of_gt hba)) h1 h2 ?_
  rw [List.perm_ext_iff_of_nodup (h1.imp ne_of_lt) (h2.imp ne_of_lt)]
  intro x
  rw [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨List.mem_finRange _, by simp⟩
  · rintro ⟨-, hx⟩
    have hr : x ∈ Set.range (J.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      simpa using hx
    obtain ⟨j, hj⟩ := hr
    exact ⟨j, List.mem_finRange _, hj⟩

/-- The list of the feet of the chords in `J` is the list of all feet with the others left out. -/
theorem map_allFeet_orderEmbOfFin (J : Finset (Fin m)) :
    ((List.finRange J.card).flatMap fun j => [(j, false), (j, true)]).map
        (fun x => (J.orderEmbOfFin rfl x.1, x.2)) =
      ((List.finRange m).flatMap fun j => [(j, false), (j, true)]).filter fun x => x.1 ∈ J := by
  have h : ∀ l : List (Fin m), (l.filter (· ∈ J)).flatMap (fun j => [(j, false), (j, true)]) =
      (l.flatMap fun j => [(j, false), (j, true)]).filter fun x => x.1 ∈ J := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => by_cases ha : a ∈ J <;> simp [ha, ih]
  rw [← h, ← map_finRange_orderEmbOfFin, List.map_flatMap, List.flatMap_map]
  rfl

/-- The words of the chords in `J`, with the names that the chords have in the whole
configuration, are the words of the configuration in which only the chords in `J` are kept. -/
theorem restrict_endpointWords (e : Fin m → Bool → Fin k × ℝ) (J : Finset (Fin m)) (c : Fin k) :
    restrict (endpointWords e) (J.map Fin.valEmbedding) c =
      ((((List.finRange J.card).flatMap fun j => [(j, false), (j, true)]).filter
        fun x => (subEndpoints e J x.1 x.2).1 = c).insertionSort
          fun x y => (subEndpoints e J x.1 x.2).2 ≤ (subEndpoints e J y.1 y.2).2).map
            fun x => ((J.orderEmbOfFin rfl x.1 : Fin m) : ℕ) := by
  have : Std.Total fun x y : Fin m × Bool => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun a b => le_total _ _⟩
  have : IsTrans (Fin m × Bool) fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun a b c h1 h2 => le_trans h1 h2⟩
  have h1 : ((((List.finRange J.card).flatMap fun j => [(j, false), (j, true)]).filter
        fun x => (subEndpoints e J x.1 x.2).1 = c).insertionSort
          fun x y => (subEndpoints e J x.1 x.2).2 ≤ (subEndpoints e J y.1 y.2).2).map
            (fun x => (J.orderEmbOfFin rfl x.1, x.2)) =
      ((((List.finRange J.card).flatMap fun j => [(j, false), (j, true)]).filter
        fun x => (subEndpoints e J x.1 x.2).1 = c).map
          fun x => (J.orderEmbOfFin rfl x.1, x.2)).insertionSort
            fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    List.map_insertionSort _ _ _ _ fun a _ b _ => Iff.rfl
  have h2 : (((List.finRange J.card).flatMap fun j => [(j, false), (j, true)]).filter
        fun x => (subEndpoints e J x.1 x.2).1 = c).map
          (fun x => (J.orderEmbOfFin rfl x.1, x.2)) =
      (((List.finRange m).flatMap fun j => [(j, false), (j, true)]).filter
        fun x => (e x.1 x.2).1 = c).filter fun x => x.1 ∈ J := by
    refine (List.filter_map (f := fun x : Fin J.card × Bool => (J.orderEmbOfFin rfl x.1, x.2))
      (p := fun x => (e x.1 x.2).1 = c)).symm.trans ?_
    rw [map_allFeet_orderEmbOfFin, List.filter_filter, List.filter_filter]
    exact List.filter_congr fun x _ => Bool.and_comm _ _
  unfold restrict endpointWords
  rw [List.filter_map, show (((fun x => decide (x ∈ J.map Fin.valEmbedding)) ∘
      fun x : Fin m × Bool => (x.1 : ℕ)) = fun x => decide (x.1 ∈ J)) by
    funext x
    simp [Fin.val_inj], List.filter_insertionSort, ← h2, ← h1, List.map_map]
  rfl

/-- The letters of the words of a configuration are the names of its chords. -/
theorem toFinset_flat_endpointWords (e : Fin m → Bool → Fin k × ℝ) :
    (flat (endpointWords e)).toFinset = (Finset.univ : Finset (Fin m)).map Fin.valEmbedding := by
  ext a
  rw [List.mem_toFinset, mem_flat, Finset.mem_map]
  unfold endpointWords
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
    exact ⟨x.1, Finset.mem_univ _, rfl⟩
  · rintro ⟨j, -, rfl⟩
    refine ⟨(e j false).1, List.mem_map.2 ⟨(j, false), (List.mem_insertionSort _).2
      (List.mem_filter.2 ⟨mem_allFeet _, by simp⟩), rfl⟩⟩

/-- The class of the diagram of the chords in `J`, read from the words of the configuration. -/
theorem ofWords_restrict_endpointWords (R : Type*) [CommRing R] (e : Fin m → Bool → Fin k × ℝ)
    (J : Finset (Fin m)) :
    Space.ofWords R (restrict (endpointWords e) (J.map Fin.valEmbedding)) =
      Space.of R (ofEndpoints (subEndpoints e J)) := by
  have hlt : ∀ a ∈ flat (endpointWords (subEndpoints e J)), a < J.card := fun a ha => by
    have ha' := List.mem_toFinset.2 ha
    rw [toFinset_flat_endpointWords, Finset.mem_map] at ha'
    obtain ⟨j, -, rfl⟩ := ha'
    exact j.2
  have h := Space.ofWords_map R (endpointWords (subEndpoints e J))
    (fun a => if h : a < J.card then ((J.orderEmbOfFin rfl ⟨a, h⟩ : Fin m) : ℕ) else a)
    fun a ha b hb hab => by
      rw [dif_pos (hlt a ha), dif_pos (hlt b hb)] at hab
      exact congrArg Fin.val ((J.orderEmbOfFin rfl).injective (Fin.ext hab))
  rw [Space.ofWords_of_isCode R (isCode_endpointWords (subEndpoints e J))] at h
  refine Eq.trans (congrArg _ (funext fun c => ?_)) h
  rw [restrict_endpointWords]
  unfold endpointWords
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp

/-- **The coproduct of the diagram of a configuration of chords** is the sum, over the sets `J` of
chords, of the tensors of the diagram of the chords in `J` and the diagram of the others. -/
theorem comul_ofEndpoints (R : Type*) [CommRing R] (e : Fin m → Bool → Fin k × ℝ) :
    comul R k (Space.of R (ofEndpoints e)) =
      ∑ J : Finset (Fin m), Space.of R (ofEndpoints (subEndpoints e J)) ⊗ₜ[R]
        Space.of R (ofEndpoints (subEndpoints e Jᶜ)) := by
  rw [comul_of, ofEndpoints, OnCircles.comulSum_mk]
  unfold comulWords
  rw [toFinset_flat_endpointWords, ← Finset.powerset_univ]
  refine (Finset.sum_nbij (fun J => J.map Fin.valEmbedding) (fun J _ => ?_) ?_ ?_
    fun J _ => ?_).symm
  · exact Finset.mem_powerset.2 (Finset.map_subset_map.2 (Finset.subset_univ J))
  · exact fun J _ J' _ h => Finset.map_injective _ h
  · intro J hJ
    obtain ⟨J', hJ', rfl⟩ := Finset.subset_map_iff.1 (Finset.mem_powerset.1 (Finset.mem_coe.1 hJ))
    exact ⟨J', by simp, rfl⟩
  · rw [← ofWords_restrict_endpointWords, ← ofWords_restrict_endpointWords,
      ← Finset.map_sdiff, ← Finset.compl_eq_univ_sdiff]

end ChordDiagram
