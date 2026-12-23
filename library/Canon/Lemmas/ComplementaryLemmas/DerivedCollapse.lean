/-
Derived neighbourhoods collapse to their subcomplexes.
-/
import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Published2.SimplicialNeighbourhood
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Derived neighbourhoods collapse

Removing a vertex `v` from a finite simplicial complex is a sequence of elementary collapses as
soon as some other vertex `w` spans a simplex with every simplex that contains `v`.  In the
barycentric subdivision of a complex the simplices that meet a full subcomplex, taken in the order
of their dimension, are such vertices.  So the simplicial neighbourhood of a full subcomplex in the
first barycentric subdivision, and that of any subcomplex in the second, collapses to the
subcomplex.

## Main results

* `ComplementaryLemmas.DerivedCollapse.collapses_deletion`: deletion of a dominated vertex.
* `ComplementaryLemmas.DerivedCollapse.collapses_neighbourhood`: the neighbourhood of a full subcomplex
  in the first barycentric subdivision.
* `ComplementaryLemmas.DerivedCollapse.collapses_secondNeighbourhood`: the neighbourhood of any subcomplex
  in the second barycentric subdivision.
-/

open DefectTQFT Published2.SimplicialNeighbourhood

namespace ComplementaryLemmas.DerivedCollapse

variable {V : Type*}

/-- An **elementary collapse** of simplicial complexes: `K` has two simplices more than `L`, the
simplex `t` and its free face `s` of one dimension less. -/
def ElementaryCollapse (K L : PreAbstractSimplicialComplex V) : Prop :=
  ∃ s t : Finset V, s ⊆ t ∧ t.card = s.card + 1 ∧ s ∉ L.faces ∧ t ∉ L.faces ∧
    K.faces = L.faces ∪ {s, t}

/-- A **collapse** of simplicial complexes: a finite sequence of elementary collapses. -/
def Collapses : PreAbstractSimplicialComplex V → PreAbstractSimplicialComplex V → Prop :=
  Relation.ReflTransGen ElementaryCollapse

/-- The complex of the simplices of `K` that do not contain the vertex `v`. -/
def deletion (K : PreAbstractSimplicialComplex V) (v : V) : PreAbstractSimplicialComplex V where
  faces := {s | s ∈ K.faces ∧ v ∉ s}
  isRelLowerSet_faces := fun _ hs => ⟨(K.isRelLowerSet_faces hs.1).1, fun _ hts ht =>
    ⟨(K.isRelLowerSet_faces hs.1).2 hts ht, fun hv => hs.2 (hts hv)⟩⟩

/-- **Deletion of a dominated vertex is a collapse.**  If the vertex `w` spans a simplex of the
finite complex `K` with every simplex that contains the vertex `v`, then `K` collapses to the
complex of the simplices without `v`. -/
theorem collapses_deletion [DecidableEq V] (K : PreAbstractSimplicialComplex V)
    (hK : K.faces.Finite) {v w : V} (hvw : w ≠ v)
    (h : ∀ s ∈ K.faces, v ∈ s → insert w s ∈ K.faces) : Collapses K (deletion K v) := by
  -- remove the pairs `s`, `insert w s` with `v ∈ s` and `w ∉ s`, the largest first
  obtain ⟨n, hn⟩ : ∃ n, {s ∈ K.faces | v ∈ s ∧ w ∉ s}.ncard = n := ⟨_, rfl⟩
  induction n generalizing K with
  | zero =>
    have h0 : {s ∈ K.faces | v ∈ s ∧ w ∉ s} = ∅ :=
      (Set.ncard_eq_zero (hK.subset fun s hs => hs.1)).1 hn
    have : deletion K v = K := by
      ext s
      refine ⟨fun hs => hs.1, fun hs => ⟨hs, fun hv => ?_⟩⟩
      have h1 : s.erase w ∈ {s ∈ K.faces | v ∈ s ∧ w ∉ s} :=
        ⟨(K.isRelLowerSet_faces hs).2 (Finset.erase_subset w s)
          ⟨v, Finset.mem_erase.2 ⟨hvw.symm, hv⟩⟩, Finset.mem_erase.2 ⟨hvw.symm, hv⟩,
          Finset.notMem_erase w s⟩
      rw [h0] at h1
      exact h1
    rw [this]
    exact .refl
  | succ n ih =>
    have hfin : {s ∈ K.faces | v ∈ s ∧ w ∉ s}.Finite := hK.subset fun s hs => hs.1
    have hne : {s ∈ K.faces | v ∈ s ∧ w ∉ s}.Nonempty := by
      rw [← Set.ncard_pos hfin, hn]
      exact n.succ_pos
    obtain ⟨s, ⟨hs, hvs, hws⟩, hmax⟩ := Set.exists_max_image _ Finset.card hfin hne
    -- the only simplices of `K` that contain `s` are `s` and `insert w s`
    have hfree : ∀ t ∈ K.faces, s ⊆ t → t = s ∨ t = insert w s := by
      intro t ht hst
      have h1 := hmax (t.erase w) ⟨(K.isRelLowerSet_faces ht).2 (Finset.erase_subset w t)
        ⟨v, Finset.mem_erase.2 ⟨hvw.symm, hst hvs⟩⟩, Finset.mem_erase.2 ⟨hvw.symm, hst hvs⟩,
          Finset.notMem_erase w t⟩
      have h2 : s = t.erase w := Finset.eq_of_subset_of_card_le
        (fun x hx => Finset.mem_erase.2 ⟨fun e => hws (e ▸ hx), hst hx⟩) h1
      by_cases hw : w ∈ t
      · exact .inr (by rw [h2, Finset.insert_erase hw])
      · exact .inl (by rw [h2, Finset.erase_eq_of_notMem hw])
    let L : PreAbstractSimplicialComplex V :=
      { faces := {t | t ∈ K.faces ∧ ¬ s ⊆ t}
        isRelLowerSet_faces := fun t ht => ⟨(K.isRelLowerSet_faces ht.1).1, fun r hrt hr =>
          ⟨(K.isRelLowerSet_faces ht.1).2 hrt hr, fun hsr => ht.2 (hsr.trans hrt)⟩⟩ }
    have hLK : ElementaryCollapse K L := by
      refine ⟨s, insert w s, Finset.subset_insert w s, Finset.card_insert_of_notMem hws,
        fun hL => hL.2 subset_rfl, fun hL => hL.2 (Finset.subset_insert w s), ?_⟩
      ext t
      constructor
      · intro ht
        by_cases hst : s ⊆ t
        · exact .inr (hfree t ht hst)
        · exact .inl ⟨ht, hst⟩
      · rintro (ht | rfl | rfl)
        · exact ht.1
        · exact hs
        · exact h s hs hvs
    have hd : deletion K v = deletion L v := by
      ext t
      exact ⟨fun ht => ⟨⟨ht.1, fun hst => ht.2 (hst hvs)⟩, ht.2⟩, fun ht => ⟨ht.1.1, ht.2⟩⟩
    rw [hd]
    refine .head hLK (ih L (hK.subset fun t ht => ht.1) ?_ ?_)
    · rintro t ⟨ht, hst⟩ hvt
      refine ⟨h t ht hvt, fun hst' => hst fun x hx => ?_⟩
      exact (Finset.mem_insert.1 (hst' hx)).resolve_left fun e => hws (e ▸ hx)
    · have h1 : {t ∈ L.faces | v ∈ t ∧ w ∉ t} = {t ∈ K.faces | v ∈ t ∧ w ∉ t} \ {s} := by
        ext t
        constructor
        · rintro ⟨⟨ht, hst⟩, hvt, hwt⟩
          exact ⟨⟨ht, hvt, hwt⟩, fun e => hst (e ▸ subset_rfl)⟩
        · rintro ⟨⟨ht, hvt, hwt⟩, hts⟩
          refine ⟨⟨ht, fun hst => ?_⟩, hvt, hwt⟩
          rcases hfree t ht hst with e | e
          · exact hts e
          · exact hwt (e ▸ Finset.mem_insert_self w s)
      have h2 : s ∈ {t ∈ K.faces | v ∈ t ∧ w ∉ t} := ⟨hs, hvs, hws⟩
      rw [h1, Set.ncard_sdiff_singleton_of_mem h2, hn]
      rfl

/-- The complex of the non-empty finite chains of sets of the family `Q`. -/
def chains (Q : Set (Finset V)) : PreAbstractSimplicialComplex (Finset V) where
  faces := {c | c.Nonempty ∧ (∀ s ∈ c, s ∈ Q) ∧ IsChain (· ⊆ ·) (c : Set (Finset V))}
  isRelLowerSet_faces := by
    intro c hc
    exact ⟨hc.1, fun d hdc hd => ⟨hd, fun s hs => hc.2.1 s (hdc hs),
      hc.2.2.mono (Finset.coe_subset.2 hdc)⟩⟩

/-- A finite family of sets has finitely many chains. -/
theorem finite_chains {Q : Set (Finset V)} (hQ : Q.Finite) : (chains Q).faces.Finite :=
  (hQ.finite_subsets.preimage Finset.coe_injective.injOn).subset fun _ hc => hc.2.1

/-- A subcomplex `L` of `K` is **full** when it contains every simplex of `K` whose vertices all
lie in `L`. -/
def IsFull (K L : PreAbstractSimplicialComplex V) : Prop :=
  ∀ s ∈ K.faces, (∀ v ∈ s, {v} ∈ L.faces) → s ∈ L.faces

/-- The barycentric subdivision of a subcomplex is a full subcomplex of the barycentric
subdivision. -/
theorem isFull_barycentricSubdivision (K L : PreAbstractSimplicialComplex V) :
    IsFull (barycentricSubdivision K) (barycentricSubdivision L) :=
  fun _ hc h => ⟨hc.1, fun s hs => (h s hs).2.1 s (Finset.mem_singleton_self s), hc.2.2⟩

/-- The simplices of the neighbourhood of a full subcomplex in the first barycentric subdivision
are the chains of simplices that meet the subcomplex. -/
theorem neighbourhood_eq_chains [DecidableEq V] {K L : PreAbstractSimplicialComplex V}
    (hLK : L ≤ K) : neighbourhood (barycentricSubdivision K) (barycentricSubdivision L) =
      chains {s ∈ K.faces | ∃ v ∈ s, {v} ∈ L.faces} := by
  ext c
  constructor
  · rintro ⟨hc, d, hd, hcd, t, htd, ht⟩
    have ht : t ∈ L.faces := ht.2.1 t (Finset.mem_singleton_self t)
    refine ⟨hc, fun s hs => ⟨hd.2.1 s (hcd hs), ?_⟩, hd.2.2.mono (Finset.coe_subset.2 hcd)⟩
    rcases hd.2.2.total (hcd hs) htd with h | h
    · obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (hd.2.1 s (hcd hs))).1
      exact ⟨v, hv, (L.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.2 (h hv))
        (Finset.singleton_nonempty v)⟩
    · obtain ⟨v, hv⟩ := (L.isRelLowerSet_faces ht).1
      exact ⟨v, h hv, (L.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.2 hv)
        (Finset.singleton_nonempty v)⟩
  · rintro ⟨hc, h, hch⟩
    -- add a vertex of the least simplex of the chain
    obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image c Finset.card hc
    obtain ⟨v, hv, hvL⟩ := (h s hs).2
    have hle : ∀ t ∈ c, {v} ⊆ t := fun t ht => by
      rcases hch.total hs ht with h1 | h1
      · exact Finset.singleton_subset_iff.2 (h1 hv)
      · rw [Finset.eq_of_subset_of_card_le h1 (hmin t ht)]
        exact Finset.singleton_subset_iff.2 hv
    refine ⟨hc, insert {v} c, ⟨Finset.insert_nonempty _ _, ?_, ?_⟩, Finset.subset_insert _ _, {v},
      Finset.mem_insert_self _ _, Finset.singleton_nonempty _, fun t ht => ?_, by simp⟩
    · intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hLK hvL
      · exact (h t ht).1
    · rw [Finset.coe_insert]
      exact hch.insert fun t ht _ => .inl (hle t ht)
    · rwa [Finset.mem_singleton.1 ht]

/-- **The neighbourhood of a full subcomplex in the first barycentric subdivision collapses to the
subdivided subcomplex.** -/
theorem collapses_neighbourhood {K L : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    (hLK : L ≤ K) (hL : IsFull K L) :
    Collapses (neighbourhood (barycentricSubdivision K) (barycentricSubdivision L))
      (barycentricSubdivision L) := by
  classical
  rw [neighbourhood_eq_chains hLK]
  -- remove the simplices outside `L` from the family, the smallest first
  suffices h : ∀ U : Finset (Finset V),
      (∀ s ∈ U, s ∈ K.faces ∧ s ∉ L.faces ∧ ∃ v ∈ s, {v} ∈ L.faces) →
        Collapses (chains (L.faces ∪ U)) (chains L.faces) by
    have hfin : {s ∈ K.faces | s ∉ L.faces ∧ ∃ v ∈ s, {v} ∈ L.faces}.Finite :=
      hK.subset fun s hs => hs.1
    have h1 := h hfin.toFinset fun s hs => hfin.mem_toFinset.1 hs
    have h2 : L.faces ∪ (hfin.toFinset : Set (Finset V)) =
        {s ∈ K.faces | ∃ v ∈ s, {v} ∈ L.faces} := by
      rw [hfin.coe_toFinset]
      ext s
      constructor
      · rintro (hs | hs)
        · obtain ⟨v, hv⟩ := (L.isRelLowerSet_faces hs).1
          exact ⟨hLK hs, v, hv, (L.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hv)
            (Finset.singleton_nonempty v)⟩
        · exact ⟨hs.1, hs.2.2⟩
      · intro hs
        by_cases hsL : s ∈ L.faces
        · exact .inl hsL
        · exact .inr ⟨hs.1, hsL, hs.2⟩
    rwa [h2] at h1
  intro U
  induction hn : U.card generalizing U with
  | zero =>
    intro _
    rw [Finset.card_eq_zero.1 hn, Finset.coe_empty, Set.union_empty]
    exact .refl
  | succ n ih =>
    intro hU
    obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image U Finset.card
      (Finset.card_pos.1 (hn ▸ n.succ_pos))
    obtain ⟨hsK, hsL, v, hv, hvL⟩ := hU s hs
    -- the simplex is dominated by its intersection with `L`
    set r := s.filter fun v => {v} ∈ L.faces with hr
    have hrs : r ⊆ s := Finset.filter_subset _ _
    have hrL : r ∈ L.faces := hL r ((K.isRelLowerSet_faces hsK).2 hrs
      ⟨v, Finset.mem_filter.2 ⟨hv, hvL⟩⟩) fun x hx => (Finset.mem_filter.1 hx).2
    have hfin : (L.faces ∪ (U : Set (Finset V))).Finite :=
      (hK.subset hLK).union U.finite_toSet
    have h1 := collapses_deletion (chains (L.faces ∪ U)) (finite_chains hfin) (v := s) (w := r)
      (fun e => hsL (e ▸ hrL)) (by
        rintro c ⟨hc, hcQ, hch⟩ hsc
        refine ⟨Finset.insert_nonempty _ _, fun t ht => ?_, ?_⟩
        · rcases Finset.mem_insert.1 ht with rfl | ht
          · exact .inl hrL
          · exact hcQ t ht
        · rw [Finset.coe_insert]
          refine hch.insert fun t ht _ => ?_
          rcases hch.total hsc ht with h | h
          · exact .inl (hrs.trans h)
          · rcases hcQ t ht with htL | htU
            · refine .inr fun x hx => Finset.mem_filter.2 ⟨h hx, ?_⟩
              exact (L.isRelLowerSet_faces htL).2 (Finset.singleton_subset_iff.2 hx)
                (Finset.singleton_nonempty x)
            · rw [Finset.eq_of_subset_of_card_le h (hmin t htU)]
              exact .inl hrs)
    have h2 : deletion (chains (L.faces ∪ U)) s = chains (L.faces ∪ (U.erase s : Finset _)) := by
      ext c
      constructor
      · rintro ⟨⟨hc, hcQ, hch⟩, hsc⟩
        exact ⟨hc, fun t ht => (hcQ t ht).imp_right fun h =>
          Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => hsc (e ▸ ht), h⟩), hch⟩
      · rintro ⟨hc, hcQ, hch⟩
        refine ⟨⟨hc, fun t ht => (hcQ t ht).imp_right fun h => Finset.mem_of_mem_erase h, hch⟩,
          fun hsc => ?_⟩
        rcases hcQ s hsc with h | h
        · exact hsL h
        · exact Finset.notMem_erase s U h
    rw [h2] at h1
    exact h1.trans (ih (U.erase s) (by rw [Finset.card_erase_of_mem hs, hn]; rfl)
      fun t ht => hU t (Finset.mem_of_mem_erase ht))

/-- **The neighbourhood of any subcomplex in the second barycentric subdivision collapses to the
subdivided subcomplex.** -/
theorem collapses_secondNeighbourhood {K L : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    (hLK : L ≤ K) :
    Collapses (neighbourhood (barycentricSubdivision (barycentricSubdivision K))
      (barycentricSubdivision (barycentricSubdivision L)))
        (barycentricSubdivision (barycentricSubdivision L)) :=
  collapses_neighbourhood (finite_chains hK)
    (fun _ hc => ⟨hc.1, fun s hs => hLK (hc.2.1 s hs), hc.2.2⟩)
    (isFull_barycentricSubdivision K L)

end ComplementaryLemmas.DerivedCollapse
