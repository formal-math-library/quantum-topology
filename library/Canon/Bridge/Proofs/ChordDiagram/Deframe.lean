import Canon.Bridge.Proofs.ChordDiagram.Unframed
import Canon.Other.Proofs.FiniteType.LinkDeframing

/-!
# The two deframings of chord diagrams on circles

A chord made isolated at the place of its first foot and a chord shrunk to a kink at the end of
its circle give the same class modulo the four-term relations, so the section of the projection to
unframed diagrams of this library is the deframing on components of the other.

## Main results

* `ChordDiagram.Space.unframedSection_ofUnframed`
-/

noncomputable section

open Canon.FiniteType (Skeleton ChordWord FramedChordSpace ChordSpace)
open Canon.FiniteType.ChordWord (shrink shrinkTerm selfChords classOf)

namespace ChordDiagram

attribute [local instance 2000] instBEqOfDecidableEq

variable {k d : ℕ} (R : Type*) [CommRing R]

/-- Leaving out the chosen letters undoes making them isolated. -/
theorem filter_notMem_isolateAux (S seen : Finset ℕ) (l : List ℕ) :
    (isolateAux S seen l).filter (· ∉ S) = l.filter (· ∉ S) := by
  induction l generalizing seen with
  | nil => rfl
  | cons x l ih =>
    rw [isolateAux_cons, List.filter_append, ih]
    by_cases hx : x ∈ S <;> by_cases hs : x ∈ seen <;> simp [hx, hs]

/-- A chord with neighbouring feet may be shrunk at the cost of a sign. -/
theorem shrinkTerm_eq_of_adjacent (W : ChordWord (Skeleton.circles k) (Fin d))
    (J : Finset (Fin d)) (h : ∀ a ∈ J, ∃ c u s, W.word c = u ++ [a] ++ [] ++ [a] ++ s) :
    shrinkTerm R d J W.word = (-1 : R) ^ J.card • classOf R d W.word := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [shrinkTerm, Finset.empty_subset, if_true]
    refine congrArg _ (congrArg _ (funext fun c => ?_))
    simp [shrink, Canon.FiniteType.ChordWord.kinks]
  | insert a J ha ih =>
    obtain ⟨c, u, s, hc⟩ := h a (Finset.mem_insert_self a J)
    rw [Canon.FiniteType.ChordDiagram.shrinkTerm_insert hc (by simp) ha,
      ih fun b hb => h b (Finset.mem_insert_of_mem hb), Finset.card_insert_of_notMem ha,
      pow_succ, mul_neg_one, neg_smul]

/-- The class of a word with some chords isolated is the class of the word with these chords
shrunk to kinks. -/
theorem Space.ofWords_isolate_otherWords (v : ChordWord (Skeleton.circles k) (Fin d))
    {J : Finset (Fin d)} (hJ : J ⊆ selfChords v.word) :
    Space.ofWords R (isolate (otherWords v) (J.map Fin.valEmbedding)) =
      Space.ofFramed k d R (classOf R d (shrink J v.word)) := by
  set S := J.map Fin.valEmbedding with hSdef
  have hw := isCode_otherWords v
  have hS : S ⊆ selfLetters (otherWords v) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨c | c, hc⟩ := (Finset.mem_filter.1 (hJ ha)).2
    · refine mem_selfLetters.2 ⟨c, ?_⟩
      rw [otherWords]
      exact (List.count_map_of_injective _ _ Fin.val_injective a).trans hc
    · exact c.elim0
  have hcount : ∀ c a, (isolate (otherWords v) S c).count a = (otherWords v c).count a :=
    count_isolate fun x hx c hc =>
      count_eq_two_of_mem_selfLetters (hw.count_flat_le x) (hS hx) hc
  obtain ⟨u, hu⟩ := exists_words (S := Finset.range d) (f := (Fin.val : Fin d → ℕ))
    (fun a ha => ⟨⟨a, Finset.mem_range.1 ha⟩, rfl⟩) (isolate (otherWords v) S)
    fun a ha => Finset.mem_range.2 ((mem_flat_otherWords v).1 (mem_flat_of_mem_flat_isolate ha))
  have hcu : ∀ c a, (u (Sum.inl c)).count a = (v.word (Sum.inl c)).count a := fun c a => by
    rw [← List.count_map_of_injective _ Fin.val Fin.val_injective a, ← hu c, hcount, otherWords,
      List.count_map_of_injective _ _ Fin.val_injective]
  let W : ChordWord (Skeleton.circles k) (Fin d) :=
    ⟨u, fun a => by
      rw [← v.count_eq_two a, sum_circles, sum_circles]
      exact Finset.sum_congr rfl fun c _ => hcu c a⟩
  have hadj : ∀ a ∈ J, ∃ c u' s', W.word c = u' ++ [a] ++ [] ++ [a] ++ s' := by
    intro a ha
    have hx : (a : ℕ) ∈ S := Finset.mem_map.2 ⟨a, ha, rfl⟩
    obtain ⟨c, hc⟩ := mem_selfLetters.1 (hS hx)
    have hmem : (a : ℕ) ∈ otherWords v c := List.count_pos_iff.1 (by omega)
    obtain ⟨l₁, l₂, hl, h₁⟩ := List.eq_append_cons_of_mem hmem
    have hiso := hu c
    rw [isolate_apply, hl,
      isolateAux_append_cons_of_notMem hx _ _ (Finset.notMem_empty _) h₁] at hiso
    obtain ⟨p, q, hpq, -, hq⟩ := List.map_eq_append_iff.1 hiso.symm
    obtain ⟨x, q', rfl, hx', hq'⟩ := List.map_eq_cons_iff.1 hq
    obtain ⟨y, q'', rfl, hy', -⟩ := List.map_eq_cons_iff.1 hq'
    exact ⟨Sum.inl c, p, q'', by
      rw [show W.word (Sum.inl c) = u (Sum.inl c) from rfl, hpq, Fin.val_injective hx',
        Fin.val_injective hy']
      simp⟩
  have hsh : shrink J W.word = shrink J v.word := by
    funext c
    rcases c with c | c
    swap
    · exact c.elim0
    unfold shrink
    refine congrArg₂ (· ++ ·) ?_ (congrArg _ (congrArg _ ?_))
    · refine List.map_injective_iff.2 Fin.val_injective ?_
      have e : ∀ l : List (Fin d), (l.filter (· ∉ J)).map Fin.val =
          (l.map Fin.val).filter (· ∉ S) := fun l => by
        rw [List.filter_map]
        refine congrArg _ (List.filter_congr fun x _ => ?_)
        simp [S, Fin.val_inj]
      rw [e, e]
      show (List.map Fin.val (u (Sum.inl c))).filter _ = _
      rw [← hu c, isolate_apply, filter_notMem_isolateAux]
      rfl
    · refine Finset.filter_congr fun a _ => ?_
      rw [← List.count_pos_iff, ← List.count_pos_iff]
      exact iff_of_eq (congrArg _ (hcu c a))
  have hJW : J ⊆ selfChords W.word := fun a ha => by
    obtain ⟨c | c, hc⟩ := (Finset.mem_filter.1 (hJ ha)).2
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ a, Sum.inl c, (hcu c a).trans hc⟩
    · exact c.elim0
  have key : classOf R d (shrink J v.word) = classOf R d W.word := by
    have h := shrinkTerm_eq_of_adjacent R W J hadj
    rw [shrinkTerm, if_pos hJW, hsh] at h
    have h2 := congrArg ((-1 : R) ^ J.card • ·) h
    simpa only [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] using h2
  rw [key, Space.ofFramed_classOf k d R (Fintype.card_fin d) W.count_eq_two Fin.val_injective]
  exact congrArg _ (funext hu)

/-- The section of the projection to unframed diagrams is the deframing on components. -/
theorem Space.unframedSection_ofUnframed (x : ChordSpace R (Skeleton.circles k) d) :
    unframedSection R k (Space.ofUnframed k d R x) =
      Space.ofFramed k d R (ChordSpace.deframeOnComponents x) := by
  refine LinearMap.congr_fun (f := unframedSection R k ∘ₗ Space.ofUnframed k d R)
    (g := Space.ofFramed k d R ∘ₗ ChordSpace.deframeOnComponents)
    (ChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Space.ofUnframed_ofDiagram,
    OnCircles.ofOther_mk, unframedSection_of, OnCircles.isolateSum_mk,
    ChordSpace.deframeOnComponents_ofDiagram]
  have hsub : ∀ J : Finset (Fin d),
      J.map Fin.valEmbedding ⊆ selfLetters (otherWords v) ↔ J ⊆ selfChords v.word := by
    intro J
    constructor
    · intro h a ha
      obtain ⟨c, hc⟩ := mem_selfLetters.1 (h (Finset.mem_map.2 ⟨a, ha, rfl⟩))
      refine Finset.mem_filter.2 ⟨Finset.mem_univ a, Sum.inl c, ?_⟩
      rw [← hc, otherWords]
      exact (List.count_map_of_injective _ _ Fin.val_injective a).symm
    · intro h x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨c | c, hc⟩ := (Finset.mem_filter.1 (h ha)).2
      · refine mem_selfLetters.2 ⟨c, ?_⟩
        rw [otherWords]
        exact (List.count_map_of_injective _ _ Fin.val_injective a).trans hc
      · exact c.elim0
  show _ = Space.ofFramed k d R (∑ J : Finset (Fin d), shrinkTerm R d J v.word)
  rw [map_sum]
  simp only [shrinkTerm, apply_ite (Space.ofFramed k d R), map_smul, map_zero]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij (fun J => J.map Fin.valEmbedding) (fun J hJ => ?_)
    (fun J _ J' _ h => Finset.map_injective _ h) (fun S hS => ?_) fun J hJ => ?_
  · exact Finset.mem_powerset.2 ((hsub J).2 (Finset.mem_filter.1 hJ).2)
  · have hS' := Finset.mem_powerset.1 hS
    have hmap : (Finset.univ.filter fun a : Fin d => (a : ℕ) ∈ S).map Fin.valEmbedding = S := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hx => ⟨⟨x, (mem_flat_otherWords v).1
        (mem_flat_of_mem_selfLetters (hS' hx))⟩, hx, rfl⟩⟩
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hsub _).1 (hmap.symm ▸ hS')⟩, hmap⟩
  · rw [Finset.card_map, Space.ofWords_isolate_otherWords R v (Finset.mem_filter.1 hJ).2]

end ChordDiagram

end
