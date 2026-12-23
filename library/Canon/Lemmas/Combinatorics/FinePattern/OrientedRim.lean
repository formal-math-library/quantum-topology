/-
The rim of an oriented combinatorial surface runs one way.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Orientation
import Canon.Lemmas.Combinatorics.FinePattern.RimCycles

/-!
# The boundary of an oriented surface

An orientation of the triangles of a complex is coherent when two triangles on one edge pass it
in opposite directions.  On a surface the edges at a vertex then follow each other, so of the two
edges of the rim at a vertex one leaves it and one enters it, and the rim has a successor along
which every edge is followed by a positive triangle.

## Main results

* `FinePattern.existsUnique_rim_out`: one positive edge of the rim leaves each rim vertex.
* `FinePattern.exists_orientedBoundary`: the rim as a positively directed boundary.
-/

open Set

namespace FinePattern

variable {ι : Type*} [DecidableEq ι] [Finite ι] {K : Set (Finset ι)} {P : ι → ι → ι → Prop}
  (hP : IsOrientation K P) (hco : ∀ a b c d, P a b c → P a b d → c = d)

omit [Finite ι] in
include hP in
/-- A positive triple has its third vertex among the triangles on its first edge. -/
theorem IsOrientation.mem_trianglesAt {a b c : ι} (h : P a b c) : c ∈ trianglesAt K a b := by
  obtain ⟨-, hac, hbc, hK⟩ := hP.mem h
  exact ⟨hac.symm, hbc.symm, hK⟩

include hP hco in
/-- **One edge of the rim leaves each vertex of it in the positive direction**, and one enters. -/
theorem existsUnique_rim_out (hc : IsClosedComplex K) (hcy : (rimGraph K).IsCycles)
    (hedge : ∀ a c, a ≠ c → ({a, c} : Finset ι) ∈ K →
      1 ≤ (trianglesAt K a c).ncard ∧ (trianglesAt K a c).ncard ≤ 2) {a : ι}
    (ha : ((rimGraph K).neighborSet a).Nonempty) :
    (∃! x, (rimGraph K).Adj a x ∧ ∃ c, P a x c) ∧ ∃! x, (rimGraph K).Adj a x ∧ ∃ c, P x a c := by
  set O : Set ι := {x | ∃ c, P a x c}
  set I : Set ι := {x | ∃ c, P x a c}
  have hcard : O.ncard = I.ncard := by
    refine Set.ncard_congr (fun x hx => hx.choose) (fun x hx => ?_) (fun x y hx hy e => ?_)
      fun y ⟨x, hx⟩ => ?_
    · exact ⟨x, hP.rotate (hP.rotate hx.choose_spec)⟩
    · exact hco _ _ _ _ (hP.rotate (hP.rotate hx.choose_spec))
        (e ▸ hP.rotate (hP.rotate hy.choose_spec))
    · exact ⟨x, ⟨y, hP.rotate hx⟩,
        hco _ _ _ _ (Exists.choose_spec (⟨y, hP.rotate hx⟩ : ∃ c, P a x c)) (hP.rotate hx)⟩
  have hnbr : ∀ {x}, x ∈ O ∪ I → a ≠ x ∧ ({a, x} : Finset ι) ∈ K := by
    intro x hx
    obtain ⟨y, z, w, h, hsub⟩ : ∃ y z w, P y z w ∧ ({a, x} : Finset ι) ⊆ {y, z, w} := by
      rcases hx with ⟨c, h⟩ | ⟨c, h⟩ <;>
        exact ⟨_, _, _, h, by simp [Finset.insert_subset_iff]⟩
    have hne : a ≠ x := by
      rcases hx with ⟨c, h⟩ | ⟨c, h⟩
      · exact (hP.mem h).1
      · exact (hP.mem h).1.symm
    obtain ⟨h₁, h₂, h₃, hK⟩ := hP.mem h
    exact ⟨hne, hc _ hK (by rw [Finset.card_insert_of_notMem (by simp [h₁, h₂]),
      Finset.card_pair h₃]) _ hsub (Finset.card_pair hne)⟩
  have hrim : ∀ {x}, (rimGraph K).Adj a x → (x ∈ O ↔ x ∉ I) := by
    rintro x ⟨hne, hK, h1⟩
    obtain ⟨d, hd⟩ := Set.ncard_eq_one.1 h1
    have hdm : d ∈ trianglesAt K a x := hd ▸ rfl
    have hno : ¬ (x ∈ O ∧ x ∈ I) := fun ⟨⟨c, h⟩, c', h'⟩ => by
      have e₁ : c = d := by simpa [hd] using hP.mem_trianglesAt h
      have h'' := hP.mem_trianglesAt h'
      rw [trianglesAt, Set.mem_ofPred_eq, Finset.insert_comm] at h''
      have hmem : c' ∈ trianglesAt K a x := ⟨h''.2.1, h''.1, h''.2.2⟩
      rw [hd] at hmem
      have e₂ : c' = d := hmem
      exact hP.not_swap h (e₁ ▸ e₂ ▸ h')
    refine ⟨fun h h' => hno ⟨h, h'⟩, fun h => ?_⟩
    rcases hP.total hne hdm.1.symm hdm.2.1.symm hdm.2.2 with h' | h'
    · exact ⟨d, h'⟩
    · exact absurd ⟨d, h'⟩ h
  have hother : ∀ {x}, x ∈ O ∪ I → ¬ (rimGraph K).Adj a x → x ∈ O ∧ x ∈ I := by
    intro x hx hno
    obtain ⟨hne, hK⟩ := hnbr hx
    obtain ⟨d, d', hdd, hd⟩ := Set.ncard_eq_two.1 (show (trianglesAt K a x).ncard = 2 by
      have h12 := hedge a x hne hK
      have : (trianglesAt K a x).ncard ≠ 1 := fun h => hno ⟨hne, hK, h⟩
      omega)
    have hdm : d ∈ trianglesAt K a x := hd ▸ Set.mem_insert d _
    have hdm' : d' ∈ trianglesAt K a x := hd ▸ Set.mem_insert_of_mem d rfl
    rcases hP.total hne hdm.1.symm hdm.2.1.symm hdm.2.2 with h | h <;>
      rcases hP.total hne hdm'.1.symm hdm'.2.1.symm hdm'.2.2 with h' | h'
    · exact absurd (hco _ _ _ _ h h') hdd
    · exact ⟨⟨d, h⟩, d', h'⟩
    · exact ⟨⟨d', h'⟩, d, h⟩
    · exact absurd (hco _ _ _ _ h h') hdd
  obtain ⟨v, w, hvw, hN⟩ := Set.ncard_eq_two.1 (hcy ha)
  have hadj : ∀ x, (rimGraph K).Adj a x ↔ x = v ∨ x = w := fun x => by
    rw [← SimpleGraph.mem_neighborSet, hN]
    simp
  have hunion : (O \ I) ∪ (I \ O) = {v, w} := Set.ext fun x => by
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h => (hadj x).1 (by_contra fun hno => ?_), fun h => ?_⟩
    · rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact h' (hother (.inl h) hno).2
      · exact h' (hother (.inr h) hno).1
    · by_cases hxO : x ∈ O
      · exact .inl ⟨hxO, (hrim ((hadj x).2 h)).1 hxO⟩
      · exact .inr ⟨by_contra fun hI => hxO ((hrim ((hadj x).2 h)).2 hI), hxO⟩
  have hsum : (O \ I).ncard + (I \ O).ncard = 2 := by
    rw [← Set.ncard_union_eq (disjoint_sdiff_sdiff), hunion, Set.ncard_pair hvw]
  have heq := (Set.ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff (Set.toFinite O)
    (Set.toFinite I)).1 hcard
  constructor
  · obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 (show (O \ I).ncard = 1 by omega)
    have hxO : x ∈ O \ I := hx ▸ rfl
    refine ⟨x, ⟨(hadj x).2 (hunion.subset (Or.inl hxO)), hxO.1⟩,
      fun y ⟨hy, hyO⟩ => ?_⟩
    have : y ∈ O \ I := ⟨hyO, (hrim hy).1 hyO⟩
    simpa [hx] using this
  · obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 (show (I \ O).ncard = 1 by omega)
    have hxI : x ∈ I \ O := hx ▸ rfl
    refine ⟨x, ⟨(hadj x).2 (hunion.subset (Or.inr hxI)), hxI.1⟩,
      fun y ⟨hy, hyI⟩ => ?_⟩
    have : y ∈ I \ O := ⟨hyI, fun h => (hrim hy).1 h hyI⟩
    simpa [hx] using this

include hP hco in
/-- **The rim of an oriented surface is a boundary followed by positive triangles.** -/
theorem exists_orientedBoundary (hc : IsClosedComplex K) (hcy : (rimGraph K).IsCycles)
    (hedge : ∀ a c, a ≠ c → ({a, c} : Finset ι) ∈ K →
      1 ≤ (trianglesAt K a c).ncard ∧ (trianglesAt K a c).ncard ≤ 2) :
    ∃ next : Equiv.Perm {a // ((rimGraph K).neighborSet a).Nonempty},
      IsBoundary K Subtype.val next ∧
      (∀ a c, (rimGraph K).Adj a c ↔
        ∃ x : {a // ((rimGraph K).neighborSet a).Nonempty},
          ({a, c} : Finset ι) = {x.1, (next x).1}) ∧
      ∀ x, ∃ c, P x.1 (next x).1 c := by
  have hu := fun x : {a // ((rimGraph K).neighborSet a).Nonempty} =>
    existsUnique_rim_out hP hco hc hcy hedge x.2
  choose f hf hfu using fun x => (hu x).1
  let s : {a // ((rimGraph K).neighborSet a).Nonempty} →
      {a // ((rimGraph K).neighborSet a).Nonempty} := fun x => ⟨f x, x.1, (hf x).1.symm⟩
  have hinj : Function.Injective s := fun x y e => by
    have e' : f x = f y := congrArg Subtype.val e
    refine Subtype.ext ((hu ⟨f x, x.1, (hf x).1.symm⟩).2.unique ⟨(hf x).1.symm, (hf x).2⟩ ?_)
    show (rimGraph K).Adj (f x) y.1 ∧ ∃ c, P y.1 (f x) c
    rw [e']
    exact ⟨(hf y).1.symm, (hf y).2⟩
  let next := Equiv.ofBijective s (Finite.injective_iff_bijective.1 hinj)
  have hadj : ∀ x, (rimGraph K).Adj x.1 (next x).1 := fun x => (hf x).1
  have hnext : ∀ x, (next x).1 = f x := fun _ => rfl
  refine ⟨next, ⟨Subtype.val_injective, fun x h => (hadj x).ne (congrArg Subtype.val h).symm,
    fun x h => ?_, fun x => (hadj x).2.1⟩, fun a c => ⟨fun h => ?_, ?_⟩, fun x => (hf x).2⟩
  · obtain ⟨⟨hne, -, h1⟩, c, hx⟩ := hf x
    obtain ⟨c', hx'⟩ := (hf (next x)).2
    rw [← hnext, h] at hx'
    obtain ⟨d, hd⟩ := Set.ncard_eq_one.1 h1
    have e₁ : c = d := by simpa [hd] using hP.mem_trianglesAt hx
    obtain ⟨h₁, h₂, h₃⟩ := hP.mem_trianglesAt hx'
    have hmem : c' ∈ trianglesAt K x.1 (f x) :=
      ⟨h₂, h₁, by rw [Finset.insert_comm]; exact h₃⟩
    rw [hd] at hmem
    have e₂ : c' = d := hmem
    exact hP.not_swap hx (e₁ ▸ e₂ ▸ hx')
  · obtain ⟨-, hK, h1⟩ := id h
    obtain ⟨d, hd⟩ := Set.ncard_eq_one.1 h1
    have hdm : d ∈ trianglesAt K a c := hd ▸ rfl
    rcases hP.total h.ne hdm.1.symm hdm.2.1.symm hdm.2.2 with h' | h'
    · refine ⟨⟨a, c, h⟩, ?_⟩
      rw [hnext, ← hfu ⟨a, c, h⟩ c ⟨h, d, h'⟩]
    · refine ⟨⟨c, a, h.symm⟩, ?_⟩
      rw [hnext, ← hfu ⟨c, a, h.symm⟩ a ⟨h.symm, d, h'⟩, Finset.pair_comm]
  · rintro ⟨x, e⟩
    have h' : s(a, c) = s(x.1, (next x).1) := Sym2.ext fun i => by
      simpa using congrArg (i ∈ ·) e
    exact ((rimGraph K).adj_congr_of_sym2 h').2 (hadj x)

end FinePattern
