/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Away.Signed
import Mathlib.Data.Fintype.Sigma

/-!
# Tagged complexes

Gluing a large simplex at a face of a complex keeps that face out of every bistellar move, as a
move has nothing but two small simplices in the star of its face. Tags of different sizes at all
vertices and at all faces through `o` therefore pin down the names of the vertices along a chain
of moves and renamings, and make every move avoid `o`.

* `DefectTQFT.Away.Tagging`: the tags.
* `DefectTQFT.Away.Tagging.moves`: moves of the tagged complex are moves avoiding `o`.
* `DefectTQFT.Away.Tagging.image_eq`: a renaming onto a complex with the same tags fixes them.
-/

open Finset

namespace DefectTQFT.Away

variable {V : Type*} [DecidableEq V]

/-- Simplices `core j ∪ extra j` to be glued to `K`, whose vertices are `S`, at its faces
`core j`: large, of different sizes, two at each vertex and one at least at each face through
`o`. -/
structure Tagging (o : V) (D : ℕ) (K : Set (Finset V)) (S : Finset V) (ι : Type*) where
  /-- The face at which a tag is glued. -/
  core : ι → Finset V
  /-- The other vertices of a tag. -/
  extra : ι → Finset V
  /-- The complex is finite. -/
  isFiniteComplex : Pachner.IsFiniteComplex K
  /-- The vertices of `K` lie in `S`. -/
  subset : ∀ t ∈ K, t ⊆ S
  /-- The apex is a vertex. -/
  apex_mem : {o} ∈ K
  /-- Tags are glued at faces. -/
  core_mem : ∀ j, core j ∈ K
  /-- The other vertices are new. -/
  disjoint_extra : ∀ j, Disjoint (extra j) S
  /-- Different tags have different new vertices. -/
  pairwiseDisjoint : Pairwise fun i j => Disjoint (extra i) (extra j)
  /-- A tag has more new vertices than a move has vertices. -/
  card_lt : ∀ j, D + 1 < (extra j).card
  /-- A tag has more vertices than any simplex of a moved complex. -/
  card_base_lt : ∀ j, S.card + 1 < (extra j).card
  /-- Different tags have different sizes. -/
  card_injective : Function.Injective fun j => (core j ∪ extra j).card
  /-- A vertex is where two tags meet. -/
  separated : ∀ x ∈ S, ∃ i j, (core i ∪ extra i) ∩ (core j ∪ extra j) = {x}
  /-- There is a tag at each face through the apex. -/
  exists_core : ∀ t ∈ K, o ∈ t → ∃ j, t ⊆ core j

namespace Tagging

variable {o : V} {D : ℕ} {K X Y : Set (Finset V)} {S : Finset V} {ι : Type*}
  (T : Tagging o D K S ι)

/-- A tag. -/
def tag (j : ι) : Finset V :=
  T.core j ∪ T.extra j

/-- The complex with the tags glued on. -/
def glued : Set (Finset V) :=
  K ∪ {t | ∃ j, t ⊆ T.tag j}

/-- The faces without new vertices of tags. -/
def trimmed (X : Set (Finset V)) : Set (Finset V) :=
  {t ∈ X | ∀ j, Disjoint t (T.extra j)}

/-- The tags are faces, nothing else contains their new vertices, and every face through `o`
lies in one. -/
structure Keeps (X : Set (Finset V)) : Prop where
  /-- The complex is finite. -/
  isFiniteComplex : Pachner.IsFiniteComplex X
  /-- The tags are faces. -/
  tag_mem : ∀ j, T.tag j ∈ X
  /-- The new vertices occur only in their tags. -/
  subset_tag : ∀ t ∈ X, ∀ j, ¬Disjoint t (T.extra j) → t ⊆ T.tag j
  /-- Faces through the apex lie in tags. -/
  apex_subset : ∀ t ∈ X, o ∈ t → ∃ j, t ⊆ T.tag j

/-- The vertices of a tag outside `S` are its new ones. -/
theorem tag_sdiff (j : ι) : T.tag j \ S = T.extra j := by
  rw [tag, union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 (T.subset _ (T.core_mem j)),
    sdiff_eq_self_of_disjoint (T.disjoint_extra j), empty_union]

/-- A part of a tag without new vertices is a part of its face. -/
theorem subset_core {t : Finset V} {j : ι} (ht : t ⊆ T.tag j)
    (hd : Disjoint t (T.extra j)) : t ⊆ T.core j := fun _ hx =>
  (mem_union.1 (ht hx)).resolve_right (disjoint_left.1 hd hx)

/-- The faces of `K` avoid the new vertices. -/
theorem disjoint_of_mem {t : Finset V} (ht : t ∈ K) (j : ι) : Disjoint t (T.extra j) :=
  ((T.disjoint_extra j).mono_right (T.subset t ht)).symm

/-- The complex with the tags glued on is finite. -/
theorem isFiniteComplex_glued [Finite ι] : Pachner.IsFiniteComplex T.glued where
  empty_mem := Or.inl T.isFiniteComplex.empty_mem
  mem_of_subset hs hts := hs.imp (T.isFiniteComplex.mem_of_subset · hts)
    fun ⟨j, hj⟩ => ⟨j, hts.trans hj⟩
  bounded := by
    have := Fintype.ofFinite ι
    refine ⟨S ∪ univ.biUnion T.tag, ?_⟩
    rintro t (ht | ⟨j, hj⟩)
    · exact (T.subset t ht).trans subset_union_left
    · exact (hj.trans (subset_biUnion_of_mem T.tag (mem_univ j))).trans subset_union_right

/-- The glued complex keeps its tags. -/
theorem keeps_glued [Finite ι] : T.Keeps T.glued where
  isFiniteComplex := T.isFiniteComplex_glued
  tag_mem j := Or.inr ⟨j, subset_rfl⟩
  subset_tag := by
    rintro t (ht | ⟨i, hi⟩) j hj
    · exact absurd (T.disjoint_of_mem ht j) hj
    · obtain rfl | hij := eq_or_ne i j
      · exact hi
      · refine absurd ?_ hj
        rw [disjoint_left]
        intro x hx hxj
        rcases mem_union.1 (hi hx) with hc | he
        · exact disjoint_left.1 (T.disjoint_extra j) hxj (T.subset _ (T.core_mem i) hc)
        · exact disjoint_left.1 (T.pairwiseDisjoint hij) he hxj
  apex_subset := by
    rintro t (ht | hj) hot
    · exact (T.exists_core t ht hot).imp fun _ hj => hj.trans subset_union_left
    · exact hj

/-- Without their new vertices the tags add nothing. -/
theorem trimmed_glued : T.trimmed T.glued = K := by
  ext t
  constructor
  · rintro ⟨ht | ⟨j, hj⟩, hd⟩
    · exact ht
    · exact T.isFiniteComplex.mem_of_subset (T.core_mem j) (T.subset_core hj (hd j))
  · exact fun ht => ⟨Or.inl ht, T.disjoint_of_mem ht⟩

variable {A Q : Finset V} {T}

/-- The face of a move is in no tag. -/
theorem Keeps.not_subset_tag (hX : T.Keeps X) (hadm : Pachner.IsAdmissible (some D) X A Q)
    (j : ι) : ¬A ⊆ T.tag j := by
  intro hs
  obtain ⟨hcard, hempty⟩ := hadm D rfl
  have hw := hempty (T.tag j \ (A ∪ Q))
    (disjoint_sdiff.mono_left subset_union_left) (disjoint_sdiff.mono_left subset_union_right)
    (hX.isFiniteComplex.mem_of_subset (hX.tag_mem j) (union_subset hs sdiff_subset))
  have h₁ := card_le_card (sdiff_eq_empty_iff_subset.1 hw)
  have h₂ : (T.extra j).card ≤ (T.tag j).card := card_le_card subset_union_right
  have h₃ := card_union_le A Q
  have := T.card_lt j
  omega

/-- A face with the face of a move has no new vertex of a tag. -/
theorem Keeps.disjoint_of_union_mem (hX : T.Keeps X)
    (hadm : Pachner.IsAdmissible (some D) X A Q) {t : Finset V} (ht : A ∪ t ∈ X) (j : ι) :
    Disjoint (A ∪ t) (T.extra j) := by
  by_contra hd
  exact hX.not_subset_tag hadm j (subset_union_left.trans (hX.subset_tag _ ht j hd))

/-- A face with the face of a move does not go through the apex. -/
theorem Keeps.apex_notMem_of_union_mem (hX : T.Keeps X)
    (hadm : Pachner.IsAdmissible (some D) X A Q) {t : Finset V} (ht : A ∪ t ∈ X) :
    o ∉ A ∪ t := fun hot =>
  let ⟨j, hj⟩ := hX.apex_subset _ ht hot
  hX.not_subset_tag hadm j (subset_union_left.trans hj)

/-- A vertex of the new simplex of a move is new or makes a face with the old one. -/
theorem eq_singleton_or_union_mem (hAQ : Pachner.IsExchange X A Q) {y : V} (hy : y ∈ Q) :
    Q = {y} ∨ A ∪ {y} ∈ X := by
  by_cases hQ : Q ⊆ {y}
  · exact Or.inl (hQ.antisymm (singleton_subset_iff.2 hy))
  · refine Or.inr (hAQ.union_mem' hQ ?_)
    rw [sdiff_eq_empty_iff_subset.2 (singleton_subset_iff.2 hy), union_empty]
    exact hAQ.mem

/-- The new simplex of a move avoids the new vertices of tags. -/
theorem Keeps.disjoint_right (hX : T.Keeps X) (hAQ : Pachner.IsExchange X A Q)
    (hadm : Pachner.IsAdmissible (some D) X A Q) (j : ι) : Disjoint Q (T.extra j) := by
  rw [Finset.disjoint_left]
  intro y hy hyj
  rcases eq_singleton_or_union_mem hAQ hy with hQ | hm
  · exact hAQ.not_mem (hQ ▸ hX.isFiniteComplex.mem_of_subset (hX.tag_mem j)
      (singleton_subset_iff.2 (mem_union_right _ hyj)))
  · exact Finset.disjoint_left.1 (hX.disjoint_of_union_mem hadm hm j)
      (mem_union_right _ (mem_singleton_self y)) hyj

/-- The new simplex of a move avoids the apex. -/
theorem Keeps.apex_notMem_right (hX : T.Keeps X) (hAQ : Pachner.IsExchange X A Q)
    (hadm : Pachner.IsAdmissible (some D) X A Q) : o ∉ Q := by
  intro ho
  rcases eq_singleton_or_union_mem hAQ ho with hQ | hm
  · obtain ⟨j, hj⟩ := T.exists_core _ T.apex_mem (mem_singleton_self o)
    exact hAQ.not_mem (hQ ▸ hX.isFiniteComplex.mem_of_subset (hX.tag_mem j)
      (hj.trans subset_union_left))
  · exact hX.apex_notMem_of_union_mem hadm hm (mem_union_right _ (mem_singleton_self o))

/-- A move keeps the tags. -/
theorem Keeps.exchange (hX : T.Keeps X) (hAQ : Pachner.IsExchange X A Q)
    (hadm : Pachner.IsAdmissible (some D) X A Q) : T.Keeps (Pachner.exchange X A Q) where
  isFiniteComplex := hX.isFiniteComplex.exchange hAQ.nonempty_left Q
  tag_mem j := ⟨hX.not_subset_tag hadm j, Or.inl (hX.tag_mem j)⟩
  subset_tag := by
    rintro t ⟨-, ht | hm⟩ j hj
    · exact hX.subset_tag t ht j hj
    · refine absurd ?_ hj
      rw [Finset.disjoint_left]
      intro y hy hyj
      by_cases hyQ : y ∈ Q
      · exact Finset.disjoint_left.1 (hX.disjoint_right hAQ hadm j) hyQ hyj
      · exact Finset.disjoint_left.1 (hX.disjoint_of_union_mem hadm hm j)
          (mem_union_right _ (mem_sdiff.2 ⟨hy, hyQ⟩)) hyj
  apex_subset := by
    rintro t ⟨-, ht | hm⟩ hot
    · exact hX.apex_subset t ht hot
    · exact absurd (mem_union_right A (mem_sdiff.2 ⟨hot, hX.apex_notMem_right hAQ hadm⟩))
        (hX.apex_notMem_of_union_mem hadm hm)

/-- A move of a tagged complex is a move avoiding `o` without the tags, and it keeps the faces
of the tagged faces. -/
theorem Keeps.move (hX : T.Keeps X) (hAQ : Pachner.IsExchange X A Q)
    (hadm : Pachner.IsAdmissible (some D) X A Q) :
    KeepingMove o D {t | ∃ j, t ⊆ T.core j} (T.trimmed X)
      (T.trimmed (Pachner.exchange X A Q)) := by
  have hA : A ∈ T.trimmed X := ⟨hAQ.mem, fun j =>
    (hX.disjoint_of_union_mem hadm (t := ∅) (by rw [union_empty]; exact hAQ.mem) j).mono_left
      subset_union_left⟩
  have hQ := hX.disjoint_right hAQ hadm
  have hsplit : ∀ {t : Finset V}, (∀ j, Disjoint (A ∪ t \ Q) (T.extra j)) →
      ∀ j, Disjoint t (T.extra j) := fun {t} h j => by
    refine (disjoint_union_left.2 ⟨(h j).mono_left subset_union_right, hQ j⟩).mono_left ?_
    rw [sdiff_union_self_eq_union]
    exact subset_union_left
  refine ⟨⟨⟨hX.isFiniteComplex.empty_mem, fun _ => Finset.disjoint_empty_left _⟩,
    fun hs hts => ⟨hX.isFiniteComplex.mem_of_subset hs.1 hts, fun j => (hs.2 j).mono_left hts⟩,
    hX.isFiniteComplex.bounded.imp fun _ hU t ht => hU t ht.1⟩, A, Q,
    { nonempty_left := hAQ.nonempty_left
      nonempty_right := hAQ.nonempty_right
      disjoint := hAQ.disjoint
      mem := hA
      not_mem := fun hm => hAQ.not_mem hm.1
      union_mem := fun t ht hQt hm => ⟨hAQ.union_mem t ht hQt hm.1, fun j =>
        disjoint_union_left.2 ⟨hA.2 j, hsplit hm.2 j⟩⟩ },
    fun d hd => ⟨(hadm d hd).1, fun w h₁ h₂ hm => (hadm d hd).2 w h₁ h₂ hm.1⟩,
    fun ho => hX.apex_notMem_of_union_mem hadm (t := ∅) (by rw [union_empty]; exact hAQ.mem)
      (mem_union_left _ ho), hX.apex_notMem_right hAQ hadm, ?_, ?_⟩
  · rintro c ⟨j, hj⟩
    exact ⟨⟨hX.isFiniteComplex.mem_of_subset (hX.tag_mem j) (hj.trans subset_union_left),
        T.disjoint_of_mem (T.isFiniteComplex.mem_of_subset (T.core_mem j) hj)⟩,
      fun hs => hX.not_subset_tag hadm j ((hs.trans hj).trans subset_union_left)⟩
  ext t
  constructor
  · rintro ⟨⟨hAt, hm⟩, hd⟩
    refine ⟨hAt, hm.imp (fun h => ⟨h, hd⟩) fun h => ⟨h, fun j => ?_⟩⟩
    exact disjoint_union_left.2 ⟨hA.2 j, (hd j).mono_left sdiff_subset⟩
  · rintro ⟨hAt, h | h⟩
    · exact ⟨⟨hAt, Or.inl h.1⟩, h.2⟩
    · exact ⟨⟨hAt, Or.inr h.1⟩, hsplit h.2⟩

/-- Moves of the tagged complex are moves avoiding `o` without the tags. -/
theorem Keeps.moves (hX : T.Keeps X)
    (h : Relation.ReflTransGen (fun X Y => Pachner.IsFiniteComplex X ∧ ∃ A Q,
      Pachner.IsExchange X A Q ∧ Pachner.IsAdmissible (some D) X A Q ∧
        Y = Pachner.exchange X A Q) X Y) :
    T.Keeps Y ∧
      KeepingMoves o D {t | ∃ j, t ⊆ T.core j} (T.trimmed X) (T.trimmed Y) := by
  induction h with
  | refl => exact ⟨hX, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨-, A, Q, hAQ, hadm, rfl⟩ := hstep
    exact ⟨ih.1.exchange hAQ hadm, Relation.ReflTransGen.tail ih.2 (ih.1.move hAQ hadm)⟩

/-- A renaming onto a complex whose other simplices are small fixes the tags. -/
theorem Keeps.image_eq (hY : T.Keeps Y) {π : Equiv.Perm V}
    (hmem : ∀ j, T.tag j ∈ Pachner.rename π Y)
    (hsmall : ∀ t ∈ Pachner.rename π Y, t.card ≤ S.card + 1 ∨ ∃ j, t ⊆ T.tag j) (i : ι) :
    (T.tag i).image π = T.tag i := by
  have hcard : ((T.tag i).image π).card = (T.tag i).card :=
    card_image_of_injective _ π.injective
  obtain ⟨k, hk⟩ : ∃ k, (T.tag i).image π ⊆ T.tag k := by
    refine (hsmall _ ⟨_, hY.tag_mem i, rfl⟩).resolve_left fun h => ?_
    change ((T.tag i).image π).card ≤ _ at h
    have h₁ := T.card_base_lt i
    have h₂ : (T.extra i).card ≤ (T.tag i).card := card_le_card subset_union_right
    omega
  obtain ⟨s, hs, hsk⟩ := hmem k
  simp only at hsk
  have his : T.tag i ⊆ s := by
    rw [← image_subset_image_iff π.injective, hsk]
    exact hk
  have hne : ¬Disjoint s (T.extra i) := by
    obtain ⟨y, hy⟩ := card_pos.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) (T.card_lt i))
    exact fun hd => Finset.disjoint_left.1 hd (his (mem_union_right _ hy)) hy
  have e : s = T.tag i := (hY.subset_tag s hs i hne).antisymm his
  subst e
  have hki : k = i := T.card_injective (show (T.tag k).card = (T.tag i).card by rw [← hsk, hcard])
  rw [hsk, hki]

end Tagging

omit [DecidableEq V] in
/-- Finitely many pairwise disjoint sets of given sizes avoiding a finite set. -/
theorem exists_disjoint_family [Infinite V] {ι : Type*} [Finite ι] (S : Finset V) (c : ι → ℕ) :
    ∃ F : ι → Finset V, (∀ j, Disjoint (F j) S) ∧ (Pairwise fun i j => Disjoint (F i) (F j)) ∧
      ∀ j, (F j).card = c j := by
  have := Fintype.ofFinite ι
  have hinf : Infinite {x : V // x ∉ S} := S.finite_toSet.infinite_compl.to_subtype
  classical
  set g : (Σ j, Fin (c j)) ↪ {x : V // x ∉ S} :=
    ((Fintype.equivFin (Σ j, Fin (c j))).toEmbedding.trans Fin.valEmbedding).trans
      (Infinite.natEmbedding _)
  refine ⟨fun j => univ.map ((Function.Embedding.sigmaMk j).trans
    (g.trans (Function.Embedding.subtype _))), fun j => ?_, fun i j hij => ?_, fun j => by simp⟩
  · rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact (g ⟨j, y⟩).2
  · simp only [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    obtain ⟨z, -, hz⟩ := mem_map.1 hx'
    exact hij (congrArg Sigma.fst (g.injective (Subtype.ext hz))).symm

end DefectTQFT.Away
