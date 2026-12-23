/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Away.Exchange
import Mathlib.Data.Finset.Option
import Mathlib.Logic.Equiv.Option

/-!
# Relative moves from relative stellar equivalence

A complex with a set `P` of boundary vertices is completed by a cone, with apex the added point
`none`, on its faces inside `P`. Exchanges and renamings that leave `P` alone become steps away
from the apex, and moves away from the apex are bistellar moves that keep a given boundary.

* `DefectTQFT.Away.coned`: the completion; `DefectTQFT.Away.base`: the faces off the apex.
* `DefectTQFT.Away.exchange_coned`, `DefectTQFT.Away.rename_coned`: exchanges and renamings
  completed.
* `DefectTQFT.Away.BoundedMove`: a move keeping a boundary.
* `DefectTQFT.Away.reflTransGen_boundedMove`: relative Pachner moves from relative exchanges.
-/

open Finset Function

namespace DefectTQFT.Away

variable {V : Type*} [DecidableEq V] {P : Set V} {D : ℕ} {K L : Set (Finset V)}

/-- The complex with a cone, of apex `none`, on its faces inside `P`. -/
def coned (P : Set V) (K : Set (Finset V)) : Set (Finset (Option V)) :=
  {s | eraseNone s ∈ K ∧ (none ∈ s → (eraseNone s : Set V) ⊆ P)}

/-- The faces off the apex, read on the original vertices. -/
def base (X : Set (Finset (Option V))) : Set (Finset V) :=
  {t | t.image some ∈ X}

omit [DecidableEq V] in
/-- Membership in the completion. -/
theorem mem_coned {s : Finset (Option V)} :
    s ∈ coned P K ↔ eraseNone s ∈ K ∧ (none ∈ s → (eraseNone s : Set V) ⊆ P) :=
  Iff.rfl

/-- The original faces in the completion. -/
theorem image_some_mem_coned {t : Finset V} : t.image some ∈ coned P K ↔ t ∈ K := by
  simp [mem_coned, eraseNone_image_some]

/-- The completion off the apex is the complex. -/
theorem base_coned : base (coned P K) = K :=
  Set.ext fun _ => image_some_mem_coned

/-- The faces through the apex are the cones on the faces inside `P`. -/
theorem insert_none_mem_coned {t : Finset V} :
    insert none (t.image some) ∈ coned P K ↔ t ∈ K ∧ (t : Set V) ⊆ P := by
  have : eraseNone (insert none (t.image some)) = t := by
    ext x
    simp
  simp [mem_coned, this]

omit [DecidableEq V] in
/-- The completion of a finite complex is finite. -/
theorem isFiniteComplex_coned (hK : Pachner.IsFiniteComplex K) :
    Pachner.IsFiniteComplex (coned P K) where
  empty_mem := ⟨by simpa using hK.empty_mem, by simp⟩
  mem_of_subset {s t} hs hts := by
    have hsub : eraseNone t ⊆ eraseNone s := fun x hx =>
      mem_eraseNone.2 (hts (mem_eraseNone.1 hx))
    exact ⟨hK.mem_of_subset hs.1 hsub, fun h => (coe_subset.2 hsub).trans (hs.2 (hts h))⟩
  bounded := by
    obtain ⟨U, hU⟩ := hK.bounded
    exact ⟨insertNone U, fun s hs x hx => by
      cases x with
      | none => exact none_mem_insertNone
      | some y => exact some_mem_insertNone.2 (hU _ hs.1 (mem_eraseNone.2 hx))⟩

/-- An exchange that avoids the faces inside `P` is one away from the apex. -/
theorem exchange_coned (hK : Pachner.IsFiniteComplex K) {A Q : Finset V}
    (h : Pachner.IsExchange K A Q) (hA : ¬(A : Set V) ⊆ P) (hQ : ¬(Q : Set V) ⊆ P) :
    Pachner.IsExchange (coned P K) (A.image some) (Q.image some) ∧
      insert none (A.image some) ∉ coned P K ∧ none ∉ Q.image (some : V → Option V) ∧
      coned P (Pachner.exchange K A Q) =
        Pachner.exchange (coned P K) (A.image some) (Q.image some) := by
  have hinj : Injective (some : V → Option V) := Option.some_injective V
  have hsub : ∀ {B : Finset V} {s : Finset (Option V)}, B.image some ⊆ s ↔ B ⊆ eraseNone s :=
    fun {B s} => by
      refine ⟨fun hs x hx => mem_eraseNone.2 (hs (mem_image_of_mem _ hx)), fun hs x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact mem_eraseNone.1 (hs hy)
  have herase : ∀ {B : Finset V} {s : Finset (Option V)},
      eraseNone (B.image some ∪ s \ Q.image some) = B ∪ eraseNone s \ Q := fun {B s} => by
    ext x
    simp
  have hnone : ∀ {B : Finset V} {s : Finset (Option V)},
      none ∈ B.image some ∪ s \ Q.image some ↔ none ∈ s := fun {B s} => by simp
  refine ⟨?_, fun hm => hA ?_, by simp, ?_⟩
  · exact
    { nonempty_left := h.nonempty_left.image _
      nonempty_right := h.nonempty_right.image _
      disjoint := (disjoint_image hinj).2 h.disjoint
      mem := image_some_mem_coned.2 h.mem
      not_mem := fun hm => h.not_mem (image_some_mem_coned.1 hm)
      union_mem := fun s _ hQs hm => by
        obtain ⟨hm, hcone⟩ := hm
        rw [herase] at hm hcone
        rw [hnone] at hcone
        refine ⟨?_, fun hn => absurd (fun x hx => hcone ?_ (mem_union_left _ hx)) hA⟩
        · rw [eraseNone_union, eraseNone_image_some]
          exact h.union_mem' (fun hs => hQs (hsub.2 hs)) hm
        · simpa using hn }
  · have := hm.2 (mem_insert_self _ _)
    exact fun x hx => this (by simpa using hx)
  · ext s
    rw [Pachner.mem_exchange, mem_coned, mem_coned, mem_coned, Pachner.mem_exchange, hsub,
      herase, hnone]
    by_cases hs : none ∈ s
    · simp only [hs, true_imp_iff]
      constructor
      · rintro ⟨⟨hAs, hm⟩, hsP⟩
        refine ⟨hAs, Or.inl ⟨hm.elim id fun hm => ?_, hsP⟩⟩
        exact hK.mem_of_subset
          (h.union_mem' (fun hs => hQ ((coe_subset.2 hs).trans hsP)) hm) subset_union_right
      · rintro ⟨hAs, ⟨hm, hsP⟩ | ⟨-, hsP⟩⟩
        · exact ⟨⟨hAs, Or.inl hm⟩, hsP⟩
        · exact absurd (fun x hx => hsP (mem_union_left _ hx)) hA
    · simp [hs]

/-- An exchange that avoids the faces inside `P` is a step away from the apex. -/
theorem innerStep_coned_exchange (hK : Pachner.IsFiniteComplex K) {A Q : Finset V}
    (h : Pachner.IsExchange K A Q) (hA : ¬(A : Set V) ⊆ P) (hQ : ¬(Q : Set V) ⊆ P) :
    InnerStep none (coned P K) (coned P (Pachner.exchange K A Q)) :=
  Or.inl ⟨_, _, exchange_coned hK h hA hQ⟩

/-- A renaming that fixes `P` is one away from the apex. -/
theorem rename_coned (π : Equiv.Perm V) (hπ : ∀ x ∈ P, π x = x) :
    Equiv.optionCongr π none = none ∧
      (∀ x, {none, x} ∈ coned P K → Equiv.optionCongr π x = x) ∧
      coned P (Pachner.rename π K) = Pachner.rename (Equiv.optionCongr π) (coned P K) := by
  refine ⟨rfl, fun x hx => ?_, ?_⟩
  · cases x with
    | none => rfl
    | some y =>
      have hy : y ∈ P := hx.2 (mem_insert_self _ _) (by simp)
      simp [hπ y hy]
  · ext s
    obtain ⟨s, rfl⟩ : ∃ u : Finset (Option V), u.image (Equiv.optionCongr π) = s :=
      ⟨s.image (Equiv.optionCongr π).symm,
        by rw [image_image, Equiv.self_comp_symm, image_id]⟩
    have e : eraseNone (s.image (Equiv.optionCongr π)) = (eraseNone s).image π := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, hyx⟩ := mem_image.1 (mem_eraseNone.1 hx)
        cases y with
        | none => simp at hyx
        | some z => exact mem_image.2 ⟨z, mem_eraseNone.2 hy, by simpa using hyx⟩
      · intro hx
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
        exact mem_eraseNone.2 (mem_image.2 ⟨some z, mem_eraseNone.1 hz, by simp⟩)
    have en : none ∈ s.image (Equiv.optionCongr π) ↔ none ∈ s := by
      simp [mem_image]
    rw [mem_coned, Pachner.rename, Pachner.rename,
      (image_injective (Equiv.optionCongr π).injective).mem_set_image, mem_coned, e, en,
      (image_injective π.injective).mem_set_image]
    refine and_congr_right fun _ => imp_congr_right fun _ => ?_
    constructor
    · intro h x hx
      have hπx := h (mem_image_of_mem π hx)
      exact π.injective (hπ _ hπx) ▸ hπx
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact (hπ y (h hy)).symm ▸ h hy

/-- A renaming that fixes `P` is a step away from the apex. -/
theorem innerStep_coned_rename (π : Equiv.Perm V) (hπ : ∀ x ∈ P, π x = x) :
    InnerStep none (coned P K) (coned P (Pachner.rename π K)) :=
  Or.inr ⟨_, rename_coned π hπ⟩

/-- A bistellar move on `D + 1` vertices that keeps the boundary `B`: neither of its two faces
is in `B`, and `B` lies in the complex. -/
def BoundedMove (B : Set (Finset V)) (D : ℕ) (K L : Set (Finset V)) : Prop :=
  Pachner.IsFiniteComplex K ∧ B ⊆ K ∧ B ⊆ L ∧ ∃ A Q, Pachner.IsExchange K A Q ∧
    Pachner.IsAdmissible (some D) K A Q ∧ A ∉ B ∧ Q ∉ B ∧ L = Pachner.exchange K A Q

/-- The faces off the apex of a finite complex form one. -/
theorem isFiniteComplex_base {X : Set (Finset (Option V))} (hX : Pachner.IsFiniteComplex X) :
    Pachner.IsFiniteComplex (base X) := by
  refine ⟨hX.empty_mem, fun hs hts => hX.mem_of_subset hs (image_subset_image hts), ?_⟩
  obtain ⟨U, hU⟩ := hX.bounded
  exact ⟨eraseNone U, fun t ht x hx => mem_eraseNone.2 (hU _ ht (mem_image_of_mem _ hx))⟩

/-- The two faces of a move away from the apex give a move off the apex that keeps the
boundary. -/
theorem exists_base_exchange {X : Set (Finset (Option V))} (hX : Pachner.IsFiniteComplex X)
    {A Q : Finset (Option V)} (hAQ : Pachner.IsExchange X A Q)
    (hadm : Pachner.IsAdmissible (some D) X A Q) (hA : none ∉ A) (hQ : none ∉ Q)
    {B : Set (Finset V)} (hB : ∀ t : Finset V, t ∈ B ↔ insert none (t.image some) ∈ X) :
    ∃ A₀ Q₀ : Finset V, A₀.image some = A ∧ Q₀.image some = Q ∧
      Pachner.IsExchange (base X) A₀ Q₀ ∧ Pachner.IsAdmissible (some D) (base X) A₀ Q₀ ∧
      A₀ ∉ B ∧ Q₀ ∉ B ∧
      base (Pachner.exchange X A Q) = Pachner.exchange (base X) A₀ Q₀ := by
  have hinj : Injective (some : V → Option V) := Option.some_injective V
  have hlift : ∀ {B : Finset (Option V)}, none ∉ B → (eraseNone B).image some = B := fun hB => by
    rw [image_some_eraseNone, erase_eq_of_notMem hB]
  obtain ⟨A, rfl⟩ : ∃ A₀ : Finset V, A₀.image some = A := ⟨_, hlift hA⟩
  obtain ⟨Q, rfl⟩ : ∃ Q₀ : Finset V, Q₀.image some = Q := ⟨_, hlift hQ⟩
  have hw : ∀ {t : Finset V}, (A ∪ t \ Q).image (some : V → Option V) =
      A.image some ∪ t.image some \ Q.image some := fun {t} => by
    rw [image_union, image_sdiff _ _ hinj]
  refine ⟨A, Q, rfl, rfl,
    { nonempty_left := by simpa using hAQ.nonempty_left
      nonempty_right := by simpa using hAQ.nonempty_right
      disjoint := (disjoint_image hinj).1 hAQ.disjoint
      mem := hAQ.mem
      not_mem := hAQ.not_mem
      union_mem := fun t ht hQt hm => by
        show (A ∪ t).image some ∈ X
        rw [image_union]
        exact hAQ.union_mem _ ((disjoint_image hinj).2 ht)
          (fun hs => hQt ((image_subset_image_iff hinj).1 hs)) (hw ▸ hm) },
    fun d hd => ?_, fun hm => ?_, fun hm => ?_, Set.ext fun t => ?_⟩
  · obtain rfl := Option.mem_some.1 hd
    obtain ⟨hcard, hempty⟩ := hadm _ rfl
    rw [card_image_of_injective _ hinj, card_image_of_injective _ hinj] at hcard
    refine ⟨hcard, fun w h₁ h₂ hm => image_eq_empty.1 (hempty _ ((disjoint_image hinj).2 h₁)
      ((disjoint_image hinj).2 h₂) ?_)⟩
    have : (A ∪ w).image some ∈ X := hm
    rwa [image_union] at this
  · have := (hadm D rfl).2 {none} (by simp) (by simp) ?_
    · simp at this
    · rw [union_comm, ← insert_eq]
      exact (hB A).1 hm
  · exact hAQ.not_subset hX ((hB Q).1 hm) (subset_insert _ _)
  · show t.image some ∈ Pachner.exchange X _ _ ↔ _
    rw [Pachner.mem_exchange, Pachner.mem_exchange, image_subset_image_iff hinj, ← hw]
    exact Iff.rfl

/-- A move away from the apex is a bistellar move off the apex that keeps the boundary. -/
theorem Move.boundedMove_base {X Y : Set (Finset (Option V))} (h : Move none D X Y)
    {B : Set (Finset V)} (hB : ∀ t : Finset V, t ∈ B ↔ insert none (t.image some) ∈ X) :
    BoundedMove B D (base X) (base Y) := by
  have hBY : ∀ t : Finset V, t ∈ B ↔ insert none (t.image some) ∈ Y := fun t => by
    rw [hB, h.mem_iff_of_apex_mem (mem_insert_self _ _)]
  have hY := h.isFiniteComplex
  obtain ⟨hX, A, Q, hAQ, hadm, hA, hQ, rfl⟩ := h
  obtain ⟨A₀, Q₀, -, -, hex, hadm₀, hA₀, hQ₀, he⟩ := exists_base_exchange hX hAQ hadm hA hQ hB
  exact ⟨isFiniteComplex_base hX,
    fun t ht => hX.mem_of_subset ((hB t).1 ht) (subset_insert _ _),
    fun t ht => hY.mem_of_subset ((hBY t).1 ht) (subset_insert _ _),
    A₀, Q₀, hex, hadm₀, hA₀, hQ₀, he⟩

/-- Chains of moves away from the apex give chains of bistellar moves that keep the boundary. -/
theorem Moves.boundedMove_base {X Y : Set (Finset (Option V))} (h : Moves none D X Y)
    {B : Set (Finset V)} (hB : ∀ t : Finset V, t ∈ B ↔ insert none (t.image some) ∈ X) :
    Relation.ReflTransGen (BoundedMove B D) (base X) (base Y) := by
  induction h with
  | refl => exact .refl
  | tail hXY hstep ih =>
    refine ih.tail (hstep.boundedMove_base fun t => ?_)
    rw [hB, Moves.mem_iff_of_apex_mem hXY (mem_insert_self _ _)]

/-- Relative exchanges and renamings of a complex are steps away from the apex of the
completion. -/
theorem reflTransGen_innerStep_coned
    (h : Relation.ReflTransGen (fun X Y => Pachner.IsFiniteComplex X ∧
      ((∃ A Q : Finset V, Pachner.IsExchange X A Q ∧ ¬(A : Set V) ⊆ P ∧ ¬(Q : Set V) ⊆ P ∧
          Y = Pachner.exchange X A Q) ∨
        ∃ π : Equiv.Perm V, (∀ x ∈ P, π x = x) ∧ Y = Pachner.rename π X)) K L) :
    Relation.ReflTransGen (InnerStep none) (coned P K) (coned P L) := by
  refine h.lift _ ?_
  rintro X Y ⟨hX, ⟨A, Q, hAQ, hA, hQ, rfl⟩ | ⟨π, hπ, rfl⟩⟩
  · exact innerStep_coned_exchange hX hAQ hA hQ
  · exact innerStep_coned_rename π hπ

variable [Infinite V]

/-- Relative Pachner theorem, combinatorial half: a chain of exchanges that avoid the faces
inside `P` and of renamings that fix `P` can be replaced by bistellar moves keeping the boundary,
with the same names of all vertices, when the completed complex has spherical links. -/
theorem reflTransGen_boundedMove (hK : Pachner.IsFiniteComplex K) {d : ℕ} (hd : 1 ≤ d)
    (hlinks : SphereLinks none (d + 1) (coned P K))
    (h : Relation.ReflTransGen (fun X Y => Pachner.IsFiniteComplex X ∧
      ((∃ A Q : Finset V, Pachner.IsExchange X A Q ∧ ¬(A : Set V) ⊆ P ∧ ¬(Q : Set V) ⊆ P ∧
          Y = Pachner.exchange X A Q) ∨
        ∃ π : Equiv.Perm V, (∀ x ∈ P, π x = x) ∧ Y = Pachner.rename π X)) K L) :
    Relation.ReflTransGen (BoundedMove {t | t ∈ K ∧ (t : Set V) ⊆ P} (d + 1)) K L := by
  have hsteps := reflTransGen_innerStep_coned h
  have ho : {none} ∈ coned P K := by
    simpa [mem_coned] using hK.empty_mem
  have := (moves_of_innerStep (isFiniteComplex_coned hK) hlinks hd ho hsteps).boundedMove_base
    (B := {t | t ∈ K ∧ (t : Set V) ⊆ P}) fun t => insert_none_mem_coned.symm
  rwa [base_coned, base_coned] at this

end DefectTQFT.Away
