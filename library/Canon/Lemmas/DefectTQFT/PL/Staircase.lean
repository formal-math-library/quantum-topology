/-
Staircase collars under subdivisions with carriers.
-/
import Canon.Lemmas.DefectTQFT.PL.RelStep
import Mathlib.Data.Finset.Union

/-!
# Staircase collars

Let the vertices of a complex `A` have carriers, finite sets of vertices of a base, and let `B` be
a complex on the set `P`, the outer boundary, numbered by `r`. The staircase collar of `A` consists
of the faces `b ∪ t` for `t` in `A` and `b` in `B` such that the carriers of `t` make a face of `B`
with `b` and come before all of `b` in the numbering, together with the faces of `A`. Starring an
edge of `A` at a vertex carried by the union of the carriers of the ends stars the collar at the
same edge, so subdivisions of `A` never reach the outer boundary.

* `DefectTQFT.CarEquiv`: complexes joined by starrings of edges and renamings keeping carriers.
* `DefectTQFT.staircase`: the collar.
* `DefectTQFT.CarEquiv.relChain_staircase`: linked tops have collars joined relative to `P`.
-/

open Finset Pachner

namespace DefectTQFT

variable {V : Type*} [DecidableEq V]

/-- An edge is starred at a new vertex carried by the union of the carriers of its ends, or the
vertices are renamed with the same carriers; all vertices stay outside `P`. -/
def CarStep (P : Finset V) (car : V → Finset V) (A A' : Set (Finset V)) : Prop :=
  IsFiniteComplex A ∧ (∀ t ∈ A, Disjoint P t) ∧
    ((∃ u v w, u ≠ v ∧ {u, v} ∈ A ∧ (∀ t ∈ A, w ∉ t) ∧ w ∉ P ∧ car w = car u ∪ car v ∧
        A' = exchange A {u, v} {w}) ∨
      ∃ π : Equiv.Perm V, (∀ x ∈ P, π x = x) ∧ (∀ x ∈ vertexSet A, car (π x) = car x) ∧
        A' = rename π A)

/-- Complexes joined by such steps and their inverses. -/
def CarEquiv (P : Finset V) (car : V → Finset V) : Set (Finset V) → Set (Finset V) → Prop :=
  Relation.EqvGen (CarStep P car)

/-- The staircase collar of `A` over the complex `B` on the vertices `P`, numbered by `r`. -/
def staircase (P : Finset V) (B : Set (Finset V)) (car : V → Finset V) (r : V → ℕ)
    (A : Set (Finset V)) : Set (Finset V) :=
  {s | s \ P ∈ A ∧ (s ∩ P = ∅ ∨ (s ∩ P ∪ (s \ P).biUnion car ∈ B ∧
    ∀ y ∈ (s \ P).biUnion car, ∀ z ∈ s ∩ P, r y ≤ r z))}

variable {P : Finset V} {B A A' : Set (Finset V)} {car : V → Finset V} {r : V → ℕ}

/-- Membership in the collar. -/
theorem mem_staircase {s : Finset V} :
    s ∈ staircase P B car r A ↔ s \ P ∈ A ∧ (s ∩ P = ∅ ∨ (s ∩ P ∪ (s \ P).biUnion car ∈ B ∧
      ∀ y ∈ (s \ P).biUnion car, ∀ z ∈ s ∩ P, r y ≤ r z)) :=
  Iff.rfl

/-- A face of the top is a face of the collar. -/
theorem mem_staircase_of_disjoint {t : Finset V} (ht : Disjoint P t) :
    t ∈ staircase P B car r A ↔ t ∈ A := by
  have e : t ∩ P = ∅ := disjoint_iff_inter_eq_empty.1 ht.symm
  rw [mem_staircase, sdiff_eq_self_of_disjoint ht.symm, e]
  simp

/-- The collar is a finite complex. -/
theorem isFiniteComplex_staircase (hA : IsFiniteComplex A) (hB : IsFiniteComplex B)
    (r : V → ℕ) (car : V → Finset V) : IsFiniteComplex (staircase P B car r A) where
  empty_mem := (mem_staircase_of_disjoint (disjoint_empty_right P)).2 hA.empty_mem
  mem_of_subset {s t} hs hts := by
    have h1 : t \ P ⊆ s \ P := sdiff_subset_sdiff hts subset_rfl
    have h2 : t ∩ P ⊆ s ∩ P := inter_subset_inter hts subset_rfl
    have h3 := biUnion_subset_biUnion_of_subset_left car h1
    refine ⟨hA.mem_of_subset hs.1 h1, hs.2.imp (fun h => subset_empty.1 (h2.trans h.le)) fun h => ?_⟩
    exact ⟨hB.mem_of_subset h.1 (union_subset_union h2 h3),
      fun y hy z hz => h.2 y (h3 hy) z (h2 hz)⟩
  bounded := by
    obtain ⟨U, hU⟩ := hA.bounded
    refine ⟨U ∪ P, fun t ht x hx => ?_⟩
    by_cases hxP : x ∈ P
    · exact mem_union_right _ hxP
    · exact mem_union_left _ (hU _ ht.1 (mem_sdiff.2 ⟨hx, hxP⟩))

/-- Starring an edge of the top stars the collar at the same edge. -/
theorem staircase_exchange (hA : IsFiniteComplex A) (hB : IsFiniteComplex B) {u v w : V} (hu : u ∉ P) (hv : v ∉ P)
    (hw : w ∉ P) (hcar : car w = car u ∪ car v) :
    staircase P B car r (exchange A {u, v} {w}) =
      exchange (staircase P B car r A) {u, v} {w} := by
  ext s
  have hnot : ({u, v} : Finset V) ⊆ s \ P ↔ ({u, v} : Finset V) ⊆ s := by
    simp [insert_subset_iff, hu, hv]
  have hd : ({u, v} ∪ s \ {w}) \ P = {u, v} ∪ (s \ P) \ {w} := by
    ext x
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]
    grind
  have hi : ({u, v} ∪ s \ {w}) ∩ P = s ∩ P := by
    ext x
    simp only [mem_inter, mem_sdiff, mem_union, mem_insert, mem_singleton]
    grind
  simp only [mem_staircase, mem_exchange, hnot, hd, hi]
  by_cases hws : w ∈ s
  · have hwd : w ∈ s \ P := mem_sdiff.2 ⟨hws, hw⟩
    have hc : ({u, v} ∪ (s \ P) \ {w}).biUnion car = (s \ P).biUnion car := by
      conv_rhs => rw [← sdiff_union_of_subset (singleton_subset_iff.2 hwd)]
      rw [union_biUnion, union_biUnion, biUnion_insert, singleton_biUnion, singleton_biUnion, hcar,
        union_comm]
    rw [hc]
    tauto
  · have hwd : w ∉ s \ P := fun h => hws (mem_sdiff.1 h).1
    rw [sdiff_singleton_eq_erase, erase_eq_of_notMem hwd]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, Or.inl ⟨h2.elim id fun h => hA.mem_of_subset h subset_union_right, h3⟩⟩
    · rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · exact ⟨⟨h1, Or.inl h2⟩, h3⟩
      · have hsub := biUnion_subset_biUnion_of_subset_left car
          (subset_union_right : s \ P ⊆ {u, v} ∪ s \ P)
        exact ⟨⟨h1, Or.inr h2⟩, h3.imp id fun h =>
          ⟨hB.mem_of_subset h.1 (union_subset_union_right hsub), fun y hy => h.2 y (hsub hy)⟩⟩

/-- Renaming the top without a change of carriers renames the collar. -/
theorem staircase_rename {π : Equiv.Perm V} (hA : IsFiniteComplex A) (hπ : ∀ x ∈ P, π x = x)
    (hcar : ∀ x ∈ vertexSet A, car (π x) = car x) :
    staircase P B car r (rename π A) = rename π (staircase P B car r A) := by
  have hP : P.image π = P := by
    conv_rhs => rw [← image_id (s := P)]
    exact image_congr fun x hx => hπ x hx
  have key : ∀ s : Finset V,
      s.image π ∈ staircase P B car r (rename π A) ↔ s ∈ staircase P B car r A := by
    intro s
    have e1 : s.image π \ P = (s \ P).image π := by
      conv_lhs => rw [← hP]
      exact (image_sdiff s P π.injective).symm
    have e2 : s.image π ∩ P = s ∩ P := by
      conv_lhs => rw [← hP, ← image_inter s P π.injective]
      conv_rhs => rw [← image_id (s := s ∩ P)]
      exact image_congr fun x hx => hπ x (mem_of_mem_inter_right hx)
    rw [mem_staircase, mem_staircase, e1, e2, Pachner.rename,
      (image_injective π.injective).mem_set_image]
    refine and_congr_right fun hm => ?_
    have e3 : ((s \ P).image π).biUnion car = (s \ P).biUnion car := by
      rw [image_biUnion]
      exact biUnion_congr rfl fun x hx => hcar x (hA.subset_vertexSet hm hx)
    rw [e3]
  ext t
  obtain ⟨s, rfl⟩ : ∃ s : Finset V, s.image π = t :=
    ⟨t.image π.symm, by rw [image_image, Equiv.self_comp_symm, image_id]⟩
  rw [key, Pachner.rename, (image_injective π.injective).mem_set_image]

/-- A step of the top is a chain of the collars that leaves the outer boundary alone. -/
theorem CarStep.relChain_staircase (h : CarStep P car A A') (hB : IsFiniteComplex B)
    (r : V → ℕ) : RelChain P (staircase P B car r A) (staircase P B car r A') := by
  obtain ⟨hA, hAP, ⟨u, v, w, huv, huvA, hw, hwP, hcar, rfl⟩ | ⟨π, hπ, hcar, rfl⟩⟩ := h
  · have hd := hAP _ huvA
    rw [disjoint_insert_right, disjoint_singleton_right] at hd
    rw [staircase_exchange hA hB hd.1 hd.2 hwP hcar]
    have hfin := isFiniteComplex_staircase (P := P) hA hB r car
    refine RelChain.of_exchange hfin (isExchange_singleton (insert_nonempty _ _)
      ((mem_staircase_of_disjoint (hAP _ huvA)).2 huvA) fun t ht hwt =>
        hw _ ht.1 (mem_sdiff.2 ⟨hwt, hwP⟩)) (fun hs => hd.1 (hs (mem_insert_self u _))) ?_
    exact fun hs => hwP (hs (mem_singleton_self w))
  · rw [staircase_rename hA hπ hcar]
    exact RelChain.of_rename (isFiniteComplex_staircase hA hB r car) hπ

/-- Linked tops have collars joined relative to the outer boundary. -/
theorem CarEquiv.relChain_staircase (h : CarEquiv P car A A') (hB : IsFiniteComplex B)
    (r : V → ℕ) : RelChain P (staircase P B car r A) (staircase P B car r A') := by
  induction h with
  | rel _ _ h => exact h.relChain_staircase hB r
  | refl _ => exact RelChain.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Two systems of carriers that agree where one of them lies in the outer boundary give the same
collar. -/
theorem staircase_congr {car' : V → Finset V} (hA : IsFiniteComplex A) (hBP : ∀ b ∈ B, b ⊆ P)
    (h : ∀ x ∈ vertexSet A, (car x ⊆ P ∨ car' x ⊆ P) → car x = car' x) :
    staircase P B car r A = staircase P B car' r A := by
  ext s
  rw [mem_staircase, mem_staircase]
  refine and_congr_right fun hm => or_congr_right ?_
  have key : ∀ c : V → Finset V, s ∩ P ∪ (s \ P).biUnion c ∈ B → ∀ x ∈ s \ P, c x ⊆ P :=
    fun c hc x hx => (subset_biUnion_of_mem c hx).trans (subset_union_right.trans (hBP _ hc))
  constructor
  · intro hh
    rwa [← biUnion_congr rfl fun x hx =>
      h x (hA.subset_vertexSet hm hx) (Or.inl (key car hh.1 x hx))]
  · intro hh
    rwa [biUnion_congr rfl fun x hx =>
      h x (hA.subset_vertexSet hm hx) (Or.inr (key car' hh.1 x hx))]

end DefectTQFT
