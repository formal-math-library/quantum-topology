/-
The abstract cobordisms between smoothings with at most one circle are underlying cobordisms.
-/
import Canon.Lemmas.BarNatan.DiskCob3.CarriedCircle
import Canon.Lemmas.BarNatan.DiskCob3l.CircleHandle
import Canon.Lemmas.BarNatan.DiskCob3l.NoEnds
import Canon.Lemmas.BarNatan.MarkedComponent.Dots
import Canon.Lemmas.BarNatan.Proofs.AbstractDiscs

/-!
# Smoothings with at most one circle

Modulo the local relations the abstract cobordisms between two smoothings with at most one circle,
not both empty, are spanned by discs and by an annulus with handles.  All of these underlie embedded
cobordisms.

## Main results

* `BarNatan.DiskCob3l.surjective_forget_zero_map`
-/

open CategoryTheory Set

noncomputable section

namespace BarNatan

open DiskCob3 Cobordism

/-- A single circle bounds a disk. -/
theorem Cobordism.gather_eq_gather_empty {O O' : Smoothing 0} {s : Finset (BoundaryCircle O O')}
    (h : ∀ c ∈ s, ∀ c' ∈ s, c = c') : gather s 0 = gather ∅ 0 := by
  refine ext' (fun x y => ?_) (fun x => ?_) rfl
  · rw [gather_rel, gather_rel]
    simp only [Finset.notMem_empty, false_and, or_false]
    exact or_iff_left_of_imp fun hxy => h _ hxy.1 _ hxy.2
  · rw [gather_genus, gather_genus, ite_self, ite_self]

/-- The wall over a single loop is an annulus. -/
theorem Cobordism.id_eq_gather_univ (O : Smoothing 0) [Subsingleton O.Loop] :
    Cobordism.id O = gather Finset.univ 0 := by
  refine ext' (fun x y => ?_) (fun x => ?_) rfl
  · rw [gather_rel]
    refine iff_of_true ?_ (Or.inr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    rcases x with i | l
    · exact i.elim0
    rcases y with i | m
    · exact i.elim0
    exact (id_rel_inr_iff O l m).2 (Subsingleton.elim _ _)
  · rw [gather_genus, ite_self]
    rfl

namespace DiskCob3l

variable {S T E : DiskCob3 (circlePoints 0)} {D : Set ℂ}

/-- Discs underlie a family of discs. -/
theorem exists_map_eq_gather_empty (S T : DiskCob3 (circlePoints 0)) :
    ∃ y : (proj _).obj S ⟶ (proj _).obj T, (forget 0).map y = Cob3l.homMk (gather ∅ 0) := by
  obtain ⟨C, hC, h⟩ := exists_isDiscs S.finite S T
  refine ⟨homMk C hC, (forget_map_homMk hC).trans (congrArg Cob3l.homMk ?_)⟩
  exact h.underlying_eq (isReading_type S) (isReading_type T) hC

/-- The annulus with a handle underlies the wall over a circle with a handle. -/
theorem exists_map_eq_tube (h : AddsDisc E S D) (hE : E.curve = ∅) (l : S.type.Loop) :
    ∃ y : (proj _).obj S ⟶ (proj _).obj S,
      (forget 0).map y = Cob3l.tube (O := S.type) (Sum.inr l) (Sum.inr l) := by
  obtain ⟨C, hC, h'⟩ := h.exists_handle hE
  have := Fintype.card_le_one_iff_subsingleton.1 (h.card_loop hE (isReading_type S)).le
  refine ⟨homMk C hC, (forget_map_homMk hC).trans (congrArg Cob3l.homMk (h'.trans ?_))⟩
  rw [id_eq_gather_univ, gather_join_of_mem (Finset.mem_univ _) (Finset.mem_univ _)]

/-- **Handles on a circle**: together with a cobordism whose boundary circles in `s` bound one
component there are those with handles on this component. -/
theorem exists_map_eq_gather {s : Finset (BoundaryCircle S.type T.type)}
    (hs : (∃ D l, AddsDisc E T D ∧ circleOf (Sum.inr (Sum.inr l)) ∈ s) ∨
      ∃ D l, AddsDisc E S D ∧ circleOf (Sum.inr (Sum.inl l)) ∈ s) (hE : E.curve = ∅)
    (h0 : ∃ y : (proj _).obj S ⟶ (proj _).obj T, (forget 0).map y = Cob3l.homMk (gather s 0))
    (n : ℕ) :
    ∃ y : (proj _).obj S ⟶ (proj _).obj T, (forget 0).map y = Cob3l.homMk (gather s n) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    rcases hs with ⟨D, l, h, hl⟩ | ⟨D, l, h, hl⟩
    · obtain ⟨t, ht⟩ := exists_map_eq_tube h hE l
      refine ⟨y ≫ t, ((forget 0).map_comp y t).trans ?_⟩
      rw [hy, ht]
      exact (Cob3l.comp_tube _ _ _).trans (congrArg Cob3l.homMk (gather_join_of_mem hl hl n))
    · obtain ⟨t, ht⟩ := exists_map_eq_tube h hE l
      refine ⟨t ≫ y, ((forget 0).map_comp t y).trans ?_⟩
      rw [hy, ht]
      exact (Cob3l.tube_comp _ _ _).trans (congrArg Cob3l.homMk (gather_join_of_mem hl hl n))

/-- The cobordisms in which the circle `m` and some others bound one component are enough. -/
theorem surjective_forget_map_of_gather (m : BoundaryCircle S.type T.type)
    (h : ∀ s, m ∈ s → ∀ n, ∃ y : (proj _).obj S ⟶ (proj _).obj T,
      (forget 0).map y = Cob3l.homMk (gather s n)) :
    Function.Surjective ((forget 0).map : ((proj _).obj S ⟶ (proj _).obj T) → _) := by
  intro (f : Cob3l.of S.type ⟶ Cob3l.of T.type)
  have hf : f ∈ Cob3l.gathered m := by
    rw [Cob3l.gathered_eq_top]
    exact Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p, rfl⟩ := hf
    exact h _ (Finset.mem_insert_self _ _) _
  | zero => exact ⟨0, (forget 0).map_zero _ _⟩
  | add f g _ _ hf hg =>
    obtain ⟨y, rfl⟩ := hf
    obtain ⟨z, rfl⟩ := hg
    exact ⟨y + z, (forget 0).map_add⟩
  | smul n f _ hf =>
    obtain ⟨y, rfl⟩ := hf
    exact ⟨n • y, (forget 0).map_zsmul⟩

/-- A family of discs on circles that are all equal. -/
theorem exists_map_eq_gather_zero {s : Finset (BoundaryCircle S.type T.type)}
    (h : ∀ c ∈ s, ∀ c' ∈ s, c = c') :
    ∃ y : (proj _).obj S ⟶ (proj _).obj T, (forget 0).map y = Cob3l.homMk (gather s 0) :=
  gather_eq_gather_empty h ▸ exists_map_eq_gather_empty S T

/-- The endomorphisms of a smoothing with one circle. -/
theorem surjective_forget_map_end (h : AddsDisc E T D) (hE : E.curve = ∅) :
    Function.Surjective ((forget 0).map : ((proj _).obj T ⟶ (proj _).obj T) → _) := by
  have hl := h.card_loop hE (isReading_type T)
  have := Fintype.card_le_one_iff_subsingleton.1 hl.le
  obtain ⟨l⟩ : Nonempty T.type.Loop := Fintype.card_pos_iff.1 (by omega)
  let m : BoundaryCircle T.type T.type := circleOf (Sum.inr (Sum.inr l))
  let m' : BoundaryCircle T.type T.type := circleOf (Sum.inr (Sum.inl l))
  have hc : ∀ c, c = m ∨ c = m' := by
    rintro ⟨i | n | n⟩
    · exact i.elim0
    · exact .inr (congrArg (fun n => circleOf (Sum.inr (Sum.inl n))) (Subsingleton.elim n l))
    · exact .inl (congrArg (fun n => circleOf (Sum.inr (Sum.inr n))) (Subsingleton.elim n l))
  have key : ∀ s : Finset (BoundaryCircle T.type T.type), m ∈ s →
      ∃ y : (proj _).obj T ⟶ (proj _).obj T, (forget 0).map y = Cob3l.homMk (gather s 0) := by
    intro s hs
    by_cases hs' : m' ∈ s
    · have h1 : s = Finset.univ := Finset.eq_univ_of_forall fun c => by
        rcases hc c with rfl | rfl
        exacts [hs, hs']
      rw [h1, ← id_eq_gather_univ]
      exact ⟨𝟙 _, ((forget 0).map_id _).trans (Cob3l.homMk_id _).symm⟩
    · have h1 : ∀ c ∈ s, c = m := fun c h => (hc c).resolve_right fun h2 => hs' (h2 ▸ h)
      exact exists_map_eq_gather_zero fun c hc c' hc' => (h1 c hc).trans (h1 c' hc').symm
  exact surjective_forget_map_of_gather m fun s hs =>
    exists_map_eq_gather (.inl ⟨D, l, h, hs⟩) hE (key s hs)

/-- **Smoothings with at most one circle**: if they are not both empty, every combination of
abstract cobordisms between them underlies a combination of embedded cobordisms. -/
theorem surjective_forget_zero_map (hS : HasAtMostOneCircle S) (hT : HasAtMostOneCircle T)
    (hne : ¬(S.curve = ∅ ∧ T.curve = ∅)) :
    Function.Surjective ((forget 0).map : ((proj _).obj S ⟶ (proj _).obj T) → _) := by
  rcases hS with hS | ⟨E, D, hE, h⟩
  · obtain ⟨E, D, hE, h⟩ := hT.resolve_left fun hT => hne ⟨hS, hT⟩
    have hl := h.card_loop hE (isReading_type T)
    have := Fintype.card_le_one_iff_subsingleton.1 hl.le
    have := Fintype.card_eq_zero_iff.1 (card_loop_of_curve_eq_empty (isReading_type S) hS)
    obtain ⟨l⟩ : Nonempty T.type.Loop := Fintype.card_pos_iff.1 (by omega)
    have hc : ∀ c : BoundaryCircle S.type T.type, c = circleOf (Sum.inr (Sum.inr l)) := by
      rintro ⟨i | n | n⟩
      · exact i.elim0
      · exact isEmptyElim n
      · exact congrArg (fun n => circleOf (Sum.inr (Sum.inr n))) (Subsingleton.elim n l)
    exact surjective_forget_map_of_gather _ fun s hs =>
      exists_map_eq_gather (.inl ⟨D, l, h, hs⟩) hE
        (exists_map_eq_gather_zero fun c _ c' _ => (hc c).trans (hc c').symm)
  rcases hT with hT | ⟨E', D', hE', h'⟩
  · have hl := h.card_loop hE (isReading_type S)
    have := Fintype.card_le_one_iff_subsingleton.1 hl.le
    have := Fintype.card_eq_zero_iff.1 (card_loop_of_curve_eq_empty (isReading_type T) hT)
    obtain ⟨l⟩ : Nonempty S.type.Loop := Fintype.card_pos_iff.1 (by omega)
    have hc : ∀ c : BoundaryCircle S.type T.type, c = circleOf (Sum.inr (Sum.inl l)) := by
      rintro ⟨i | n | n⟩
      · exact i.elim0
      · exact congrArg (fun n => circleOf (Sum.inr (Sum.inl n))) (Subsingleton.elim n l)
      · exact isEmptyElim n
    exact surjective_forget_map_of_gather _ fun s hs =>
      exists_map_eq_gather (.inr ⟨D, l, h, hs⟩) hE
        (exists_map_eq_gather_zero fun c _ c' _ => (hc c).trans (hc c').symm)
  · obtain rfl : E = E' := Subtype.ext (hE.trans hE'.symm)
    obtain ⟨g, hg, -⟩ := h.exists_carries_of_curve_eq_empty h' hE
    let e : (proj _).obj S ≅ (proj _).obj T := (proj _).mapIso (traceIso hg)
    intro f
    obtain ⟨y, hy⟩ := surjective_forget_map_end h hE (f ≫ (forget 0).map e.inv)
    exact ⟨y ≫ e.hom, by
      rw [Functor.map_comp, hy, Category.assoc, ← Functor.map_comp, e.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.comp_id]⟩

end DiskCob3l

end BarNatan
