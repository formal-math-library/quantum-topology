import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Curve
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Fibred
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Opposite
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.OrderTotal
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.AppendVertex

/-!
# Fillings of a curve over two steps

A filling of a curve in `[2]` gives each visit a place in a chain, in their order, prescribed
except at the middle vertex; one filling is below another if its places are before at the visits
going up and after at those going down. The fillings form a preorder with contractible nerve:
move the free places to the next prescribed one, the last visit first. So do the chains of
fillings, as those ending below a given one are joined with it.

Consecutive visits of the middle vertex by a valid curve go in opposite directions. Hence the
places of the visits in a chain of fillings are in the order of the visits at any two vertices.

## Main definitions and results

* `Canon.PreorderChain`, `Canon.PreorderChain.isWeakEquivalence_terminalFrom_nerve`
* `Canon.Planar.Curve.Filling`, `Canon.Planar.Curve.Filling.isWeakEquivalence_terminalFrom_nerve`
* `Canon.Planar.Curve.Filling.le_of_idx_lt`
-/

open CategoryTheory Limits Opposite Simplicial

namespace Canon

/-- A chain in a preorder, indexed by a simplex. -/
structure PreorderChain (Q : Type) [Preorder Q] where
  /-- The simplex. -/
  index : SimplexCategory
  /-- The elements. -/
  val : Fin (index.len + 1) →o Q

namespace PreorderChain

variable {Q : Type} [Preorder Q]

/-- A map of simplices carrying one chain to the other. -/
@[ext]
structure Hom (X Y : PreorderChain Q) : Type where
  /-- The map of simplices. -/
  map : X.index ⟶ Y.index
  val_map : ∀ i, Y.val (map.toOrderHom i) = X.val i

instance : SmallCategory (PreorderChain Q) where
  Hom := Hom
  id _ := ⟨𝟙 _, fun _ ↦ rfl⟩
  comp f g := ⟨f.map ≫ g.map, fun i ↦ (g.val_map _).trans (f.val_map i)⟩
  id_comp f := Hom.ext (Category.id_comp f.map)
  comp_id f := Hom.ext (Category.comp_id f.map)
  assoc f g h := Hom.ext (Category.assoc f.map g.map h.map)

theorem hom_ext {X Y : PreorderChain Q} {f g : X ⟶ Y} (h : f.map = g.map) : f = g :=
  Hom.ext h

theorem hom_le_top {X Y : PreorderChain Q} (f : X ⟶ Y) :
    X.val (Fin.last _) ≤ Y.val (Fin.last _) :=
  (f.val_map _).symm.trans_le (Y.val.monotone (Fin.le_last _))

/-- The greatest element of a chain. -/
def top : PreorderChain Q ⥤ Q where
  obj X := X.val (Fin.last _)
  map f := homOfLE (hom_le_top f)

/-- A chain with one more element at its end. -/
def append (X : PreorderChain Q) (q : Q) (h : X.val (Fin.last _) ≤ q) : PreorderChain Q where
  index := EndsAt.succ X.index
  val := ⟨Fin.snoc (α := fun _ ↦ Q) X.val q, Fin.monotone_iff_le_succ.2 fun i ↦ by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      exact h
    | cast i =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact X.val.monotone (Fin.castSucc_le_succ i)⟩

theorem append_last (X : PreorderChain Q) (q : Q) (h : X.val (Fin.last _) ≤ q) :
    (append X q h).val (Fin.last _) = q :=
  Fin.snoc_last (α := fun _ ↦ Q) q X.val

/-- The chain inside the one with one more element. -/
def face (X : PreorderChain Q) (q : Q) (h : X.val (Fin.last _) ≤ q) : X ⟶ append X q h :=
  ⟨EndsAt.incl X.index, fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Q) q X.val i⟩

/-- A map extended to the added elements. -/
def appendMap {X Y : PreorderChain Q} (f : X ⟶ Y) (q : Q) (h : X.val (Fin.last _) ≤ q)
    (h' : Y.val (Fin.last _) ≤ q) : append X q h ⟶ append Y q h' :=
  ⟨EndsAt.succMap f.map, fun i ↦ by
    induction i using Fin.lastCases with
    | last =>
      exact (congrArg (append Y q h').val (EndsAt.succMap_last f.map)).trans
        ((append_last Y q h').trans (append_last X q h).symm)
    | cast i =>
      refine (congrArg (append Y q h').val (show (EndsAt.succMap f.map).toOrderHom i.castSucc =
        (f.map.toOrderHom i).castSucc from
          congrArg (fun g ↦ g.toOrderHom i) (EndsAt.incl_succMap f.map))).trans ?_
      exact (Fin.snoc_castSucc (α := fun _ ↦ Q) q Y.val _).trans ((f.val_map i).trans
        (Fin.snoc_castSucc (α := fun _ ↦ Q) q X.val i).symm)⟩

/-- The chains ending below an element form a category with contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_structuredArrow (q : Qᵒᵖ) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow q (top (Q := Q)).op))) := by
  let le (X : StructuredArrow q (top (Q := Q)).op) : X.right.unop.val (Fin.last _) ≤ q.unop :=
    leOfHom X.hom.unop
  let G : StructuredArrow q (top (Q := Q)).op ⥤ StructuredArrow q (top (Q := Q)).op :=
    { obj := fun X ↦ StructuredArrow.mk (Y := op (append X.right.unop q.unop (le X)))
        (homOfLE (append_last X.right.unop q.unop (le X)).le).op
      map := fun {X Y} f ↦ StructuredArrow.homMk
        (appendMap f.right.unop q.unop (le Y) (le X)).op
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
      map_id := fun X ↦ StructuredArrow.hom_ext _ _
        (Quiver.Hom.unop_inj (hom_ext EndsAt.succMap_id))
      map_comp := fun f g ↦ StructuredArrow.hom_ext _ _
        (Quiver.Hom.unop_inj (hom_ext (EndsAt.succMap_comp g.right.unop.map f.right.unop.map))) }
  let pt : PreorderChain Q := ⟨⦋0⦌, ⟨fun _ ↦ q.unop, fun _ _ _ ↦ le_rfl⟩⟩
  let c : StructuredArrow q (top (Q := Q)).op :=
    StructuredArrow.mk (Y := op pt) (homOfLE (le_refl q.unop)).op
  refine isWeakEquivalence_terminalFrom_nerve_of_natTrans G c
    { app := fun X ↦ StructuredArrow.homMk (face _ _ (le X)).op
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
      naturality := fun X Y f ↦ StructuredArrow.hom_ext _ _
        (Quiver.Hom.unop_inj (hom_ext (EndsAt.incl_succMap f.right.unop.map))) }
    { app := fun X ↦ StructuredArrow.homMk
        (Quiver.Hom.op (X := pt) (Y := append X.right.unop q.unop (le X))
          ⟨SimplexCategory.const ⦋0⦌ _ (Fin.last _), fun _ ↦ append_last _ _ _⟩)
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
      naturality := fun X Y f ↦ StructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (hom_ext
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
          EndsAt.succMap_last f.right.unop.map))))) }

/-- **The chains in a preorder with contractible nerve form a category with contractible
nerve.** -/
theorem isWeakEquivalence_terminalFrom_nerve
    (h : IsWeakEquivalence (terminal.from (nerve Q))) :
    IsWeakEquivalence (terminal.from (nerve (PreorderChain Q)ᵒᵖ)) :=
  isWeakEquivalence_terminalFrom_nerve_of_final (top (Q := Q)).op
    isWeakEquivalence_terminalFrom_nerve_structuredArrow
    (isWeakEquivalence_terminalFrom_nerve_op h)

end PreorderChain

namespace Planar.Curve

variable {p p' : SegalGamma} (C : Curve p p' ⦋2⦌) {N : ℕ}

/-- A visit of the middle vertex. -/
abbrev IsMiddle (t : Fin C.length) : Prop := ((C.visit t).vertex : ℕ) = 1

/-- Monotone places of the visits in a chain, prescribed outside the middle vertex. -/
@[ext]
structure Filling (a : Fin C.length → Fin (N + 1)) where
  /-- The places. -/
  val : Fin C.length →o Fin (N + 1)
  fixed : ∀ t, ¬C.IsMiddle t → val t = a t

variable {C} {a : Fin C.length → Fin (N + 1)}

instance : Preorder (C.Filling a) where
  le w w' := ∀ t, if (C.visit t).up then w.val t ≤ w'.val t else w'.val t ≤ w.val t
  le_refl w t := by split_ifs <;> exact le_rfl
  le_trans w w' w'' h h' t := by
    have := h t
    have := h' t
    split_ifs at * with hu
    exacts [le_trans ‹w.val t ≤ w'.val t› ‹w'.val t ≤ w''.val t›,
      le_trans ‹w''.val t ≤ w'.val t› ‹w'.val t ≤ w.val t›]

namespace Filling

/-- The next prescribed place. -/
def next (a : Fin C.length → Fin (N + 1)) (t : Fin C.length) : Fin (N + 1) :=
  (Finset.univ.filter fun u ↦ t ≤ u ∧ ¬C.IsMiddle u).inf a

theorem next_mono : Monotone (next a) := fun t u h ↦ Finset.inf_mono fun z hz ↦ by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact ⟨h.trans hz.1, hz.2⟩

theorem le_next (w : C.Filling a) (t : Fin C.length) : w.val t ≤ next a t :=
  Finset.le_inf fun u hu ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact (w.val.monotone hu.1).trans_eq (w.fixed u hu.2)

theorem next_le {t u : Fin C.length} (h : t ≤ u) (hu : ¬C.IsMiddle u) : next a t ≤ a u :=
  Finset.inf_le (by simp [h, hu])

/-- Prescribed places in their order have a filling: each free visit takes the next one. -/
def ofFixed (h : ∀ t u, t ≤ u → ¬C.IsMiddle t → ¬C.IsMiddle u → a t ≤ a u) : C.Filling a where
  val :=
    { toFun := fun t ↦ if C.IsMiddle t then next a t else a t
      monotone' := fun t u htu ↦ by
        show (if _ then _ else _) ≤ (if _ then _ else _)
        split_ifs with ht hu hu
        · exact next_mono htu
        · exact next_le htu hu
        · refine Finset.le_inf fun z hz ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact h t z (htu.trans hz.1) ht hz.2
        · exact h t u htu ht hu }
  fixed _ ht := if_neg ht

/-- The free places from the visit `s` on moved to the next prescribed ones. -/
def moved (s : ℕ) (w : C.Filling a) : C.Filling a where
  val :=
    { toFun := fun t ↦ if C.IsMiddle t ∧ s ≤ (t : ℕ) then next a t else w.val t
      monotone' := fun t u h ↦ by
        show (if _ then _ else _) ≤ (if _ then _ else _)
        split_ifs with h₁ h₂ h₂
        · exact next_mono h
        · have hu : ¬C.IsMiddle u := fun e ↦ h₂ ⟨e, h₁.2.trans (Fin.le_def.1 h)⟩
          exact (next_le h hu).trans_eq (w.fixed u hu).symm
        · exact (le_next w t).trans (next_mono h)
        · exact w.val.monotone h }
  fixed t ht := (if_neg fun h ↦ ht h.1).trans (w.fixed t ht)

theorem moved_val (s : ℕ) (w : C.Filling a) (t : Fin C.length) :
    (moved s w).val t = if C.IsMiddle t ∧ s ≤ (t : ℕ) then next a t else w.val t :=
  rfl

theorem moved_mono (s : ℕ) : Monotone (moved (C := C) (a := a) s) := fun w w' h t ↦ by
  have := h t
  rw [moved_val, moved_val]
  split_ifs at * <;> first | (exact le_rfl) | assumption

theorem moved_moved_succ (s : ℕ) (hs : s < C.length) :
    Relation.EqvGen HasNatTrans (moved_mono (a := a) s).functor
      (moved_mono (a := a) (s + 1)).functor := by
  have key : ∀ (w : C.Filling a) (t : Fin C.length),
      ((moved (s + 1) w).val t ≤ (moved s w).val t) ∧
      ((t : ℕ) ≠ s → (moved s w).val t = (moved (s + 1) w).val t) := fun w t ↦ by
    rw [moved_val, moved_val]
    refine ⟨?_, fun hne ↦ ?_⟩
    · split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact absurd ⟨h₁.1, by omega⟩ h₂
      · exact le_next w t
      · exact le_rfl
    · refine if_congr (and_congr_right fun _ ↦ ?_) rfl rfl
      omega
  by_cases hu : (C.visit ⟨s, hs⟩).up
  · refine .symm _ _ (.rel _ _ (hasNatTrans_of_le fun w t ↦ ?_))
    by_cases ht : (t : ℕ) = s
    · obtain rfl : t = ⟨s, hs⟩ := Fin.ext ht
      rw [if_pos hu]
      exact (key w _).1
    · show if _ then (moved (s + 1) w).val t ≤ (moved s w).val t
        else (moved s w).val t ≤ (moved (s + 1) w).val t
      rw [(key w t).2 ht]
      split_ifs <;> exact le_rfl
  · refine .rel _ _ (hasNatTrans_of_le fun w t ↦ ?_)
    by_cases ht : (t : ℕ) = s
    · obtain rfl : t = ⟨s, hs⟩ := Fin.ext ht
      rw [if_neg hu]
      exact (key w _).1
    · show if _ then (moved s w).val t ≤ (moved (s + 1) w).val t
        else (moved (s + 1) w).val t ≤ (moved s w).val t
      rw [(key w t).2 ht]
      split_ifs <;> exact le_rfl

/-- **The fillings form a preorder with contractible nerve.** -/
theorem isWeakEquivalence_terminalFrom_nerve (w₀ : C.Filling a) :
    IsWeakEquivalence (terminal.from (nerve (C.Filling a))) := by
  refine isWeakEquivalence_terminalFrom_nerve_of_eqvGen (moved 0 w₀)
    (.trans _ (moved_mono (a := a) C.length).functor _ (.rel _ _ (hasNatTrans_of_le fun w t ↦ ?_))
      (.trans _ (moved_mono (a := a) 0).functor _ ?_ (.rel _ _ (hasNatTrans_of_le fun w t ↦ ?_))))
  · show if _ then w.val t ≤ (moved C.length w).val t else (moved C.length w).val t ≤ w.val t
    have e : (moved C.length w).val t = w.val t :=
      if_neg fun h ↦ absurd h.2 (Nat.not_le.2 t.isLt)
    rw [e]
    split_ifs <;> exact le_rfl
  · suffices ∀ i, i ≤ C.length → Relation.EqvGen HasNatTrans (moved_mono (a := a) i).functor
        (moved_mono (a := a) 0).functor from this _ le_rfl
    intro i hi
    induction i with
    | zero => exact .refl _
    | succ i ih => exact .trans _ _ _ (.symm _ _ (moved_moved_succ i hi)) (ih (by omega))
  · show if _ then (moved 0 w).val t ≤ (moved 0 w₀).val t
      else (moved 0 w₀).val t ≤ (moved 0 w).val t
    have e : (moved 0 w).val t = (moved 0 w₀).val t := by
      rw [moved_val, moved_val]
      by_cases h : C.IsMiddle t
      · rw [if_pos ⟨h, Nat.zero_le _⟩, if_pos ⟨h, Nat.zero_le _⟩]
      · rw [if_neg (fun e ↦ h e.1), if_neg (fun e ↦ h e.1), w.fixed t h, w₀.fixed t h]
    rw [e]
    split_ifs <;> exact le_rfl

end Filling

/-- Consecutive visits of the middle vertex go in opposite directions. -/
theorem IsValid.up_ne_up (hC : C.IsValid) {s t : Fin C.length}
    (h : (t : ℕ) = s + 1) (hs : C.IsMiddle s) (ht : C.IsMiddle t) :
    (C.visit s).up ≠ (C.visit t).up := by
  intro e
  have hlen : (⦋2⦌ : SimplexCategory).len = 2 := rfl
  unfold IsMiddle at hs ht
  rcases hC.step s t h with ⟨h', -⟩ | ⟨h', -⟩
  · unfold Visit.outGap Visit.inGap at h'
    rw [e] at h'
    split_ifs at h' <;> omega
  · unfold IsEndGap Visit.outGap at h'
    split_ifs at h' <;> (rcases h' with h' | h' <;> omega)

namespace Filling

/-- In a chain of fillings of a valid curve the places of an earlier visit are before those of a
later one, at any two vertices. -/
theorem le_of_idx_lt (hC : C.IsValid) {l : ℕ} (w : Fin (l + 1) →o C.Filling a)
    {t u : Fin C.length} (h : t < u) (i j : Fin (l + 1)) : (w i).val t ≤ (w j).val u := by
  let t' : Fin C.length := ⟨(t : ℕ) + 1, lt_of_le_of_lt (Fin.lt_def.1 h) u.isLt⟩
  refine le_trans ?_ ((w j).val.monotone (show t' ≤ u from Fin.le_def.2 h))
  by_cases ht : C.IsMiddle t
  · by_cases ht' : C.IsMiddle t'
    · have hne := hC.up_ne_up (s := t) (t := t') rfl ht ht'
      by_cases hu : (C.visit t).up
      · have hu' : ¬((C.visit t').up = true) := fun e ↦ hne (hu.trans e.symm)
        have h₁ : (w i).val t ≤ (w (Fin.last _)).val t := by
          have := w.monotone (Fin.le_last i) t
          rwa [if_pos hu] at this
        have h₂ : (w (Fin.last _)).val t' ≤ (w j).val t' := by
          have := w.monotone (Fin.le_last j) t'
          rwa [if_neg hu'] at this
        exact h₁.trans (((w _).val.monotone (Fin.le_def.2 (Nat.le_succ _))).trans h₂)
      · have hu' : (C.visit t').up = true := by
          rw [Bool.not_eq_true] at hu
          rcases Bool.eq_false_or_eq_true (C.visit t').up with e | e
          exacts [e, absurd (hu.trans e.symm) hne]
        have h₁ : (w i).val t ≤ (w 0).val t := by
          have := w.monotone (Fin.zero_le i) t
          rwa [if_neg hu] at this
        have h₂ : (w 0).val t' ≤ (w j).val t' := by
          have := w.monotone (Fin.zero_le j) t'
          rwa [if_pos hu'] at this
        exact h₁.trans (((w _).val.monotone (Fin.le_def.2 (Nat.le_succ _))).trans h₂)
    · exact ((w i).val.monotone (Fin.le_def.2 (Nat.le_succ _))).trans_eq
        (((w i).fixed _ ht').trans ((w j).fixed _ ht').symm)
  · exact (((w i).fixed _ ht).trans ((w j).fixed _ ht).symm).trans_le
      ((w j).val.monotone (Fin.le_def.2 (Nat.le_succ _)))

end Filling

end Planar.Curve

end Canon
