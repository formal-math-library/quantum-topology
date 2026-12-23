/-
Finite pictures of the pairing of a network, and the erasing of the boxes of a block of slices.
-/
import Canon.Lemmas.BMWPlanar.ReaderLoop

/-!
# Reading a block of slices in a finite picture

The states of `Canon.Lemmas.BMWPlanar.Model` are pairings of infinitely many points, but a block
of a few slices only changes the partners of finitely many of them: the points that hang at the
place of the block with their partners, the marks and darts of the boxes of the block and the
legs of its caps.  This file reads a block in a picture of the pairing on these points, indexed
by a finite type on which everything can be computed:

* `PlanarAlgebraB.BMW.Model.Frame`: a pairing looks like a pairing of indices on the image of an
  injection and like a fixed pairing elsewhere; cuts inside the image are computed on the
  indices (`Frame.detach`), and two pairings with pictures on the same points correspond
  (`Frame.agree`, `Frame.sim`).
* `PlanarAlgebraB.BMW.Model.Loc`, `PlanarAlgebraB.BMW.Model.IsLocal`: the indices of the points
  near a block, and the conditions under which they are different points (`IsLocal.injective`,
  `IsLocal.frame`).
* `PlanarAlgebraB.BMW.Model.Window`: a state seen through a window of its row; caps, cups, boxes
  and cuts are read in the window (`Window.capStep`, `Window.cupStep`, `Window.boxStep`,
  `Window.cut`), and two states seen through the same window correspond (`IsLocal.sim`).

The second part turns cuts of the darts of boxes into the erasing of crossings:

* `PlanarAlgebraB.BMW.Model.cutBoxes`, `PlanarAlgebraB.BMW.Model.runWord_cutBoxes`: the boxes of a
  list cut out of a state; this commutes with reading slices of other names.
* `PlanarAlgebraB.BMW.Model.Presents.erases`, `PlanarAlgebraB.BMW.Model.Presents.erases_block`: a
  code that has the arcs of a state with boxes cut out is the code of the state with the crossings
  of these boxes erased.
-/

namespace PlanarAlgebraB

namespace BMW

namespace Model

open Diagram

/-! ### Finite pictures of a pairing -/

/-- The pairing `e` looks like the pairing `τ` of the index type `β` on the image of the
injection `φ`, and like the pairing `e₀` elsewhere; no partner under `e₀` of a point outside the
image lies in the image. -/
structure Frame {β : Type} (φ : β → Pt) (τ : β → β) (e₀ e : Pt → Pt) : Prop where
  inj : Function.Injective φ
  on : ∀ j, e (φ j) = φ (τ j)
  off : ∀ y, y ∉ Set.range φ → e y = e₀ y
  off_mem : ∀ y, y ∉ Set.range φ → e₀ y ∉ Set.range φ

variable {β : Type} {φ : β → Pt} {τ τ₁ τ₂ : β → β} {e₀ e e₁ e₂ : Pt → Pt}

/-- A pairing is its own picture on a set of points that is closed under it. -/
theorem Frame.init (he : Function.Involutive e₀) (hφ : Function.Injective φ)
    (hon : ∀ j, e₀ (φ j) = φ (τ j)) : Frame φ τ e₀ e₀ :=
  ⟨hφ, hon, fun _ _ => rfl, fun y hy ⟨j, hj⟩ => hy ⟨τ j, by rw [← hon, hj, he]⟩⟩

/-- Cutting a pair of points of the picture out of the pairing is computed in the picture. -/
theorem Frame.detach [DecidableEq β] (h : Frame φ τ e₀ e) (he : Function.Involutive e)
    (a b : β) : Frame φ (detach τ a b) e₀ (detach e (φ a) (φ b)) :=
  ⟨h.inj, fun j => detach_map h.inj h.on a b j,
    fun y hy => (detach_apply_of_notMem_range he h.on a b hy).trans (h.off y hy), h.off_mem⟩

theorem Frame.apply_eq_iff (h : Frame φ τ e₀ e) (a b : β) : e (φ a) = φ b ↔ τ a = b := by
  rw [h.on]
  exact h.inj.eq_iff

/-- The permutation of the points that acts on the image of the injection `φ` as the
permutation `σ` of the indices and fixes the other points. -/
noncomputable def liftPerm (hφ : Function.Injective φ) (σ : Equiv.Perm β) : Equiv.Perm Pt :=
  @Equiv.Perm.extendDomain β Pt σ (· ∈ Set.range φ) (Classical.decPred _) (Equiv.ofInjective φ hφ)

theorem liftPerm_apply (hφ : Function.Injective φ) (σ : Equiv.Perm β) (j : β) :
    liftPerm hφ σ (φ j) = φ (σ j) :=
  @Equiv.Perm.extendDomain_apply_image β Pt σ (· ∈ Set.range φ) (Classical.decPred _)
    (Equiv.ofInjective φ hφ) j

theorem liftPerm_of_notMem (hφ : Function.Injective φ) (σ : Equiv.Perm β) {y : Pt}
    (hy : y ∉ Set.range φ) : liftPerm hφ σ y = y :=
  @Equiv.Perm.extendDomain_apply_not_subtype β Pt σ (· ∈ Set.range φ) (Classical.decPred _)
    (Equiv.ofInjective φ hφ) y hy

theorem liftPerm_of_fixed (hφ : Function.Injective φ) (σ : Equiv.Perm β) {y : Pt}
    (hy : ∀ j, φ j = y → σ j = j) : liftPerm hφ σ y = y := by
  by_cases hr : y ∈ Set.range φ
  · obtain ⟨j, rfl⟩ := hr
    rw [liftPerm_apply, hy j rfl]
  · exact liftPerm_of_notMem hφ σ hr

theorem map_liftPerm_eq_self (hφ : Function.Injective φ) (σ : Equiv.Perm β) (l : List Pt)
    (h : ∀ j, φ j ∈ l → σ j = j) : l.map (liftPerm hφ σ) = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun y hy => liftPerm_of_fixed hφ σ fun j hj => h j (hj ▸ hy)

/-- Two pairings with pictures `τ₁` and `τ₂` on the same points correspond, up to the
permutation of the points given by a permutation `σ` of the indices, on the points outside the
picture and on those of a set `J` of indices that is closed under `τ₂` and on which `σ` carries
`τ₂` to `τ₁`. -/
theorem Frame.agree (h₁ : Frame φ τ₁ e₀ e₁) (h₂ : Frame φ τ₂ e₀ e₂) (P₁ : IsPairing e₁)
    (P₂ : IsPairing e₂) (σ : Equiv.Perm β) (J : Set β) (hJ : ∀ j ∈ J, τ₂ j ∈ J)
    (hσ : ∀ j ∈ J, τ₁ (σ j) = σ (τ₂ j)) :
    Agree (liftPerm h₁.inj σ) ((Set.range φ)ᶜ ∪ φ '' J) e₁ e₂ := by
  refine ⟨P₁, P₂, ?_, ?_⟩
  · rintro x (hx | ⟨j, hj, rfl⟩)
    · exact Or.inl (by rw [h₂.off x hx]; exact h₂.off_mem x hx)
    · exact Or.inr ⟨τ₂ j, hJ j hj, (h₂.on j).symm⟩
  · rintro x (hx | ⟨j, hj, rfl⟩)
    · rw [liftPerm_of_notMem _ _ hx, h₁.off x hx, h₂.off x hx,
        liftPerm_of_notMem _ _ (h₂.off_mem x hx)]
    · rw [liftPerm_apply, h₁.on, h₂.on, liftPerm_apply, hσ j hj]

/-- Two states with pictures on the same points correspond. -/
theorem Frame.sim {S₁ S₂ : St} (h₁ : Frame φ τ₁ e₀ S₁.e) (h₂ : Frame φ τ₂ e₀ S₂.e)
    (P₁ : IsPairing S₁.e) (W₂ : WF S₂) (σ : Equiv.Perm β) (J : Set β)
    (hJ : ∀ j ∈ J, τ₂ j ∈ J) (hσ : ∀ j ∈ J, τ₁ (σ j) = σ (τ₂ j))
    (hrow : S₁.row = S₂.row.map (liftPerm h₁.inj σ)) (hrowJ : ∀ j, φ j ∈ S₂.row → j ∈ J) :
    Sim (liftPerm h₁.inj σ) ((Set.range φ)ᶜ ∪ φ '' J) S₁ S₂ :=
  { toAgree := h₁.agree h₂ P₁ W₂.pairing σ J hJ hσ
    nodup' := W₂.nodup
    marker' := W₂.marker
    row := hrow
    row_mem := fun x hx => by
      by_cases hr : x ∈ Set.range φ
      · obtain ⟨j, rfl⟩ := hr
        exact Or.inr ⟨j, hrowJ j hx, rfl⟩
      · exact Or.inl hr }

/-- Indices for the points near a block of slices: `h` points that hang above the block and
their partners, the marks and darts of `b` boxes, and the legs of `c` caps. -/
inductive Loc (h b c : ℕ) : Type
  | hang (j : Fin h) : Loc h b c
  | part (j : Fin h) : Loc h b c
  | mark (j : Fin b) (k : ZMod 4) : Loc h b c
  | dart (j : Fin b) (k : ZMod 4) : Loc h b c
  | leg (j : Fin c) (s : Bool) : Loc h b c
  deriving DecidableEq, Fintype

namespace Loc

variable {h b c : ℕ}

/-- The pairing of the indices before the block is read. -/
def base : Loc h b c → Loc h b c
  | hang j => part j
  | part j => hang j
  | mark j k => dart j k
  | dart j k => mark j k
  | leg j s => leg j (!s)

/-- The indices of the points that hang and of their partners. -/
def isHP : Loc h b c → Bool
  | hang _ => true
  | part _ => true
  | _ => false

/-- The points with the given indices: `P` lists the points that hang, `e` is the pairing, `bx`
lists the names of the boxes and `cp` those of the caps. -/
def pt (P : Fin h → Pt) (e : Pt → Pt) (bx : Fin b → ℕ) (cp : Fin c → ℕ) : Loc h b c → Pt
  | hang j => P j
  | part j => e (P j)
  | mark j k => Pt.mark (bx j) k
  | dart j k => Pt.dart (bx j) k
  | leg j s => Pt.leg (cp j) s

end Loc

/-- A block of slices can be read below the state `S`: the points `P j` hang in `S`, are
different and are not partners of each other, and the names `bx j` of the boxes and `cp j` of the
caps of the block are different and fresh for `S`. -/
structure IsLocal (S : St) {h b c : ℕ} (P : Fin h → Pt) (bx : Fin b → ℕ) (cp : Fin c → ℕ) :
    Prop where
  wf : WF S
  mem : ∀ j, P j ∈ S.row
  inj : Function.Injective P
  apart : ∀ j j', S.e (P j) ≠ P j'
  bx_inj : Function.Injective bx
  cp_inj : Function.Injective cp
  box : ∀ j k, S.e (Pt.mark (bx j) k) = Pt.dart (bx j) k ∧ Pt.mark (bx j) k ∉ S.row
  cap : ∀ j s, S.e (Pt.leg (cp j) s) = Pt.leg (cp j) (!s) ∧ Pt.leg (cp j) s ∉ S.row

namespace IsLocal

variable {S : St} {h b c : ℕ} {P : Fin h → Pt} {bx : Fin b → ℕ} {cp : Fin c → ℕ}

theorem apply_dart (H : IsLocal S P bx cp) (j : Fin b) (k : ZMod 4) :
    S.e (Pt.dart (bx j) k) = Pt.mark (bx j) k := by
  rw [← (H.box j k).1, H.wf.pairing.1]

theorem injective (H : IsLocal S P bx cp) : Function.Injective (Loc.pt P S.e bx cp) := by
  have he := H.wf.pairing.1
  have hm := H.wf.marker
  have key1 : ∀ (j : Fin h) (x : Pt), x ∉ S.row → P j ≠ x := fun j x hx hh => hx (hh ▸ H.mem j)
  have key2 : ∀ (j : Fin h) (x : Pt), S.e x ∉ S.row → S.e (P j) ≠ x := fun j x hx hh =>
    hx (by rw [← hh, he]; exact H.mem j)
  have hdart : ∀ c k, Pt.dart c k ∉ S.row := fun c k hh => hm _ hh c k rfl
  rintro (j | j | ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, s⟩) (j' | j' | ⟨j', k'⟩ | ⟨j', k'⟩ | ⟨j', s'⟩) hh <;>
    simp only [Loc.pt] at hh
  · rw [H.inj hh]
  · exact absurd hh.symm (H.apart j' j)
  · exact absurd hh (key1 j _ (H.box j' k').2)
  · exact absurd hh (key1 j _ (hdart _ _))
  · exact absurd hh (key1 j _ (H.cap j' s').2)
  · exact absurd hh (H.apart j j')
  · rw [H.inj (he.injective hh)]
  · exact absurd hh (key2 j _ (by rw [(H.box j' k').1]; exact hdart _ _))
  · exact absurd hh (key2 j _ (by rw [H.apply_dart]; exact (H.box j' k').2))
  · exact absurd hh (key2 j _ (by rw [(H.cap j' s').1]; exact (H.cap j' _).2))
  · exact absurd hh.symm (key1 j' _ (H.box j k).2)
  · exact absurd hh.symm (key2 j' _ (by rw [(H.box j k).1]; exact hdart _ _))
  · injection hh with h1 h2
    rw [H.bx_inj h1, h2]
  · exact absurd hh (by simp)
  · exact absurd hh (by simp)
  · exact absurd hh.symm (key1 j' _ (hdart _ _))
  · exact absurd hh.symm (key2 j' _ (by rw [H.apply_dart]; exact (H.box j k).2))
  · exact absurd hh (by simp)
  · injection hh with h1 h2
    rw [H.bx_inj h1, h2]
  · exact absurd hh (by simp)
  · exact absurd hh.symm (key1 j' _ (H.cap j s).2)
  · exact absurd hh.symm (key2 j' _ (by rw [(H.cap j s).1]; exact (H.cap j _).2))
  · exact absurd hh (by simp)
  · exact absurd hh (by simp)
  · injection hh with h1 h2
    rw [H.cp_inj h1, h2]


theorem frame (H : IsLocal S P bx cp) : Frame (Loc.pt P S.e bx cp) Loc.base S.e S.e := by
  refine Frame.init H.wf.pairing.1 H.injective ?_
  rintro (j | j | ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, s⟩) <;> simp only [Loc.pt, Loc.base]
  · exact H.wf.pairing.1 _
  · exact (H.box j k).1
  · exact H.apply_dart j k
  · exact (H.cap j s).1

/-- The points of the picture that hang in the state are the points `P j` and partners of
these. -/
theorem eq_of_mem_row (H : IsLocal S P bx cp) {x : Loc h b c}
    (hx : Loc.pt P S.e bx cp x ∈ S.row) : (∃ j, x = Loc.hang j) ∨ ∃ j, x = Loc.part j := by
  rcases x with j | j | ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, s⟩
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr ⟨j, rfl⟩
  · exact absurd hx (H.box j k).2
  · exact absurd rfl (H.wf.marker _ hx (bx j) k)
  · exact absurd hx (H.cap j s).2

/-- The points that carry a fresh name other than the names of the block are outside the
picture. -/
theorem notMem_range_of_named (H : IsLocal S P bx cp) {ng : ℕ × Slice Label} (hf : Fresh S ng)
    (hb : ∀ j k, Pt.mark (bx j) k ∉ named ng) (hc : ∀ j s, Pt.leg (cp j) s ∉ named ng) {x : Pt}
    (hx : x ∈ named ng) : x ∉ Set.range (Loc.pt P S.e bx cp) := by
  have he := H.wf.pairing.1
  rintro ⟨(j | j | ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, s⟩), rfl⟩ <;> simp only [Loc.pt] at hx
  · exact (hf _ hx).2 (H.mem j)
  · have h1 := (hf _ hx).1
    rw [he] at h1
    rcases base_named hx with ⟨c', k', h2⟩ | h2
    · exact H.wf.marker _ (H.mem j) c' k' (by rw [h1, h2])
    · exact (hf _ h2).2 (by rw [← h1]; exact H.mem j)
  · exact hb j k hx
  · obtain ⟨ν, i, (_ | _) | ⟨k', lab⟩⟩ := ng
    · exact hx
    · obtain ⟨s, hs⟩ := hx
      exact nomatch hs
    · obtain ⟨t, ht⟩ := hx
      exact nomatch ht
  · exact hc j s hx

/-- A dart of a box other than the boxes of the block is outside the picture or the partner of
a point that hangs. -/
theorem eq_part_of_dart (H : IsLocal S P bx cp) {c' : ℕ} (hc' : ∀ j, bx j ≠ c') {k : ZMod 4}
    {x : Loc h b c} (hx : Loc.pt P S.e bx cp x = Pt.dart c' k) : ∃ j, x = Loc.part j := by
  rcases x with j | j | ⟨j, k'⟩ | ⟨j, k'⟩ | ⟨j, s⟩ <;> simp only [Loc.pt] at hx
  · exact absurd hx (H.wf.marker _ (H.mem j) c' k)
  · exact ⟨j, rfl⟩
  · exact absurd hx (by simp)
  · injection hx with h1 h2
    exact absurd h1 (hc' j)
  · exact absurd hx (by simp)

end IsLocal


/-! ### Cutting the boxes out of a state -/

theorem WF.cut {S : St} (hS : WF S) (d d' : Pt) : WF (cut d d' S) :=
  ⟨hS.pairing.detach d d', hS.nodup, hS.marker⟩

/-- Cutting a pair of darts of other boxes out of the pairing keeps a name fresh. -/
theorem Fresh.cut {S : St} (hS : WF S) {ng : ℕ × Slice Label} (hf : Fresh S ng) {c c' : ℕ}
    {k k' : ZMod 4} (hc : ∀ j, Pt.mark c j ∉ named ng) (hc' : ∀ j, Pt.mark c' j ∉ named ng) :
    Fresh (cut (Pt.dart c k) (Pt.dart c' k') S) ng := by
  intro x hx
  refine ⟨?_, (hf x hx).2⟩
  have h0 := (hf x hx).1
  show detach S.e (Pt.dart c k) (Pt.dart c' k') x = base x
  rw [← h0]
  obtain ⟨ν, i, (_ | _) | ⟨k'', lab⟩⟩ := ng
  · exact absurd hx (by simp [named])
  · obtain ⟨s, rfl⟩ := hx
    refine detach_of_apply_ne hS.pairing.1 (by simp) (by simp) ?_ ?_ <;>
      · rw [h0]; simp [base]
  · obtain ⟨t, rfl⟩ := hx
    refine detach_of_apply_ne hS.pairing.1 (by simp) (by simp) ?_ ?_
    · rw [h0]
      intro hh
      simp only [base, Pt.dart.injEq] at hh
      exact hc t ⟨t, by rw [hh.1]⟩
    · rw [h0]
      intro hh
      simp only [base, Pt.dart.injEq] at hh
      exact hc' t ⟨t, by rw [hh.1]⟩

/-- The state with the boxes of the given names cut out: for each box the darts `0`, `2` and
the darts `1`, `3` are cut out of the pairing, which pulls its two strings straight.  The list
is worked off from its last entry to its first. -/
def cutBoxes : List ℕ → St → St
  | [], S => S
  | c :: ns, S =>
    cut (Pt.dart c 1) (Pt.dart c 3) (cut (Pt.dart c 0) (Pt.dart c 2) (cutBoxes ns S))

theorem WF.cutBoxes {S : St} (hS : WF S) (ns : List ℕ) : WF (cutBoxes ns S) := by
  induction ns with
  | nil => exact hS
  | cons c ns ih => exact (ih.cut _ _).cut _ _

/-- Cutting boxes out of a state commutes with reading named slices of other names. -/
theorem runWord_cutBoxes {S : St} (hS : WF S) {nw : List (ℕ × Slice Label)}
    (hadm : Admissible nw) (hf : ∀ ng ∈ nw, Fresh S ng) (ns : List ℕ)
    (hns : ∀ c ∈ ns, ∀ ng ∈ nw, ∀ j, Pt.mark c j ∉ named ng) :
    runWord nw (cutBoxes ns S) = cutBoxes ns (runWord nw S) ∧
      ∀ ng ∈ nw, Fresh (cutBoxes ns S) ng := by
  induction ns with
  | nil => exact ⟨rfl, hf⟩
  | cons c ns ih =>
    obtain ⟨h1, h2⟩ := ih fun c' hc' => hns c' (List.mem_cons_of_mem _ hc')
    have hc := hns c List.mem_cons_self
    have W := hS.cutBoxes ns
    have h3 : ∀ ng ∈ nw, Fresh (cut (Pt.dart c 0) (Pt.dart c 2) (cutBoxes ns S)) ng :=
      fun ng hng => Fresh.cut W (h2 ng hng) (hc ng hng) (hc ng hng)
    refine ⟨?_, fun ng hng => Fresh.cut (W.cut _ _) (h3 ng hng) (hc ng hng) (hc ng hng)⟩
    show runWord nw (cut (Pt.dart c 1) (Pt.dart c 3) (cut (Pt.dart c 0) (Pt.dart c 2)
      (cutBoxes ns S))) = cut (Pt.dart c 1) (Pt.dart c 3) (cut (Pt.dart c 0) (Pt.dart c 2)
      (cutBoxes ns (runWord nw S)))
    rw [runWord_cut (W.cut _ _) hadm h3 (by simp; decide) hc hc,
      runWord_cut W hadm h2 (by simp; decide) hc hc, h1]

/-- The pairing of a state with boxes cut out is the pairing of its code with the strands
pulled straight through the crossings of these boxes, and the strings that close up are the
strands that close up. -/
theorem Presents.cutBoxes_apply {bn : List ℕ} {fl : List Bool} {F : St} {D : PD}
    (h : Presents bn fl F D) (hnd : bn.Nodup) (cs : List D.Crossing) :
    (∀ d : D.Dart, (cutBoxes (cs.map fun c : D.Crossing => bn.getD (c : ℕ) 0) F).e (pt bn d) =
        pt bn (D.straightened cs d)) ∧
      (cutBoxes (cs.map fun c : D.Crossing => bn.getD (c : ℕ) 0) F).loops =
        F.loops + D.closedStrands cs := by
  have hinj : Function.Injective (pt bn : D.Dart → Pt) := pt_injective hnd (le_of_eq h.num)
  induction cs with
  | nil => exact ⟨fun d => h.edge d, rfl⟩
  | cons c cs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set T := cutBoxes (cs.map fun c : D.Crossing => bn.getD (c : ℕ) 0) F with hT
    have e1 : ∀ d : D.Dart, detach T.e (pt bn (c, 0)) (pt bn (c, 2)) (pt bn d) =
        pt bn (detach (D.straightened cs) (c, 0) (c, 2) d) := fun d =>
      detach_map hinj ih1 (c, 0) (c, 2) d
    refine ⟨fun d => ?_, ?_⟩
    · exact detach_map hinj e1 (c, 1) (c, 3) d
    · show T.loops + (if T.e (pt bn (c, 0)) = pt bn (c, 2) then 1 else 0) +
          (if detach T.e (pt bn (c, 0)) (pt bn (c, 2)) (pt bn (c, 1)) = pt bn (c, 3) then 1
            else 0) = F.loops + (D.closedStrands cs +
          (if D.straightened cs (c, 0) = (c, 2) then 1 else 0) +
          (if detach (D.straightened cs) (c, 0) (c, 2) (c, 1) = (c, 3) then 1 else 0))
      rw [ih2, ih1, e1, if_congr hinj.eq_iff rfl rfl, if_congr hinj.eq_iff rfl rfl]
      omega

/-- A code that has the arcs of a state with some boxes cut out is the code of the state with
the crossings of these boxes erased. -/
theorem Presents.erases {bn bn' : List ℕ} {fl fl' : List Bool} {F F' : St} {D D' : PD}
    (hD : Presents bn fl F D) (hD' : Presents bn' fl' F' D') (hnd : bn.Nodup)
    (hnd' : bn'.Nodup) (cs : List D.Crossing) (f : D'.Crossing → D.Crossing)
    (hname : ∀ x, bn.getD (f x) 0 = bn'.getD x 0)
    (hflag : ∀ x, fl.getD (f x) false = fl'.getD x false)
    (hcs : ∀ b, b ∈ cs ↔ ∀ x, f x ≠ b)
    (he : ∀ (x : D'.Crossing) (k : ZMod 4),
      (cutBoxes (cs.map fun c : D.Crossing => bn.getD (c : ℕ) 0) F).e (Pt.dart (bn'.getD x 0) k) =
        F'.e (Pt.dart (bn'.getD x 0) k))
    (hl : (cutBoxes (cs.map fun c : D.Crossing => bn.getD (c : ℕ) 0) F).loops = F'.loops) :
    D.Erases cs D' := by
  obtain ⟨hc1, hc2⟩ := hD.cutBoxes_apply hnd cs
  have hinj : Function.Injective (pt bn : D.Dart → Pt) := pt_injective hnd (le_of_eq hD.num)
  refine ⟨f, fun _ => 0, ?_, ?_, hcs, fun x i => ?_, fun x i => ?_⟩
  · rw [hD'.loops, ← hl, hc2, hD.loops]
  · intro x y hxy
    have h1 : bn'.getD x 0 = bn'.getD y 0 := by rw [← hname, ← hname, hxy]
    have hx : (x : ℕ) < bn'.length := hD'.num ▸ x.2
    have hy : (y : ℕ) < bn'.length := hD'.num ▸ y.2
    rw [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy] at h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd').1 h1)
  · apply hinj
    rw [add_zero, add_zero, ← hc1]
    have h2 := hD'.edge (x, i)
    simp only [pt, hname]
    rw [he, h2]
  · rw [add_zero, hD.isOver, hD'.isOver]
    simp only [PD.overOfOdd, hflag]


/-! ### Erasing the boxes of a block of slices -/

theorem length_boxFlags (nw : List (ℕ × Slice Label)) :
    (boxFlags (nw.map Prod.snd)).length = (boxNames nw).length := by
  induction nw with
  | nil => rfl
  | cons ng nw ih =>
    obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng
    · simpa [boxFlags, boxNames] using ih
    · simpa [boxFlags, boxNames] using ih
    · cases lab <;> simpa [boxFlags, boxNames] using ih

/-- **Erasing the boxes of a block.**  Let `D` and `D'` be codes that have the arcs of the
states read off two lists of named slices which differ in a block: `nb` in the first list and
`nb'`, without boxes, in the second.  If the state read off the first list up to and including
its block, with the boxes of the block cut out, corresponds to the state read off the second list
up to and including its block, with as many closed strings, by a permutation that fixes the
points with the names of the slices after the block and the darts of the boxes outside the
block, then `D'` is `D` with the crossings of the boxes of the block erased. -/
theorem Presents.erases_block {nu nb nb' nv : List (ℕ × Slice Label)} {D D' : PD}
    (hadm : Admissible (nu ++ nb ++ nv)) (hadm' : Admissible (nu ++ nb' ++ nv))
    (hD : Presents (boxNames (nu ++ nb ++ nv)) (boxFlags ((nu ++ nb ++ nv).map Prod.snd))
      (runWord (nu ++ nb ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ nb' ++ nv)) (boxFlags ((nu ++ nb' ++ nv).map Prod.snd))
      (runWord (nu ++ nb' ++ nv) init) D')
    (hnb' : boxNames nb' = []) {π : Equiv.Perm Pt} {L : Set Pt}
    (hsim : Sim π L (cutBoxes (boxNames nb) (runWord nb (runWord nu init)))
      (runWord nb' (runWord nu init)))
    (hnamed : ∀ ng ∈ nv, ∀ x ∈ named ng, x ∈ L ∧ π x = x)
    (hdart : ∀ c ∈ boxNames (nu ++ nv), ∀ k, Pt.dart c k ∈ L ∧ π (Pt.dart c k) = Pt.dart c k)
    (hloops : (cutBoxes (boxNames nb) (runWord nb (runWord nu init))).loops =
      (runWord nb' (runWord nu init)).loops) :
    ∃ cs : List D.Crossing,
      cs.map (fun c : D.Crossing => (c : ℕ)) =
        List.range' (boxNames nu).length (boxNames nb).length ∧
        D.Erases cs D' := by
  set a := (boxNames nu).length with ha
  set m := (boxNames nb).length with hm
  have hbn : boxNames (nu ++ nb ++ nv) = boxNames nu ++ boxNames nb ++ boxNames nv := by
    rw [boxNames_append, boxNames_append]
  have hbn' : boxNames (nu ++ nb' ++ nv) = boxNames nu ++ boxNames nv := by
    rw [boxNames_append, boxNames_append, hnb', List.append_nil]
  have hfl : boxFlags ((nu ++ nb ++ nv).map Prod.snd) = boxFlags (nu.map Prod.snd) ++
      boxFlags (nb.map Prod.snd) ++ boxFlags (nv.map Prod.snd) := by
    rw [List.map_append, List.map_append, boxFlags_append, boxFlags_append]
  have hflb : boxFlags (nb'.map Prod.snd) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [length_boxFlags, hnb']
    rfl
  have hfl' : boxFlags ((nu ++ nb' ++ nv).map Prod.snd) = boxFlags (nu.map Prod.snd) ++
      boxFlags (nv.map Prod.snd) := by
    rw [List.map_append, List.map_append, boxFlags_append, boxFlags_append, hflb,
      List.append_nil]
  have hnum : D.numCrossings = a + m + (boxNames nv).length := by
    rw [hD.num, hbn]
    simp [ha, hm, Nat.add_assoc]
  have hnum' : D'.numCrossings = a + (boxNames nv).length := by
    rw [hD'.num, hbn']
    simp [ha]
  -- the states
  set S₀ := runWord nu init with hS₀
  set S₁ := runWord nb S₀ with hS₁
  set S₂ := runWord nb' S₀ with hS₂
  have hF : runWord (nu ++ nb ++ nv) init = runWord nv S₁ := by
    rw [runWord_append, runWord_append]
  have hF' : runWord (nu ++ nb' ++ nv) init = runWord nv S₂ := by
    rw [runWord_append, runWord_append]
  have W₁ : WF S₁ := by
    have := wf_runWord_init hadm.left
    rwa [runWord_append] at this
  have hfr₁ : ∀ ng ∈ nv, Fresh S₁ ng := fun ng hng => by
    have := fresh_runWord_init hadm hng
    rwa [runWord_append] at this
  have hfr₂ : ∀ ng ∈ nv, Fresh S₂ ng := fun ng hng => by
    have := fresh_runWord_init hadm' hng
    rwa [runWord_append] at this
  have hns : ∀ c ∈ boxNames nb, ∀ ng ∈ nv, ∀ j, Pt.mark c j ∉ named ng := by
    intro c hc ng hng j hj
    obtain ⟨ng', h1, h2⟩ := mem_boxNames hc
    exact Set.disjoint_left.1 (hadm.disjoint (List.mem_append_right _ h1) hng) (h2 j) hj
  obtain ⟨hcut, -⟩ := runWord_cutBoxes W₁ hadm.right hfr₁ (boxNames nb) hns
  obtain ⟨L', -, hdart', hsim', hlp⟩ := hsim.runWord hadm.right fun ng hng x hx =>
    ⟨(hnamed ng hng x hx).1, (hnamed ng hng x hx).2, (hfr₂ ng hng x hx).2⟩
  rw [hcut] at hsim' hlp
  rw [hF] at hD
  rw [hF'] at hD'
  -- the crossings of the block
  have hlt : ∀ t ∈ List.range' a m, t < D.numCrossings := fun t ht => by
    rw [List.mem_range'_1] at ht
    omega
  let cs : List D.Crossing := (List.range' a m).pmap (fun t ht => ⟨t, ht⟩) hlt
  have hcsval : cs.map (fun c : D.Crossing => (c : ℕ)) = List.range' a m := by
    simp only [cs, List.map_pmap]
    exact (List.pmap_eq_map ..).trans (List.map_id _)
  have hcsmem : ∀ b : D.Crossing, b ∈ cs ↔ a ≤ (b : ℕ) ∧ (b : ℕ) < a + m := by
    intro b
    simp only [cs, List.mem_pmap, List.mem_range'_1]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hb
      exact ⟨b, hb, rfl⟩
  have hnames : cs.map (fun c : D.Crossing => (boxNames (nu ++ nb ++ nv)).getD (c : ℕ) 0) =
      boxNames nb := by
    have h1 : cs.map (fun c : D.Crossing => (boxNames (nu ++ nb ++ nv)).getD (c : ℕ) 0) =
        (cs.map fun c : D.Crossing => (c : ℕ)).map
          fun t => (boxNames (nu ++ nb ++ nv)).getD t 0 := by
      rw [List.map_map]
      rfl
    rw [h1, hcsval, hbn]
    apply List.ext_getElem
    · simp [hm]
    · intro t h1 h2
      simp only [List.length_map, List.length_range'] at h1
      simp only [List.getElem_map, List.getElem_range', one_mul]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by omega)]
      simp [ha]
  let f : D'.Crossing → D.Crossing := fun x =>
    ⟨if (x : ℕ) < a then x else x + m, by have := x.2; split_ifs <;> omega⟩
  refine ⟨cs, hcsval, hD.erases hD' (nodup_boxNames hadm) (nodup_boxNames hadm') cs f
    (fun x => ?_) (fun x => ?_) (fun b => ?_) (fun x k => ?_) ?_⟩
  · have hx := x.2
    rw [hbn, hbn']
    by_cases hxa : (x : ℕ) < a
    · simp only [f, if_pos hxa]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega),
        List.getElem_append_left (by omega)]
    · simp only [f, if_neg hxa]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_append_right (by omega)]
      congr 1
      simp
      omega
  · have hx := x.2
    have l1 := length_boxFlags nu
    have l2 := length_boxFlags nb
    have l3 := length_boxFlags nv
    rw [hfl, hfl']
    by_cases hxa : (x : ℕ) < a
    · simp only [f, if_pos hxa]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega),
        List.getElem_append_left (by omega)]
    · simp only [f, if_neg hxa]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_append_right (by omega)]
      congr 1
      simp
      omega
  · rw [hcsmem]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      have := congrArg Fin.val hx
      simp only [f] at this
      split_ifs at this <;> omega
    · intro h
      by_contra hcon
      have hb := b.2
      by_cases hba : (b : ℕ) < a
      · exact h ⟨b, by omega⟩ (Fin.ext (by simp [f, hba]))
      · have hbm : a + m ≤ (b : ℕ) := by omega
        refine h ⟨b - m, by omega⟩ (Fin.ext ?_)
        have : ¬ ((b : ℕ) - m < a) := by omega
        simp only [f, if_neg this]
        omega
  · rw [hnames]
    have hxmem : (boxNames (nu ++ nb' ++ nv)).getD (x : ℕ) 0 ∈ boxNames (nu ++ nv) := by
      rw [hbn', List.getD_eq_getElem _ _ (by have := x.2; simp; omega)]
      rw [boxNames_append]
      exact List.getElem_mem _
    obtain ⟨h1, h2⟩ := hdart _ hxmem k
    have h3 := hsim'.agree _ (hdart' _ _ h1)
    rw [h2] at h3
    rw [h3]
    have h4 := hD'.edge (x, k)
    rw [h4]
    have hemem : (boxNames (nu ++ nb' ++ nv)).getD ((D'.edge (x, k)).1 : ℕ) 0 ∈
        boxNames (nu ++ nv) := by
      rw [hbn', List.getD_eq_getElem _ _ (by have := (D'.edge (x, k)).1.2; simp; omega)]
      rw [boxNames_append]
      exact List.getElem_mem _
    exact (hdart _ hemem _).2
  · rw [hnames]
    omega


/-! ### Reading a block of slices in a finite picture -/

/-- The state `S` seen through a window: its pairing has the picture `τ`, the points that hang
are those of the list `lrow`, then the points of the picture with the indices `T`, then those of
the list `r`, and `n` strings have closed up besides `n₀`. -/
structure Window {β : Type} (φ : β → Pt) (e₀ : Pt → Pt) (lrow r : List Pt) (n₀ : ℕ)
    (τ : β → β) (T : List β) (n : ℕ) (S : St) : Prop where
  frame : Frame φ τ e₀ S.e
  pairing : IsPairing S.e
  row : S.row = lrow ++ T.map φ ++ r
  loops : S.loops = n₀ + n

namespace Window

variable {β : Type} [DecidableEq β] {φ : β → Pt} {e₀ : Pt → Pt} {lrow r : List Pt} {n₀ : ℕ}
  {τ : β → β} {T : List β} {n : ℕ} {S : St}

omit [DecidableEq β] in
/-- A cap is read in the window. -/
theorem capStep (w : Window φ e₀ lrow r n₀ τ T n S) {i t : ℕ} (hl : lrow.length = i)
    (T₁ T₂ : List β) (hT : T = T₁ ++ T₂) (ht : T₁.length = t) {m : ℕ} (jf jt : β)
    (hf : φ jf = Pt.leg m false) (htr : φ jt = Pt.leg m true) :
    Window φ e₀ lrow r n₀ τ (T₁ ++ jf :: jt :: T₂) n (Model.capStep m (i + t) S) := by
  have hrow : S.row = (lrow ++ T₁.map φ) ++ (T₂.map φ ++ r) := by
    rw [w.row, hT]; simp
  rw [capStep_of_row m hrow (by simp [hl, ht])]
  exact ⟨w.frame, w.pairing, by simp [hf, htr], w.loops⟩

/-- A cup is read in the window. -/
theorem cupStep (w : Window φ e₀ lrow r n₀ τ T n S) {i t : ℕ} (hl : lrow.length = i)
    (T₁ T₂ : List β) {a b : β} (hT : T = T₁ ++ a :: b :: T₂) (ht : T₁.length = t) :
    Window φ e₀ lrow r n₀ (detach τ a b) (T₁ ++ T₂) (n + if τ a = b then 1 else 0)
      (Model.cupStep (i + t) S) := by
  have hrow : S.row = (lrow ++ T₁.map φ) ++ φ a :: φ b :: (T₂.map φ ++ r) := by
    rw [w.row, hT]; simp
  rw [cupStep_of_row hrow (by simp [hl, ht])]
  refine ⟨w.frame.detach w.pairing.1 a b, w.pairing.detach _ _, by simp, ?_⟩
  show S.loops + _ = _
  rw [w.loops, if_congr (w.frame.apply_eq_iff a b) rfl rfl, Nat.add_assoc]

/-- A box is read in the window. -/
theorem boxStep (w : Window φ e₀ lrow r n₀ τ T n S) {i t : ℕ} (hl : lrow.length = i)
    (T₁ T₂ : List β) {a b : β} (hT : T = T₁ ++ a :: b :: T₂) (ht : T₁.length = t) {c : ℕ}
    (m₀ m₁ m₂ m₃ : β) (h₀ : φ m₀ = Pt.mark c 0) (h₁ : φ m₁ = Pt.mark c 1)
    (h₂ : φ m₂ = Pt.mark c 2) (h₃ : φ m₃ = Pt.mark c 3) :
    Window φ e₀ lrow r n₀ (detach (detach τ a m₀) b m₃) (T₁ ++ m₁ :: m₂ :: T₂) n
      (Model.boxStep c (i + t) S) := by
  have hrow : S.row = (lrow ++ T₁.map φ) ++ φ a :: φ b :: (T₂.map φ ++ r) := by
    rw [w.row, hT]; simp
  rw [boxStep_of_row c hrow (by simp [hl, ht]), ← h₀, ← h₃]
  refine ⟨(w.frame.detach w.pairing.1 a m₀).detach (w.pairing.detach _ _).1 b m₃,
    (w.pairing.detach _ _).detach _ _, by simp [h₁, h₂], w.loops⟩

/-- A pair of points of the picture is cut out of the pairing. -/
theorem cut (w : Window φ e₀ lrow r n₀ τ T n S) (a b : β) :
    Window φ e₀ lrow r n₀ (detach τ a b) T (n + if τ a = b then 1 else 0)
      (Model.cut (φ a) (φ b) S) := by
  refine ⟨w.frame.detach w.pairing.1 a b, w.pairing.detach _ _, w.row, ?_⟩
  show S.loops + _ = _
  rw [w.loops, if_congr (w.frame.apply_eq_iff a b) rfl rfl, Nat.add_assoc]

omit [DecidableEq β] in
/-- Two states seen through the same window have as many closed strings as their windows
show. -/
theorem loops_eq (w : Window φ e₀ lrow r n₀ τ T n S) {τ' : β → β} {T' : List β} {n' : ℕ}
    {S' : St} (w' : Window φ e₀ lrow r n₀ τ' T' n' S') (h : n = n') : S.loops = S'.loops := by
  rw [w.loops, w'.loops, h]

end Window

/-- The partner of a point does not change when named slices are read, if neither the point nor
its partner hangs or carries one of the names. -/
theorem runWord_e_of {S : St} (hS : WF S) {nw : List (ℕ × Slice Label)} (hadm : Admissible nw)
    (hf : ∀ ng ∈ nw, Fresh S ng) {x : Pt} (hx : x ∉ S.row) (hex : S.e x ∉ S.row)
    (hx' : ∀ ng ∈ nw, x ∉ named ng) (hex' : ∀ ng ∈ nw, S.e x ∉ named ng) :
    (runWord nw S).e x = S.e x := by
  induction nw generalizing S with
  | nil => rfl
  | cons ng nw ih =>
    rw [Admissible, List.pairwise_cons] at hadm
    have h1 : (Model.step S ng).e x = S.e x :=
      step_e_of hS hx (hx' ng List.mem_cons_self) hex (hex' ng List.mem_cons_self)
    rw [runWord_cons, ih (hS.step fun y hy => (hf ng List.mem_cons_self y hy).2) hadm.2
      (fun ng' h' => Fresh.step hS (hf ng' (List.mem_cons_of_mem _ h')) (hadm.1 ng' h'))
      (fun hh => ?_) (fun hh => ?_) (fun ng' h' => hx' ng' (List.mem_cons_of_mem _ h'))
      (fun ng' h' => by rw [h1]; exact hex' ng' (List.mem_cons_of_mem _ h')), h1]
    · rcases mem_row_step hh with hh | hh
      · exact hx hh
      · exact hx' ng List.mem_cons_self hh
    · rw [h1] at hh
      rcases mem_row_step hh with hh | hh
      · exact hex hh
      · exact hex' ng List.mem_cons_self hh


theorem dart_notMem_named (c : ℕ) (k : ZMod 4) (ng : ℕ × Slice Label) :
    Pt.dart c k ∉ named ng := by
  obtain ⟨ν, i, (_ | _) | ⟨k', lab⟩⟩ := ng
  · exact fun h => h
  · rintro ⟨s, hs⟩
    exact nomatch hs
  · rintro ⟨t, ht⟩
    exact nomatch ht

namespace IsLocal

variable {S : St} {h b c : ℕ} {P : Fin h → Pt} {bx : Fin b → ℕ} {cp : Fin c → ℕ}

/-- The points that hang beside the window are outside the picture or partners of points that
hang in the window. -/
theorem eq_part_of_mem (H : IsLocal S P bx cp) {lrow r : List Pt} {T₀ : List (Loc h b c)}
    (hrow₀ : S.row = lrow ++ T₀.map (Loc.pt P S.e bx cp) ++ r) (hT₀ : ∀ j, Loc.hang j ∈ T₀)
    {x : Loc h b c} (hx : Loc.pt P S.e bx cp x ∈ lrow ++ r) : ∃ j, x = Loc.part j := by
  have hmem : Loc.pt P S.e bx cp x ∈ S.row := by
    rw [hrow₀]
    rcases List.mem_append.1 hx with h' | h'
    · exact List.mem_append_left _ (List.mem_append_left _ h')
    · exact List.mem_append_right _ h'
  rcases H.eq_of_mem_row hmem with ⟨j, rfl⟩ | hj
  · exfalso
    have hnd := H.wf.nodup
    rw [hrow₀] at hnd
    have h1 : Loc.pt P S.e bx cp (Loc.hang j) ∈ T₀.map (Loc.pt P S.e bx cp) :=
      List.mem_map_of_mem (hT₀ j)
    rcases List.mem_append.1 hx with h' | h'
    · exact (List.disjoint_of_nodup_append (List.nodup_append.1 hnd).1) h' h1
    · exact (List.disjoint_of_nodup_append hnd) (List.mem_append_right _ h1) h'
  · exact hj

/-- **Two readings of a block correspond.**  Two states seen through the same window, whose
pictures correspond by a permutation `σ` of the indices on a set `J` of indices, correspond as
states. -/
theorem sim (H : IsLocal S P bx cp) {lrow r : List Pt} {T₀ : List (Loc h b c)}
    (hrow₀ : S.row = lrow ++ T₀.map (Loc.pt P S.e bx cp) ++ r) (hT₀ : ∀ j, Loc.hang j ∈ T₀)
    {n₀ : ℕ} {τ₁ τ₂ : Loc h b c → Loc h b c} {T₁ T₂ : List (Loc h b c)} {n₁ n₂ : ℕ}
    {S₁ S₂ : St} (w₁ : Window (Loc.pt P S.e bx cp) S.e lrow r n₀ τ₁ T₁ n₁ S₁)
    (w₂ : Window (Loc.pt P S.e bx cp) S.e lrow r n₀ τ₂ T₂ n₂ S₂) (W₂ : WF S₂)
    (σ : Equiv.Perm (Loc h b c)) (J : Set (Loc h b c)) (hJ : ∀ j ∈ J, τ₂ j ∈ J)
    (hσ : ∀ j ∈ J, τ₁ (σ j) = σ (τ₂ j)) (hT : T₁ = T₂.map σ) (hTJ : ∀ j ∈ T₂, j ∈ J)
    (hpart : ∀ j, Loc.part j ∈ J ∧ σ (Loc.part j) = Loc.part j) :
    Sim (liftPerm H.injective σ)
      ((Set.range (Loc.pt P S.e bx cp))ᶜ ∪ Loc.pt P S.e bx cp '' J) S₁ S₂ := by
  subst hT
  have hfix : ∀ l' : List Pt, (∀ y ∈ l', y ∈ lrow ++ r) →
      l'.map (liftPerm H.injective σ) = l' := fun l' hl' =>
    map_liftPerm_eq_self H.injective σ l' fun j hj => by
      obtain ⟨j', rfl⟩ := H.eq_part_of_mem hrow₀ hT₀ (hl' _ hj)
      exact (hpart j').2
  refine Frame.sim w₁.frame w₂.frame w₁.pairing W₂ σ J hJ hσ ?_ fun j hj => ?_
  · rw [w₁.row, w₂.row, List.map_append, List.map_append,
      hfix lrow fun y hy => List.mem_append_left _ hy,
      hfix r fun y hy => List.mem_append_right _ hy, List.map_map, List.map_map]
    congr 2
    exact List.map_congr_left fun j _ => (liftPerm_apply H.injective σ j).symm
  · rw [w₂.row] at hj
    rcases List.mem_append.1 hj with hj | hj
    · rcases List.mem_append.1 hj with hj | hj
      · obtain ⟨j', rfl⟩ := H.eq_part_of_mem hrow₀ hT₀ (List.mem_append_left _ hj)
        exact (hpart j').1
      · obtain ⟨j', hj', hjj⟩ := List.mem_map.1 hj
        rw [← H.injective hjj]
        exact hTJ j' hj'
    · obtain ⟨j', rfl⟩ := H.eq_part_of_mem hrow₀ hT₀ (List.mem_append_right _ hj)
      exact (hpart j').1

/-- The points that carry a fresh name other than the names of the block are points of
comparison, fixed by the permutation. -/
theorem named_mem (H : IsLocal S P bx cp) (σ : Equiv.Perm (Loc h b c)) (J : Set (Loc h b c))
    {ng : ℕ × Slice Label} (hf : Fresh S ng) (hb : ∀ j k, Pt.mark (bx j) k ∉ named ng)
    (hc : ∀ j s, Pt.leg (cp j) s ∉ named ng) {x : Pt} (hx : x ∈ named ng) :
    x ∈ (Set.range (Loc.pt P S.e bx cp))ᶜ ∪ Loc.pt P S.e bx cp '' J ∧
      liftPerm H.injective σ x = x :=
  ⟨Or.inl (H.notMem_range_of_named hf hb hc hx),
    liftPerm_of_notMem _ _ (H.notMem_range_of_named hf hb hc hx)⟩

/-- The darts of the boxes other than those of the block are points of comparison, fixed by
the permutation. -/
theorem dart_mem (H : IsLocal S P bx cp) (σ : Equiv.Perm (Loc h b c)) (J : Set (Loc h b c))
    (hpart : ∀ j, Loc.part j ∈ J ∧ σ (Loc.part j) = Loc.part j) {c' : ℕ}
    (hc' : ∀ j, bx j ≠ c') (k : ZMod 4) :
    Pt.dart c' k ∈ (Set.range (Loc.pt P S.e bx cp))ᶜ ∪ Loc.pt P S.e bx cp '' J ∧
      liftPerm H.injective σ (Pt.dart c' k) = Pt.dart c' k := by
  by_cases hr : Pt.dart c' k ∈ Set.range (Loc.pt P S.e bx cp)
  · obtain ⟨x, hx⟩ := hr
    obtain ⟨j, rfl⟩ := H.eq_part_of_dart hc' hx
    rw [← hx]
    exact ⟨Or.inr ⟨_, (hpart j).1, rfl⟩, by rw [liftPerm_apply, (hpart j).2]⟩
  · exact ⟨Or.inl hr, liftPerm_of_notMem _ _ hr⟩

end IsLocal

end Model

end BMW

end PlanarAlgebraB
