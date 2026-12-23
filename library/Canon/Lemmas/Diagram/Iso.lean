import Canon.Diagram.Basic
import Mathlib.Algebra.Group.End
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Relabellings, mirror images and added components of a combinatorial link diagram

`Diagram.PD.Iso D D'` says that two codes differ by a relabelling of the crossings and a rotation
of the four dart labels at each crossing.  This file records the data of such a relabelling as
`Diagram.PD.IsIsoVia D D' e r` and proves that everything read off a diagram is unchanged by it.
It also describes the states of the mirror image of a diagram, and of a diagram with further
components without crossings.

## Relabellings

* `Diagram.PD.iso_iff`, `Diagram.PD.Iso.refl`, `Diagram.PD.Iso.symm`, `Diagram.PD.Iso.trans`:
  relabelling is an equivalence relation.
* `Diagram.PD.IsIsoVia.dartEquiv`: the bijection of darts, which commutes with `edge`, `rot`,
  `opp` and the smoothings, and preserves `isOver`.
* `Diagram.PD.IsIsoVia.numCircles_eq`: a state and its pull-back give the same number of circles.
* `Diagram.PD.IsIsoVia.numComponents_eq`, `numFaces_eq`, `numPieces_eq`, `isPlanar_iff`.
* `Diagram.PD.IsIsoVia.mapOrientation`: transport of an orientation, with
  `Diagram.PD.IsIsoVia.sign_mapOrientation` and `Diagram.PD.IsIsoVia.writhe_mapOrientation`.
* `Diagram.PD.IsIsoVia.mirror`, `Diagram.PD.IsIsoVia.crossingChange`: the relabelling also relates
  the mirror images, and the diagrams with corresponding crossings changed.
* `Diagram.PD.Iso.sum_state_eq`: a sum over the states of a function of the numbers of
  `A`-smoothings, `B`-smoothings and circles is unchanged by a relabelling.

## Mirror images

The mirror image of a diagram has the same arcs and every crossing changed.  The `A`-smoothing of
a crossing of the mirror image is the `B`-smoothing of the crossing of the diagram, so a state of
the mirror image has the circles of the complementary state of the diagram.

* `Diagram.PD.mirror_numCircles`: `D.mirror.numCircles s = D.numCircles fun c => !s c`.
* `Diagram.PD.mirror_sum_state`: a sum over the states of the mirror image of a function of the
  numbers of `A`-smoothings, `B`-smoothings and circles is the sum over the states of the diagram
  with the two numbers of smoothings exchanged.
* `Diagram.PD.mirror_sign`, `Diagram.PD.mirror_writhe`: an orientation of the mirror image with
  the directions of an orientation of the diagram has the opposite local writhes and writhe.

## Components without crossings

Adding `k` simple closed curves without crossings to a diagram `D` gives the code
`{ D with loops := D.loops + k }`, with the crossings, arcs and states of `D`.

* `Diagram.PD.numCircles_loops_add`: every state has `k` more circles.
* `Diagram.PD.numComponents_loops_add`: the diagram has `k` more components.
* `Diagram.PD.isPlanar_loops_add_iff`: planarity is not affected.
-/

namespace Diagram

/-- The number of cycles of a permutation is the number of classes of the relation of lying on
one cycle. -/
theorem numCycles_eq_natCard_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    numCycles σ = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  unfold numCycles
  exact Fintype.card_eq_nat_card

/-- Two permutations intertwined by a bijection have the same number of cycles. -/
theorem numCycles_eq_of_conj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (f : α ≃ β) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (h : ∀ a, τ (f a) = f (σ a)) : numCycles σ = numCycles τ := by
  have hτ : τ = f.permCongrHom σ := by
    ext b
    have := h (f.symm b)
    simpa [Equiv.permCongrHom] using this
  have hpow : ∀ (i : ℤ) (a : α), (τ ^ i) (f a) = f ((σ ^ i) a) := by
    intro i a
    rw [hτ, ← map_zpow]
    simp [Equiv.permCongrHom]
  rw [numCycles_eq_natCard_sameCycle σ, numCycles_eq_natCard_sameCycle τ]
  refine Nat.card_congr (Quotient.congr f ?_)
  intro a b
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [hpow, hi]⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, f.injective (by rw [← hpow, hi])⟩

namespace PD

/-- The data of a relabelling from `D` to `D'`: a bijection `e` of the crossings and a rotation
`r c` of the dart labels at each crossing `c`, such that the two codes have the same number of
components without crossings, arcs go to arcs and over strands to over strands. -/
def IsIsoVia (D D' : PD) (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) : Prop :=
  D.loops = D'.loops ∧
    (∀ c i, D'.edge (e c, i + r c) =
      (e (D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1)) ∧
    ∀ c i, D'.isOver (e c, i + r c) = D.isOver (c, i)

/-- Two codes are related by `Diagram.PD.Iso` exactly when some relabelling carries one to the
other. -/
theorem iso_iff (D D' : PD) : D.Iso D' ↔ ∃ e r, D.IsIsoVia D' e r := by
  constructor
  · rintro ⟨hl, e, r, he, ho⟩
    exact ⟨e, r, hl, he, ho⟩
  · rintro ⟨e, r, hl, he, ho⟩
    exact ⟨hl, e, r, he, ho⟩

namespace IsIsoVia

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- The bijection of darts given by a relabelling: the dart `(c, i)` goes to `(e c, i + r c)`. -/
def dartEquiv (_h : D.IsIsoVia D' e r) : D.Dart ≃ D'.Dart where
  toFun d := (e d.1, d.2 + r d.1)
  invFun d := (e.symm d.1, d.2 - r (e.symm d.1))
  left_inv d := by simp
  right_inv d := by simp

theorem dartEquiv_apply (h : D.IsIsoVia D' e r) (d : D.Dart) :
    h.dartEquiv d = (e d.1, d.2 + r d.1) := rfl

/-- Related codes have the same number of crossings. -/
theorem numCrossings_eq (_h : D.IsIsoVia D' e r) : D.numCrossings = D'.numCrossings := by
  simpa using Fintype.card_congr e

/-- Related codes have the same number of components without crossings. -/
theorem loops_eq (h : D.IsIsoVia D' e r) : D.loops = D'.loops := h.1

/-- A relabelling carries arcs to arcs. -/
theorem edge_dartEquiv (h : D.IsIsoVia D' e r) (d : D.Dart) :
    D'.edge (h.dartEquiv d) = h.dartEquiv (D.edge d) := h.2.1 d.1 d.2

/-- A relabelling preserves the over strands. -/
theorem isOver_dartEquiv (h : D.IsIsoVia D' e r) (d : D.Dart) :
    D'.isOver (h.dartEquiv d) = D.isOver d := h.2.2 d.1 d.2

/-- A relabelling commutes with the counterclockwise rotation about a crossing. -/
theorem rot_dartEquiv (h : D.IsIsoVia D' e r) (d : D.Dart) :
    D'.rot (h.dartEquiv d) = h.dartEquiv (D.rot d) := by
  simp only [rot, dartEquiv_apply]
  exact Prod.ext rfl (by ring)

/-- A relabelling commutes with passing across a crossing. -/
theorem opp_dartEquiv (h : D.IsIsoVia D' e r) (d : D.Dart) :
    D'.opp (h.dartEquiv d) = h.dartEquiv (D.opp d) := by
  simp only [opp, dartEquiv_apply]
  exact Prod.ext rfl (by ring)

/-- A relabelling carries the smoothing of the pulled-back state to the smoothing of the
state. -/
theorem smooth_dartEquiv (h : D.IsIsoVia D' e r) (s : D'.State) (d : D.Dart) :
    D'.smooth s (h.dartEquiv d) = h.dartEquiv (D.smooth (fun c => s (e c)) d) := by
  have ho := h.isOver_dartEquiv d
  by_cases hc : D.isOver d = s (e d.1)
  · have h1 : D.smooth (fun c => s (e c)) d = (d.1, d.2 + 1) := if_pos hc
    have h2 : D'.smooth s (h.dartEquiv d) = (e d.1, d.2 + r d.1 + 1) :=
      if_pos (ho.trans hc)
    rw [h1, h2, dartEquiv_apply]
    exact Prod.ext rfl (add_right_comm _ _ _)
  · have h1 : D.smooth (fun c => s (e c)) d = (d.1, d.2 - 1) := if_neg hc
    have h2 : D'.smooth s (h.dartEquiv d) = (e d.1, d.2 + r d.1 - 1) :=
      if_neg fun hh => hc (ho.symm.trans hh)
    rw [h1, h2, dartEquiv_apply]
    exact Prod.ext rfl (by ring)

/-- **Circles are preserved by relabelling.**  A state of `D'` and its pull-back to `D` produce
the same number of circles. -/
theorem numCircles_eq (h : D.IsIsoVia D' e r) (s : D'.State) :
    D.numCircles (fun c => s (e c)) = D'.numCircles s := by
  unfold numCircles
  rw [h.loops_eq]
  congr 2
  refine numCycles_eq_of_conj h.dartEquiv _ _ fun d => ?_
  change D'.smooth s (D'.edge (h.dartEquiv d)) =
    h.dartEquiv (D.smooth (fun c => s (e c)) (D.edge d))
  rw [h.edge_dartEquiv, h.smooth_dartEquiv]

/-- Relabelling preserves the number of link components. -/
theorem numComponents_eq (h : D.IsIsoVia D' e r) : D.numComponentsB = D'.numComponentsB := by
  unfold numComponentsB
  rw [h.loops_eq]
  congr 2
  refine numCycles_eq_of_conj h.dartEquiv _ _ fun d => ?_
  change D'.opp (D'.edge (h.dartEquiv d)) = h.dartEquiv (D.opp (D.edge d))
  rw [h.edge_dartEquiv, h.opp_dartEquiv]

/-- Relabelling preserves the number of faces. -/
theorem numFaces_eq (h : D.IsIsoVia D' e r) : D.numFaces = D'.numFaces := by
  unfold numFaces
  refine numCycles_eq_of_conj h.dartEquiv _ _ fun d => ?_
  change D'.rot (D'.edge (h.dartEquiv d)) = h.dartEquiv (D.rot (D.edge d))
  rw [h.edge_dartEquiv, h.rot_dartEquiv]

/-- The crossings reachable from `c` along at most `k` arcs go to the crossings reachable from
the image of `c`. -/
theorem ball_eq (h : D.IsIsoVia D' e r) (c : D.Crossing) (k : ℕ) :
    D'.ball (e c) k = (D.ball c k).image e := by
  induction k with
  | zero => simp [ball]
  | succ k ih =>
    have hstep : ∀ c'' : D.Crossing,
        (Finset.univ.image fun i => (D'.edge (e c'', i)).1) =
          (Finset.univ.image fun i => (D.edge (c'', i)).1).image e := by
      intro c''
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨i - r c'', ?_⟩
        have := h.2.1 c'' (i - r c'')
        rw [sub_add_cancel] at this
        rw [this]
      · rintro ⟨i, rfl⟩
        refine ⟨i + r c'', ?_⟩
        rw [h.2.1 c'' i]
    simp only [ball, ih, Finset.image_union, Finset.image_biUnion, Finset.biUnion_image, hstep]

/-- Relabelling preserves the number of connected pieces. -/
theorem numPieces_eq (h : D.IsIsoVia D' e r) : D.numPieces = D'.numPieces := by
  unfold numPieces
  have h1 : (Finset.univ.image fun c' => D'.ball c' D'.numCrossings) =
      (Finset.univ.image fun c => D.ball c D.numCrossings).image (Finset.image e) := by
    ext B
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨c', rfl⟩
      refine ⟨e.symm c', ?_⟩
      rw [← h.ball_eq, h.numCrossings_eq, Equiv.apply_symm_apply]
    · rintro ⟨c, rfl⟩
      refine ⟨e c, ?_⟩
      rw [h.ball_eq, h.numCrossings_eq]
  rw [h1, Finset.card_image_of_injective _ (Finset.image_injective e.injective)]

/-- Relabelling preserves planarity. -/
theorem isPlanar_iff (h : D.IsIsoVia D' e r) : D.IsPlanar ↔ D'.IsPlanar := by
  unfold IsPlanar
  rw [h.numFaces_eq, h.numCrossings_eq, h.numPieces_eq]

/-- The pull-back of a state along a relabelling has as many crossings with a given smoothing
as the state. -/
theorem card_filter_state (_h : D.IsIsoVia D' e r) (s : D'.State) (b : Bool) :
    (Finset.univ.filter fun c => s (e c) = b).card = (Finset.univ.filter fun c' => s c' = b).card := by
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext c'
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact hc
  · intro hc
    exact ⟨e.symm c', by simpa using hc, by simp⟩

/-- A sum over the states of a function of the number of `A`-smoothings, the number of
`B`-smoothings and the number of circles is unchanged by a relabelling. -/
theorem sum_state_eq {M : Type*} [AddCommMonoid M] (h : D.IsIsoVia D' e r) (F : ℕ → ℕ → ℕ → M) :
    ∑ s : D.State, F (Finset.univ.filter fun c => s c = false).card
        (Finset.univ.filter fun c => s c = true).card (D.numCircles s) =
      ∑ s : D'.State, F (Finset.univ.filter fun c => s c = false).card
        (Finset.univ.filter fun c => s c = true).card (D'.numCircles s) := by
  refine (Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ fun s => ?_).symm
  have hs : (Equiv.arrowCongr e.symm (Equiv.refl Bool)) s = fun c => s (e c) := by
    funext c
    simp [Equiv.arrowCongr]
  rw [hs, h.card_filter_state s false, h.card_filter_state s true, h.numCircles_eq s]

/-- The relabelling inverse to a given one. -/
theorem symm (h : D.IsIsoVia D' e r) : D'.IsIsoVia D e.symm fun c' => -r (e.symm c') := by
  refine ⟨h.1.symm, ?_, ?_⟩
  · intro c' i
    have h1 := h.edge_dartEquiv (h.dartEquiv.symm (c', i))
    rw [Equiv.apply_symm_apply] at h1
    have h2 : h.dartEquiv.symm (D'.edge (c', i)) = D.edge (h.dartEquiv.symm (c', i)) := by
      rw [h1, Equiv.symm_apply_apply]
    have h3 : ∀ d' : D'.Dart, h.dartEquiv.symm d' = (e.symm d'.1, d'.2 + -r (e.symm d'.1)) :=
      fun d' => Prod.ext rfl (sub_eq_add_neg _ _)
    rw [h3, h3] at h2
    exact h2.symm
  · intro c' i
    have h1 := h.isOver_dartEquiv (h.dartEquiv.symm (c', i))
    rw [Equiv.apply_symm_apply] at h1
    have h3 : h.dartEquiv.symm (c', i) = (e.symm c', i + -r (e.symm c')) :=
      Prod.ext rfl (sub_eq_add_neg _ _)
    rw [h3] at h1
    exact h1.symm

/-- The composite of two relabellings. -/
theorem trans {D'' : PD} {e' : D'.Crossing ≃ D''.Crossing} {r' : D'.Crossing → ZMod 4}
    (h : D.IsIsoVia D' e r) (h' : D'.IsIsoVia D'' e' r') :
    D.IsIsoVia D'' (e.trans e') fun c => r c + r' (e c) := by
  have hcomp : ∀ d : D.Dart, h'.dartEquiv (h.dartEquiv d) =
      ((e.trans e') d.1, d.2 + (r d.1 + r' (e d.1))) :=
    fun d => Prod.ext rfl (add_assoc _ _ _)
  refine ⟨h.1.trans h'.1, ?_, ?_⟩
  · intro c i
    have h1 := h'.edge_dartEquiv (h.dartEquiv (c, i))
    rw [h.edge_dartEquiv, hcomp, hcomp] at h1
    exact h1
  · intro c i
    have h1 := h'.isOver_dartEquiv (h.dartEquiv (c, i))
    rw [h.isOver_dartEquiv, hcomp] at h1
    exact h1

/-- The transport of an orientation along a relabelling. -/
def mapOrientation (h : D.IsIsoVia D' e r) (o : D.Orientation) : D'.Orientation where
  out d' := o.out (h.dartEquiv.symm d')
  out_edge d' := by
    have h1 := h.edge_dartEquiv (h.dartEquiv.symm d')
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, Equiv.symm_apply_apply, o.out_edge]
  out_opp d' := by
    have h1 := h.opp_dartEquiv (h.dartEquiv.symm d')
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, Equiv.symm_apply_apply, o.out_opp]
  loopDir i := o.loopDir (Fin.cast h.loops_eq.symm i)

theorem mapOrientation_out (h : D.IsIsoVia D' e r) (o : D.Orientation) (d : D.Dart) :
    (h.mapOrientation o).out (h.dartEquiv d) = o.out d := by
  simp [mapOrientation]

/-- A finite check behind `sign_mapOrientation`: rotating the dart labels at a crossing by `ρ`,
and exchanging the roles of the two strands when `ρ` is odd, does not change the local writhe. -/
theorem sign_rotation_aux : ∀ (ρ : ZMod 4) (b b' x0 x1 : Bool),
    ((decide (0 + ρ = 1 ∨ 0 + ρ = 3) == b') =
      (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == b)) →
    (((if 0 - ρ = 0 then x0 else if 0 - ρ = 1 then x1 else if 0 - ρ = 2 then !x0 else !x1) ==
      (if 1 - ρ = 0 then x0 else if 1 - ρ = 1 then x1 else if 1 - ρ = 2 then !x0 else !x1))
        != b') = ((x0 == x1) != b) := by
  decide

/-- The local writhe of a crossing is preserved by relabelling. -/
theorem sign_mapOrientation (h : D.IsIsoVia D' e r) (o : D.Orientation) (c : D.Crossing) :
    D'.sign (h.mapOrientation o) (e c) = D.sign o c := by
  have hov : (decide (0 + r c = 1 ∨ 0 + r c = 3) == D'.oddOver (e c)) =
      (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == D.oddOver c) := by
    have h0 := h.2.2 c 0
    rwa [isOver_eq, isOver_eq] at h0
  have hout : ∀ j : ZMod 4, (h.mapOrientation o).out (e c, j) =
      (if j - r c = 0 then o.out (c, 0) else if j - r c = 1 then o.out (c, 1)
        else if j - r c = 2 then !o.out (c, 0) else !o.out (c, 1)) := by
    intro j
    have h1 : (h.mapOrientation o).out (e c, j) = o.out (c, j - r c) := by
      have := h.mapOrientation_out o (c, j - r c)
      rw [dartEquiv_apply] at this
      simpa using this
    rw [h1]
    have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
    have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
    have h4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases h4 (j - r c) with hk | hk | hk | hk <;> rw [hk]
    · rw [if_pos rfl]
    · rw [if_neg (by decide), if_pos rfl]
    · rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
      exact h2
    · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      exact h3
  unfold sign
  rw [hout 0, hout 1]
  have key := sign_rotation_aux (r c) (D.oddOver c) (D'.oddOver (e c)) (o.out (c, 0))
    (o.out (c, 1)) hov
  rw [key]

/-- The writhe is preserved by relabelling. -/
theorem writhe_mapOrientation (h : D.IsIsoVia D' e r) (o : D.Orientation) :
    D'.writhe (h.mapOrientation o) = D.writhe o := by
  unfold writhe
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun c _ => h.sign_mapOrientation o c

/-- Relabelling preserves the number of crossings of a given local writhe. -/
theorem card_filter_sign (h : D.IsIsoVia D' e r) (o : D.Orientation) (ε : ℤ) :
    (Finset.univ.filter fun c' => D'.sign (h.mapOrientation o) c' = ε).card =
      (Finset.univ.filter fun c => D.sign o c = ε).card := by
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext c'
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · intro hc
    refine ⟨e.symm c', ?_, by simp⟩
    rw [← h.sign_mapOrientation, Equiv.apply_symm_apply]
    exact hc
  · rintro ⟨c, hc, rfl⟩
    rw [h.sign_mapOrientation]
    exact hc

/-- A relabelling of two diagrams is a relabelling of their mirror images. -/
theorem mirror (h : D.IsIsoVia D' e r) : D.mirror.IsIsoVia D'.mirror e r := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro (c : D.Crossing) i
  have h1 : D'.isOver (e c, i + r c) = D.isOver (c, i) := h.2.2 c i
  change (!D'.isOver (e c, i + r c)) = !D.isOver (c, i)
  rw [h1]

/-- A relabelling of two diagrams is a relabelling of the diagrams obtained by changing a
crossing of the first and the corresponding crossing of the second. -/
theorem crossingChange (h : D.IsIsoVia D' e r) (c : D.Crossing) :
    (D.crossingChange c).IsIsoVia (D'.crossingChange (e c)) e r := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro (c₁ : D.Crossing) i
  have h1 : D'.isOver (e c₁, i + r c₁) = D.isOver (c₁, i) := h.2.2 c₁ i
  change (if e c₁ = e c then !D'.isOver (e c₁, i + r c₁) else D'.isOver (e c₁, i + r c₁)) =
    (if c₁ = c then !D.isOver (c₁, i) else D.isOver (c₁, i))
  by_cases hc : c₁ = c
  · rw [if_pos hc, if_pos (congrArg e hc), h1]
  · rw [if_neg hc, if_neg (fun hh => hc (e.injective hh)), h1]

end IsIsoVia

/-- Every code is a relabelling of itself. -/
theorem Iso.refl (D : PD) : D.Iso D := by
  refine (iso_iff D D).2 ⟨Equiv.refl _, fun _ => 0, rfl, ?_, ?_⟩
  · intro c i
    simp
  · intro c i
    simp

/-- Relabelling is symmetric. -/
theorem Iso.symm {D D' : PD} (h : D.Iso D') : D'.Iso D := by
  obtain ⟨e, r, h⟩ := (iso_iff D D').1 h
  exact (iso_iff D' D).2 ⟨_, _, h.symm⟩

/-- Relabelling is transitive. -/
theorem Iso.trans {D D' D'' : PD} (h : D.Iso D') (h' : D'.Iso D'') : D.Iso D'' := by
  obtain ⟨e, r, h⟩ := (iso_iff D D').1 h
  obtain ⟨e', r', h'⟩ := (iso_iff D' D'').1 h'
  exact (iso_iff D D'').2 ⟨_, _, h.trans h'⟩

/-- Relabelling preserves the number of crossings. -/
theorem Iso.numCrossings_eq {D D' : PD} (h : D.Iso D') : D.numCrossings = D'.numCrossings := by
  obtain ⟨e, r, h⟩ := (iso_iff D D').1 h
  exact h.numCrossings_eq

/-- Relabelling preserves the number of link components. -/
theorem Iso.numComponents_eq {D D' : PD} (h : D.Iso D') : D.numComponentsB = D'.numComponentsB := by
  obtain ⟨e, r, h⟩ := (iso_iff D D').1 h
  exact h.numComponents_eq

/-- Relabelling preserves planarity. -/
theorem Iso.isPlanar_iff {D D' : PD} (h : D.Iso D') : D.IsPlanar ↔ D'.IsPlanar := by
  obtain ⟨e, r, h⟩ := (iso_iff D D').1 h
  exact h.isPlanar_iff

/-- A sum over the states of a function of the number of `A`-smoothings, the number of
`B`-smoothings and the number of circles is the same for two codes that differ by a
relabelling. -/
theorem Iso.sum_state_eq {M : Type*} [AddCommMonoid M] {D D' : PD} (h : D.Iso D')
    (F : ℕ → ℕ → ℕ → M) :
    ∑ s : D.State, F (Finset.univ.filter fun c => s c = false).card
        (Finset.univ.filter fun c => s c = true).card (D.numCircles s) =
      ∑ s : D'.State, F (Finset.univ.filter fun c => s c = false).card
        (Finset.univ.filter fun c => s c = true).card (D'.numCircles s) := by
  obtain ⟨e, r, h⟩ := (iso_iff D D').1 h
  exact h.sum_state_eq F

/-- The mirror images of two codes that differ by a relabelling differ by a relabelling. -/
theorem Iso.mirror {D D' : PD} (h : D.Iso D') : D.mirror.Iso D'.mirror := by
  obtain ⟨e, r, h⟩ := (iso_iff D D').1 h
  exact (iso_iff _ _).2 ⟨e, r, h.mirror⟩

/-! ### The mirror image -/

/-- The mirror image of the mirror image is the diagram. -/
theorem mirror_mirror (D : PD) : D.mirror.mirror = D := by
  cases D
  simp [mirror]

/-- A dart of the mirror image is on the over strand exactly when it is on the under strand of the
diagram. -/
theorem mirror_isOver (D : PD) (d : D.Dart) : D.mirror.isOver d = !D.isOver d := rfl

/-- The mirror image has the arcs of the diagram. -/
theorem mirror_edgePerm (D : PD) : D.mirror.edgePerm = D.edgePerm := rfl

/-- The mirror image has the components of the diagram. -/
theorem mirror_numComponents (D : PD) : D.mirror.numComponentsB = D.numComponentsB := rfl

/-- The mirror image has the faces of the diagram. -/
theorem mirror_numFaces (D : PD) : D.mirror.numFaces = D.numFaces := rfl

/-- The crossings reached from a crossing along at most `k` arcs are the same in the mirror
image. -/
theorem mirror_ball (D : PD) (c : D.Crossing) (k : ℕ) : D.mirror.ball c k = D.ball c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change D.mirror.ball c k ∪ (D.mirror.ball c k).biUnion _ = D.ball c k ∪ (D.ball c k).biUnion _
    rw [ih]
    rfl

/-- The mirror image has as many connected pieces as the diagram. -/
theorem mirror_numPieces (D : PD) : D.mirror.numPieces = D.numPieces :=
  congrArg (fun f : D.Crossing → Finset D.Crossing => (Finset.univ.image f).card)
    (funext fun c => D.mirror_ball c D.numCrossings)

/-- The mirror image of a diagram on the sphere is a diagram on the sphere. -/
theorem mirror_isPlanar_iff (D : PD) : D.mirror.IsPlanar ↔ D.IsPlanar := by
  unfold IsPlanar
  rw [mirror_numFaces, mirror_numPieces]
  rfl

/-- A state smooths the mirror image as the complementary state smooths the diagram. -/
theorem mirror_smooth (D : PD) (s : D.State) (d : D.Dart) :
    D.mirror.smooth s d = D.smooth (fun c => !s c) d := by
  have h : (D.mirror.isOver d = s d.1) ↔ (D.isOver d = !s d.1) := by
    rw [mirror_isOver]
    cases D.isOver d <;> cases s d.1 <;> simp
  by_cases hd : D.isOver d = !s d.1
  · exact (if_pos (h.2 hd)).trans (if_pos hd).symm
  · exact (if_neg (fun h' => hd (h.1 h'))).trans (if_neg hd).symm

/-- A state smooths the mirror image as the complementary state smooths the diagram, as
permutations of the darts. -/
theorem mirror_smoothPerm (D : PD) (s : D.State) :
    D.mirror.smoothPerm s = D.smoothPerm fun c => !s c :=
  Equiv.ext (D.mirror_smooth s)

/-- A state of the mirror image has as many circles as the complementary state of the diagram. -/
theorem mirror_numCircles (D : PD) (s : D.State) :
    D.mirror.numCircles s = D.numCircles fun c => !s c := by
  unfold numCircles
  rw [mirror_smoothPerm]
  rfl

/-- The crossings with the `A`-smoothing in the complementary state are those with the
`B`-smoothing in the state, and conversely. -/
theorem card_filter_not_state (D : PD) (s : D.State) (b : Bool) :
    (Finset.univ.filter fun c => (!s c) = b).card = (Finset.univ.filter fun c => s c = !b).card := by
  congr 1
  ext c
  cases s c <;> cases b <;> simp

/-- A sum over the states of the mirror image of a function of the number of `A`-smoothings, the
number of `B`-smoothings and the number of circles is the sum over the states of the diagram of the
function with the two numbers of smoothings exchanged. -/
theorem mirror_sum_state {M : Type*} [AddCommMonoid M] (D : PD) (F : ℕ → ℕ → ℕ → M) :
    ∑ s : D.mirror.State, F (Finset.univ.filter fun c => s c = false).card
        (Finset.univ.filter fun c => s c = true).card (D.mirror.numCircles s) =
      ∑ s : D.State, F (Finset.univ.filter fun c => s c = true).card
        (Finset.univ.filter fun c => s c = false).card (D.numCircles s) := by
  have hinv : Function.Involutive fun (s : D.State) (c : D.Crossing) => !s c := by
    intro s
    funext c
    exact Bool.not_not (s c)
  refine Fintype.sum_equiv hinv.toPerm _ _ fun s => ?_
  rw [mirror_numCircles]
  change _ = F (Finset.univ.filter fun c => (!s c) = true).card
    (Finset.univ.filter fun c => (!s c) = false).card (D.numCircles fun c => !s c)
  rw [card_filter_not_state, card_filter_not_state]
  rfl

/-- An orientation of the mirror image with the same directions as an orientation of the diagram
gives every crossing the opposite local writhe. -/
theorem mirror_sign (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (h : o'.out = o.out) (c : D.Crossing) : D.mirror.sign o' c = -D.sign o c := by
  have key : ∀ x y v : Bool, (if ((x == y) != !v) = true then (1 : ℤ) else -1) =
      -(if ((x == y) != v) = true then (1 : ℤ) else -1) := by decide
  have e : D.mirror.sign o' c =
      if ((o'.out (c, 0) == o'.out (c, 1)) != !D.oddOver c) = true then (1 : ℤ) else -1 := rfl
  rw [e, h]
  exact key _ _ _

/-- An orientation of the mirror image with the same directions as an orientation of the diagram
has the opposite writhe. -/
theorem mirror_writhe (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (h : o'.out = o.out) : D.mirror.writhe o' = -D.writhe o := by
  show ∑ c : D.Crossing, D.mirror.sign o' c = -∑ c : D.Crossing, D.sign o c
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => D.mirror_sign o o' h c

/-- Every orientation of a diagram is an orientation of its mirror image, with the same
directions. -/
theorem exists_mirror_orientation (D : PD) (o : D.Orientation) :
    ∃ o' : D.mirror.Orientation, o'.out = o.out :=
  ⟨⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩, rfl⟩

/-! ### Components without crossings -/

/-- Adding `k` components without crossings to a diagram adds `k` circles to every state. -/
theorem numCircles_loops_add (D : PD) (k : ℕ) (s : D.State) :
    PD.numCircles { D with loops := D.loops + k } s = D.numCircles s + k :=
  (Nat.add_assoc _ _ _).symm

/-- Adding `k` components without crossings to a diagram adds `k` components. -/
theorem numComponents_loops_add (D : PD) (k : ℕ) :
    PD.numComponentsB { D with loops := D.loops + k } = D.numComponentsB + k :=
  (Nat.add_assoc _ _ _).symm

/-- The crossings reached from a crossing along at most `n` arcs do not depend on the components
without crossings. -/
theorem ball_loops_add (D : PD) (k : ℕ) (c : D.Crossing) (n : ℕ) :
    PD.ball { D with loops := D.loops + k } c n = D.ball c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change PD.ball { D with loops := D.loops + k } c n ∪
      (PD.ball { D with loops := D.loops + k } c n).biUnion _ = D.ball c n ∪ (D.ball c n).biUnion _
    rw [ih]

/-- Adding components without crossings to a diagram on the sphere gives a diagram on the sphere,
and conversely. -/
theorem isPlanar_loops_add_iff (D : PD) (k : ℕ) :
    PD.IsPlanar { D with loops := D.loops + k } ↔ D.IsPlanar := by
  have h : PD.numPieces { D with loops := D.loops + k } = D.numPieces :=
    congrArg (fun f : D.Crossing → Finset D.Crossing => (Finset.univ.image f).card)
      (funext fun c => D.ball_loops_add k c D.numCrossings)
  unfold IsPlanar
  rw [h]
  rfl

end PD

end Diagram
