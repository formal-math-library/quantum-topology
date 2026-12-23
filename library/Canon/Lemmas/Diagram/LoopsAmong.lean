/-
Components without crossings and their directions in an oriented Reidemeister move.
-/
import Canon.Diagram.Reidemeister

/-!
# Components without crossings in an oriented Reidemeister move

An oriented Reidemeister move (`Diagram.PD.IsOrientedReidemeisterMove`) keeps the directions of the
components without crossings away from the move: those of the diagram with the curl or the two new
crossings are among those of the other diagram (`Diagram.PD.LoopsAmong`).  This file gives the ways
to prove this clause, and shows that the clause costs nothing up to a relabelling: a move between
the codes and the directions at the crossings (`Diagram.PD.IsOrientedMove`) is an oriented
Reidemeister move once the direction bits of the components without crossings of the diagram
without the curl are chosen suitably.

## Main definitions

* `Diagram.PD.withLoopDir`: an oriented diagram with other directions on its components without
  crossings.

## Main results

* `Diagram.PD.loopsAmong_of_injective`, `Diagram.PD.loopsAmong_iff_exists_injective`: the clause
  holds exactly if the components can be matched injectively, directions being kept.
* `Diagram.PD.IsOrientedMove.loops_le`: adding a curl or two crossings adds no component without
  crossings.
* `Diagram.PD.IsOrientedMove.exists_loopDir`: a move between the codes becomes an oriented
  Reidemeister move after a change of the direction bits of the components without crossings of
  the diagram without the curl.
* `Diagram.PD.IsOrientedMove.isOrientedReidemeisterMove_of_loops`: a move that ends at a diagram
  without such components is an oriented Reidemeister move.
-/

namespace Diagram

namespace PD

variable {X Y Z : Σ D : PD, D.Orientation}

/-- Every oriented diagram has its components without crossings among its own. -/
theorem LoopsAmong.refl (X : Σ D : PD, D.Orientation) : LoopsAmong X X := fun _ => le_rfl

/-- Being among the components without crossings of another diagram is transitive. -/
theorem LoopsAmong.trans (h : LoopsAmong X Y) (h' : LoopsAmong Y Z) : LoopsAmong X Z :=
  fun b => (h b).trans (h' b)

/-- If the components without crossings of `Y` are matched injectively with components without
crossings of `X`, directions being kept, then they are among those of `X`. -/
theorem loopsAmong_of_injective (g : Fin Y.1.loops → Fin X.1.loops) (hg : Function.Injective g)
    (h : ∀ j, X.2.loopDir (g j) = Y.2.loopDir j) : LoopsAmong Y X := by
  intro b
  refine Finset.card_le_card_of_injOn g (fun j hj => ?_) hg.injOn
  rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
  exact ⟨Finset.mem_univ _, (h j).trans hj.2⟩

/-- The components without crossings of `Y` are among those of `X` exactly if they can be matched
injectively with components without crossings of `X`, directions being kept. -/
theorem loopsAmong_iff_exists_injective :
    LoopsAmong Y X ↔ ∃ g : Fin Y.1.loops → Fin X.1.loops,
      Function.Injective g ∧ ∀ j, X.2.loopDir (g j) = Y.2.loopDir j := by
  refine ⟨fun h => ?_, fun ⟨g, hg, h⟩ => loopsAmong_of_injective g hg h⟩
  have key : ∀ b : Bool, Nonempty ({j // Y.2.loopDir j = b} ↪ {i // X.2.loopDir i = b}) := by
    intro b
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h b
  choose e he using fun b => (key b).elim fun e => (⟨e, trivial⟩ : ∃ e' :
    {j // Y.2.loopDir j = b} ↪ {i // X.2.loopDir i = b}, True)
  refine ⟨fun j => (e (Y.2.loopDir j) ⟨j, rfl⟩).1, fun j j' hjj' => ?_,
    fun j => (e (Y.2.loopDir j) ⟨j, rfl⟩).2⟩
  have hjj : (e (Y.2.loopDir j) ⟨j, rfl⟩).1 = (e (Y.2.loopDir j') ⟨j', rfl⟩).1 := hjj'
  have hdir : Y.2.loopDir j = Y.2.loopDir j' := by
    rw [← (e (Y.2.loopDir j) ⟨j, rfl⟩).2, ← (e (Y.2.loopDir j') ⟨j', rfl⟩).2, hjj]
  have hmove : ∀ (b : Bool) (hb : Y.2.loopDir j = b),
      (e (Y.2.loopDir j) ⟨j, rfl⟩).1 = (e b ⟨j, hb⟩).1 := by
    intro b hb
    subst hb
    rfl
  exact congrArg Subtype.val ((e (Y.2.loopDir j')).injective
    (Subtype.ext ((hmove _ hdir).symm.trans hjj)))

/-- A diagram with no component without crossings has them among those of any diagram. -/
theorem loopsAmong_of_loops_eq_zero (h : Y.1.loops = 0) (X : Σ D : PD, D.Orientation) :
    LoopsAmong Y X := by
  have : IsEmpty (Fin Y.1.loops) := by rw [h]; infer_instance
  exact loopsAmong_of_injective isEmptyElim (fun j => isEmptyElim j) fun j => isEmptyElim j

/-- The two directions together count all the components without crossings. -/
theorem card_loopDir_add_card_loopDir (X : Σ D : PD, D.Orientation) :
    (Finset.univ.filter fun i => X.2.loopDir i = true).card +
      (Finset.univ.filter fun i => X.2.loopDir i = false).card = X.1.loops := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin X.1.loops)))
    (p := fun i => X.2.loopDir i = true)
  have h2 : (Finset.univ.filter fun i => ¬ X.2.loopDir i = true) =
      Finset.univ.filter fun i => X.2.loopDir i = false := by
    ext i
    simp
  rw [h2] at h
  exact h.trans (Finset.card_univ.trans (Fintype.card_fin _))

/-- If the components without crossings of `Y` are among those of `X`, then `Y` has at most as
many of them as `X`. -/
theorem LoopsAmong.loops_le (h : LoopsAmong Y X) : Y.1.loops ≤ X.1.loops := by
  rw [← card_loopDir_add_card_loopDir Y, ← card_loopDir_add_card_loopDir X]
  exact Nat.add_le_add (h true) (h false)

/-- If the components without crossings of `Y` are among those of `X` and the two diagrams have
equally many of them, then those of `X` are among those of `Y`: the directions occur equally
often. -/
theorem LoopsAmong.symm_of_loops_eq (h : LoopsAmong Y X) (hl : X.1.loops = Y.1.loops) :
    LoopsAmong X Y := by
  have hX := card_loopDir_add_card_loopDir X
  have hY := card_loopDir_add_card_loopDir Y
  have ht := h true
  have hf := h false
  intro b
  cases b <;> omega

/-- The oriented diagram `X` with the directions `ld` on its components without crossings, the
code and the directions at the crossings being kept. -/
def withLoopDir (X : Σ D : PD, D.Orientation) (ld : Fin X.1.loops → Bool) :
    Σ D : PD, D.Orientation :=
  ⟨X.1, ⟨X.2.out, X.2.out_edge, X.2.out_opp, ld⟩⟩

/-- Changing the directions of the components without crossings is a relabelling in the sense of
`IsoCarrying`, which compares the directions at the crossings only. -/
theorem isoCarrying_withLoopDir (X : Σ D : PD, D.Orientation) (ld : Fin X.1.loops → Bool) :
    IsoCarrying X.1 (withLoopDir X ld).1 X.2.out (withLoopDir X ld).2.out :=
  ⟨rfl, Equiv.refl _, fun _ => 0, fun c i => by rw [add_zero, add_zero]; rfl,
    fun c i => by rw [add_zero]; rfl, fun c i => by rw [add_zero]; rfl⟩

/-- A move between the codes and the directions at the crossings does not see the directions of
the components without crossings of the first diagram, the one without the curl or the two new
crossings. -/
theorem isOrientedMove_withLoopDir_left {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    (ld : Fin X.1.loops → Bool) : IsOrientedMove τ (withLoopDir X ld) Y ↔ IsOrientedMove τ X Y := by
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩ <;> exact Iff.rfl

/-- A move between the codes and the directions at the crossings does not see the directions of
the components without crossings of the second diagram, the one with the curl or the two new
crossings. -/
theorem isOrientedMove_withLoopDir_right {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    (ld : Fin Y.1.loops → Bool) : IsOrientedMove τ X (withLoopDir Y ld) ↔ IsOrientedMove τ X Y := by
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩ <;> exact Iff.rfl

/-- Adding a curl or two crossings adds no component without crossings: the diagram with the curl
or the bigon removed has as many as the other diagram, and the strands that close up besides; a
third move keeps their number. -/
theorem IsOrientedMove.loops_le {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    (h : IsOrientedMove τ X Y) : Y.1.loops ≤ X.1.loops := by
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · obtain ⟨d, -, -, -, f, r, he, -⟩ := h
    exact Nat.le.intro he.1.symm
  · obtain ⟨⟨a, b, -, -, -, -, -, -, -, f, r, he, -⟩, -⟩ := h
    exact Nat.le.intro he.1.symm
  · obtain ⟨a, b, c, -, -, -, -, -, -, -, -, -, -, -, hl, -⟩ := h
    exact hl.ge

/-- The directions of the components without crossings of `Y`, followed by the direction `true`,
as directions on the components without crossings of `X`. -/
def loopDirFrom (Y X : Σ D : PD, D.Orientation) (i : Fin X.1.loops) : Bool :=
  if h : i.1 < Y.1.loops then Y.2.loopDir ⟨i.1, h⟩ else true

/-- If `Y` has at most as many components without crossings as `X`, then those of `Y` are among
those of `X` with the directions `loopDirFrom Y X`. -/
theorem loopsAmong_withLoopDir_loopDirFrom (h : Y.1.loops ≤ X.1.loops) :
    LoopsAmong Y (withLoopDir X (loopDirFrom Y X)) := by
  refine loopsAmong_of_injective (X := withLoopDir X (loopDirFrom Y X)) (Fin.castLE h)
    (Fin.castLE_injective h) fun j => ?_
  show loopDirFrom Y X (Fin.castLE h j) = Y.2.loopDir j
  unfold loopDirFrom
  rw [dif_pos (by simp)]
  rfl

/-- A move between the codes and the directions at the crossings is an oriented Reidemeister move
once the components without crossings of the first diagram, the one without the curl or the two
new crossings, are given suitable directions: those of the other diagram, and any direction for
the strands that close up. -/
theorem IsOrientedMove.exists_loopDir {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    (h : IsOrientedMove τ X Y) :
    ∃ ld : Fin X.1.loops → Bool, IsOrientedReidemeisterMove τ (withLoopDir X ld) Y :=
  ⟨loopDirFrom Y X, Or.inl ⟨(isOrientedMove_withLoopDir_left _).2 h,
    loopsAmong_withLoopDir_loopDirFrom h.loops_le⟩⟩

/-- A move that ends at a diagram all of whose components have crossings is an oriented
Reidemeister move. -/
theorem IsOrientedMove.isOrientedReidemeisterMove_of_loops
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} (h : IsOrientedMove τ X Y)
    (hY : Y.1.loops = 0) : IsOrientedReidemeisterMove τ X Y :=
  Or.inl ⟨h, loopsAmong_of_loops_eq_zero hY X⟩

/-- An oriented Reidemeister move is a move between the codes and the directions at the crossings,
in one of the two directions. -/
theorem IsOrientedReidemeisterMove.isOrientedMove_or
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} (h : IsOrientedReidemeisterMove τ X Y) :
    IsOrientedMove τ X Y ∨ IsOrientedMove τ Y X :=
  h.imp And.left And.left

/-- A value that is kept by relabellings and by oriented Reidemeister moves is kept by every move
between the codes and the directions at the crossings: the directions of the components without
crossings are first changed by a relabelling. -/
theorem IsOrientedMove.eq_of_invariant {α : Type*} {F : (Σ D : PD, D.Orientation) → α}
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    (hF : ∀ X Y : Σ D : PD, D.Orientation,
      (IsoCarrying X.1 Y.1 X.2.out Y.2.out ∨ ∃ τ, IsOrientedReidemeisterMove τ X Y) → F X = F Y)
    (h : IsOrientedMove τ X Y) : F X = F Y := by
  obtain ⟨ld, hld⟩ := h.exists_loopDir
  exact (hF _ _ (Or.inl (isoCarrying_withLoopDir X ld))).trans (hF _ _ (Or.inr ⟨τ, hld⟩))

/-- A value that is kept by relabellings and by oriented Reidemeister moves is kept by relabellings
and by moves between the codes and the directions at the crossings. -/
theorem eq_of_isoCarrying_or_isOrientedMove {α : Type*} {F : (Σ D : PD, D.Orientation) → α}
    (hF : ∀ X Y : Σ D : PD, D.Orientation,
      (IsoCarrying X.1 Y.1 X.2.out Y.2.out ∨ ∃ τ, IsOrientedReidemeisterMove τ X Y) → F X = F Y)
    (h : IsoCarrying X.1 Y.1 X.2.out Y.2.out ∨ ∃ τ, IsOrientedMove τ X Y) : F X = F Y :=
  h.elim (fun hiso => hF X Y (Or.inl hiso)) fun ⟨_, hτ⟩ => hτ.eq_of_invariant hF

end PD

end Diagram
