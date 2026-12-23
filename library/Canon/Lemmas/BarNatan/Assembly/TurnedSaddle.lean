/-
A saddle in a disk that is turned by half a turn.
-/
import Canon.BarNatan.TangleIsotopy
import Canon.Lemmas.BarNatan.Assembly.HalfTurn
import Canon.Lemmas.BarNatan.Assembly.Renaming

/-!
# The saddle in a turned disk

When a movie of tangle diagrams is placed into a larger diagram, the small disk of a step gets
certain surroundings.  For a saddle the diagrams before and after the step do not tell them: they
look the same when the small disk is turned by half a turn.  Other diagrams in the disk do.

## Main results

* `BarNatan.TangleContext.IsPlaced.isInside`: the steps of a placed movie are performed inside the
  larger diagram.
* `BarNatan.HalfTurn.exists_not_isPlaced`: the saddle in a turned disk is another step.
-/

namespace BarNatan

open ArcDiagram

/-- The last step of a movie that is placed into the free hole of `E` is performed inside `E`. -/
theorem TangleContext.IsPlaced.isInside {s s' : List Bool} {E : TangleContext s s'}
    {X Y Z : OrientedTangleDiagram s} {A B : OrientedTangleDiagram s'} {m : TangleMovie X Y}
    {M : TangleMovie (E.fill X) (E.fill Y)} {t : TangleStep Y Z} {ρ : TangleStep (E.fill Y) A}
    {τ : TangleStep A B} {ρ' : TangleStep B (E.fill Z)}
    (h : E.IsPlaced (m.snoc t) (((M.snoc ρ).snoc τ).snoc ρ')) : E.IsInside t τ := by
  cases h with
  | snoc _ _ _ _ _ _ hτ => exact hτ

namespace HalfTurn

variable {a : Bool}

variable (a) in
/-- The surroundings that turn a disk by half a turn. -/
abbrev context : TangleContext (ends a) (ends a) := ⟨0, Fin.elim0, code a, noOthers⟩

variable (a) in
/-- Two strands, one of them with a curl. -/
def curled : OrientedTangleDiagram (ends a) where
  toTangleDiagram := TangleDiagram.ofTable 4 1 ![1, 0, 4, 7, 2, 6, 5, 3] (fun _ => true) 4
    ![0, 1, 2, 1, 1, 2, 3, 2] 1
  start := OrientedTangleDiagram.tableStart 4 1 ![a, !a, a, !a, !a, !a, a, a]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The strand at the end `2` has the curl. -/
theorem pair_curled (a : Bool) : ∃ y, (curled a).arcs.pair (Sum.inl (2 : Fin 4)) = Sum.inr y := by
  cases a <;> decide +kernel

/-- The turned disk has the strands of the diagram in its hole at the opposite ends. -/
theorem thru_eq {T : ∀ j, OrientedTangleDiagram (strings a j)} {U : OrientedTangleDiagram (ends a)}
    (A : (code a).Assembly T U) (q : Fin 4) :
    (Curves.thru (Sum.inl (q + 2 : Fin 4)) : U.Strand) = A.inner ⟨0, Curves.thru (Sum.inl q)⟩ := by
  have h : (Curves.thru (Sum.inl (q + 2 : Fin 4)) : (code a).Strand) =
      Curves.thru (Sum.inr ⟨0, q⟩) := (Curves.thru_apply _).symm.trans (congrArg Curves.thru (by
    revert q
    cases a <;> decide))
  exact (A.outer_end _).symm.trans ((congrArg A.outer h).trans (A.isGlued.seam ⟨0, q⟩))

/-- When the disk is turned once more, the curl comes to lie on the other strand. -/
theorem not_iso_curled (a : Bool) : ¬ ((context a).fill (curled a)).Iso
    ((context a).fill ((context a).fill (curled a))) := by
  rintro ⟨e, r, -, -, hp, -⟩
  let A := fun X => (code a).compositeAssembly (withActive X noOthers) ((context a).region X)
    ((context a).seam X) ((context a).isRegionGluing X)
  have h₁ : (Curves.thru (Sum.inl (0 : Fin 4)) :
      ((context a).fill ((context a).fill (curled a))).Strand) =
        Curves.thru (Sum.inl (1 : Fin 4)) := by
    refine (thru_eq (A _) 2).trans (.trans ?_ (thru_eq (A _) 3).symm)
    refine congrArg (fun x => (A _).inner ⟨0, x⟩) ((thru_eq (A _) 0).trans (.trans ?_
      (thru_eq (A _) 1).symm))
    exact congrArg (fun x => (A (curled a)).inner ⟨0, x⟩)
      (Curves.thru_apply (a := (curled a).arcs.pair) (Sum.inl (0 : Fin 4))).symm
  have h₂ := (Curves.eq_or_eq_of_thru ((context a).fill _).arcs.pair_pair h₁).resolve_left fun h =>
    absurd (Sum.inl_injective h) (by decide : (1 : Fin 4) ≠ 0)
  obtain ⟨⟨c, p⟩, hc⟩ := pair_curled a
  have h₃ : (Curves.thru (Sum.inl (0 : Fin 4)) : ((context a).fill (curled a)).Strand) =
      Curves.thru (Sum.inr ⟨(A (curled a)).cross ⟨0, c⟩, p⟩) :=
    (thru_eq (A _) 2).trans ((congrArg (fun x => (A (curled a)).inner ⟨0, x⟩)
      ((Curves.thru_apply _).symm.trans (congrArg Curves.thru hc))).trans
        ((A (curled a)).inner_dart 0 c p))
  have h₄ := (Curves.eq_or_eq_of_thru ((context a).fill _).arcs.pair_pair h₃).resolve_left nofun
  have h₅ := hp (Sum.inl (0 : Fin 4))
  rw [← h₄] at h₅
  exact nomatch h₂.trans h₅

/-- A diagram in a turned disk is relabelled when the diagram in the hole is. -/
theorem exists_isRelabelling {X Y : OrientedTangleDiagram (ends a)} (h : X.Iso Y)
    {U : OrientedTangleDiagram (ends a)} (A : (code a).Assembly (withActive X noOthers) U) :
    ∃ e r π, U.IsRelabelling ((context a).fill Y) e r π := by
  obtain ⟨e, r, π, eR, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨R, -⟩ := OrientedTangleDiagram.IsRelabelling.exists_renaming (X := X) (Y := Y)
    ⟨h₁, h₂, h₃, eR, h₄⟩
  obtain ⟨S, -⟩ := A.exists_renaming ((code a).compositeAssembly (withActive Y noOthers)
    ((context a).region Y) ((context a).seam Y) ((context a).isRegionGluing Y))
    (Fin.cases R fun j => j.elim0)
  obtain ⟨π, h, -⟩ := S.exists_isRelabelling
  exact ⟨_, _, π, h⟩

/-- **The saddle in a disk turned by half a turn** is not the saddle in the disk that is turned once
more, although the diagrams before it look the same, and so do those after it. -/
theorem exists_not_isPlaced (a : Bool) :
    ∃ (ρ : TangleStep ((context a).fill (source a)) (source a))
      (ρ' : TangleStep (target a) ((context a).fill (target a))), ρ.interaction = none ∧
      ρ'.interaction = none ∧ ¬ (context a).IsPlaced ((TangleMovie.nil (source a)).snoc (saddle a))
        ((((TangleMovie.nil ((context a).fill (source a))).snoc ρ).snoc (saddle a)).snoc ρ') := by
  obtain ⟨e, r, π, h⟩ := exists_isRelabelling (iso_source a) ((code a).compositeAssembly (before a)
    (beforeRegion a) (noLoops (card_seamLoop a).1) (isRegionGluing a).1)
  obtain ⟨e', r', π', h'⟩ := exists_isRelabelling (iso_target a) ((code a).compositeAssembly
    (after a) (afterRegion a) (noLoops (card_seamLoop a).2) (isRegionGluing a).2)
  exact ⟨.relabel _ _ _ h.symm, .relabel _ _ _ h', rfl, rfl, fun hP => not_iso_curled a
    (hP.isInside.2 (C := context a) (C' := context a) rfl rfl (curled a))⟩

end HalfTurn

end BarNatan
