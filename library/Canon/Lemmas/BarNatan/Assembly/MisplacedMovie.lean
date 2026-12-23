/-
A step of a movie at another place is not the given step placed into a larger diagram.
-/
import Canon.Lemmas.BarNatan.Assembly.PlacedMovie
import Canon.Lemmas.BarNatan.Assembly.RenumberedCurves
import Canon.Lemmas.BarNatan.Assembly.TwoCircles

/-!
# The same interaction at another place

Two circles lie side by side in the free hole of a planar arc diagram, and one of them dies.  If the
other one dies instead, then the frames are the same and so is the elementary string interaction,
but this is not the given movie, placed into the free hole.

## Main results

* `BarNatan.TangleContext.exists_not_isPlaced`: a step at another place.
* `BarNatan.TwoCircles.exists_not_isPlaced`: the death of the other circle.
-/

namespace BarNatan

open ArcDiagram

/-- Two relabellings in succession are a relabelling. -/
theorem OrientedTangleDiagram.IsRelabelling.exists_trans {s : List Bool}
    {X Y Z : OrientedTangleDiagram s} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
    {e' : Fin Y.numCrossings ≃ Fin Z.numCrossings} {r' : Fin Y.numCrossings → Fin 4}
    {π' : Fin Y.arcs.loops ≃ Fin Z.arcs.loops} (h : X.IsRelabelling Y e r π)
    (h' : Y.IsRelabelling Z e' r' π') : ∃ f q, X.IsRelabelling Z f q (π.trans π') := by
  obtain ⟨R, -, -, hR⟩ := h.exists_renaming
  obtain ⟨R', -, -, hR'⟩ := h'.exists_renaming
  obtain ⟨ρ, hρ, hl⟩ := (R.trans R').exists_isRelabelling
  obtain rfl : ρ = π.trans π' := Equiv.ext fun l =>
    Curves.closed_injective ((hl l).symm.trans ((congrArg R'.strand (hR l)).trans (hR' _)))
  exact ⟨_, _, hρ⟩

/-- A movie of relabellings is a relabelling. -/
theorem TangleMovie.Renames.exists_isRelabelling {s : List Bool} {X Y : OrientedTangleDiagram s}
    {m : TangleMovie X Y} {f π} (h : m.Renames f π) : ∃ e r, X.IsRelabelling Y e r π := by
  induction h with
  | nil => exact ⟨_, _, X.isRelabelling_refl⟩
  | snoc _ h' ih =>
    obtain ⟨e, r, h⟩ := ih
    exact h.exists_trans h'

/-- A closed curve `l` of the diagram in the hole `i` has a part in common with a curve of another
composite diagram only if this is so for `l` and a curve in the hole `i`. -/
theorem OrientedPlanarArcCode.exists_of_share {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    {D : OrientedPlanarArcCode (Fin d) ss s} {T T' : ∀ i, OrientedTangleDiagram (ss i)}
    {ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T}
    {ν' : Fin (Fintype.card (D.SeamLoop T')) ≃ D.SeamLoop T'}
    {R : ∀ i, (T i).arcs.Mark → (T' i).arcs.Mark → Prop} {i : Fin d} {l : Fin (T i).arcs.loops}
    {u' : D.CompositeMark T'}
    (h : D.Share ν ν' R (Sum.inr ((D.loopKind T ν).symm (Sum.inl (Sum.inr ⟨i, l⟩)))) u') :
    ∃ c', R i (Sum.inr l) c' := by
  have h1 : ∀ z, ¬ D.Through ν z (Sum.inr ((D.loopKind T ν).symm (Sum.inl (Sum.inr ⟨i, l⟩)))) := by
    rintro z ⟨γ, hγ, -⟩
    exact nomatch (Equiv.apply_symm_apply _ _).symm.trans hγ
  rcases h with ⟨z | l₀, h, -⟩ | ⟨j, z | l₀, c', hR, h, -⟩
  · exact (h1 _ h).elim
  · exact nomatch (Equiv.injective _ (Sum.inr_injective h) :)
  · exact (h1 _ h).elim
  · cases Sum.inr_injective (Sum.inl_injective (Equiv.injective _ (Sum.inr_injective h)))
    exact ⟨c', hR⟩

/-- **A step at another place.**  Let the step `t` keep the closed curve `π l` but not the closed
curve `l`, although the two can be exchanged.  Then there is a step between the same larger diagrams
with the same elementary string interaction that is not the step `t`, placed into the free hole. -/
theorem TangleContext.exists_not_isPlaced {s s' : List Bool} (E : TangleContext s s')
    {X Y : OrientedTangleDiagram s} (t : TangleStep X Y)
    {e : Fin X.numCrossings ≃ Fin X.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin X.arcs.loops} (h : X.IsRelabelling X e r π) {l : Fin X.arcs.loops}
    (hl : ∀ u', ¬ t.Keeps (Sum.inr l) u') {l' : Fin Y.arcs.loops}
    (hl' : t.Keeps (Sum.inr (π l)) (Sum.inr l')) :
    ∃ (A B : OrientedTangleDiagram s') (ρ : TangleStep (E.fill X) A) (τ : TangleStep A B)
      (ρ' : TangleStep B (E.fill Y)), ρ.interaction = none ∧ E.IsInside t τ ∧
      ρ'.interaction = none ∧ ¬ E.IsPlaced ((TangleMovie.nil X).snoc t)
        ((((TangleMovie.nil (E.fill X)).snoc ρ).snoc τ).snoc ρ') := by
  obtain ⟨M, hM, -⟩ := E.exists_isPlaced ((TangleMovie.nil X).snoc (.relabel e r π h))
  obtain ⟨_, σ, hσ, hσ'⟩ := hM.exists_renames (TangleMovie.Renames.nil.snoc h)
  obtain ⟨f, q, hf⟩ := hσ.exists_isRelabelling
  obtain ⟨N, hN, -⟩ := E.exists_isPlaced ((TangleMovie.nil X).snoc t)
  cases hN with
  | @snoc _ _ _ _ _ t A B ρ τ ρ' h₁ h₂ h₃ hK =>
    obtain ⟨_, _, π₁, h₁', rfl⟩ := ρ.exists_eq_relabel h₁
    obtain ⟨f', q', hf'⟩ := hf.exists_trans h₁'
    refine ⟨A, B, .relabel f' q' _ hf', τ, ρ', rfl, h₂, h₃, fun hP => ?_⟩
    cases hP with
    | snoc _ _ _ _ _ _ _ _ hK' =>
      have h1 : σ (E.closedCurve X l) = E.closedCurve X (π l) := hσ' l
      obtain ⟨v, v', k₁, k₂, k₃⟩ := (hK (Sum.inr (σ (E.closedCurve X l)))
        (Sum.inr (E.closedCurve Y l'))).2 (by
          rw [h1]
          exact Or.inr ⟨0, Sum.inr (π l), Sum.inr l', hl', rfl, rfl⟩)
      obtain rfl := TangleStep.eq_of_keeps_relabel k₁
      obtain ⟨c', hc⟩ := OrientedPlanarArcCode.exists_of_share
        ((hK' (Sum.inr (E.closedCurve X l)) _).1 ⟨_, v', Or.inl rfl, k₂, k₃⟩)
      exact hl c' hc

open ClarkMorrisonWalker.BesideExample TwoCircles in
/-- **The death of the other circle** is not the death of the first one, placed into the free hole,
although it is a step between the same diagrams and a circle dies in both. -/
theorem TwoCircles.exists_not_isPlaced {s' : List Bool} (E : TangleContext [] s') :
    ∃ (A B : OrientedTangleDiagram s') (ρ : TangleStep (E.fill frame) A) (τ : TangleStep A B)
      (ρ' : TangleStep B (E.fill circleFrame)), ρ.interaction = none ∧ E.IsInside death τ ∧
      ρ'.interaction = none ∧
      ¬ E.IsPlaced ((TangleMovie.nil frame).snoc death)
        ((((TangleMovie.nil (E.fill frame)).snoc ρ).snoc τ).snoc ρ') := by
  refine E.exists_not_isPlaced death isRelabelling (l := first)
    (fun u' h => (OrientedPlanarArcCode.exists_of_share h).elim fun _ h => h)
    (l' := (code.loopKind _ circleSeam).symm (Sum.inl (Sum.inr ⟨1, (0 : Fin 1)⟩))) ?_
  rw [Equiv.swap_apply_left]
  exact Or.inr ⟨1, Sum.inr (0 : Fin 1), Sum.inr (0 : Fin 1), rfl, rfl, rfl⟩

end BarNatan
