/-
The closed curves without crossings that a movie of relabellings renumbers.
-/
import Canon.Lemmas.BarNatan.Assembly.RelabellingMovie
import Canon.Lemmas.Knot.Cobordism.MatchedComponents
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# Renumbered curves

A movie in which nothing happens still renumbers the closed curves without crossings, and it can be
seen on the cobordism which number a closed curve gets.

## Main results

* `BarNatan.TangleContext.IsPlaced.exists_renames`: a movie of relabellings inside a larger diagram.
* `BarNatan.TangleMovie.Renames.unique`: movies of relabellings that present isotopic cobordisms
  renumber the closed curves in the same way.
* `BarNatan.TangleMovie.not_areIsotopic_nil`: exchanging two circles is not the same as nothing.
* `BarNatan.TangleContext.not_areIsotopic_nil`: the same for tangle diagrams inside link diagrams.
-/

namespace BarNatan

theorem TangleMovie.Renames.exists_of_snoc {s : List Bool} {X Y Z : OrientedTangleDiagram s}
    {m : TangleMovie X Y} {t : TangleStep Y Z} {f π} (h : (m.snoc t).Renames f π) :
    ∃ g ρ e r ρ' h', m.Renames g ρ ∧ t = .relabel e r ρ' h' ∧ π = ρ.trans ρ' := by
  cases h with
  | snoc h h' => exact ⟨_, _, _, _, _, h', h, rfl, rfl⟩

/-- A relabelling of the record of a link diagram is an isotopy of the plane, and it relates the
closed curves as it renumbers them. -/
theorem MovieStep.loop_toKnot {X Y : OrientedTangleDiagram []} {t : MovieStep X Y}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} {h : X.IsRelabelling Y e r π}
    (ht : t.toTangle = .relabel e r π h) :
    t.toKnot.kind = .isotopy ∧ ∀ l, t.toKnot.loop l (π l) := by
  cases t with
  | act => exact nomatch ht
  | relabel e' r' π' h' =>
    cases ht
    exact ⟨rfl, fun l => rfl⟩

/-- **Relabelled records and link cobordisms.**  A movie of relabellings presents a cobordism that
ends, at the closed curve with the new number, where it begins at the closed curve with the old
number. -/
theorem Movie.exists_matches {X : OrientedTangleDiagram []} {F₀ : Knot.Frame X.toCode} :
    ∀ {Y : OrientedTangleDiagram []} (M : Movie X Y) {f π} (_ : M.toTangle.Renames f π) {J}
      {F₁ : Knot.Frame Y.toCode} {S : Knot.LinkCobordism F₀.link F₁.link}
      (_ : M.toKnot.IsCutExactly F₀ J F₁ S),
      ∃ e, S.Matches e ∧ ∀ l : Fin X.arcs.loops, (F₁.loop (π l) : Fin F₁.n) = e (F₀.loop l)
  | _, @Quiver.Path.nil _ movieQuiver _, f, π, hM, J, F₁, S, hS => by
    simp only [Movie.toKnot, Knot.Movie.IsCutExactly] at hS
    obtain ⟨-, rfl, rfl⟩ := hS
    cases hM
    exact ⟨_, Knot.LinkCobordism.matches_cylinder _, fun l => rfl⟩
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.nil _ movieQuiver _) t, f, π, hM, J, F₁,
      S, hS => by
    obtain ⟨_, π₁, e, r, π₂, h, h₁, ht, rfl⟩ := hM.exists_of_snoc
    obtain ⟨hk, hl⟩ := MovieStep.loop_toKnot ht
    cases h₁
    simp only [Movie.toKnot, Knot.Movie.IsCutExactly] at hS
    obtain ⟨f, hf, hf'⟩ := Knot.MovieStep.IsPiece.exists_matches hk hS.2
    exact ⟨f, hf, fun l => (hf' _ _).1 (hl l)⟩
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.cons _ movieQuiver _ _ _ M t') t, f, π,
      hM, J, F₁, S, hS => by
    obtain ⟨_, π₁, e, r, π₂, h, h₁, ht, rfl⟩ := hM.exists_of_snoc
    obtain ⟨hk, hl⟩ := MovieStep.loop_toKnot ht
    simp only [Movie.toKnot, Knot.Movie.IsCutExactly] at hS
    obtain ⟨J', G, S₁, E, -, hS₁, hE, rfl⟩ := hS
    obtain ⟨f, hf, hf'⟩ := Knot.MovieStep.IsPiece.exists_matches hk hE
    obtain ⟨g, hg, hg'⟩ := Movie.exists_matches _ h₁ hS₁
    exact ⟨_, hg.stack hf, fun l => ((hf' _ _).1 (hl (π₁ l))).trans (congrArg f (hg' l))⟩

namespace TangleContext

variable {s s' : List Bool} (E : TangleContext s s')

/-- The closed curve `l` of the tangle diagram `X`, in the composite diagram. -/
noncomputable def closedCurve (X : OrientedTangleDiagram s) (l : Fin X.arcs.loops) :
    Fin (E.fill X).arcs.loops :=
  (E.arcs.loopKind (withActive X E.piece) (E.seam X)).symm (Sum.inl (Sum.inr ⟨0, l⟩))

theorem closedCurve_injective (X : OrientedTangleDiagram s) :
    Function.Injective (E.closedCurve X) := fun l l' h => by
  have h1 := Sum.inr_injective (Sum.inl_injective (Equiv.injective _ h))
  exact eq_of_heq (Sigma.mk.inj h1).2

variable {E}

/-- **Relabellings placed into larger diagrams.**  A movie of relabellings, placed into the free
hole, consists of relabellings, which renumber the closed curves there in the same way. -/
theorem IsPlaced.exists_renames {X Y : OrientedTangleDiagram s} {m : TangleMovie X Y}
    {M : TangleMovie (E.fill X) (E.fill Y)} (h : E.IsPlaced m M) :
    ∀ {f π} (_ : m.Renames f π), ∃ g ρ, M.Renames g ρ ∧
      ∀ l, ρ (E.closedCurve X l) = E.closedCurve Y (π l) := by
  induction h with
  | nil =>
    intro f π hm
    cases hm
    exact ⟨_, _, .nil, fun l => rfl⟩
  | @snoc Y Z m M _ t A B t₁ t₂ t₃ h₁ h₂ h₃ hK ih =>
    intro f π hm
    obtain ⟨_, π₀, e, r, π', h, hm', rfl, rfl⟩ := hm.exists_of_snoc
    obtain ⟨g, ρ, hρ, hl⟩ := ih hm'
    obtain ⟨_, _, π₁, h₁', rfl⟩ := t₁.exists_eq_relabel h₁
    obtain ⟨_, _, π₂, h₂', rfl⟩ := t₂.exists_eq_relabel h₂.1
    obtain ⟨_, _, π₃, h₃', rfl⟩ := t₃.exists_eq_relabel h₃
    refine ⟨_, _, ((hρ.snoc h₁').snoc h₂').snoc h₃', fun l => ?_⟩
    obtain ⟨v, v', k₁, k₂, k₃⟩ := (hK (Sum.inr (E.closedCurve Y (π₀ l)))
      (Sum.inr (E.closedCurve Z (π' (π₀ l))))).2
        (Or.inr ⟨0, Sum.inr (π₀ l), Sum.inr (π' (π₀ l)), Or.inl rfl, rfl, rfl⟩)
    obtain rfl := TangleStep.eq_of_keeps_relabel k₁
    obtain rfl := TangleStep.eq_of_keeps_relabel k₂
    have k := Sum.inr.inj (TangleStep.eq_of_keeps_relabel k₃)
    show π₃ (π₂ (π₁ (ρ (E.closedCurve X l)))) = E.closedCurve Z (π' (π₀ l))
    rw [hl, k]

end TangleContext

namespace TangleMovie

/-- Two movies of relabellings that present isotopic link cobordisms renumber the closed curves in
the same way. -/
theorem Renames.unique {X Y : OrientedTangleDiagram []} {m m' : TangleMovie X Y} {f f' π π'}
    (hm : m.Renames f π) (hm' : m'.Renames f' π') (h : m.AreIsotopic m') : π = π' := by
  cases h with
  | @mk _ _ M M' F₀ F₁ S S' J J' h h' hS =>
    obtain ⟨T, hT, hcut⟩ := h
    obtain ⟨T', hT', hcut'⟩ := h'
    obtain ⟨e, he, hl⟩ := M.exists_matches hm hcut
    obtain ⟨e', he', hl'⟩ := M'.exists_matches hm' hcut'
    have hTT : T.IsotopicB T' :=
      FurtherTheory.isotopicB_compose (FurtherTheory.isotopicB_compose hT.symm hS) hT'
    obtain rfl := (he.of_isotopicB hTT).unique he'
    exact Equiv.ext fun l => F₁.loop.injective (Subtype.ext ((hl l).trans (hl' l).symm))

/-- **Exchanged circles.**  A relabelling that gives a closed curve the number of another one does
not present the same cobordism as the movie without steps. -/
theorem not_areIsotopic_nil {X : OrientedTangleDiagram []}
    {e : Fin X.numCrossings ≃ Fin X.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin X.arcs.loops} (h : X.IsRelabelling X e r π)
    (hπ : π ≠ Equiv.refl _) : ¬ ((nil X).snoc (.relabel e r π h)).AreIsotopic (nil X) :=
  fun hi => hπ ((Renames.nil.snoc h).unique .nil hi)

end TangleMovie

open TangleMovie in
/-- **Exchanged circles inside link diagrams.**  This is so for the closed curves of a tangle
diagram inside every link diagram. -/
theorem TangleContext.not_areIsotopic_nil {s : List Bool} (E : TangleContext s [])
    {X : OrientedTangleDiagram s} {e : Fin X.numCrossings ≃ Fin X.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin X.arcs.loops}
    (h : X.IsRelabelling X e r π) (hπ : π ≠ Equiv.refl _)
    {M M' : TangleMovie (E.fill X) (E.fill X)}
    (hM : E.IsPlaced ((nil X).snoc (.relabel e r π h)) M) (hM' : E.IsPlaced (nil X) M') :
    ¬ M.AreIsotopic M' := fun hi => hπ <| by
  obtain ⟨_, ρ, hρ, hl⟩ := hM.exists_renames (Renames.nil.snoc h)
  obtain ⟨_, ρ', hρ', hl'⟩ := hM'.exists_renames .nil
  obtain rfl := hρ.unique hρ' hi
  exact Equiv.ext fun l => E.closedCurve_injective X ((hl l).symm.trans (hl' l))

end BarNatan
