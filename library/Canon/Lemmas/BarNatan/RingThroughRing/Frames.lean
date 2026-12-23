/-
The highest component of a frame, read off the code.
-/
import Canon.Knot.Movie
import Canon.Lemmas.BarNatan.RingThroughRing.Highest

/-!
# The highest component of a frame

A dart or a free loop of a code stands for a component of every frame of the code.  If all strands
that pass over at the crossings of a code belong to one component, this component lies over the
others in every frame.

## Main definitions and results

* `AdditionalLemmas.Mark`, `AdditionalLemmas.component`: the component for which a dart or a free loop stands.
* `AdditionalLemmas.IsOverMark`: the strands over the crossings, or those under them, are all on the
  component of a dart.
* `AdditionalLemmas.isHighest_of_isOverMark`, `AdditionalLemmas.isHighest_of_isEmpty`.
-/

open Set Diagram
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

variable {X : Σ P : PD, P.Orientation}

/-- The darts and the free loops of a code. -/
abbrev Mark (X : Σ P : PD, P.Orientation) : Type := X.1.Dart ⊕ Fin X.1.loops

/-- The component of a frame for which a dart or a free loop stands. -/
def component (F : Knot.Frame X) : Mark X → Fin F.n
  | Sum.inl d => F.comp d
  | Sum.inr l => F.loop l

/-- The darts over the crossings if `b` is true, and those under them if not, are the four darts
where the strand through the dart `d` passes its first two crossings. -/
def IsOverMark (X : Σ P : PD, P.Orientation) (b : Bool) (d : X.1.Dart) : Prop :=
  ∀ e, X.1.isOver e = b → e = d ∨ e = X.1.opp d ∨ e = X.1.edge d ∨ e = X.1.opp (X.1.edge d)

variable (F : Knot.Frame X)

/-- An arc joins darts of one component. -/
theorem comp_edge (d : X.1.Dart) : F.comp (X.1.edge d) = F.comp d := by
  rcases h : X.2.out d with _ | _
  · have h' : X.2.out (X.1.edge d) = true := by rw [X.2.out_edge, h]; rfl
    obtain ⟨δ, -, hδ, -⟩ := F.isMarking.2.2.2.2.2.1 _ h'
    rw [X.1.edge_edge] at hδ
    exact hδ.1.symm
  · obtain ⟨δ, -, hδ, -⟩ := F.isMarking.2.2.2.2.2.1 _ h
    exact hδ.1

/-- Two components that meet in the projection of a frame are the two branches at a crossing of the
code, in one of the two orders. -/
theorem exists_crossing {i j : Fin F.n} (hij : j ≠ i) {s t : ℝ}
    (h : vertProj (F.link j s) = vertProj (F.link i t)) :
    ∃ d d' : X.1.Dart, X.1.isOver d' = !X.1.isOver d ∧ F.comp d = i ∧ F.comp d' = j ∧
      (X.1.isOver d = true ↔ F.link j s 2 < F.link i t 2) := by
  have hd : ∀ k u, F.diagram k u = vertProj (F.link k u) := F.isProjectionOf.1
  have hD : F.diagram j s = F.diagram i t := by rw [hd, hd, h]
  have hmem : F.diagram i t ∈ F.diagram.crossings :=
    ⟨i, j, t, s, rfl, hD, fun h' => hij h'.1.symm⟩
  obtain ⟨c, -, hc⟩ := F.isMarking.2.2.2.2.1.surjOn hmem
  obtain ⟨h01, hne⟩ := F.isMarking.2.1 c
  have hover := F.isMarking.2.2.1 c
  have hflip : X.1.isOver (c, 1) = !X.1.isOver (c, 0) := by
    have := X.1.isOver_rot c 0
    rwa [zero_add] at this
  have hpt : ∀ {k l : Fin F.n} {u v : ℝ}, SameParam k l u v → F.link k u = F.link l v := by
    rintro k _ u v ⟨rfl, m, hm⟩
    rw [← sub_add_cancel u v, hm, add_comm]
    simpa using (F.link.periodic k).int_mul m v
  have hor : ∀ {k : Fin F.n} {u : ℝ}, F.diagram k u = F.diagram i t →
      SameParam (F.comp (c, 0)) k (F.par (c, 0)) u ∨ SameParam (F.comp (c, 1)) k (F.par (c, 1)) u :=
    fun hk => (F.diagram.no_triple h01 (h01.symm.trans (hc.trans hk.symm))).elim
      (fun h' => absurd h' hne) fun h' => h'.symm
  have hne' : ¬ SameParam (F.comp (c, 1)) (F.comp (c, 0)) (F.par (c, 1)) (F.par (c, 0)) :=
    fun ⟨h1, m, hm⟩ => hne ⟨h1.symm, -m, by push_cast; linarith⟩
  have hhigh := F.isProjectionOf.2 _ _ _ _ h01 hne
  have hhigh' := F.isProjectionOf.2 _ _ _ _ h01.symm hne'
  have hxor := F.diagram.isOver_xor h01 hne
  rcases hor rfl with hi | hi <;> rcases hor hD with hj | hj
  · exact absurd (hj.1.symm.trans hi.1) hij
  · refine ⟨(c, 0), (c, 1), hflip, hi.1, hj.1, ?_⟩
    rw [← hpt hi, ← hpt hj, ← hhigh, hxor, ← hover, PD.oddOver, hflip]
    simp
  · refine ⟨(c, 1), (c, 0), by rw [hflip, Bool.not_not], hi.1, hj.1, ?_⟩
    rw [← hpt hi, ← hpt hj, ← hhigh', ← hover, PD.oddOver]
  · exact absurd (hj.1.symm.trans hi.1) hij

/-- **The highest component, read off the code**: the one to which all strands over the crossings
belong; and likewise for the lowest one. -/
theorem isHighest_of_isOverMark {b : Bool} {d : X.1.Dart} (h : IsOverMark X b d) :
    IsHighest (bif b then 1 else -1) F.link (F.comp d) := by
  have hopp : ∀ e, F.comp (X.1.opp e) = F.comp e := fun e => (F.isMarking.1 e).1
  have hcomp : ∀ e, X.1.isOver e = b → F.comp e = F.comp d := fun e he => by
    rcases h e he with rfl | rfl | rfl | rfl
    exacts [rfl, hopp d, comp_edge F d, (hopp _).trans (comp_edge F d)]
  intro j hj s t hp
  obtain ⟨e, e', hflip, he, he', hlt⟩ := exists_crossing F hj hp
  have hb : X.1.isOver e = b := by
    by_contra hne
    refine hj (he' ▸ hcomp e' ?_)
    rw [hflip]
    revert hne
    cases X.1.isOver e <;> cases b <;> simp
  subst hb
  rcases ho : X.1.isOver e with _ | _
  · have h1 := mt hlt.2 (by simp [ho])
    have h2 : F.link (F.comp d) t ≠ F.link j s := fun h' => hj (F.link.injective h').1.symm
    have h3 : F.link (F.comp d) t 2 < F.link j s 2 :=
      (not_lt.1 h1).lt_of_ne fun h' => h2 (eq_of_vertProj_eq hp.symm h')
    simpa using h3
  · simpa using hlt.1 ho

/-- In a frame without crossings no component lies over another one. -/
theorem isHighest_of_isEmpty (h : X.1.numCrossings = 0) (ε : ℝ) (i : Fin F.n) :
    IsHighest ε F.link i := fun _ hj _ _ hp =>
  let ⟨d, _⟩ := exists_crossing F hj hp
  (Fin.cast h d.1).elim0

/-- The diagram of a frame has no crossings if the code has none. -/
theorem crossings_eq_empty (h : X.1.numCrossings = 0) : F.diagram.crossings = ∅ :=
  eq_empty_of_forall_notMem fun _ hx =>
    let ⟨c, _⟩ := F.isMarking.2.2.2.2.1.surjOn hx
    (Fin.cast h c).elim0

end AdditionalLemmas

end
