/-
Tests for the places where strings start and end.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.BraidStatistics
import Canon.Lemmas.FurtherTheorems.WalkerWang.FusionStatistics
import Canon.Lemmas.FurtherTheorems.WalkerWang.Mirror
import Canon.Lemmas.FurtherTheorems.WalkerWang.PrismStrings
import Canon.FurtherTheorems.WalkerWang.StringEnds

/-!
# Tests for the places where strings start and end

* Strings along a path from one place to another fuse as the labels do, and strings along two paths
  that fork just above a surface are exchanged by the braiding, if the edges at their ends are
  directed away from the vertices to which the paths lead there.
* Reflection in the surface on which the graph is drawn exchanges the two paths of a fork. Two paths
  fork in one order only.
* On every edge of a prism the strings along the faces to the left and to the right of the edge
  fork, and they fork on this edge only. Strings that end on the same edge do not, and neither do
  strings of which one runs through the vertex at which the other ends.
* A string that goes into a triangle of the prism and out again leads from one place to another,
  and its two darts are determined. A string that goes below the graph leads to no place in the same
  sheet, and a closed string leads to no other place.
-/

namespace FurtherTheorems.WalkerWang.StringEndsSanity

open CombinatorialMapB LatticeConjectures FurtherNotions.BoundaryStrings

universe u

section Statistics

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P Q : Type*} [TopologicalSpace P] {K : PlaquetteCurves Γ Q}
  {b : {dir : E → D // Γ.IsBranching dir}}

/-- **Strings fuse as the labels do** if the ends of their path look alike. -/
theorem hasFusionStatistics_of_isAligned (B : T.Braiding) {C : StringPath K} {d d' : D}
    (h : IsAligned C d d') (hb : b.1 (Γ.edge d) ≠ d) (hb' : b.1 (Γ.edge d') ≠ d') :
    HasFusionStatistics fun s κ ι => C.endOp T B b s κ ι := by
  obtain ⟨hC, rfl, rfl, hs⟩ := h
  exact C.hasFusionStatistics_endOp hC hs hb hb'

/-- **Strings that fork are exchanged by the braiding** just above a surface. -/
theorem hasBraidStatistics_of_isFork (B : T.Braiding) {L : LatticeIn K P} {f : Q → Q} {q : Q}
    {C C' : FurtherNotions.BoundaryStrings.SurfacePath L K f q} {d : D}
    (h : IsFork d C.toStringPath C'.toStringPath) (hb : b.1 (Γ.edge d) ≠ d) {s t : M}
    (κ : Σ x y, T.V s x y) (κ' : Σ x y, T.V t x y) :
    HasBraidStatistics B (fun ι => C.endOp T B b s κ ι)
      fun ι => C'.endOp T B b t κ' ι := by
  obtain ⟨⟨top, k, k', h, h', hk⟩, he, ht', ht⟩ := h
  exact FurtherNotions.BoundaryStrings.SurfacePath.hasBraidStatistics B b h h' hk he ht ht' hb κ κ'

end Statistics

section Mirror

variable {D V E F Q : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {K : PlaquetteCurves Γ Q} {C C' : StringPath K} {d d' : D}

/-- The two places to which a path leads are determined. -/
theorem isAligned_unique {e e' : D} (h : IsAligned C d d') (h' : IsAligned C e e') :
    d = e ∧ d' = e' :=
  ⟨h.2.1.symm.trans h'.2.1, h.2.2.1.symm.trans h'.2.2.1⟩

/-- Two paths fork in one order only: one of them is on the left. -/
theorem not_isFork_swap [DecidableEq V] {d d' : D} (h : IsFork d C C') : ¬ IsFork d' C' C := by
  rintro ⟨⟨top', l', l, h₁', h₁, hl⟩, -⟩
  obtain ⟨⟨top, k, k', h₀, h₀', hk⟩, -⟩ := h
  rw [h₀] at h₁
  rw [h₀'] at h₁'
  cases h₁
  cases h₁'
  cases top' <;> exact lt_asymm hk hl

/-- **Reflection in the surface** on which the graph is drawn exchanges left and right. -/
theorem isFork_mirror_iff [DecidableEq V] {d : D} :
    IsFork d C.mirror C'.mirror ↔ IsFork d C' C := by
  have hv (C : StringPath K) : C.mirror.vertices = C.vertices := by
    simp [StringPath.vertices, StringPath.mirror, mirrorPoint_fst, Function.comp_def]
  rw [IsFork, IsFork, hv, hv]
  refine and_congr ⟨?_, ?_⟩ (and_congr ?_ and_comm)
  · rintro ⟨_ | _, k, k', h, h', hk⟩
    · exact ⟨true, k', k, (Equiv.eq_symm_apply _).2 h', (Equiv.eq_symm_apply _).2 h, hk⟩
    · exact ⟨false, k', k, (Equiv.eq_symm_apply _).2 h', (Equiv.eq_symm_apply _).2 h, hk⟩
  · rintro ⟨_ | _, k, k', h, h', hk⟩
    · exact ⟨true, k', k, congrArg mirrorPoint h', congrArg mirrorPoint h, hk⟩
    · exact ⟨false, k', k, congrArg mirrorPoint h', congrArg mirrorPoint h, hk⟩
  · simp only [StringPath.mirror, mirrorPoint_fst]
    exact ne_comm

/-- It does not change whether the ends look alike. -/
theorem isAligned_mirror_iff {d d' : D} : IsAligned C.mirror d d' ↔ IsAligned C d d' := by
  simp only [IsAligned, StringPath.mirror, mirrorPoint_fst, mirrorPoint_sheet,
    mirrorPoint.injective.ne_iff, Bool.not_inj_iff]

end Mirror

section Prism

open Prism

/-- **The faces beside an edge**: the strings that come along an edge of the prism and follow the
faces on its left and on its right fork. -/
theorem isFork_turn (d : Fin 18) : IsFork d (turnLeft d) (turnRight d) := by
  refine ⟨⟨true, (0 : Fin 2), (1 : Fin 2), rfl, rfl, Fin.zero_lt_one⟩, ?_, ?_, ?_⟩
  all_goals
    revert d
    decide +kernel

/-- One of the strings may go below the graph. -/
theorem isFork_below : IsFork 5 below rightAndOn :=
  ⟨⟨true, (0 : Fin 5), (3 : Fin 5), rfl, rfl, by decide⟩, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- Strings that end on the same edge do not fork. -/
theorem not_isFork_left_right {d : Fin 18} : ¬ IsFork d left right := fun h =>
  h.2.1 (by decide +kernel)

/-- Strings do not fork if one of them runs through the vertex at which the other ends. -/
theorem not_isFork_left_rightAndOn {d : Fin 18} : ¬ IsFork d left rightAndOn := fun h =>
  h.2.2.2 (by decide +kernel)

/-- **The ends of a string that goes into a triangle and out again** look alike exactly for the
directions along it. -/
theorem isAligned_inAndOut_iff {b : {dir : Fin 9 → Fin 18 // graph.IsBranching dir}} :
    (IsAligned inAndOut inAndOut.start.1 inAndOut.stop.1 ∧
      b.1 (graph.edge inAndOut.start.1) ≠ inAndOut.start.1 ∧
      b.1 (graph.edge inAndOut.stop.1) ≠ inAndOut.stop.1) ↔
      b.1 0 = 10 ∧ b.1 2 = 6 := by
  have h0 : ∀ d, graph.edge d = 0 → (d ≠ 0 ↔ d = 10) := by decide +kernel
  have h2 : ∀ d, graph.edge d = 2 → (d ≠ 16 ↔ d = 6) := by decide +kernel
  rw [← h0 _ (b.2.1 0), ← h2 _ (b.2.1 2)]
  exact ⟨fun h => h.2, fun h => ⟨⟨by decide +kernel, rfl, rfl, rfl⟩, h⟩⟩

/-- The edges of the prism have such directions, without sources or sinks. -/
theorem exists_isAligned :
    ∃ b : {dir : Fin 9 → Fin 18 // graph.IsBranching dir},
      IsAligned inAndOut inAndOut.start.1 inAndOut.stop.1 ∧
        b.1 (graph.edge inAndOut.start.1) ≠ inAndOut.start.1 ∧
        b.1 (graph.edge inAndOut.stop.1) ≠ inAndOut.stop.1 :=
  ⟨⟨![10, 3, 6, 1, 4, 2, 9, 12, 15], by decide +kernel⟩, isAligned_inAndOut_iff.2 ⟨rfl, rfl⟩⟩

/-- The ends of a string that goes below the graph do not look alike. -/
theorem not_isAligned_through {d d' : Fin 18} : ¬ IsAligned through d d' :=
  fun h => absurd h.2.2.2 (by decide +kernel)

/-- A closed string has no ends that look alike. -/
theorem not_isAligned_triangle {d d' : Fin 18} : ¬ IsAligned triangle d d' :=
  fun h => h.1 rfl

end Prism

end FurtherTheorems.WalkerWang.StringEndsSanity
