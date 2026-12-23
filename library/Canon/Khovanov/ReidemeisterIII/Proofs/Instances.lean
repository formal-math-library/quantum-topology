/-
Instances of the configuration of the third Reidemeister move in the proof of Lee.
-/
import Canon.Khovanov.ReidemeisterIII.Proofs
import Canon.Diagram.Witnesses.Moves
import Canon.Lemmas.Diagram.LoopsAmong

/-!
# Instances of Lee's configuration of the third Reidemeister move

Part (2) of `KhovanovB.homology_reidemeisterIII` is stated for a third Reidemeister move in a
special position on the codes of the two diagrams: the three crossings `a`, `b`, `c` of the move
come last, the corner `x` of the triangle lies at `b` on the over strand, and the corners `y`,
`z` lie at `a` and `c`, in either order, on the under strands.  This file gives two moves between
planar codes with three crossings that are in this position, one for each order of `y` and `z`,
with the relabelling of the crossings and the turns of the darts written out, and applies the
theorem to them.

## Main definitions and results

* `KhovanovB.Example.leeCurls`, `KhovanovB.Example.leeTrefoil`: two codes with three crossings
  that differ by a third move, the corner `y` at the first crossing;
  `KhovanovB.Example.leeTrefoil₂`, `KhovanovB.Example.leeCurls₂`: the same with the corner `y` at
  the last crossing.
* `KhovanovB.Example.isOrientedMove_leeCurls`, `KhovanovB.Example.isOrientedMove_leeTrefoil₂`: the
  moves, with directions.
* `KhovanovB.Example.exists_splitting_leeCurls`, `KhovanovB.Example.exists_splitting_leeTrefoil₂`:
  all the hypotheses of part (2) hold for them; the smoothed codes agree, and the chains of the
  two diagrams split into three subcomplexes each, the last two acyclic, the first ones
  isomorphic.
-/

namespace KhovanovB

namespace Example

open Diagram Diagram.Example

/-- The code with the arcs of the triangle with a curl at each corner
(`Diagram.Example.threeCurlsEdge`) in which the strand through the darts `1` and `3` passes over
at the second crossing and under at the first and the third. -/
def leeCurls : PD :=
  ⟨3, threeCurlsEdge, threeCurlsEdge_edge, threeCurlsEdge_ne, PD.overOfOdd ![false, true, false],
    PD.overOfOdd_rot _, 0⟩

/-- The code with the arcs of the standard diagram of the trefoil
(`Diagram.Example.trefoilEdge`) in which the strand through the darts `1` and `3` passes over at
the first crossing and under at the second and the third. -/
def leeTrefoil : PD :=
  ⟨3, trefoilEdge, trefoilEdge_edge, trefoilEdge_ne, PD.overOfOdd ![true, false, false],
    PD.overOfOdd_rot _, 0⟩

/-- The code with the arcs of the standard diagram of the trefoil in which the strand through the
darts `1` and `3` passes over at the second crossing and under at the first and the third. -/
def leeTrefoil₂ : PD :=
  ⟨3, trefoilEdge, trefoilEdge_edge, trefoilEdge_ne, PD.overOfOdd ![false, true, false],
    PD.overOfOdd_rot _, 0⟩

/-- The code with the arcs of the triangle with a curl at each corner in which the strand through
the darts `1` and `3` passes over at the first crossing and under at the second and the
third. -/
def leeCurls₂ : PD :=
  ⟨3, threeCurlsEdge, threeCurlsEdge_edge, threeCurlsEdge_ne, PD.overOfOdd ![true, false, false],
    PD.overOfOdd_rot _, 0⟩

/-- A direction on `leeCurls`. -/
def leeCurlsOriented : Σ D : PD, D.Orientation :=
  ⟨leeCurls, ⟨trefoilOut, by decide, by decide, fun i => i.elim0⟩⟩

/-- The direction on `leeTrefoil` that the move gives it. -/
def leeTrefoilOriented : Σ D : PD, D.Orientation :=
  ⟨leeTrefoil, ⟨fun d => !trefoilOut d, by decide, by decide, fun i => i.elim0⟩⟩

/-- A direction on `leeTrefoil₂`. -/
def leeTrefoilOriented₂ : Σ D : PD, D.Orientation :=
  ⟨leeTrefoil₂, ⟨trefoilOut, by decide, by decide, fun i => i.elim0⟩⟩

/-- The direction on `leeCurls₂` that the move gives it. -/
def leeCurlsOriented₂ : Σ D : PD, D.Orientation :=
  ⟨leeCurls₂, ⟨fun d => !trefoilOut d, by decide, by decide, fun i => i.elim0⟩⟩

/-- The third move from `leeCurls` to `leeTrefoil`, with directions: the top strand crosses the
middle strand positively, the bottom strand negatively, and the middle strand crosses the bottom
strand positively. -/
theorem isOrientedMove_leeCurls :
    PD.IsOrientedMove (.inr (.inr (true, false, true))) leeCurlsOriented leeTrefoilOriented := by
  refine ⟨((1 : Fin 3), 3), ((0 : Fin 3), 3), ((2 : Fin 3), 3), by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    rfl, Equiv.swap (0 : Fin 3) (1 : Fin 3), fun _ => 2, ?_, ?_, ?_⟩ <;> decide

/-- The third move from `leeTrefoil₂` to `leeCurls₂`, with directions. -/
theorem isOrientedMove_leeTrefoil₂ :
    PD.IsOrientedMove (.inr (.inr (true, false, true))) leeTrefoilOriented₂
      leeCurlsOriented₂ := by
  refine ⟨((1 : Fin 3), 3), ((2 : Fin 3), 3), ((0 : Fin 3), 3), by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    rfl, Equiv.swap (0 : Fin 3) (1 : Fin 3), fun _ => 2, ?_, ?_, ?_⟩ <;> decide

/-- The third move from `leeCurls` to `leeTrefoil` at the triangle with corners at the darts `3`
of the crossings `1`, `0`, `2`, the crossings `0` and `1` exchanged and all darts turned by a half
turn, with the correspondence of the ends of the arcs that this gives. -/
theorem isOmega3At_leeCurls :
    leeCurls.IsOmega3At leeTrefoil ((1 : Fin 3), 3) ((0 : Fin 3), 3) ((2 : Fin 3), 3)
      (Equiv.swap (0 : Fin 3) (1 : Fin 3)) (fun _ => 2) fun u =>
        (Equiv.swap (0 : Fin 3) (1 : Fin 3)
          (leeCurls.trianglePerm ((1 : Fin 3), 3) ((0 : Fin 3), 3) ((2 : Fin 3), 3) u).1,
          (leeCurls.trianglePerm ((1 : Fin 3), 3) ((0 : Fin 3), 3) ((2 : Fin 3), 3) u).2 + 2) := by
  unfold PD.IsOmega3At
  decide

/-- The third move from `leeTrefoil₂` to `leeCurls₂` at the triangle with corners at the darts
`3` of the crossings `1`, `2`, `0`, with the same relabelling. -/
theorem isOmega3At_leeTrefoil₂ :
    leeTrefoil₂.IsOmega3At leeCurls₂ ((1 : Fin 3), 3) ((2 : Fin 3), 3) ((0 : Fin 3), 3)
      (Equiv.swap (0 : Fin 3) (1 : Fin 3)) (fun _ => 2) fun u =>
        (Equiv.swap (0 : Fin 3) (1 : Fin 3)
          (leeTrefoil₂.trianglePerm ((1 : Fin 3), 3) ((2 : Fin 3), 3) ((0 : Fin 3), 3) u).1,
          (leeTrefoil₂.trianglePerm ((1 : Fin 3), 3) ((2 : Fin 3), 3) ((0 : Fin 3), 3)
            u).2 + 2) := by
  unfold PD.IsOmega3At
  decide

/-- A diagram with three crossings has no crossing besides its last three, so that the condition
on the turns of the darts at the other crossings is empty. -/
theorem eq_zero_of_ne_of_fin_three (k : Fin 3) (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ 2) :
    (2 : ZMod 4) = 0 := by
  revert k
  decide

/-- Lee's configuration of the third move occurs with the corner `y` at the crossing `a` and the
corner `z` at the crossing `c`: for the move from `leeCurls` to `leeTrefoil`, with `x`, `y`, `z`
the darts `3` of the crossings `1`, `0`, `2`, the crossings `0` and `1` exchanged and all darts
turned by a half turn, all the hypotheses of part (2) of `KhovanovB.homology_reidemeisterIII`
hold.  So the two smoothed codes agree, and the chains of the two diagrams split into three
subcomplexes each, the last two acyclic and the first ones isomorphic as complexes. -/
theorem exists_splitting_leeCurls (R : Type) [CommRing R] :
    ((leeCurls.resolve (2 : Fin 3) false).resolve (1 : Fin 2) false).resolve (0 : Fin 1) true =
        ((leeTrefoil.resolve (2 : Fin 3) false).resolve (1 : Fin 2) true).resolve (0 : Fin 1)
          false ∧
      ∃ (X : Fin 3 → Submodule R (EnhancedState leeCurls → R))
        (Y : Fin 3 → Submodule R (EnhancedState leeTrefoil → R))
        (ρ : (EnhancedState leeCurls → R) →ₗ[R] (EnhancedState leeTrefoil → R)),
        DirectSum.IsInternal X ∧ DirectSum.IsInternal Y ∧
        (∀ k, X k ≤ (X k).comap (differential R leeCurls)) ∧
        (∀ k, Y k ≤ (Y k).comap (differential R leeTrefoil)) ∧
        (∀ k, k ≠ 0 → ∀ v ∈ X k, differential R leeCurls v = 0 →
          ∃ w ∈ X k, differential R leeCurls w = v) ∧
        (∀ k, k ≠ 0 → ∀ v ∈ Y k, differential R leeTrefoil v = 0 →
          ∃ w ∈ Y k, differential R leeTrefoil w = v) ∧
        (X 0).map ρ = Y 0 ∧ (∀ v ∈ X 0, ρ v = 0 → v = 0) ∧
        ∀ v ∈ X 0, ρ (differential R leeCurls v) = differential R leeTrefoil (ρ v) := by
  obtain ⟨h0, X, Y, ρ, -, -, -, -, -, -, hX, hY, hiX, hiY, haX, haY, -, -, -, -, hρ, hρi, -, hρd⟩ :=
    (homology_reidemeisterIII_proved R leeCurls leeTrefoil leeCurlsOriented.2
      leeTrefoilOriented.2 (true, false, true)
      (isOrientedMove_leeCurls.isOrientedReidemeisterMove_of_loops rfl)).2
      (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) rfl rfl rfl
      (((1 : Fin 3), 3) : leeCurls.Dart) (((0 : Fin 3), 3) : leeCurls.Dart)
      (((2 : Fin 3), 3) : leeCurls.Dart)
      rfl (Or.inl ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide)
      (Equiv.swap (0 : Fin 3) (1 : Fin 3)) (by decide)
      _ _ _ rfl rfl rfl
      (fun _ => 2) eq_zero_of_ne_of_fin_three
      _ isOmega3At_leeCurls _ rfl
      (1 : Fin 2) rfl (fun _ => (0 : Fin 1)) (fun _ => rfl)
      (1 : Fin 2) rfl (fun _ => (0 : Fin 1)) (fun _ => rfl)
      _ _ (fun _ _ => rfl) rfl _ _ (fun _ _ => rfl) rfl _ _ _ rfl rfl rfl _ _ _ rfl rfl rfl _ rfl
  exact ⟨h0, X, Y, ρ, hiX, hiY, fun k => (hX k).1, fun k => (hY k).1, haX, haY, hρ, hρi, hρd⟩

/-- Lee's configuration of the third move occurs with the corner `y` at the crossing `c` and the
corner `z` at the crossing `a`: for the move from `leeTrefoil₂` to `leeCurls₂`, with `x`, `y`,
`z` the darts `3` of the crossings `1`, `2`, `0`, all the hypotheses of part (2) of
`KhovanovB.homology_reidemeisterIII` hold, with the same conclusions. -/
theorem exists_splitting_leeTrefoil₂ (R : Type) [CommRing R] :
    ((leeTrefoil₂.resolve (2 : Fin 3) false).resolve (1 : Fin 2) false).resolve (0 : Fin 1)
          true =
        ((leeCurls₂.resolve (2 : Fin 3) false).resolve (1 : Fin 2) true).resolve (0 : Fin 1)
          false ∧
      ∃ (X : Fin 3 → Submodule R (EnhancedState leeTrefoil₂ → R))
        (Y : Fin 3 → Submodule R (EnhancedState leeCurls₂ → R))
        (ρ : (EnhancedState leeTrefoil₂ → R) →ₗ[R] (EnhancedState leeCurls₂ → R)),
        DirectSum.IsInternal X ∧ DirectSum.IsInternal Y ∧
        (∀ k, X k ≤ (X k).comap (differential R leeTrefoil₂)) ∧
        (∀ k, Y k ≤ (Y k).comap (differential R leeCurls₂)) ∧
        (∀ k, k ≠ 0 → ∀ v ∈ X k, differential R leeTrefoil₂ v = 0 →
          ∃ w ∈ X k, differential R leeTrefoil₂ w = v) ∧
        (∀ k, k ≠ 0 → ∀ v ∈ Y k, differential R leeCurls₂ v = 0 →
          ∃ w ∈ Y k, differential R leeCurls₂ w = v) ∧
        (X 0).map ρ = Y 0 ∧ (∀ v ∈ X 0, ρ v = 0 → v = 0) ∧
        ∀ v ∈ X 0, ρ (differential R leeTrefoil₂ v) = differential R leeCurls₂ (ρ v) := by
  obtain ⟨h0, X, Y, ρ, -, -, -, -, -, -, hX, hY, hiX, hiY, haX, haY, -, -, -, -, hρ, hρi, -, hρd⟩ :=
    (homology_reidemeisterIII_proved R leeTrefoil₂ leeCurls₂ leeTrefoilOriented₂.2
      leeCurlsOriented₂.2 (true, false, true)
      (isOrientedMove_leeTrefoil₂.isOrientedReidemeisterMove_of_loops rfl)).2
      (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) rfl rfl rfl
      (((1 : Fin 3), 3) : leeTrefoil₂.Dart) (((2 : Fin 3), 3) : leeTrefoil₂.Dart)
      (((0 : Fin 3), 3) : leeTrefoil₂.Dart)
      rfl (Or.inr ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide)
      (Equiv.swap (0 : Fin 3) (1 : Fin 3)) (by decide)
      _ _ _ rfl rfl rfl
      (fun _ => 2) eq_zero_of_ne_of_fin_three
      _ isOmega3At_leeTrefoil₂ _ rfl
      (1 : Fin 2) rfl (fun _ => (0 : Fin 1)) (fun _ => rfl)
      (1 : Fin 2) rfl (fun _ => (0 : Fin 1)) (fun _ => rfl)
      _ _ (fun _ _ => rfl) rfl _ _ (fun _ _ => rfl) rfl _ _ _ rfl rfl rfl _ _ _ rfl rfl rfl _ rfl
  exact ⟨h0, X, Y, ρ, hiX, hiY, fun k => (hX k).1, fun k => (hY k).1, haX, haY, hρ, hρi, hρd⟩

end Example

end KhovanovB
