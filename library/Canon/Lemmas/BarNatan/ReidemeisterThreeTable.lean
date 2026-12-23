import Canon.Lemmas.BarNatan.ReductionCheck
import Canon.Lemmas.BarNatan.ReidemeisterThreeCube

/-!
# The cubes of the third Reidemeister move, by tables

The cobordisms between neighbouring models of the smoothings of the two triangles of the third
Reidemeister move are given by labels of their ports (`BarNatan.triCobL_000_001` and the
following).  This file collects these labels in two tables, `BarNatan.triLabL` and
`BarNatan.triLabR`, and builds from them, for every choice `o` of the over strands, the cubes
of models `BarNatan.triCubeL o` and `BarNatan.triCubeR o` of the two triangles, in the form
that the decidable identities of `BarNatan.CobCube` take.
-/

namespace BarNatan

/-- The labels of the cobordism between two neighbouring models of the triangle before the move:
the labels of the six boundary points, of the loops of the first model and of the loops of the
second one. -/
def triLabL (u u' : Fin 3 → Bool) : (Fin 6 → ℕ) × ℕ × ℕ :=
  match u 0, u 1, u 2, u' 0, u' 1, u' 2 with
  | false, false, false, false, false, true => (![0, 0, 0, 1, 1, 0], 0, 0)
  | false, false, false, false, true, false => (![0, 1, 1, 2, 2, 0], 0, 0)
  | false, false, false, true, false, false => (![0, 1, 1, 0, 0, 0], 0, 0)
  | false, false, true, false, false, false => (![0, 0, 0, 1, 1, 0], 0, 0)
  | false, false, true, false, true, true => (![0, 0, 0, 1, 1, 0], 0, 0)
  | false, false, true, true, false, true => (![0, 0, 1, 1, 1, 1], 0, 0)
  | false, true, false, false, false, false => (![0, 1, 1, 2, 2, 0], 0, 0)
  | false, true, false, false, true, true => (![0, 1, 1, 2, 2, 0], 1, 0)
  | false, true, false, true, true, false => (![0, 1, 1, 2, 2, 0], 2, 0)
  | false, true, true, false, false, true => (![0, 0, 0, 1, 1, 0], 0, 0)
  | false, true, true, false, true, false => (![0, 1, 1, 2, 2, 0], 0, 1)
  | false, true, true, true, true, true => (![0, 1, 1, 1, 1, 0], 0, 0)
  | true, false, false, false, false, false => (![0, 1, 1, 0, 0, 0], 0, 0)
  | true, false, false, true, false, true => (![0, 0, 0, 0, 1, 1], 0, 0)
  | true, false, false, true, true, false => (![0, 1, 1, 0, 0, 0], 0, 0)
  | true, false, true, false, false, true => (![0, 0, 1, 1, 1, 1], 0, 0)
  | true, false, true, true, false, false => (![0, 0, 0, 0, 1, 1], 0, 0)
  | true, false, true, true, true, true => (![0, 0, 1, 1, 0, 0], 0, 0)
  | true, true, false, false, true, false => (![0, 1, 1, 2, 2, 0], 0, 2)
  | true, true, false, true, false, false => (![0, 1, 1, 0, 0, 0], 0, 0)
  | true, true, false, true, true, true => (![0, 1, 1, 1, 1, 0], 0, 0)
  | true, true, true, false, true, true => (![0, 1, 1, 1, 1, 0], 0, 0)
  | true, true, true, true, false, true => (![0, 0, 1, 1, 0, 0], 0, 0)
  | true, true, true, true, true, false => (![0, 1, 1, 1, 1, 0], 0, 0)
  | _, _, _, _, _, _ => (![0, 0, 0, 0, 0, 0], 0, 0)

/-- The labels of the cobordism between two neighbouring models of the triangle after the move:
the labels of the six boundary points, of the loops of the first model and of the loops of the
second one. -/
def triLabR (u u' : Fin 3 → Bool) : (Fin 6 → ℕ) × ℕ × ℕ :=
  match u 0, u 1, u 2, u' 0, u' 1, u' 2 with
  | false, false, false, false, false, true => (![0, 0, 1, 1, 1, 1], 0, 0)
  | false, false, false, false, true, false => (![0, 0, 1, 1, 2, 2], 0, 1)
  | false, false, false, true, false, false => (![0, 0, 0, 0, 1, 1], 0, 0)
  | false, false, true, false, false, false => (![0, 0, 1, 1, 1, 1], 0, 0)
  | false, false, true, false, true, true => (![0, 0, 1, 1, 1, 1], 0, 0)
  | false, false, true, true, false, true => (![0, 0, 0, 1, 1, 0], 0, 0)
  | false, true, false, false, false, false => (![0, 0, 1, 1, 2, 2], 1, 0)
  | false, true, false, false, true, true => (![0, 0, 1, 1, 2, 2], 2, 0)
  | false, true, false, true, true, false => (![0, 0, 1, 1, 2, 2], 0, 0)
  | false, true, true, false, false, true => (![0, 0, 1, 1, 1, 1], 0, 0)
  | false, true, true, false, true, false => (![0, 0, 1, 1, 2, 2], 0, 2)
  | false, true, true, true, true, true => (![0, 0, 1, 1, 0, 0], 0, 0)
  | true, false, false, false, false, false => (![0, 0, 0, 0, 1, 1], 0, 0)
  | true, false, false, true, false, true => (![0, 1, 1, 0, 0, 0], 0, 0)
  | true, false, false, true, true, false => (![0, 0, 0, 0, 1, 1], 0, 0)
  | true, false, true, false, false, true => (![0, 0, 0, 1, 1, 0], 0, 0)
  | true, false, true, true, false, false => (![0, 1, 1, 0, 0, 0], 0, 0)
  | true, false, true, true, true, true => (![0, 1, 1, 1, 1, 0], 0, 0)
  | true, true, false, false, true, false => (![0, 0, 1, 1, 2, 2], 0, 0)
  | true, true, false, true, false, false => (![0, 0, 0, 0, 1, 1], 0, 0)
  | true, true, false, true, true, true => (![0, 0, 1, 1, 0, 0], 0, 0)
  | true, true, true, false, true, true => (![0, 0, 1, 1, 0, 0], 0, 0)
  | true, true, true, true, false, true => (![0, 1, 1, 1, 1, 0], 0, 0)
  | true, true, true, true, true, false => (![0, 0, 1, 1, 0, 0], 0, 0)
  | _, _, _, _, _, _ => (![0, 0, 0, 0, 0, 0], 0, 0)

/-- The cube of models of the triangle before the move, the odd strand being over at the
crossings `c` with `o c = true`: the vertex `s` is the model of the state in which the
crossings whose even strand is over have changed their smoothing, and the cobordisms are
given by the labels. -/
def triCubeL (o : Fin 3 → Bool) : CobCube 6 3 where
  X := fun s => triModelL fun c => s c == o c
  cob := fun s s' => Cobordism.ofPortLabel
    (triLabL (fun c => s c == o c) fun c => s' c == o c).1
    (triLabL (fun c => s c == o c) fun c => s' c == o c).2.1
    (triLabL (fun c => s c == o c) fun c => s' c == o c).2.2

/-- The cube of models of the triangle after the move, the odd strand being over at the
crossings `c` with `o c = true`. -/
def triCubeR (o : Fin 3 → Bool) : CobCube 6 3 where
  X := fun s => triModelR fun c => s c == o c
  cob := fun s s' => Cobordism.ofPortLabel
    (triLabR (fun c => s c == o c) fun c => s' c == o c).1
    (triLabR (fun c => s c == o c) fun c => s' c == o c).2.1
    (triLabR (fun c => s c == o c) fun c => s' c == o c).2.2

/-- The cobordisms between neighbouring models of the triangle before the move are those
given by the labels `BarNatan.triLabL`, in both directions of every edge of the cube. -/
theorem triModelL_cob_eq : ∀ u u' : Fin 3 → Bool, IsCubeEdge u u' ∨ IsCubeEdge u' u →
    triModelL_isTriModel.cob u u' = Cobordism.ofPortLabel (triLabL u u').1
      (triLabL u u').2.1 (triLabL u u').2.2 := by
  rw [forall_cube_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [forall_cube_three] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_000_001.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun _ => triCobL_000_010.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_000_100.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_001_000.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_001_011.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_001_101.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_010_000.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_010_011.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_010_110.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_011_001.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun _ => triCobL_011_010.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_011_111.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun _ => triCobL_100_000.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_100_101.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun _ => triCobL_100_110.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_101_001.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_101_100.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_101_111.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_110_010.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_110_100.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_110_111.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_111_011.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobL_111_101.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun _ => triCobL_111_110.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)

/-- The cobordisms between neighbouring models of the triangle after the move are those
given by the labels `BarNatan.triLabR`, in both directions of every edge of the cube. -/
theorem triModelR_cob_eq : ∀ u u' : Fin 3 → Bool, IsCubeEdge u u' ∨ IsCubeEdge u' u →
    triModelR_isTriModel.cob u u' = Cobordism.ofPortLabel (triLabR u u').1
      (triLabR u u').2.1 (triLabR u u').2.2 := by
  rw [forall_cube_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [forall_cube_three] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_000_001.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun _ => triCobR_000_010.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_000_100.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_001_000.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_001_011.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_001_101.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_010_000.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_010_011.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_010_110.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_011_001.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun _ => triCobR_011_010.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_011_111.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun _ => triCobR_100_000.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_100_101.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun _ => triCobR_100_110.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_101_001.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_101_100.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_101_111.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_110_010.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_110_100.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_110_111.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_111_011.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)
  · exact fun _ => triCobR_111_101.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun _ => triCobR_111_110.trans (Cobordism.ofPortLabel_eq _ _ _ _ _).symm
  · exact fun h => absurd h (by decide)

/-- **The decidable identities of the third Reidemeister move** for the over strands `o`: the
identities of the circles of the two triangles, of the identification of the smoothings that
are not contracted and of the reduced differentials, and the degrees of the edges. -/
def TriCheck (o : Fin 3 → Bool) : Prop :=
  ∃ x y x' y' : Fin 6,
    (triCubeL o).SideCheck (triangleEdge o false) (triangleCircle o) (triangleEdge o true) x y ∧
    (triCubeR o).SideCheck (triangleEdge o false) (triangleCircle o) (triangleEdge o true)
      x' y' ∧
    (triCubeL o).IdentCheck (triCubeR o) (triangleEdge o false) (triangleCircle o)
      (triangleEdge o true)
      (some (triangleEdge o false, triangleCircle o, triangleEdge o true)) (triangleIdent o)
      (triangleSign o) 0 ∧
    (triCubeL o).CommCheck (triCubeR o) (triangleEdge o false) (triangleCircle o)
      (triangleEdge o true)
      (some (triangleEdge o false, triangleCircle o, triangleEdge o true)) (triangleIdent o)
      (triangleSign o) ∧
    (triCubeL o).EdgeDegCheck ∧ (triCubeR o).EdgeDegCheck

end BarNatan
