import Canon.Lemmas.BarNatan.ReidemeisterTwo

/-!
# The reduction of the bracket of the bigon

The matrices `(1 - h d) ι` and `ι' (1 - d h)` built from the homotopy `h` that contracts the
circle of the bigon are mutually inverse homotopy equivalences of degree `0` between the cube of
the bigon and the parallel strands, in the form `BarNatan.IsMatReduction`
(`BarNatan.isMatReduction_bigon`).

The identities between cobordisms behind this hold for every cube with one circle
(`Canon/Lemmas/BarNatan/CircleCube.lean`).
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

/-- The cube of the two parallel strands: a single vertex. -/
abbrev parallelCube : CobCube 4 0 := ⟨parallel.smoothing, parallel.cubeCob⟩

/-- The state `01` of the bigon is the one that is not contracted. -/
theorem eq_of_not_contracted_bigon {s : Fin 2 → Bool} (hs : ¬ CobCube.Contracted
    (some (![false, false], ![true, false], ![true, true])) s) : s = ![false, true] := by
  decide +revert

/-- **The chain maps of the second Reidemeister move form a reduction.** -/
theorem isMatReduction_bigon :
    IsMatReduction bigon.smoothing parallel.smoothing (fun a => (cubeHeight a : ℤ))
      (fun a => (cubeHeight a : ℤ)) (-1) (cubeDiff bigon.cubeEdgeMap inferInstance)
      (circleHomotopy bigon.smoothing inferInstance ![false, false] ![true, false] ![true, true])
      (cubeDiff parallel.cubeEdgeMap inferInstance) 0
      (circleIdent bigon.smoothing parallel.smoothing ![false, false] ![true, false]
        ![true, true] (fun _ => ![]) fun _ => 1)
      (circleIdentInv bigon.smoothing parallel.smoothing ![false, false] ![true, false]
        ![true, true] (fun _ => ![]) fun _ => 1) := by
  have h : ∀ s, ¬ CobCube.Contracted (some (![false, false], ![true, false], ![true, true])) s →
      ∀ q, (bigon.smoothing s).pair q = (parallel.smoothing ![]).pair q := fun s hs q => by
    obtain rfl := eq_of_not_contracted_bigon hs
    exact (bigon_pair_01 q).trans (parallel_pair q).symm
  exact bigonCube.isMatReduction parallelCube (x' := 0) (y' := 0)
    (cubeDiff_comp_cubeDiff isCommCube_bigon _)
    (cubeDiff_comp_cubeDiff
      (isCommCube_cubeEdgeMap_of_numCrossings_le_one parallel (Nat.zero_le 1)) _)
    bigonCube_hasCircle.sideCheck (c' := none) trivial
    (CobCube.identCheck_of_pair (fun a a' ha ha' _ => (eq_of_not_contracted_bigon ha).trans
        (eq_of_not_contracted_bigon ha').symm)
      (fun b _ => ⟨![false, true], by decide, Subsingleton.elim _ _⟩)
      (fun a ha => ⟨id, by rw [eq_of_not_contracted_bigon ha]; decide, Or.inl rfl⟩)
      (fun a ha => bigonCube_hasCircle.isEmpty a fun e => ha (Or.inr (Or.inl e)))
      (fun _ _ => isEmpty_loop_parallel _) h)
    (CobCube.commCheck_of_signCheck bigonCube_hasCircle
      (fun b b' => parallel.hasSaddles.edgeTerms b b') (fun _ _ => isEmpty_loop_parallel _)
      (fun a ha => ⟨id, h a ha⟩)
      (by decide : CobCube.SignCheck (n' := 0) _ _ _ none (fun _ => ![]) fun _ => 1))
    bigonCube_hasCircle.degree parallel.hasSaddles.degree

end BarNatan
