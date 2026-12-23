/-
Tests for paths just above the boundary surface.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.EssentialPath
import Canon.Lemmas.FurtherTheorems.WalkerWang.EssentialPieces
import Canon.Lemmas.FurtherTheorems.WalkerWang.SolidTorusCount
import Canon.Lemmas.FurtherNotions.BoundaryStrings.BallCircle
import Canon.Models.FurtherNotions.BoundaryStrings.BallLattice
import Canon.Models.FurtherNotions.BoundaryStrings.SurfaceStrings
import Canon.Models.FurtherNotions.BoundaryStrings.TorusMeridian
import Canon.Models.FurtherNotions.BoundaryStrings.TorusWinding
import Canon.FurtherNotions.BoundaryStrings.Region.Sanity
import Canon.FurtherNotions.BoundaryStrings.SurfacePath

/-!
# Tests for paths just above the boundary surface

* A path meets no two-cell (`start_iterate_ne`), and all of it lies on one piece of the surface cut
  along the two-cells, which faces the outside (`exists_gap_mem_outside`). The two-cells around this
  piece are in the boundary of the region (`exists_gap_boundary`).
* A path is determined by its curve and its length (`eq_of_length_eq`), and there are two-cells at
  both of its ends (`sourceCells_nonempty`, `mem_sourceCells_iff`).
* Beside the surface of a ball there are paths exactly on its outer side, and no closed path there
  winds once (`exists_stop_eq_iff`, `not_windsOnce`).
* In a solid torus the ends of a path can be as far apart as one likes (`exists_long_path`), and on
  the boundary of every lattice there is a closed path that is not null-homologous
  (`exists_closed_path`).
* A closed path that winds once is not null-homologous (`edgeChain_ne_sum`), nor up to two-cells a
  multiple of another chain (`isUnit_of_edgeChain_eq`), and in a solid torus it does not separate
  the boundary (`natCard_pieces_eq`). A meridian does not separate it either, but does not wind once
  (`exists_meridian`), and there is a closed path that winds twice (`exists_twice`).
* For one lattice in a solid torus the paths that wind once are found by counting rows
  (`windsOnce_iff_abs_sum_eq`), and the longitude is one of them (`windsOnce_longitude_iff`,
  `exists_windsOnce`).
-/

namespace FurtherNotions.BoundaryStrings.SurfacePathTest

open CombinatorialMapB LatticeConjectures FurtherNotions.WalkerWang

universe u

section Path

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P Q : Type*} {L : PlaquetteCurves Γ P} {X : Type*}
  [TopologicalSpace X] {S : LatticeIn L X} {K : PlaquetteCurves Γ Q} {i : P → Q} {q : Q}

/-- The points of a path are successive points of its curve. -/
theorem exists_iterate_eq (C : SurfacePath S K i q) {x}
    (hx : x ∈ C.start :: (C.inner ++ [C.stop])) : ∃ n, K.next^[n] (K.start q) = x := by
  rw [C.follows, C.start_eq] at hx
  obtain ⟨n, -, rfl⟩ := List.mem_iterate.1 hx
  exact ⟨n, rfl⟩

/-- **All of a path lies on one piece of the surface cut along the two-cells**, and this piece faces
the outside. -/
theorem exists_gap_mem_outside (C : SurfacePath S K i q) :
    ∃ f, IsSubsystem i L K f ∧ ∃ o ∈ S.outside, ∀ x ∈ C.start :: (C.inner ++ [C.stop]),
      ∃ g, (∀ j, f _ _ _ j < x.2.2.2 ↔ j.castSucc < g) ∧
        Quot.mk L.AreAdjacent ⟨x.1, x.2.1, x.2.2.1, g⟩ = o := by
  obtain ⟨f, hf, h⟩ := C.isAbove
  obtain ⟨g, hg, ho⟩ := h _ List.mem_cons_self
  refine ⟨f, hf, _, ho, fun x hx => ?_⟩
  obtain ⟨n, rfl⟩ := exists_iterate_eq C hx
  rw [← C.start_eq]
  exact exists_gap_iterate hf (fun y => C.start_eq ▸ mapPoint_ne_start hf C.ne_curve y) hg n

/-- **A path runs beside the boundary of `X`**: the two-cells around the piece on which it lies are in
the boundary. -/
theorem exists_gap_boundary (C : SurfacePath S K i q) (e : X ≃ₜ region L S.outside) :
    ∃ f, IsSubsystem i L K f ∧ ∃ o, (∀ x ∈ C.start :: (C.inner ++ [C.stop]),
      ∃ g, (∀ j, f _ _ _ j < x.2.2.2 ↔ j.castSucc < g) ∧
        Quot.mk L.AreAdjacent ⟨x.1, x.2.1, x.2.2.1, g⟩ = o) ∧
      ∀ c, flagCell L c = o → ∀ t : stdSimplex ℝ (Fin 4), t.1 3 = 0 →
        ∃ y ∈ TopManifold.boundary 3 X, (e y : L.cellulatedSpace) = L.toCellulatedSpace c t := by
  obtain ⟨f, hf, o, ho, h⟩ := exists_gap_mem_outside C
  refine ⟨f, hf, o, h, fun c hc t ht => ?_⟩
  have hr := RegionTest.toCellulatedSpace_mem_region L S.outside c ht
  exact ⟨e.symm ⟨_, hr⟩, (RegionTest.mem_boundary_iff S e _).2 ⟨c, hc ▸ ho, t, ht, by simp⟩, by simp⟩

/-- **A path meets no two-cell**: none of its points is on the curve of one. -/
theorem start_iterate_ne (C : SurfacePath S K i q) {x}
    (hx : x ∈ C.start :: (C.inner ++ [C.stop])) (p : P) (n : ℕ) :
    K.next^[n] (K.start (i p)) ≠ x ∧ K.next^[n] (K.start (i p)) ≠ K.chord x := by
  obtain ⟨m, hm⟩ := exists_iterate_eq C hx
  refine not_or.1 fun h => C.ne_curve p ((K.cover x).unique ⟨n, h⟩ ⟨m, Or.inl hm⟩)

/-- Along one curve there is one path of each length. -/
theorem eq_of_length_eq {C C' : SurfacePath S K i q}
    (h : C.inner.length = C'.inner.length) : C = C' := by
  have hf := C.follows
  rw [h, C.start_eq, ← C'.start_eq, ← C'.follows] at hf
  obtain ⟨S, c, d, _, h₁, _, _, h₂, h₃⟩ := C
  obtain ⟨S', c', d', _, h₁', _, _, h₂', h₃'⟩ := C'
  obtain rfl : S = S' := by
    obtain ⟨start, inner, stop, _, _, _, rfl, rfl, _⟩ := S
    obtain ⟨start', inner', stop', _, _, _, rfl, rfl, _⟩ := S'
    obtain rfl : start = start' := h₁.trans h₁'.symm
    obtain ⟨rfl, hs⟩ := List.append_inj' (List.cons.inj hf).2 rfl
    obtain rfl : stop = stop' := by simpa using hs
    rfl
  obtain rfl : c = c' := Set.ext fun p => (h₂ p).trans (h₂' p).symm
  obtain rfl : d = d' := Set.ext fun p => (h₃ p).trans (h₃' p).symm
  rfl

/-- The two-cells at an end of a path are those whose curves beside it pass this end. -/
theorem mem_sourceCells_iff (C : SurfacePath S K i q) (p : P) :
    (p ∈ C.sourceCells ↔ C.source ∈ K.plaquetteVertices (i p)) ∧
      (p ∈ C.targetCells ↔ C.target ∈ K.plaquetteVertices (i p)) := by
  obtain ⟨f, hf, -⟩ := C.isAbove
  rw [plaquetteVertices_subsystem hf.1 hf.2.1 hf.2.2 p]
  exact ⟨C.mem_sourceCells p, C.mem_targetCells p⟩

/-- There are two-cells at both ends of a path, as each edge of a lattice is on one. -/
theorem sourceCells_nonempty (C : SurfacePath S K i q) :
    C.sourceCells.Nonempty ∧ C.targetCells.Nonempty := by
  have h (d : D) : ∃ p, Γ.vert d ∈ L.plaquetteVertices p := by
    obtain ⟨x, -, -, rfl, -⟩ := S.hasPassage d
    obtain ⟨p, ⟨n, hn⟩, -⟩ := L.cover x
    refine ⟨p, List.mem_toFinset.2 (List.mem_map.2 ⟨_, L.mem_loop_iff_iterate.2 ⟨n, rfl⟩, ?_⟩)⟩
    rcases hn with hn | hn
    · exact congrArg (fun y => Γ.vert y.1) hn
    · exact (congrArg (fun y => Γ.vert y.1) hn).trans (L.chord_vert x)
  obtain ⟨⟨p, hp⟩, ⟨r, hr⟩⟩ := h (Γ.flip C.start.1), h C.stop.1
  exact ⟨⟨p, (C.mem_sourceCells p).2 (C.source_eq ▸ hp)⟩, r, (C.mem_targetCells r).2
    (C.target_eq ▸ hr)⟩

/-- If there is a path along a curve, the gap in which the curve starts faces the outside, however
this gap is found. -/
theorem mem_outside (C : SurfacePath S K i q) {f} (hf : IsSubsystem i L K f) {g}
    (hg : ∀ j, f _ _ _ j < (K.start q).2.2.2 ↔ j.castSucc < g) :
    Quot.mk L.AreAdjacent ⟨(K.start q).1, (K.start q).2.1, (K.start q).2.2.1, g⟩ ∈ S.outside := by
  obtain ⟨f', hf', h⟩ := C.isAbove
  obtain ⟨g', hg', ho⟩ := h (K.start q) (C.start_eq ▸ List.mem_cons_self)
  obtain rfl := hf.eq hf'
  obtain rfl : g = g' := IsGapAt.eq hg hg'
  exact ho

end Path

section Ball

open ThetaSphere BallCircle Metric

/-- The path along the circle on the outer side of a ball, or along the half of it. -/
noncomputable def circlePath (closed : Bool) :
    SurfacePath BallLattice.lattice (facesAndCircle true) some none where
  start := (facesAndCircle true).start none
  inner := bif closed then [(facesAndCircle true).next ((facesAndCircle true).start none)] else []
  stop := (facesAndCircle true).next^[if closed then 2 else 1] ((facesAndCircle true).start none)
  source := 1
  target := if closed then 0 else 1
  sourceCells := {p | 1 ∈ BallLattice.curves.plaquetteVertices p}
  targetCells := {p | (if closed then 0 else 1) ∈ BallLattice.curves.plaquetteVertices p}
  ends_mid := by revert closed; decide +kernel
  source_eq := rfl
  target_eq := by revert closed; decide +kernel
  isChain := by
    cases closed
    exacts [List.isChain_pair.2 (Or.inl rfl),
      List.isChain_cons_cons.2 ⟨Or.inl rfl, List.isChain_pair.2 (Or.inl rfl)⟩]
  once := by revert closed; decide +kernel
  closed_or_open := by revert closed; decide +kernel
  ne_curve := Option.some_ne_none
  start_eq := rfl
  follows := by revert closed; decide +kernel
  isAbove := exists_isSubsystem_forall_mem BallLattice.outside (isSubsystem_keepFace true)
    Option.some_ne_none (i := (1 : Fin 3)) (m := (bif closed then 1 else 0) + 2)
    (by unfold IsGapAt; decide +kernel) rfl (by revert closed; decide +kernel)
  mem_sourceCells _ := Iff.rfl
  mem_targetCells _ := Iff.rfl

/-- **In a ball** paths run along the circle if it lies on the outer side of the surface, and along
no other curve. They can end at each point of the circle. -/
theorem exists_stop_eq_iff : ∃ S : LatticeIn (ofSystem facialSystem)
    (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1), S.outside = {outerPiece} ∧
      ∀ (outer : Bool) (q : Option (Fin 3))
        (x : thetaSphere.SidePoint (facesAndCircle outer).mid (facesAndCircle outer).corner),
        (∃ C : SurfacePath S (facesAndCircle outer) some q, C.stop = x) ↔ outer = true ∧ q = none ∧
          ∃ n, (facesAndCircle outer).next^[n] ((facesAndCircle outer).start none) = x := by
  refine ⟨BallLattice.lattice, rfl, fun outer q x => ⟨?_, ?_⟩⟩
  · rintro ⟨C, rfl⟩
    obtain rfl : q = none := by
      rcases q with _ | p
      exacts [rfl, absurd rfl (C.ne_curve p)]
    refine ⟨?_, rfl, exists_iterate_eq C (by simp)⟩
    by_contra h
    obtain rfl : outer = false := by simpa using h
    exact absurd (val_eq_one (mem_outside C (isSubsystem_keepFace false) (g := (0 : Fin 1))
      (by decide +kernel))) (by decide)
  · rintro ⟨rfl, rfl, n, rfl⟩
    have hper : Function.IsPeriodicPt (facesAndCircle true).next 2
      ((facesAndCircle true).start none) := by decide +kernel
    rw [← hper.iterate_mod_apply]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]
    exacts [⟨circlePath true, hper⟩, ⟨circlePath false, rfl⟩]

/-- **In a ball** no closed path winds once, as each is null-homologous. -/
theorem not_windsOnce : ∃ S : LatticeIn (ofSystem facialSystem)
    (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1), S.outside = {outerPiece} ∧
      ∀ {Q : Type} {K : PlaquetteCurves thetaSphere Q} {i : Fin 3 → Q} {q : Q}
        (C : SurfacePath S K i q), ¬ C.WindsOnce := by
  refine ⟨BallLattice.lattice, rfl, ?_⟩
  intro Q K i q C h
  let z := edgeChain (C.start :: C.inner)
  have hz : z 0 + z 1 + z 2 = 0 := by
    have h := SurfacePath.sum_edgeChain_eq_zero h.1 (0 : Fin 2)
    rwa [show ({d | thetaSphere.vert d = 0} : Finset (Fin 6)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      ← add_assoc] at h
  have hf (d : Fin 6) : z (thetaSphere.flip d) = -z d := edgeChain_flip _ d
  have hL (p : Fin 3) : edgeChain (BallLattice.curves.loop p) =
      ![![1, -1, 0, -1, 1, 0], ![0, 1, -1, 0, -1, 1], ![-1, 0, 1, 1, 0, -1]] p := by
    rw [BallLattice.curves.loop_eq_iterate p 2 two_ne_zero (by revert p; decide +kernel)
      (by revert p; decide +kernel)]
    revert p
    decide +kernel
  refine h.edgeChain_ne_sum ![z 0, z 0 + z 1, 0] (funext fun d => ?_)
  change z d = _
  have h0 : z 3 = -z 0 := hf 0
  have h1 : z 4 = -z 1 := hf 1
  have h2 : z 5 = -z 2 := hf 2
  fin_cases d <;> simp [Fin.sum_univ_three, hL] <;> omega

end Ball

section SolidTorus

open TorusLattice LongTorus Metric

section General

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P : Type*} [Fintype P] {L : PlaquetteCurves Γ P} {X : Type*}
  [TopologicalSpace X]

/-- **On the boundary of every lattice in a solid torus there is a closed path that is not
null-homologous**: it bounds no integral combination of two-cells. -/
theorem exists_closed_path (S : LatticeIn L X)
    (e : X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle) :
    ∃ (K : PlaquetteCurves Γ (Option P)) (C : SurfacePath S K some none), C.stop = C.start ∧
      ∀ n : P → ℤ, edgeChain (C.start :: C.inner) ≠ ∑ p, n p • edgeChain (L.loop p) :=
  FurtherTheorems.WalkerWang.exists_surfacePath S e

variable {S : LatticeIn L X} {K : PlaquetteCurves Γ (Option P)} {C : SurfacePath S K some none}

/-- A closed path that winds once is not null-homologous. -/
theorem edgeChain_ne_sum (hC : C.WindsOnce) (n : P → ℤ) :
    edgeChain (C.start :: C.inner) ≠ ∑ p, n p • edgeChain (L.loop p) :=
  hC.edgeChain_ne_sum n

/-- **Up to two-cells a closed path that winds once is no proper multiple of another chain.** So a
path that winds three times does not wind once. -/
theorem isUnit_of_edgeChain_eq (hC : C.WindsOnce) {m : ℤ} {c : D → ℤ} {n : P → ℤ}
    (h : edgeChain (C.start :: C.inner) = m • c + ∑ p, n p • edgeChain (L.loop p)) : IsUnit m := by
  obtain ⟨-, w, hw, h1⟩ := hC
  refine isUnit_of_dvd_one ⟨∑ d, w d * c d, h1.symm.trans ?_⟩
  simp_rw [h, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm (w _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hw, mul_zero, Finset.sum_const_zero, add_zero]

/-- **In a solid torus a closed path that winds once does not separate the boundary**: the surface
cut along the two-cells has as many pieces when it is cut along the path as well. -/
theorem natCard_pieces_eq (e : X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle)
    (hC : C.WindsOnce) : Nat.card (Quot K.AreAdjacent) = Nat.card (Quot L.AreAdjacent) :=
  FurtherTheorems.WalkerWang.card_pieces_eq (FurtherTheorems.WalkerWang.card_add_one_eq L S e) hC.1
    hC.edgeChain_ne_sum

end General

/-- The path along the longitude from the row `0` to the row `m`. -/
noncomputable def longPath {n : ℕ} (m : ZMod (n + 3)) :
    SurfacePath (TorusLattice.lattice n) (ofSystem (discsAndLongitude n)) some none :=
  ofSurfaceString (TorusLattice.lattice n) (openString m) isSubsystem_keepIndex (g := (1 : Fin 3))
    (by decide : ∀ j : Fin 2, (keepIndex (false, false, 2) false true j : ℕ) < 1 ↔ (j : ℕ) < 1) rfl

/-- **The ends of a path can be as far apart as one likes**: for each `l ≠ 0` there is a lattice in
the solid torus, and a path just above its boundary whose ends are more than `l` edges apart and on
no common two-cell. -/
theorem exists_long_path {l : ℕ} (hl : l ≠ 0) :
    ∃ C : SurfacePath (TorusLattice.lattice (2 * l)) (ofSystem (discsAndLongitude (2 * l))) some
        none,
      Disjoint C.sourceCells C.targetCells ∧
        ∀ γ, (hexagons (2 * l)).IsPath γ C.source C.target → l < γ.length :=
  ⟨longPath l, disjoint_openString hl, fun _ => lt_length_of_isPath⟩

/-- So there can be other two-cells at the one end than at the other. -/
theorem exists_sourceCells_ne : ∃ (D V E F P X : Type) (_ : Fintype D) (_ : DecidableEq D)
    (_ : DecidableEq V) (_ : TopologicalSpace X) (Γ : CombinatorialMapB D V E F)
    (L : PlaquetteCurves Γ P) (S : LatticeIn L X) (K : PlaquetteCurves Γ (Option P))
    (C : SurfacePath S K some none), C.sourceCells ≠ C.targetCells := by
  obtain ⟨C, hC, -⟩ := exists_long_path one_ne_zero
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, C, fun h =>
    (sourceCells_nonempty C).1.ne_empty (disjoint_self.1 (h ▸ hC))⟩

/-- **In the solid torus** a closed path winds once exactly if in all it gets three rows further, in
one direction or the other. -/
theorem windsOnce_iff_abs_sum_eq {Q : Type*} {K : PlaquetteCurves (hexagons 0) Q}
    {i : ZMod (0 + 3) × Fin 3 → Q} {q : Q} (C : SurfacePath (TorusLattice.lattice 0) K i q) :
    C.WindsOnce ↔ C.stop = C.start ∧
      |((C.start :: C.inner).map fun x => if x.2.1 then 0 else shift x.1.2).sum| = 3 :=
  TorusLattice.windsOnce_iff C

set_option synthInstance.maxSize 10000 in
/-- **The longitude** runs once round the solid torus, so a path along it winds once if it closes
up. -/
theorem windsOnce_longitude_iff (C : SurfacePath (TorusLattice.lattice 0)
    (ofSystem (discsAndLongitude 0)) some none) : C.WindsOnce ↔ C.stop = C.start := by
  rw [TorusLattice.windsOnce_iff, and_iff_left_iff_imp]
  intro hC
  rw [← C.loop_none hC, PlaquetteCurves.loop_eq_iterate _ none 6 (by decide) (by decide +kernel)
    (by decide +kernel)]
  decide +kernel

/-- **Some path in a solid torus winds once**, namely the whole longitude. -/
theorem exists_windsOnce : ∃ (D V E F P : Type) (_ : Fintype D) (_ : DecidableEq D)
    (_ : DecidableEq V) (Γ : CombinatorialMapB D V E F) (L : PlaquetteCurves Γ P)
    (S : LatticeIn L (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle))
    (K : PlaquetteCurves Γ (Option P)) (C : SurfacePath S K some none), C.WindsOnce :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, longPath 0, (windsOnce_longitude_iff _).2 rfl⟩

/-- The closed path just above the boundary of a meridian disc, or the one that winds twice. -/
noncomputable def closedSurfacePath (twice : Bool) : SurfacePath (TorusLattice.lattice 0)
    (ofSystem (discsAndCurve twice)) some none where
  toStringPath := closedPath twice
  sourceCells := {p | (closedPath twice).source ∈ (TorusLattice.curves 0).plaquetteVertices p}
  targetCells := {p | (closedPath twice).target ∈ (TorusLattice.curves 0).plaquetteVertices p}
  ne_curve := Option.some_ne_none
  start_eq := rfl
  follows := by
    rw [closedPath, List.length_iterate]
    exact cons_iterate_append twice
  isAbove := exists_isSubsystem_forall_mem (TorusLattice.outside 0) (isSubsystem_keepPoint twice)
    Option.some_ne_none (i := (1 : Fin 3)) (by unfold IsGapAt; revert twice; decide +kernel) rfl
    (cons_iterate_append twice)
  mem_sourceCells _ := Iff.rfl
  mem_targetCells _ := Iff.rfl

/-- Neither of them winds once. -/
theorem not_windsOnce_closedSurfacePath (twice : Bool) : ¬ (closedSurfacePath twice).WindsOnce :=
  fun h => absurd ((TorusLattice.windsOnce_iff _).1 h).2 ((by decide +kernel : ∀ twice,
    |(((closedPath twice).start :: (closedPath twice).inner).map fun x =>
      if x.2.1 then 0 else shift x.1.2).sum| ≠ 3) twice)

/-- **A meridian of a solid torus** runs just above the boundary of a disc. It does not separate the
boundary of the solid torus, but it does not wind once. -/
theorem exists_meridian : ∃ (D V E F P : Type) (_ : Fintype D) (_ : DecidableEq D)
    (_ : DecidableEq V) (Γ : CombinatorialMapB D V E F) (L : PlaquetteCurves Γ P)
    (S : LatticeIn L (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle))
    (K : PlaquetteCurves Γ (Option P)) (C : SurfacePath S K some none) (p : P), C.stop = C.start ∧
      C.vertices = L.plaquetteVertices p ∧
        Nat.card (Quot K.AreAdjacent) = Nat.card (Quot L.AreAdjacent) ∧ ¬ C.WindsOnce :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, closedSurfacePath false, (0, 2), rfl, vertices_closedPath,
    natCard_meridian, not_windsOnce_closedSurfacePath false⟩

set_option synthInstance.maxSize 10000 in
/-- **A closed path can wind twice round a solid torus**: then some integral cocycle has the value
two on it, but none has the value one. -/
theorem exists_twice : ∃ (D V E F P : Type) (_ : Fintype D) (_ : DecidableEq D)
    (_ : DecidableEq V) (Γ : CombinatorialMapB D V E F) (L : PlaquetteCurves Γ P)
    (S : LatticeIn L (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle))
    (K : PlaquetteCurves Γ (Option P)) (C : SurfacePath S K some none), C.stop = C.start ∧
      (∃ w : D → ℤ, (∀ p, ∑ d, w d * edgeChain (L.loop p) d = 0) ∧
        ∑ d, w d * edgeChain (C.start :: C.inner) d = 2) ∧ ¬ C.WindsOnce := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, closedSurfacePath true, rfl,
    ⟨fun d => -if d.1 = 0 ∧ d.2.2 = (false, 2) then 1 else 0, fun p => ?_, ?_⟩,
    not_windsOnce_closedSurfacePath true⟩ <;>
    simp_rw [neg_mul, Finset.sum_neg_distrib, ← TorusLattice.turns_eq_sum]
  · rw [TorusLattice.edgeChain_loop, TorusLattice.turns_cellChain, neg_zero]
  · exact (by decide +kernel : -TorusLattice.turns
      (edgeChain ((closedPath true).start :: (closedPath true).inner)) = 2)

end SolidTorus

end FurtherNotions.BoundaryStrings.SurfacePathTest
