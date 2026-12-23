/-
Tests for plaquette curves and their cellulations.
-/
import Canon.LatticeConjectures.PlaquetteCurves
import Canon.Lemmas.LatticeConjectures.PlaquetteCurvesExamples
import Canon.Lemmas.LatticeConjectures.PlaquetteCurvesTorus
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.CentreCharts
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.VertexLink
import Canon.Lemmas.CombinatorialMap.PlaquetteSystem
import Canon.Lemmas.CombinatorialMap.PlaquetteSystemExamples
import Canon.CombinatorialMap.PlaquetteSystem.Sanity
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Tests for plaquette curves

* A plaquette system is the same thing as plaquette curves that pass each edge at most once
  (`exists_ofSystem_eq_iff`), with the same loops and the same cellulations.
* Three cellulations are not regular: in one a curve passes the bridge of the dumbbell in both
  directions (`bridge_isCellulation`), in another, a projective space, a curve runs twice round
  a loop in one direction (`projective_loop`), and in the cubic lattice with one cube, the
  three-torus, a square passes each of its two edges twice (`cubeTorus_not_ofSystem`).
* In a cellulation the barycentric triangles round every vertex and round every centre of a
  three-cell glue to spheres (`isCellulation_links_sphere`), so every three-cell is a ball.
* Chords pair the points of each hexagon and do not cross, in either sheet; they may turn back
  on a side. The vertices are trivalent, every point is on the curve of a plaquette, different
  plaquettes have different curves, and every curve runs along some edge.
* An edge on no two-cell (`lollipop_not_isCellulation`), a vertex whose link is not connected
  although every edge is on a two-cell and the count equation holds
  (`finger_not_isCellulation`, `rimFinger_not_isCellulation`), too few plaquettes
  (`parallel_not_isCellulation`), or a piece that is not planar although every link is connected
  (`outer_not_isCellulation`) prevent a cellulation.
-/

namespace LatticeConjectures

open CombinatorialMapB

namespace PlaquetteCurvesTest

open ThetaSphere DumbbellCurves Dumbbell

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*}

/-- The loops of a plaquette system are the same. -/
theorem loop_ofSystem (S : Γ.PlaquetteSystem P) (p : P) : (ofSystem S).loop p = S.loop p :=
  rfl

/-- In a plaquette system every passage leaves by another leg, so each leg has one as soon as
its edge is on a two-cell. -/
theorem forall_hasPassage_ofSystem (S : Γ.PlaquetteSystem P) :
    (∀ d, (ofSystem S).HasPassage d) ↔ ∀ e, ∃ top, S.mid e top ≠ 0 := by
  refine ⟨fun h e => ?_, fun h d => ?_⟩
  · obtain ⟨d, rfl⟩ := Γ.edge_surjective e
    obtain ⟨⟨d', c, top, i⟩, n, rfl, rfl, -⟩ := h d
    exact ⟨top, Nat.ne_zero_of_lt i.isLt⟩
  set L := ofSystem S
  obtain ⟨top, ht⟩ := h (Γ.edge d)
  set x : Γ.SidePoint L.mid L.corner := ⟨d, false, top, ⟨0, Nat.pos_of_ne_zero ht⟩⟩
  have hinj : Function.Injective L.next := fun a b hab => by
    have hc := congrArg joinPoint hab
    simp only [PlaquetteCurves.next, joinPoint_joinPoint] at hc
    simpa [L.chord_chord] using congrArg L.chord hc
  have hback : ∀ (n : ℕ) z, L.next^[n] (L.chord (L.next^[n] z)) = L.chord z := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply L.next k z, Function.iterate_succ_apply' L.next k _, ih]
      change joinPoint (L.chord (L.chord (joinPoint (L.chord z)))) = L.chord z
      rw [L.chord_chord, joinPoint_joinPoint]
  have hper : ∀ z, ∃ q, 0 < q ∧ L.next^[q] z = z := fun z =>
    Function.mem_periodicPts.1 (hinj.mem_periodicPts z)
  have hmid : ∃ n, (L.chord (L.next^[n] x)).2.1 = false := by
    obtain ⟨q, hq, hqx⟩ := hper x
    refine ⟨q - 1, ?_⟩
    rw [show q = (q - 1) + 1 by omega, Function.iterate_succ_apply'] at hqx
    have hc := congrArg joinPoint hqx
    rw [PlaquetteCurves.next, joinPoint_joinPoint] at hc
    rw [hc]
    rfl
  refine ⟨x, Nat.find hmid, rfl, rfl, fun k hk => ?_, Nat.find_spec hmid, fun hd => ?_⟩
  · exact Bool.eq_true_of_not_eq_false (Nat.find_min hmid hk)
  generalize hn : Nat.find hmid = n at hd
  have hy : (L.chord (L.next^[n] x)).2.1 = false := hn ▸ Nat.find_spec hmid
  -- both ends of the passage lie on the curve of one plaquette, on one edge
  have join_mid : ∀ z : Γ.SidePoint L.mid L.corner, z.2.1 = false →
      (joinPoint z).2.1 = false ∧ (joinPoint z).1 = Γ.flip z.1 := by
    rintro ⟨e, c, t, k⟩ (rfl : c = false)
    exact ⟨rfl, rfl⟩
  have hflip : Γ.edge d = Γ.edge (Γ.flip d) := (Γ.edge_eq_iff d _).2 (Or.inr rfl)
  have key : ∀ p i j (a b : Γ.SidePoint L.mid L.corner), L.next^[i] (L.start p) = a →
      L.next^[j] (L.start p) = b → a.2.1 = false → b.2.1 = false → a.1 = d →
        b.1 = Γ.flip d → False := by
    rintro p i j a b rfl rfl ha hb had hbd
    have he : (L.next^[i] (L.start p)) = L.next^[j] (L.start p) :=
      S.once p i j ha hb ((congrArg Γ.edge had).trans (hflip.trans (congrArg Γ.edge hbd.symm)))
    exact Γ.flip_ne d ((hbd.symm.trans (congrArg Sigma.fst he.symm)).trans had)
  obtain ⟨p, ⟨m, hm | hm⟩, -⟩ := L.cover x
  · have hm' : L.next^[m] (L.start p) = x := hm
    refine key p m (n + 1 + m) x (joinPoint (L.chord (L.next^[n] x))) hm' ?_ rfl
      (join_mid _ hy).1 rfl ((join_mid _ hy).2.trans (congrArg Γ.flip hd))
    rw [Function.iterate_add_apply, hm', Function.iterate_succ_apply']
    rfl
  · have hm' : L.next^[m] (L.start p) = L.chord x := hm
    obtain ⟨q, hq, hqs⟩ := hper (L.start p)
    -- the reversed passage is on the curve as well
    refine key p (m + n * (q - 1)) (m + 1) (L.chord (L.next^[n] x)) (joinPoint x) ?_ ?_
      hy rfl hd rfl
    · apply hinj.iterate n
      rw [hback, ← Function.iterate_add_apply, ← hm',
        show n + (m + n * (q - 1)) = m + q * n by
          obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          ring,
        Function.iterate_add_apply,
        Function.IsPeriodicPt.mul_const hqs n]
    · rw [Function.iterate_succ_apply', hm', PlaquetteCurves.next, L.chord_chord]

/-- A plaquette system is a cellulation as plaquette curves exactly when it is one. -/
theorem isCellulation_ofSystem (S : Γ.PlaquetteSystem P) :
    (ofSystem S).IsCellulation ↔ S.IsCellulation := by
  have hjoin : (ofSystem S).joinGap = S.joinGap := by
    funext g
    obtain ⟨d, _ | _, top, i⟩ := g <;> rfl
  have hadj : (ofSystem S).AreAdjacent = S.AreAdjacent := by
    funext a b
    simp only [PlaquetteCurves.AreAdjacent, PlaquetteSystem.AreAdjacent, hjoin]
    rfl
  unfold PlaquetteCurves.IsCellulation PlaquetteSystem.IsCellulation
  rw [hadj, forall_hasPassage_ofSystem]
  rfl

/-- The plaquette curves that come from plaquette systems are those in which every curve passes
each edge at most once. -/
theorem exists_ofSystem_eq_iff (L : PlaquetteCurves Γ P) :
    (∃ S, ofSystem S = L) ↔ ∀ p m n, let x := L.next^[m] (L.start p)
      let y := L.next^[n] (L.start p)
      x.2.1 = false → y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y := by
  constructor
  · rintro ⟨S, rfl⟩
    exact S.once
  · intro h
    exact ⟨{
      trivalent := L.trivalent
      mid := L.mid
      corner := L.corner
      chord := L.chord
      start := L.start
      chord_chord := L.chord_chord
      chord_ne := L.chord_ne
      chord_vert := L.chord_vert
      chord_sheet := L.chord_sheet
      noncrossing := L.noncrossing
      start_mid := L.start_mid
      once := h
      cover := L.cover }, rfl⟩

/-- The boundaries of the faces of the theta graph cellulate the three-sphere. -/
theorem facial_isCellulation : (ofSystem facialSystem).IsCellulation :=
  (isCellulation_ofSystem _).2 PlaquetteSystemTest.facialSystem_isCellulation

/-- The resolved dual cellulation of the triangulation of the three-sphere by two tetrahedra,
with four vertices, six edges, six two-cells and four balls, is a cellulation. -/
theorem dual_isCellulation : (ofSystem DoubledTetrahedron.dualSystem).IsCellulation :=
  (isCellulation_ofSystem _).2 PlaquetteSystemTest.dualSystem_isCellulation

/-- Three parallel loops round one face leave a piece that is not planar. -/
theorem parallel_not_isCellulation : ¬ (ofSystem parallelSystem).IsCellulation :=
  fun h => PlaquetteSystemTest.parallelSystem_not_isCellulation ((isCellulation_ofSystem _).1 h)

/-- The count equation is not a consequence of connected links: the outside curve of the plane
dumbbell alone has a passage from every leg, but leaves one piece, which is not planar. -/
theorem outer_not_isCellulation :
    (∀ d, outer.HasPassage d) ∧
      Nat.card (Fin 2) + Nat.card (Fin 1) < Nat.card (Fin 3) + Nat.card (Quot outer.AreAdjacent) ∧
      ¬ outer.IsCellulation := by
  have h : Nat.card (Fin 2) + Nat.card (Fin 1) <
      Nat.card (Fin 3) + Nat.card (Quot outer.AreAdjacent) := by
    rw [natCard_pieces_outer]; simp
  refine ⟨fun d => ?_, h, fun hL => (ne_of_lt h) hL.2⟩
  have key : ∀ d, ∃ x : dumbbell.SidePoint outer.mid outer.corner,
      x.2.1 = false ∧ x.1 = d ∧ (outer.chord x).2.1 = false ∧ (outer.chord x).1 ≠ d := by
    decide +kernel
  obtain ⟨x, hx, hd, hy, hne⟩ := key d
  exact ⟨x, 0, hx, hd, fun k hk => absurd hk (Nat.not_lt_zero k), hy, hne⟩

/-- A cellulation that is not regular: two vertices, three edges, two discs and one ball. -/
theorem bridge_isCellulation : bridge.IsCellulation := by
  refine ⟨?_, ?_⟩
  · exact fun d => ⟨⟨d, false, true, ⟨0, by revert d; decide +kernel⟩⟩, 0, rfl, rfl,
      fun k hk => absurd hk (Nat.not_lt_zero k), by revert d; decide +kernel⟩
  · rw [natCard_pieces_bridge]
    simp

/-- The second curve of `bridge` goes round the second loop, along the bridge, round the first
loop and back along the bridge, entering the hexagons at the legs of these darts in this order. -/
theorem bridge_loop :
    (bridge.loop 1).map (fun x => x.1) = [4, 2, 0, 3] := by
  have h4 : Function.IsPeriodicPt bridge.next 4 (bridge.start 1) := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    decide +kernel
  have hne : ∀ k : Fin 4, 0 < (k : ℕ) →
      bridge.next^[k] (bridge.start 1) ≠ bridge.start 1 := by decide +kernel
  have hp : Function.minimalPeriod bridge.next (bridge.start 1) = 4 := by
    refine le_antisymm (h4.minimalPeriod_le (by decide)) (le_of_not_gt fun hlt => ?_)
    exact hne ⟨_, hlt⟩ (h4.minimalPeriod_pos (by decide))
      (Function.isPeriodicPt_minimalPeriod _ _)
  rw [PlaquetteCurves.loop, hp]
  decide +kernel

/-- A cellulation of a projective space by one ball. -/
theorem projective_isCellulation : projective.IsCellulation := by
  refine ⟨?_, ?_⟩
  · exact fun d => ⟨⟨d, false, true, ⟨0, by revert d; decide +kernel⟩⟩, 0, rfl, rfl,
      fun k hk => absurd hk (Nat.not_lt_zero k), by revert d; decide +kernel⟩
  · rw [natCard_pieces_projective]
    simp

/-- The second curve of `projective` has seven points: twice it leaves along the second loop by
the same dart, and never by the other one, so it is twice the generator of the homology. -/
theorem projective_loop :
    (projective.loop 1).length = 7 ∧
      ((projective.loop 1).filter fun x => decide (x.2.1 = false ∧ x.1 = 4)).length = 2 ∧
      ((projective.loop 1).filter fun x => decide (x.2.1 = false ∧ x.1 = 5)).length = 0 := by
  have h7 : Function.IsPeriodicPt projective.next 7 (projective.start 1) := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    decide +kernel
  have hne : ∀ k : Fin 7, 0 < (k : ℕ) →
      projective.next^[k] (projective.start 1) ≠ projective.start 1 := by decide +kernel
  have hp : Function.minimalPeriod projective.next (projective.start 1) = 7 := by
    have hle := h7.minimalPeriod_le (by decide)
    refine le_antisymm hle (le_of_not_gt fun hlt => ?_)
    exact hne ⟨_, hlt⟩ (h7.minimalPeriod_pos (by decide))
      (Function.isPeriodicPt_minimalPeriod _ _)
  rw [PlaquetteCurves.loop, hp]
  decide +kernel

/-- The non-regular cellulations do not come from plaquette systems. -/
theorem bridge_not_ofSystem : ¬ ∃ S, ofSystem S = bridge := by
  rw [exists_ofSystem_eq_iff]
  intro h
  exact absurd (h 1 1 3 (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

/-- The squares of the cubic lattice with one cube cellulate the three-torus and do not come from
a plaquette system. -/
theorem cubeTorus_not_ofSystem :
    CubeTorus.squares.IsCellulation ∧ ¬ ∃ S, ofSystem S = CubeTorus.squares := by
  refine ⟨CubeTorus.isCellulation_squares, fun hS => ?_⟩
  obtain ⟨p, m, n, hx, hy, he, hne⟩ := CubeTorus.squares_not_regular
  exact hne ((exists_ofSystem_eq_iff _).1 hS p m n hx hy he)

/-- The discs on the two loops of the dumbbell satisfy the Euler equation, but leave the bridge on
no two-cell, so they do not cellulate. -/
theorem lollipop_not_isCellulation :
    Nat.card (Fin 2) + Nat.card (Fin 2) = Nat.card (Fin 3) + Nat.card (Quot lollipop.AreAdjacent) ∧
      ¬ lollipop.IsCellulation := by
  refine ⟨by rw [natCard_pieces_lollipop]; simp, ?_⟩
  rintro ⟨h, -⟩
  obtain ⟨⟨d, c, top, i⟩, n, rfl, rfl, -⟩ := h 2
  cases top <;> exact Nat.not_lt_zero _ i.isLt

/-- In `finger` every edge is on a disc and the count equation holds, but the curves at the first
vertex do not connect the bridge with the loop, so it is no cellulation. -/
theorem finger_not_isCellulation :
    (∀ e, ∃ top, finger.mid e top ≠ 0) ∧
      Nat.card (Fin 2) + Nat.card (Fin 2) = Nat.card (Fin 3) + Nat.card (Quot finger.AreAdjacent) ∧
      ¬ finger.IsCellulation := by
  refine ⟨fun e => ⟨true, by revert e; decide +kernel⟩, by rw [natCard_pieces_finger]; simp, ?_⟩
  rintro ⟨h, -⟩
  obtain ⟨x, n, hx, hd, hk, hy, hne⟩ := h 2
  cases n with
  | zero => exact hne ((by decide +kernel : ∀ y, y.1 = 2 → (finger.chord y).1 = 2) x hd)
  | succ n =>
    have h0 := hk 0 n.succ_pos
    exact absurd h0
      ((by decide +kernel : ∀ y, y.1 = 2 → ¬ (finger.chord y).2.1 = true) x hd)

/-- A leg that is left only over the rim for the same leg is no passage: in `rimFinger` every
edge is on a disc and the count equation holds, but it is no cellulation. -/
theorem rimFinger_not_isCellulation :
    (∀ e, ∃ top, rimFinger.mid e top ≠ 0) ∧
      Nat.card (Fin 2) + Nat.card (Fin 2) =
        Nat.card (Fin 3) + Nat.card (Quot rimFinger.AreAdjacent) ∧
      ¬ rimFinger.IsCellulation := by
  refine ⟨fun e => ⟨true, Nat.one_ne_zero⟩, by rw [natCard_pieces_rimFinger]; simp, ?_⟩
  rintro ⟨h, -⟩
  obtain ⟨x, n, hx, hd, hk, hy, hne⟩ := h 2
  obtain ⟨d, c, top, i⟩ := x
  obtain rfl : d = 2 := hd
  obtain rfl : c = false := hx
  have key : ∀ t j, let y : dumbbell.SidePoint rimFinger.mid rimFinger.corner := ⟨2, false, t, j⟩
      (rimFinger.chord y).2.1 = true ∧ (rimFinger.chord (rimFinger.next y)).2.1 = false ∧
        (rimFinger.chord (rimFinger.next y)).1 = 2 := by
    decide +kernel
  obtain ⟨h0, h1, h1'⟩ := key top i
  rcases n with _ | _ | n
  · rw [Function.iterate_zero_apply, h0] at hy
    exact Bool.false_ne_true hy.symm
  · rw [show (0 + 1 : ℕ) = 1 from rfl, Function.iterate_one] at hne
    exact hne h1'
  · have h := hk 1 (by omega)
    rw [Function.iterate_one, h1] at h
    exact Bool.false_ne_true h

/-- No cellulation has, without corner points, a leg whose curves all turn back. -/
theorem not_exists_isCellulation_turn_back :
    ¬ ∃ L : PlaquetteCurves dumbbell (Fin 2), (∀ e, L.mid e true = ![1, 2, 1] e) ∧
      (∀ d, L.corner d = 0) ∧ (∀ x, x.1 = 2 → (L.chord x).1 = 2) ∧ L.IsCellulation := by
  rintro ⟨L, -, hc, h2, h, -⟩
  obtain ⟨x, n, hx, hd, hk, hy, hne⟩ := h 2
  cases n with
  | zero => exact hne (h2 x hd)
  | succ n =>
    have h0 := hk 0 n.succ_pos
    generalize L.chord (L.next^[0] x) = z at h0
    obtain ⟨d, c, top, i⟩ := z
    obtain rfl : c = true := h0
    exact absurd i.isLt (by simp [hc])

/-- No single plaquette cellulates the theta graph. -/
theorem not_isCellulation_of_one (L : PlaquetteCurves thetaSphere (Fin 1)) :
    ¬ L.IsCellulation := by
  rintro ⟨-, h⟩
  have : 0 < Nat.card (Quot L.AreAdjacent) :=
    Nat.card_pos_iff.2 ⟨⟨Quot.mk _ ⟨0, true, false, 0⟩⟩,
      Finite.of_surjective _ Quot.mk_surjective⟩
  simp at h
  omega

/-- Different plaquettes have different curves. -/
theorem start_injective (L : PlaquetteCurves Γ P) : Function.Injective L.start := by
  intro p q h
  obtain ⟨r, -, hr⟩ := L.cover (L.start p)
  rw [hr p ⟨0, Or.inl rfl⟩, hr q ⟨0, Or.inl h.symm⟩]

/-- Two plaquettes never share the curve round a loop of the dumbbell. -/
theorem not_exists_shared_curve :
    ¬ ∃ L : PlaquetteCurves dumbbell (Fin 2), L.start 0 = L.start 1 := by
  rintro ⟨L, h⟩
  exact absurd (start_injective L h) (by decide)

/-- A single loop at a vertex carries no plaquette curves: the vertices are trivalent. -/
theorem isEmpty_loopSphere : IsEmpty (PlaquetteCurves loopSphere (Fin 0)) :=
  ⟨fun L => absurd L.trivalent (by decide)⟩

/-- A single edge carries no plaquette curves: no vertex has one leg alone. -/
theorem isEmpty_segmentSphere : IsEmpty (PlaquetteCurves segmentSphere (Fin 0)) :=
  ⟨fun L => absurd L.trivalent (by decide)⟩

/-- The chords pair the points of each hexagon, so there is an even number of them. -/
theorem even_natCard_hexagon (L : PlaquetteCurves Γ P) (v : V) (top : Bool) :
    Even (Nat.card {x : Γ.SidePoint L.mid L.corner // Γ.vert x.1 = v ∧ x.2.2.1 = top}) := by
  classical
  have := Fintype.ofFinite {x : Γ.SidePoint L.mid L.corner // Γ.vert x.1 = v ∧ x.2.2.1 = top}
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : Function.End {x : Γ.SidePoint L.mid L.corner // Γ.vert x.1 = v ∧ x.2.2.1 = top} :=
    fun x => ⟨L.chord x, (L.chord_vert _).trans x.2.1, (L.chord_sheet _).trans x.2.2⟩
  have hf : f ^ 2 ^ 1 = 1 := by
    rw [pow_one, pow_two]
    exact funext fun x => Subtype.ext (L.chord_chord x.1)
  have : IsEmpty (Function.fixedPoints f) :=
    ⟨fun h => L.chord_ne h.1.1 (congrArg Subtype.val h.2)⟩
  have h := Equiv.Perm.card_fixedPoints_modEq hf
  rw [Fintype.card_eq_zero (α := Function.fixedPoints f)] at h
  rw [Nat.card_eq_fintype_card]
  exact Nat.even_iff.2 h

/-- Without plaquettes there are no points, not even a small circle round an end of a corner. -/
theorem not_exists_stray_circle :
    ¬ ∃ L : PlaquetteCurves thetaSphere (Fin 0), L.corner 0 ≠ 0 := by
  rintro ⟨L, h⟩
  obtain ⟨p, -⟩ := L.cover ⟨0, true, true, ⟨0, Nat.pos_of_ne_zero h⟩⟩
  exact p.elim0

/-- No two plaquettes follow one curve, starting at different points or in opposite
directions. -/
theorem not_exists_shared_orbit :
    ¬ ∃ L : PlaquetteCurves thetaSphere (Fin 2),
      L.start 1 = L.chord (L.start 0) ∨ L.start 1 = L.next (L.start 0) := by
  rintro ⟨L, h⟩
  obtain ⟨r, -, hr⟩ := L.cover (L.start 1)
  have h1 := hr 1 ⟨0, Or.inl rfl⟩
  rcases h with h | h
  · exact absurd ((hr 0 ⟨0, Or.inr (by rw [h, L.chord_chord]; rfl)⟩).trans h1.symm) (by decide)
  · exact absurd ((hr 0 ⟨1, Or.inl h.symm⟩).trans h1.symm) (by decide)

/-- A curve may turn back on a side: a chord may join two points of one side. -/
theorem exists_chord_same_side :
    ∃ L : PlaquetteCurves dumbbell (Fin 2), ∃ x,
      (L.chord x).1 = x.1 ∧ (L.chord x).2.1 = x.2.1 :=
  ⟨finger, ⟨2, false, true, ⟨0, by decide +kernel⟩⟩, by decide +kernel, by decide +kernel⟩

/-- Chords do not cross: on the theta graph, with two points on each edge of the top sheet, the
first point of a leg is not joined to the second one of the next leg at every vertex. -/
theorem not_exists_crossing :
    ¬ ∃ L : PlaquetteCurves thetaSphere (Fin 3), (∀ e, L.mid e true = 2) ∧
      ∀ x, x.2.1 = false → x.2.2.1 = true → (x.2.2.2 : ℕ) = 0 →
        (L.chord x).1 = thetaSphere.rot x.1 ∧ (L.chord x).2.1 = false ∧
          ((L.chord x).2.2.2 : ℕ) = 1 := by
  rintro ⟨L, hmid, hch⟩
  let x : thetaSphere.SidePoint L.mid L.corner := ⟨0, false, true, ⟨0, by simp [hmid]⟩⟩
  let z : thetaSphere.SidePoint L.mid L.corner := ⟨1, false, true, ⟨0, by simp [hmid]⟩⟩
  obtain ⟨x1, x2, x3⟩ := hch x rfl rfl rfl
  obtain ⟨z1, z2, z3⟩ := hch z rfl rfl rfl
  have hzx : z ≠ x := fun h => absurd (congrArg Sigma.fst h) (show (1 : Fin 6) ≠ 0 by decide)
  have r0 : thetaSphere.rot (0 : Fin 6) = 1 := by decide
  have r1 : thetaSphere.rot (1 : Fin 6) = 2 := by decide
  have x1' : (L.chord x).1 = 1 := x1.trans r0
  have z1' : (L.chord z).1 = 2 := z1.trans r1
  have hv : thetaSphere.vert z.1 = thetaSphere.vert x.1 :=
    show thetaSphere.vert (1 : Fin 6) = thetaSphere.vert 0 by decide
  have h1 : arcPosition x z < arcPosition x (L.chord x) := by
    simp [arcPosition, legsPassed, x, z, x1', x2, x3, r0, Prod.Lex.toLex_lt_toLex]
  have h2 := L.noncrossing x z hv rfl hzx h1
  simp [arcPosition, legsPassed, x, z, x1', x2, x3, z1', z2, z3, r0,
    Prod.Lex.toLex_lt_toLex] at h2

/-- In the lower sheet, and between corners, chords do not cross either: two points on one corner
are not joined to the two points of the next corner in the same order. -/
theorem not_exists_corner_crossing :
    ¬ ∃ L : PlaquetteCurves thetaSphere (Fin 1), L.corner 0 = 2 ∧
      ∀ x, x.1 = 0 → x.2.1 = true → x.2.2.1 = false →
        (L.chord x).1 = 1 ∧ (L.chord x).2.1 = true ∧ ((L.chord x).2.2.2 : ℕ) = x.2.2.2 := by
  rintro ⟨L, hc, hch⟩
  let x : thetaSphere.SidePoint L.mid L.corner := ⟨0, true, false, ⟨0, by simp [hc]⟩⟩
  let z : thetaSphere.SidePoint L.mid L.corner := ⟨0, true, false, ⟨1, by simp [hc]⟩⟩
  obtain ⟨x1, x2, x3⟩ := hch x rfl rfl rfl
  obtain ⟨z1, z2, z3⟩ := hch z rfl rfl rfl
  have hzx : z ≠ x := fun h =>
    absurd (congrArg (fun y => (y.2.2.2 : ℕ)) h) (show (1 : ℕ) ≠ 0 by decide)
  have r0 : thetaSphere.rot (0 : Fin 6) = 1 := by decide
  have h1 : arcPosition x z < arcPosition x (L.chord x) := by
    simp [arcPosition, legsPassed, x, z, x1, x2, x3, r0, Prod.Lex.toLex_lt_toLex]
  have h2 := L.noncrossing x z rfl rfl hzx h1
  simp [arcPosition, legsPassed, x, z, x1, x2, x3, z1, z2, z3, r0,
    Prod.Lex.toLex_lt_toLex] at h2

/-- A curve changes its sheet only at a corner: without corner points none lies over the edge
`0` and under the edge `1` of the theta graph. -/
theorem not_exists_jump :
    ¬ ∃ L : PlaquetteCurves thetaSphere (Fin 1),
      (∀ e top, L.mid e top = bif top then ![1, 0, 0] e else ![0, 1, 0] e) ∧
        ∀ d, L.corner d = 0 := by
  rintro ⟨L, hm, hc⟩
  let x : thetaSphere.SidePoint L.mid L.corner := ⟨0, false, true, ⟨0, by simp [hm]; decide⟩⟩
  have key : ∀ y : thetaSphere.SidePoint L.mid L.corner,
      thetaSphere.vert y.1 = 0 → y.2.2.1 = true → y = x := by
    rintro ⟨d, c, top, i⟩ hv (rfl : top = true)
    have hd := i.isLt
    cases c
    · change (i : ℕ) < L.mid (thetaSphere.edge d) true at hd
      rw [hm] at hd
      have aux : ∀ (n : ℕ) (d : Fin 6), thetaSphere.vert d = 0 →
          n < ![1, 0, 0] (thetaSphere.edge d) → d = 0 ∧ n = 0 := by
        intro n d hv hn
        have hb : ![1, 0, 0] (thetaSphere.edge d) ≤ 1 := by clear hn hv; revert d; decide +kernel
        refine ⟨?_, by omega⟩
        have h0 : 0 < ![1, 0, 0] (thetaSphere.edge d) := by omega
        clear hn hb
        revert h0 hv; revert d; decide +kernel
      obtain ⟨rfl, hi⟩ := aux _ d hv hd
      obtain rfl : i = ⟨0, by simp [hm]; decide⟩ := Fin.ext hi
      rfl
    · change (i : ℕ) < L.corner d at hd
      rw [hc] at hd
      exact absurd hd (Nat.not_lt_zero _)
  exact L.chord_ne x (key _ ((L.chord_vert x).trans
    (show thetaSphere.vert (0 : Fin 6) = 0 by decide))
      (L.chord_sheet x))

/-- Chords stay at their vertex: no curve runs along a single edge of the theta graph. -/
theorem not_exists_single_edge :
    ¬ ∃ L : PlaquetteCurves thetaSphere (Fin 1),
      (∀ e top, L.mid e top = bif top then ![1, 0, 0] e else 0) ∧ ∀ d, L.corner d = 0 := by
  rintro ⟨L, hm, hc⟩
  let x : thetaSphere.SidePoint L.mid L.corner := ⟨0, false, true, ⟨0, by simp [hm]; decide⟩⟩
  have key : ∀ y : thetaSphere.SidePoint L.mid L.corner, thetaSphere.vert y.1 = 0 → y = x := by
    rintro ⟨d, c, top, i⟩ hv
    have hd := i.isLt
    cases c
    · change (i : ℕ) < L.mid (thetaSphere.edge d) top at hd
      rw [hm] at hd
      have aux : ∀ (n : ℕ) (d : Fin 6) (top : Bool), thetaSphere.vert d = 0 →
          n < (bif top then ![1, 0, 0] (thetaSphere.edge d) else 0) →
            d = 0 ∧ top = true ∧ n = 0 := by
        intro n d top hv hn
        cases top
        · exact absurd hn (Nat.not_lt_zero _)
        change n < ![1, 0, 0] (thetaSphere.edge d) at hn
        have hb : ![1, 0, 0] (thetaSphere.edge d) ≤ 1 := by clear hn hv; revert d; decide +kernel
        refine ⟨?_, rfl, by omega⟩
        have h0 : 0 < ![1, 0, 0] (thetaSphere.edge d) := by omega
        clear hn hb
        revert h0 hv; revert d; decide +kernel
      obtain ⟨rfl, rfl, hi⟩ := aux _ d top hv hd
      obtain rfl : i = ⟨0, by simp [hm]; decide⟩ := Fin.ext hi
      rfl
    · change (i : ℕ) < L.corner d at hd
      rw [hc] at hd
      exact absurd hd (Nat.not_lt_zero _)
  exact L.chord_ne x (key _ ((L.chord_vert x).trans
    (show thetaSphere.vert (0 : Fin 6) = 0 by decide)))

/-- A cellulation of the three-sphere in which the second disc meets the bridge twice, once in
each direction. -/
theorem exists_isCellulation_nonregular :
    ∃ L : PlaquetteCurves dumbbell (Fin 2),
      (∀ e, L.mid e true = ![2, 2, 1] e ∧ L.mid e false = 0) ∧ L.IsCellulation :=
  ⟨bridge, fun _ => ⟨rfl, rfl⟩, bridge_isCellulation⟩

/-- One point on each loop of the dumbbell and none on the bridge is no cellulation. -/
theorem not_exists_isCellulation_lollipop :
    ¬ ∃ L : PlaquetteCurves dumbbell (Fin 2),
      (∀ e, L.mid e true = ![1, 0, 1] e ∧ L.mid e false = 0) ∧ L.IsCellulation := by
  rintro ⟨L, hm, h, -⟩
  obtain ⟨⟨d, c, top, i⟩, n, rfl, rfl, -⟩ := h 2
  have hi : (i : ℕ) < L.mid 1 top := i.isLt
  cases top
  · exact absurd hi (by rw [(hm 1).2]; exact Nat.not_lt_zero _)
  · exact absurd hi (by rw [(hm 1).1]; exact Nat.not_lt_zero _)

/-- Two loops on the theta graph, one of which passes from the bottom sheet to the top at
corners, give a cellulation with one ball. -/
theorem exists_isCellulation_over_under :
    ∃ L : PlaquetteCurves thetaSphere (Fin 2),
      L.IsCellulation ∧ L.mid = (fun e top => bif top then ![0, 0, 1] e else 1) ∧
      L.corner = ![0, 0, 1, 1, 0, 0] ∧
      (∀ x, ((L.chord x).1, (L.chord x).2.1) =
        bif x.2.1 then
          bif x.2.2.1 then ![(0, true), (1, true), (2, false), (5, false), (4, true), (5, true)] x.1
          else ![(0, true), (1, true), (0, false), (3, false), (4, true), (5, true)] x.1
        else
          bif x.2.2.1 then
            ![(0, false), (1, false), (2, true), (3, false), (4, false), (3, true)] x.1
          else ![(2, true), (2, false), (1, false), (3, true), (5, false), (4, false)] x.1) := by
  obtain ⟨S, hm, hc, hch, hS⟩ := PlaquetteSystemTest.exists_isCellulation_over_under
  exact ⟨ofSystem S, (isCellulation_ofSystem S).2 hS, hm, hc, hch⟩

/-- The boundaries of the three faces of the theta graph, with all of their data, give a
cellulation with two balls. -/
theorem exists_isCellulation_facial :
    ∃ L : PlaquetteCurves thetaSphere (Fin 3),
      L.mid = (fun _ top => bif top then 2 else 0) ∧ L.corner = (fun _ => 0) ∧
      (∀ x, ((L.chord x).1, ((L.chord x).2.2.2 : ℕ)) =
        if (x.2.2.2 : ℕ) = 1 then (thetaSphere.rot x.1, 0) else (thetaSphere.rot.symm x.1, 1)) ∧
      L.IsCellulation := by
  obtain ⟨S, hm, hc, hch, hS⟩ := PlaquetteSystemTest.exists_isCellulation_facial
  exact ⟨ofSystem S, hm, hc, hch, (isCellulation_ofSystem S).2 hS⟩

/-- Every curve runs along an edge: none consists of corner points alone. -/
theorem exists_mid_ne_zero (L : PlaquetteCurves Γ P) (p : P) :
    ∃ e top, L.mid e top ≠ 0 := by
  have h := L.start_mid p
  generalize L.start p = x at h
  obtain ⟨d, c, top, i⟩ := x
  obtain rfl : c = false := h
  exact ⟨Γ.edge d, top, Nat.ne_zero_of_lt i.isLt⟩

/-- No curve on the theta graph goes round an end of a corner without running along an edge. -/
theorem not_exists_corner_circle :
    ¬ ∃ L : PlaquetteCurves thetaSphere (Fin 1), ∀ e top, L.mid e top = 0 := by
  rintro ⟨L, h⟩
  obtain ⟨e, top, he⟩ := exists_mid_ne_zero L 0
  exact he (h e top)

open PlaquetteCurves SimplexGluing in
/-- In a cellulation, regular or not, every link is a sphere: the triangles of the barycentric
subdivision round a vertex, and those round the centre of a three-cell, glue to the two-sphere.
The criterion is thus enough for a manifold in which every three-cell is a ball. -/
theorem isCellulation_links_sphere [Fintype D] [Finite V] [Fintype E] (L : PlaquetteCurves Γ P)
    (hL : L.IsCellulation) :
    (∀ K : Quotient (changeSetoid L.change {i | i ≠ 0}),
      Nonempty (Space (classChange L.change {i | i ≠ 0} K Fin.succ succ_mem_ne_zero) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    ∀ K : Quotient (changeSetoid L.change {i | i ≠ 3}),
      Nonempty (Link L.change K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨L.nonempty_homeomorph_vertexLink_sphere hL.1,
    fun K => (L.exists_centreChart hL K).elim fun _ h => h.elim fun e _ => ⟨e⟩⟩

end PlaquetteCurvesTest

end LatticeConjectures
