/-
Tests for plaquette systems and cellulations.
-/
import Canon.CombinatorialMap.PlaquetteSystem
import Canon.Lemmas.CombinatorialMap.PlaquetteSystemExamples
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for plaquette systems

The three boundaries of the faces of the theta graph form a plaquette system, each loop passing
two edges. It is a cellulation of the three-sphere: two vertices, three edges, three discs and
two balls. Three parallel copies of one face have the same numbers of cells, but one piece that
they leave is not planar, so they are no cellulation, and neither is a single loop. Chords may
not cross, a curve is a walk in the graph that passes an edge at most once and changes between the
sheets only at corners, and different plaquettes have different curves.
The two-cells dual to two tetrahedra glued along their boundaries, projected with one diagonal
below the other, give a cellulation with four balls.
-/

namespace CombinatorialMapB.PlaquetteSystemTest

open PlaquetteSystem ThetaSphere

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : Γ.PlaquetteSystem P)

/-- An edge carries at most as many points as there are plaquettes: each curve runs along it at
most once. -/
theorem mid_le_card [Finite P] (d : D) :
    L.mid (Γ.edge d) true + L.mid (Γ.edge d) false ≤ Nat.card P := by
  let pt : (Σ top : Bool, Fin (L.mid (Γ.edge d) top)) → Γ.SidePoint L.mid L.corner :=
    fun a => ⟨d, false, a.1, a.2⟩
  have horb : ∀ a, ∃ p n, L.next^[n] (L.start p) = pt a ∨
      L.next^[n] (L.start p) = joinPoint (pt a) := by
    intro a
    obtain ⟨p, ⟨n, hn | hn⟩, -⟩ := L.cover (pt a)
    · exact ⟨p, n, Or.inl hn⟩
    · refine ⟨p, n + 1, Or.inr ?_⟩
      rw [Function.iterate_succ_apply']
      exact (congrArg L.next hn).trans (congrArg joinPoint (L.chord_chord _))
  choose f n hn using horb
  have hpt : Function.Injective pt := fun a b h => by
    simpa [pt, Sigma.ext_iff] using h
  have hjoin : ∀ a b, joinPoint (pt a) = joinPoint (pt b) → a = b := by
    rintro ⟨t, i⟩ ⟨t', j⟩ h
    obtain rfl : t = t' := congrArg (fun z => z.2.2.1) h
    simp only [pt, joinPoint, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact congrArg (Sigma.mk t) (Fin.rev_injective (Fin.cast_injective _ h))
  have hne : ∀ a b, pt a ≠ joinPoint (pt b) := fun a b h =>
    Γ.flip_ne d (congrArg Sigma.fst h).symm
  have hf : Function.Injective f := by
    intro a b hab
    have hedge : ∀ c, ∀ x, x = pt c ∨ x = joinPoint (pt c) →
        x.2.1 = false ∧ Γ.edge x.1 = Γ.edge d := by
      rintro c x (rfl | rfl)
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, ((Γ.edge_eq_iff d (Γ.flip d)).2 (Or.inr rfl)).symm⟩
    have ha := hn a
    rw [hab] at ha
    have key : L.next^[n a] (L.start (f b)) = L.next^[n b] (L.start (f b)) :=
      L.once (f b) (n a) (n b) (hedge a _ ha).1 (hedge b _ (hn b)).1
        ((hedge a _ ha).2.trans (hedge b _ (hn b)).2.symm)
    rcases ha with ha | ha <;> rcases hn b with hb | hb <;> rw [key] at ha <;>
      have e := ha.symm.trans hb
    · exact hpt e
    · exact absurd e (hne a b)
    · exact absurd e.symm (hne b a)
    · exact hjoin a b e
  have := Nat.card_le_card_of_injective f hf
  simpa [Fintype.sum_bool] using this

/-- Different plaquettes start on different curves. -/
theorem start_injective : Function.Injective L.start := by
  intro p q h
  obtain ⟨r, -, hr⟩ := L.cover (L.start p)
  rw [hr p ⟨0, Or.inl rfl⟩, hr q ⟨0, Or.inl h.symm⟩]

/-- The loop of a plaquette is a walk in the graph: a step across the middle of an edge leads from
one end of the edge to the other, and a step round a corner stays at its vertex. -/
theorem vert_next (x : Γ.SidePoint L.mid L.corner) :
    ((L.next x).2.1 = false → Γ.vert (Γ.flip (L.next x).1) = Γ.vert x.1) ∧
      ((L.next x).2.1 = true → Γ.vert (L.next x).1 = Γ.vert x.1) := by
  rw [← L.chord_vert x, PlaquetteSystem.next]
  obtain ⟨d, c, top, i⟩ := L.chord x
  cases c
  · exact ⟨fun _ => congrArg Γ.vert (Γ.flip_flip d), fun h => (Bool.false_ne_true h).elim⟩
  · exact ⟨fun h => (Bool.false_ne_true h.symm).elim, fun _ => rfl⟩

/-- A loop changes between the two sheets only at corners: where these carry no points, it stays
on its sheet. -/
theorem sheet_iterate_next (h : ∀ d, L.corner d = 0) (x : Γ.SidePoint L.mid L.corner) (n : ℕ) :
    (L.next^[n] x).2.2.1 = x.2.2.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, ← L.chord_sheet (L.next^[n] x), PlaquetteSystem.next]
    obtain ⟨d, c, top, i⟩ := L.chord (L.next^[n] x)
    cases c
    · rfl
    · exact ((Fin.cast (h d) i).elim0 : _)

/-- There are no crossing chords: no system on the theta graph has two points on each edge of
the top sheet, of which each first one is joined to the second one of the next leg. -/
theorem not_exists_crossing :
    ¬ ∃ L : thetaSphere.PlaquetteSystem (Fin 3), (∀ e, L.mid e true = 2) ∧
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

/-- Three plaquettes whose loops are the boundaries of the faces: each loop has two points. -/
theorem facialSystem_loop (p : Fin 3) :
    (facialSystem.loop p).length = 2 ∧
      ∀ x ∈ facialSystem.loop p, x.2.1 = false ∧ x.2.2.1 = true := by
  have h1 : Function.IsPeriodicPt facialSystem.next 2 (facialSystem.start p) := by
    revert p
    unfold Function.IsPeriodicPt Function.IsFixedPt
    decide
  have h2 : facialSystem.next (facialSystem.start p) ≠ facialSystem.start p := by
    revert p; decide
  have hp : Function.minimalPeriod facialSystem.next (facialSystem.start p) = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 h1.minimalPeriod_dvd with h | h
    · exact absurd (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h) h2
    · exact h
  rw [PlaquetteSystem.loop, hp]
  clear h1 h2 hp
  revert p
  decide

/-- The class of a gap of `facialSystem`: between the two loops on a leg, or outside them. -/
def facialClass (g : facialSystem.Gap) : Bool :=
  g.2.1 == false && g.2.2.1 && (g.2.2.2 : ℕ) == 1

theorem facialClass_eq (a b : facialSystem.Gap) (h : facialSystem.AreAdjacent a b) :
    facialClass a = facialClass b := by
  rcases h with rfl | ⟨d, top, rfl, rfl⟩ | ⟨d, top, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · revert a; decide
  · revert d top; decide
  · revert d top; decide
  · revert x; decide

/-- The three faces give a cellulation: two pieces of the surface are left, both planar. -/
theorem facialSystem_isCellulation : facialSystem.IsCellulation := by
  let q : facialSystem.Gap → Quot facialSystem.AreAdjacent := Quot.mk _
  have hJ : ∀ g, q g = q (facialSystem.joinGap g) := fun g => Quot.sound (Or.inl rfl)
  have hS : ∀ d top, q ⟨d, false, top, Fin.last _⟩ = q ⟨d, true, top, 0⟩ := fun d top =>
    Quot.sound (Or.inr (Or.inl ⟨d, top, rfl, rfl⟩))
  have hT : ∀ d top, q ⟨d, true, top, Fin.last _⟩ = q ⟨thetaSphere.rot d, false, top, 0⟩ :=
    fun d top => Quot.sound (Or.inr (Or.inr (Or.inl ⟨d, top, rfl, rfl⟩)))
  have hC : ∀ x : thetaSphere.SidePoint facialSystem.mid facialSystem.corner,
      q ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.succ⟩ = q ⟨(facialSystem.chord x).1,
        (facialSystem.chord x).2.1, (facialSystem.chord x).2.2.1,
        (facialSystem.chord x).2.2.2.castSucc⟩ := fun x =>
    Quot.sound (Or.inr (Or.inr (Or.inr ⟨x, rfl, rfl⟩)))
  have conn : ∀ {α : Type} (f : Fin 6 → α), f 1 = f 0 → f 2 = f 1 → f 3 = f 0 →
      f 4 = f 1 → f 5 = f 2 → ∀ d, f d = f 0 := by
    intro α f e1 e2 e3 e4 e5 d
    fin_cases d
    exacts [rfl, e1, e2.trans e1, e3, e4.trans e1, e5.trans (e2.trans e1)]
  let bd : Fin 6 → Quot facialSystem.AreAdjacent := fun d => q ⟨d, false, false, 0⟩
  have hbd : ∀ d, bd d = bd 0 := conn bd
    (((hS 0 false).trans (hT 0 false)).symm) (((hS 1 false).trans (hT 1 false)).symm)
    (hJ ⟨0, false, false, 0⟩).symm (hJ ⟨1, false, false, 0⟩).symm
    (hJ ⟨2, false, false, 0⟩).symm
  let td : Fin 6 → Quot facialSystem.AreAdjacent := fun d => q ⟨d, false, true, 1⟩
  have htd : ∀ d, td d = td 0 := conn td
    (hC ⟨1, false, true, ⟨0, Nat.two_pos⟩⟩) (hC ⟨2, false, true, ⟨0, Nat.two_pos⟩⟩)
    (hJ ⟨0, false, true, 1⟩).symm (hJ ⟨1, false, true, 1⟩).symm (hJ ⟨2, false, true, 1⟩).symm
  have hlow : ∀ d, q ⟨d, true, false, 0⟩ = bd 0 := fun d => (hS d false).symm.trans (hbd d)
  have hhigh : ∀ d, q ⟨d, true, true, 0⟩ = bd 0 := fun d => (hJ _).trans (hlow d)
  have key : ∀ g, q g = bif facialClass g then td 0 else bd 0 := by
    rintro ⟨d, c, top, i⟩
    cases c <;> cases top
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hbd d
    · change Fin 3 at i
      fin_cases i
      · exact (hJ _).trans ((hS (thetaSphere.flip d) true).trans (hhigh _))
      · exact htd d
      · exact (hS d true).trans (hhigh d)
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hlow d
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hhigh d
  have e : Quot facialSystem.AreAdjacent ≃ Bool :=
    { toFun := Quot.lift facialClass facialClass_eq
      invFun := fun b => bif b then td 0 else bd 0
      left_inv := fun x => Quot.inductionOn x fun g => (key g).symm
      right_inv := fun b => by cases b <;> rfl }
  refine ⟨fun _ => ⟨true, Nat.two_pos.ne'⟩, ?_⟩
  rw [Nat.card_congr e]
  simp

/-- The piece of a gap of `parallelSystem`: between two of the loops, or outside all. -/
def parallelClass (g : parallelSystem.Gap) : Fin 3 :=
  if g.2.1 = false ∧ g.2.2.1 = true ∧ g.1 ∈ ({0, 1, 3, 4} : Finset (Fin 6)) then
    if g.1 = 0 ∨ g.1 = 4 then ![0, 1, 2, 0] (Fin.ofNat 4 g.2.2.2)
    else ![0, 2, 1, 0] (Fin.ofNat 4 g.2.2.2)
  else 0

theorem parallelClass_eq (a b : parallelSystem.Gap) (h : parallelSystem.AreAdjacent a b) :
    parallelClass a = parallelClass b := by
  rcases h with rfl | ⟨d, top, rfl, rfl⟩ | ⟨d, top, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · revert a; decide
  · revert d top; decide
  · revert d top; decide
  · revert x; decide

/-- Three parallel loops round one face have as many vertices, edges and plaquettes as the
three faces, but leave at least three pieces, one of them not planar: no cellulation. -/
theorem parallelSystem_not_isCellulation : ¬ parallelSystem.IsCellulation := by
  rintro ⟨-, h⟩
  have hs : Function.Surjective
      (Quot.lift parallelClass parallelClass_eq) := by
    intro k
    refine ⟨Quot.mk _ ⟨0, false, true, ⟨![0, 1, 2] k, ?_⟩⟩, ?_⟩
    · revert k; decide
    · revert k; decide
  have := Nat.card_le_card_of_surjective _ hs
  simp at h this
  omega

/-- The theta graph has a cellulation whose three plaquettes run along the top sheet, two on
each edge, and turn from each leg to the next one. -/
theorem exists_isCellulation :
    ∃ L : thetaSphere.PlaquetteSystem (Fin 3), (∀ e, L.mid e true = 2) ∧
      (∀ x, x.2.1 = false → x.2.2.1 = true → (x.2.2.2 : ℕ) = 1 →
        (L.chord x).1 = thetaSphere.rot x.1 ∧ (L.chord x).2.1 = false ∧
          ((L.chord x).2.2.2 : ℕ) = 0) ∧ L.IsCellulation :=
  ⟨facialSystem, fun _ => rfl, by decide, facialSystem_isCellulation⟩

/-- Counterclockwise round a hexagon, no leg lies between a point and a later point of the same
side, and all three lie between it and an earlier one. -/
theorem legsPassed_same_side :
    legsPassed (⟨0, false, true, ⟨0, Nat.two_pos⟩⟩ : thetaSphere.SidePoint (fun _ _ => 2) fun _ => 0)
        ⟨0, false, true, ⟨1, Nat.one_lt_two⟩⟩ = 0 ∧
      legsPassed (⟨0, false, true, ⟨1, Nat.one_lt_two⟩⟩ : thetaSphere.SidePoint (fun _ _ => 2) fun _ => 0)
        ⟨0, false, true, ⟨0, Nat.two_pos⟩⟩ = 3 := by
  decide

/-- In a cellulation every edge is on a two-cell, so it carries a point of one of the curves. -/
theorem exists_mid_ne_zero_of_isCellulation (h : L.IsCellulation) (d : D) :
    0 < L.mid (Γ.edge d) true + L.mid (Γ.edge d) false := by
  obtain ⟨top, ht⟩ := h.1 (Γ.edge d)
  cases top <;> omega

/-- A single loop edge at a vertex carries no plaquette system: the vertices are trivalent, as
after resolving, and the chords of a hexagon have their meaning only there. -/
theorem isEmpty_loopSphere : IsEmpty (loopSphere.PlaquetteSystem (Fin 0)) :=
  ⟨fun L => absurd L.trivalent (by decide)⟩

/-- Three plaquettes on the theta graph need not give a cellulation. -/
theorem exists_not_isCellulation :
    ∃ L : thetaSphere.PlaquetteSystem (Fin 3), ¬ L.IsCellulation :=
  ⟨parallelSystem, parallelSystem_not_isCellulation⟩

/-- No system with a single plaquette is a cellulation of the theta graph. -/
theorem not_isCellulation_of_one (L : thetaSphere.PlaquetteSystem (Fin 1)) :
    ¬ L.IsCellulation := by
  rintro ⟨-, h⟩
  have : 0 < Nat.card (Quot L.AreAdjacent) :=
    Nat.card_pos_iff.2 ⟨⟨Quot.mk _ ⟨0, true, false, 0⟩⟩,
      Finite.of_surjective _ Quot.mk_surjective⟩
  simp at h
  omega

/-- No system with two plaquettes is a cellulation of the tetrahedral graph, even if every edge
is on one of them: the boundary surface has genus three. -/
theorem not_isCellulation_of_two (L : tetrahedron.PlaquetteSystem (Fin 2)) :
    ¬ L.IsCellulation := by
  rintro ⟨-, h⟩
  have : 0 < Nat.card (Quot L.AreAdjacent) :=
    Nat.card_pos_iff.2 ⟨⟨Quot.mk _ ⟨0, true, false, 0⟩⟩,
      Finite.of_surjective _ Quot.mk_surjective⟩
  simp at h
  omega

/-- A loop that goes over one edge and under the other has four points: two on edges and two on
corners. -/
theorem linkedSystem_loop :
    (∀ x, linkedSystem.chord x ≠ x) ∧
      linkedSystem.next^[4] (linkedSystem.start 0) = linkedSystem.start 0 ∧
      linkedSystem.next (linkedSystem.start 0) = ⟨0, true, false, ⟨0, Nat.one_pos⟩⟩ := by
  refine ⟨linkedSystem.chord_ne, ?_, ?_⟩ <;> decide

/-- A single loop, wound round a leg or not, is no cellulation of the theta graph. -/
theorem curlSystem_not_isCellulation : ¬ curlSystem.IsCellulation :=
  not_isCellulation_of_one curlSystem

/-- The class of a gap of `dualSystem`: one of the four balls at the corners of the tetrahedra. -/
def dualClass (g : DoubledTetrahedron.dualSystem.Gap) : Fin 4 :=
  bif g.2.1 then ![0, 3, 0, 3, 3, 0, 3, 0, 0, 0, 3, 3] g.1
  else bif g.2.2.1 then
    (![[0, 1, 2, 0], [0, 2, 3], [3, 2, 1, 0], [0, 1, 2, 3], [3, 2, 1, 3], [3, 1, 0],
      [0, 1, 2, 3], [3, 2, 0], [0, 2, 1, 0], [3, 2, 1, 0], [0, 1, 3], [3, 1, 2, 3]] g.1).getD
        g.2.2.2 0
  else
    (![[0], [0, 3], [3, 0], [0, 3], [3], [3, 0], [0, 3], [3, 0], [0], [3, 0], [0, 3], [3]] g.1).getD
      g.2.2.2 0

/-- A distance of a gap of `dualSystem` from a chosen gap of its class. -/
def dualRank (g : DoubledTetrahedron.dualSystem.Gap) : ℕ :=
  bif g.2.1 then
    bif g.2.2.1 then ![2, 2, 2, 4, 5, 5, 3, 3, 3, 6, 6, 5] g.1
    else ![1, 1, 1, 3, 4, 4, 2, 2, 2, 5, 5, 4] g.1
  else bif g.2.2.1 then
    (![[3, 0, 0, 3], [3, 1, 3], [3, 1, 1, 3], [4, 2, 2, 4], [5, 3, 3, 6], [6, 3, 5],
      [4, 2, 2, 4], [4, 2, 4], [4, 1, 1, 4], [5, 3, 3, 5], [6, 4, 7], [7, 4, 4, 6]] g.1).getD
        g.2.2.2 0
  else
    (![[0], [2, 0], [1, 2], [3, 2], [4], [3, 4], [3, 2], [1, 3], [1], [3, 4], [5, 4], [5]] g.1).getD
      g.2.2.2 0

/-- The chosen gaps of the four classes. -/
def dualRoot : Fin 4 → DoubledTetrahedron.dualSystem.Gap :=
  ![⟨0, false, false, ⟨0, Nat.one_pos⟩⟩, ⟨0, false, true, ⟨1, by decide⟩⟩,
    ⟨0, false, true, ⟨2, by decide⟩⟩, ⟨1, false, false, ⟨1, by decide⟩⟩]

set_option synthInstance.maxSize 8000 in
set_option maxRecDepth 8000 in
/-- The two-cells dual to two tetrahedra glued along their boundaries, with over and under
passages, give a cellulation: four vertices, six edges, six discs and four balls. -/
theorem dualSystem_isCellulation : DoubledTetrahedron.dualSystem.IsCellulation := by
  refine ⟨fun e => ⟨true, by revert e; decide⟩, ?_⟩
  rw [natCard_quot_areAdjacent DoubledTetrahedron.dualSystem dualClass dualRoot dualRank
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp

set_option synthInstance.maxSize 8000 in
set_option maxRecDepth 8000 in
/-- The loop of a two-cell runs along the edges of the dual polygon and along the new edges
between them, over or under as in the projection: one diagonal is wholly below. -/
theorem dualSystem_loop :
    (∀ p, DoubledTetrahedron.dualSystem.next^[![4, 4, 2, 4, 4, 2] p]
      (DoubledTetrahedron.dualSystem.start p) = DoubledTetrahedron.dualSystem.start p) ∧
    ∀ n : Fin 4, (DoubledTetrahedron.dualSystem.next^[n]
      (DoubledTetrahedron.dualSystem.start 3)).2.2.1 = false ∧
      (DoubledTetrahedron.dualSystem.next^[n]
        (DoubledTetrahedron.dualSystem.start 0)).2.2.1 = true := by
  decide

/-- The class of a gap of `overUnderSystem`: there is a single ball. -/
def overUnderClass (_g : overUnderSystem.Gap) : Fin 1 := 0

/-- A distance of a gap of `overUnderSystem` from a chosen gap. -/
def overUnderRank (g : overUnderSystem.Gap) : ℕ :=
  bif g.2.1 then
    bif g.2.2.1 then (![[4], [4], [8, 2], [3, 9], [5], [5]] g.1).getD g.2.2.2 0
    else (![[5], [5], [7, 1], [2, 8], [6], [6]] g.1).getD g.2.2.2 0
  else bif g.2.2.1 then (![[3], [5], [3, 9], [4], [6], [10, 4]] g.1).getD g.2.2.2 0
  else (![[0, 6], [6, 6], [6, 7], [7, 1], [7, 7], [8, 7]] g.1).getD g.2.2.2 0

set_option synthInstance.maxSize 8000 in
set_option maxRecDepth 8000 in
/-- Two loops on the theta graph, one of which passes from the bottom sheet to the top at
corners, give a cellulation with one ball. -/
theorem exists_isCellulation_over_under :
    ∃ L : thetaSphere.PlaquetteSystem (Fin 2),
      L.mid = (fun e top => bif top then ![0, 0, 1] e else 1) ∧
      L.corner = ![0, 0, 1, 1, 0, 0] ∧
      (∀ x, ((L.chord x).1, (L.chord x).2.1) =
        bif x.2.1 then
          bif x.2.2.1 then ![(0, true), (1, true), (2, false), (5, false), (4, true), (5, true)] x.1
          else ![(0, true), (1, true), (0, false), (3, false), (4, true), (5, true)] x.1
        else
          bif x.2.2.1 then ![(0, false), (1, false), (2, true), (3, false), (4, false), (3, true)] x.1
          else ![(2, true), (2, false), (1, false), (3, true), (5, false), (4, false)] x.1) ∧
      L.IsCellulation := by
  refine ⟨overUnderSystem, rfl, rfl, by decide, fun e => ⟨false, by revert e; decide⟩, ?_⟩
  rw [natCard_quot_areAdjacent overUnderSystem overUnderClass
    (fun _ => ⟨0, false, false, ⟨0, by decide⟩⟩) overUnderRank
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp

/-- The facial cellulation of the theta graph, with all of its data: two points on each edge of
the top sheet, each second one joined to the first one of the next leg. -/
theorem exists_isCellulation_facial :
    ∃ L : thetaSphere.PlaquetteSystem (Fin 3),
      L.mid = (fun _ top => bif top then 2 else 0) ∧ L.corner = (fun _ => 0) ∧
      (∀ x, ((L.chord x).1, ((L.chord x).2.2.2 : ℕ)) =
        if (x.2.2.2 : ℕ) = 1 then (thetaSphere.rot x.1, 0) else (thetaSphere.rot.symm x.1, 1)) ∧
      L.IsCellulation :=
  ⟨facialSystem, rfl, rfl, by decide, facialSystem_isCellulation⟩

end CombinatorialMapB.PlaquetteSystemTest
