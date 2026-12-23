/-
Small plaquette systems on the theta graph of the sphere.
-/
import Canon.CombinatorialMap.PlaquetteSystem
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Examples of plaquette systems

Plaquette systems on the theta graph of the sphere, given by tables: the boundaries of the three
faces on the top sheet, three parallel copies of one of them, a loop that winds once round one
leg, a loop that lies over one edge and under the other, two such loops that cut out one ball,
and the two-cells dual to the edges of two tetrahedra glued along their boundaries.
-/

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D] {Γ : CombinatorialMapB D V E F} {mid : E → Bool → ℕ}
  {corner : D → ℕ}

/-- If the curve from each start closes after `k` steps, the condition that it runs along an
edge once can be checked on the first `k` points. -/
theorem once_of_periodic {P : Type*} (chord : Equiv.Perm (Γ.SidePoint mid corner))
    (start : P → Γ.SidePoint mid corner) (k : ℕ) (hk : 0 < k)
    (hper : ∀ p, (fun y => joinPoint (chord y))^[k] (start p) = start p)
    (h : ∀ p, ∀ m : Fin k, ∀ n : Fin k,
      let x := (fun y => joinPoint (chord y))^[m] (start p)
      let y := (fun y => joinPoint (chord y))^[n] (start p)
      x.2.1 = false → y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y) :
    ∀ p m n, let x := (fun y => joinPoint (chord y))^[m] (start p)
      let y := (fun y => joinPoint (chord y))^[n] (start p)
      x.2.1 = false → y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y := by
  intro p m n
  have e : ∀ j, (fun y => joinPoint (chord y))^[j] (start p) =
      (fun y => joinPoint (chord y))^[j % k] (start p) := fun j =>
    (Function.IsPeriodicPt.iterate_mod_apply (hper p) j).symm
  rw [e m, e n]
  exact h p ⟨m % k, Nat.mod_lt _ hk⟩ ⟨n % k, Nat.mod_lt _ hk⟩

/-- If the curve from each start closes after `k` steps, the covering condition can be checked on
the first `k` points. -/
theorem cover_of_periodic {P : Type*} (chord : Equiv.Perm (Γ.SidePoint mid corner))
    (start : P → Γ.SidePoint mid corner) (k : ℕ) (hk : 0 < k)
    (hper : ∀ p, (fun y => joinPoint (chord y))^[k] (start p) = start p)
    (h : ∀ x, ∃ p, (∃ n : Fin k, (fun y => joinPoint (chord y))^[n] (start p) = x ∨
        (fun y => joinPoint (chord y))^[n] (start p) = chord x) ∧
      ∀ q, (∃ n : Fin k, (fun y => joinPoint (chord y))^[n] (start q) = x ∨
        (fun y => joinPoint (chord y))^[n] (start q) = chord x) → q = p) :
    ∀ x, ∃! p, ∃ n, (fun y => joinPoint (chord y))^[n] (start p) = x ∨
      (fun y => joinPoint (chord y))^[n] (start p) = chord x := by
  intro x
  have e : ∀ p j, (fun y => joinPoint (chord y))^[j] (start p) =
      (fun y => joinPoint (chord y))^[j % k] (start p) := fun p j =>
    (Function.IsPeriodicPt.iterate_mod_apply (hper p) j).symm
  obtain ⟨p, ⟨n, hn⟩, hu⟩ := h x
  refine ⟨p, ⟨n, hn⟩, ?_⟩
  rintro q ⟨j, hj⟩
  rw [e q j] at hj
  exact hu q ⟨⟨j % k, Nat.mod_lt _ hk⟩, hj⟩

/-- A pairing of side points given by a table of their sides, for sides that carry at most as
many points as the sides they are paired with. -/
def pairingOfTable (σ : D → Bool → Bool → D × Bool)
    (hσ : ∀ d c top, Γ.sidePoints mid corner d c top =
      Γ.sidePoints mid corner (σ d c top).1 (σ d c top).2 top) :
    Γ.SidePoint mid corner → Γ.SidePoint mid corner
  | ⟨d, c, top, i⟩ => ⟨(σ d c top).1, (σ d c top).2, top, Fin.cast (hσ d c top) i.rev⟩

/-- The pieces of the cut surface are counted by an invariant `cls` of gaps and a rank that falls
towards a chosen gap of each value. -/
theorem natCard_quot_areAdjacent [DecidableEq D] {P : Type*} (L : Γ.PlaquetteSystem P) {k : ℕ}
    (cls : L.Gap → Fin k) (root : Fin k → L.Gap) (rank : L.Gap → ℕ)
    (hroot : ∀ i, cls (root i) = i) (hjoin : ∀ g, cls (L.joinGap g) = cls g)
    (hside : ∀ d top, cls ⟨d, false, top, Fin.last _⟩ = cls ⟨d, true, top, 0⟩)
    (hturn : ∀ d top, cls ⟨d, true, top, Fin.last _⟩ = cls ⟨Γ.rot d, false, top, 0⟩)
    (hchord : ∀ x, cls ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.succ⟩ = cls ⟨(L.chord x).1,
      (L.chord x).2.1, (L.chord x).2.2.1, (L.chord x).2.2.2.castSucc⟩)
    (near : ∀ g, g = root (cls g) ∨ rank (L.joinGap g) < rank g ∨
      (∃ d top, (g = ⟨d, false, top, Fin.last _⟩ ∧ rank ⟨d, true, top, 0⟩ < rank g) ∨
        (g = ⟨d, true, top, 0⟩ ∧ rank ⟨d, false, top, Fin.last _⟩ < rank g) ∨
        (g = ⟨d, true, top, Fin.last _⟩ ∧ rank ⟨Γ.rot d, false, top, 0⟩ < rank g) ∨
        (g = ⟨Γ.rot d, false, top, 0⟩ ∧ rank ⟨d, true, top, Fin.last _⟩ < rank g)) ∨
      ∃ x, (g = ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.succ⟩ ∧ rank ⟨(L.chord x).1, (L.chord x).2.1,
          (L.chord x).2.2.1, (L.chord x).2.2.2.castSucc⟩ < rank g) ∨
        (g = ⟨(L.chord x).1, (L.chord x).2.1, (L.chord x).2.2.1, (L.chord x).2.2.2.castSucc⟩ ∧
          rank ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.succ⟩ < rank g)) :
    Nat.card (Quot L.AreAdjacent) = k := by
  have hcls : ∀ a b, L.AreAdjacent a b → cls a = cls b := by
    rintro a b (rfl | ⟨d, top, rfl, rfl⟩ | ⟨d, top, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · exact (hjoin a).symm
    · exact hside d top
    · exact hturn d top
    · exact hchord x
  have step : ∀ g, g = root (cls g) ∨
      ∃ h, rank h < rank g ∧ (L.AreAdjacent g h ∨ L.AreAdjacent h g) := by
    intro g
    rcases near g with h | h | ⟨d, top, h | h | h | h⟩ | ⟨x, h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, h, Or.inl (Or.inl rfl)⟩
    · exact Or.inr ⟨_, h.2, Or.inl (Or.inr (Or.inl ⟨d, top, h.1, rfl⟩))⟩
    · exact Or.inr ⟨_, h.2, Or.inr (Or.inr (Or.inl ⟨d, top, rfl, h.1⟩))⟩
    · exact Or.inr ⟨_, h.2, Or.inl (Or.inr (Or.inr (Or.inl ⟨d, top, h.1, rfl⟩)))⟩
    · exact Or.inr ⟨_, h.2, Or.inr (Or.inr (Or.inr (Or.inl ⟨d, top, rfl, h.1⟩)))⟩
    · exact Or.inr ⟨_, h.2, Or.inl (Or.inr (Or.inr (Or.inr ⟨x, h.1, rfl⟩)))⟩
    · exact Or.inr ⟨_, h.2, Or.inr (Or.inr (Or.inr (Or.inr ⟨x, rfl, h.1⟩)))⟩
  have key : ∀ n g, rank g = n → Quot.mk L.AreAdjacent g = Quot.mk _ (root (cls g)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g hg
      rcases step g with h | ⟨b, hb, hadj | hadj⟩
      · exact congrArg _ h
      · rw [hcls g b hadj]
        exact (Quot.sound hadj).trans (ih _ (hg ▸ hb) b rfl)
      · rw [← hcls b g hadj]
        exact (Quot.sound hadj).symm.trans (ih _ (hg ▸ hb) b rfl)
  let e : Quot L.AreAdjacent ≃ Fin k :=
    { toFun := Quot.lift cls hcls
      invFun := fun i => Quot.mk _ (root i)
      left_inv := fun q => Quot.inductionOn q fun g => (key _ g rfl).symm
      right_inv := hroot }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

namespace ThetaSphere

/-- The points of the boundaries of the three faces, drawn on the top sheet: two on each edge. -/
abbrev facialMid (_e : Fin 3) (top : Bool) : ℕ := bif top then 2 else 0

/-- At each vertex the boundary of a face joins the last point of a leg to the first point of the
next leg. -/
def facialChord : thetaSphere.SidePoint facialMid (fun _ => 0) →
    thetaSphere.SidePoint facialMid (fun _ => 0)
  | ⟨d, false, true, i⟩ =>
    if (i : ℕ) = 1 then ⟨thetaSphere.rot d, false, true, ⟨0, Nat.two_pos⟩⟩
    else ⟨thetaSphere.rot.symm d, false, true, ⟨1, Nat.one_lt_two⟩⟩
  | ⟨_, false, false, i⟩ => i.elim0
  | ⟨_, true, _, i⟩ => i.elim0

/-- The boundaries of the three faces of the theta graph, pushed to the top sheet. -/
def facialSystem : thetaSphere.PlaquetteSystem (Fin 3) where
  trivalent := by decide
  mid := facialMid
  corner := fun _ => 0
  chord := ⟨facialChord, facialChord, by decide, by decide⟩
  start p := ⟨Fin.castLE (by decide) p, false, true, ⟨1, Nat.one_lt_two⟩⟩
  chord_chord := by decide
  chord_ne := by decide
  chord_vert := by decide
  chord_sheet := by decide
  noncrossing := by decide
  start_mid := by decide
  once := once_of_periodic _ _ 2 (by decide) (by decide) (by decide)
  cover := cover_of_periodic _ _ 2 (by decide) (by decide) (by decide)

/-- The system without plaquettes: no point on any side. -/
def emptySystem : thetaSphere.PlaquetteSystem (Fin 0) where
  trivalent := by decide
  mid _ _ := 0
  corner := fun _ => 0
  chord := Equiv.refl _
  start p := p.elim0
  chord_chord := by decide
  chord_ne := by decide
  chord_vert := by decide
  chord_sheet := by decide
  noncrossing := by decide
  start_mid p := p.elim0
  once p := p.elim0
  cover := by
    intro x
    obtain ⟨d, c, top, i⟩ := x
    cases c <;> exact i.elim0

/-- The points of three parallel loops along the edges `0` and `1` on the top sheet. -/
abbrev parallelMid (e : Fin 3) (top : Bool) : ℕ := bif top then ![3, 3, 0] e else 0

/-- Three parallel copies of the boundary of one face. -/
def parallelSystem : thetaSphere.PlaquetteSystem (Fin 3) where
  trivalent := by decide
  mid := parallelMid
  corner := fun _ => 0
  chord := ⟨pairingOfTable (fun d c _ => (bif c then d else ![1, 0, 2, 4, 3, 5] d, c)) (by decide),
    pairingOfTable (fun d c _ => (bif c then d else ![1, 0, 2, 4, 3, 5] d, c)) (by decide), by decide,
    by decide⟩
  start p := ⟨0, false, true, p⟩
  chord_chord := by decide
  chord_ne := by decide
  chord_vert := by decide
  chord_sheet := by decide
  noncrossing := by decide
  start_mid := by decide
  once := once_of_periodic _ _ 2 (by decide) (by decide) (by decide)
  cover := cover_of_periodic _ _ 2 (by decide) (by decide) (by decide)

/-- The points of a loop along the edges `0` and `1` on the top sheet. -/
abbrev curlMid (e : Fin 3) (top : Bool) : ℕ := bif top then ![1, 1, 0] e else 0

/-- The sides paired by the chords of `curlSystem`: at the vertex `0` the loop goes round the
leg `0`, down through the corner before it and up through the corner after it. -/
def curlTable (d : Fin 6) (c top : Bool) : Fin 6 × Bool :=
  bif c then
    bif top then ![(1, false), (1, true), (0, false), (3, true), (4, true), (5, true)] d
    else ![(2, true), (1, true), (0, true), (3, true), (4, true), (5, true)] d
  else bif top then ![(2, true), (0, true), (2, false), (4, false), (3, false), (5, false)] d
    else (d, false)

set_option synthInstance.maxSize 2000 in
/-- A loop along the edges `0` and `1` that winds once round the leg `0` at the vertex `0`. -/
def curlSystem : thetaSphere.PlaquetteSystem (Fin 1) where
  trivalent := by decide
  mid := curlMid
  corner := ![1, 0, 1, 0, 0, 0]
  chord := ⟨pairingOfTable curlTable (by decide), pairingOfTable curlTable (by decide),
    by decide, by decide⟩
  start _ := ⟨0, false, true, ⟨0, Nat.one_pos⟩⟩
  chord_chord := by decide
  chord_ne := by decide
  chord_vert := by decide
  chord_sheet := by decide
  noncrossing := by decide
  start_mid := by decide
  once := once_of_periodic _ _ 4 (by decide) (by decide) (by decide)
  cover := cover_of_periodic _ _ 4 (by decide) (by decide) (by decide)

/-- The points of a loop that lies over the edge `0` and under the edge `1`. -/
abbrev linkedMid (e : Fin 3) (top : Bool) : ℕ := bif top then ![1, 0, 0] e else ![0, 1, 0] e

/-- The sides paired by the chords of `linkedSystem`. -/
def linkedTable (d : Fin 6) (c top : Bool) : Fin 6 × Bool :=
  bif c then
    bif top then ![(0, false), (1, true), (2, true), (3, false), (4, true), (5, true)] d
    else ![(1, false), (1, true), (2, true), (4, false), (4, true), (5, true)] d
  else
    bif top then ![(0, true), (1, false), (2, false), (3, true), (4, false), (5, false)] d
    else ![(0, false), (0, true), (2, false), (3, false), (3, true), (5, false)] d

set_option synthInstance.maxSize 2000 in
/-- A loop along the edges `0` and `1` that lies over the first and under the second. -/
def linkedSystem : thetaSphere.PlaquetteSystem (Fin 1) where
  trivalent := by decide
  mid := linkedMid
  corner := ![1, 0, 0, 1, 0, 0]
  chord := ⟨pairingOfTable linkedTable (by decide), pairingOfTable linkedTable (by decide),
    by decide, by decide⟩
  start _ := ⟨0, false, true, ⟨0, Nat.one_pos⟩⟩
  chord_chord := by decide
  chord_ne := by decide
  chord_vert := by decide
  chord_sheet := by decide
  noncrossing := by decide
  start_mid := by decide
  once := once_of_periodic _ _ 4 (by decide) (by decide) (by decide)
  cover := cover_of_periodic _ _ 4 (by decide) (by decide) (by decide)

/-- The points of two loops: one under the edges `1` and `2`, the other under the edge `0` and
over the edge `2`. -/
abbrev overUnderMid (e : Fin 3) (top : Bool) : ℕ := bif top then ![0, 0, 1] e else 1

/-- The sides paired by the chords of `overUnderSystem`. -/
def overUnderTable (d : Fin 6) (c top : Bool) : Fin 6 × Bool :=
  bif c then
    bif top then ![(0, true), (1, true), (2, false), (5, false), (4, true), (5, true)] d
    else ![(0, true), (1, true), (0, false), (3, false), (4, true), (5, true)] d
  else
    bif top then ![(0, false), (1, false), (2, true), (3, false), (4, false), (3, true)] d
    else ![(2, true), (2, false), (1, false), (3, true), (5, false), (4, false)] d

set_option synthInstance.maxSize 2000 in
/-- Two loops on the theta graph, one changing sheets at corners, that cut out one ball. -/
def overUnderSystem : thetaSphere.PlaquetteSystem (Fin 2) where
  trivalent := by decide
  mid := overUnderMid
  corner := ![0, 0, 1, 1, 0, 0]
  chord := ⟨pairingOfTable overUnderTable (by decide), pairingOfTable overUnderTable (by decide),
    by decide, by decide⟩
  start p := ⟨Fin.castLE (by decide) p, false, false, ⟨0, Nat.one_pos⟩⟩
  chord_chord := by decide
  chord_ne := by decide
  chord_vert := by decide
  chord_sheet := by decide
  noncrossing := by decide
  start_mid := by decide
  once := once_of_periodic _ _ 4 (by decide) (by decide) (by decide)
  cover := cover_of_periodic _ _ 4 (by decide) (by decide) (by decide)

end ThetaSphere

/-- The resolved one-skeleton of the cellulation dual to two tetrahedra glued along their
boundaries: the four edges `0, 1, 2, 3` run between the centres of the tetrahedra, and each
centre is split into two vertices by one of the new edges `4, 5`. -/
def doubledTetrahedron : CombinatorialMapB (Fin 12) (Fin 4) (Fin 6) (Fin 4) :=
  ofTables ⟨![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9], ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10],
      by decide, by decide⟩
    ⟨![8, 7, 3, 2, 11, 10, 9, 1, 0, 6, 5, 4], ![8, 7, 3, 2, 11, 10, 9, 1, 0, 6, 5, 4],
      by decide, by decide⟩
    ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3] ![0, 1, 4, 4, 2, 3, 5, 1, 0, 5, 3, 2]
    ![0, 1, 2, 1, 3, 2, 1, 0, 2, 2, 3, 1] 12
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

namespace DoubledTetrahedron

/-- The points of the six loops: five loops on the top sheet and the diagonal that passes below. -/
abbrev dualMid (e : Fin 6) (top : Bool) : ℕ :=
  bif top then ![3, 2, 3, 2, 3, 3] e else ![0, 1, 0, 1, 1, 1] e

/-- At a vertex the first points of a leg are joined to the leg before it and the last to the leg
after it, as many as the numbers of points on the three legs determine. -/
def dualChord : doubledTetrahedron.SidePoint dualMid (fun _ => 0) →
    doubledTetrahedron.SidePoint dualMid (fun _ => 0)
  | ⟨d, false, top, i⟩ =>
    let d₁ := doubledTetrahedron.rot d
    let d₂ := doubledTetrahedron.rot d₁
    let n : Fin 12 → ℕ := fun a => dualMid (doubledTetrahedron.edge a) top
    let k := (n d + n d₁ - n d₂) / 2
    if (i : ℕ) < n d - k then
      if h : n d₂ - 1 - (i : ℕ) < n d₂ then ⟨d₂, false, top, ⟨_, h⟩⟩ else ⟨d, false, top, i⟩
    else
      if h : n d - 1 - (i : ℕ) < n d₁ then ⟨d₁, false, top, ⟨_, h⟩⟩ else ⟨d, false, top, i⟩
  | ⟨_, true, _, i⟩ => i.elim0

/-- The dart at which the loop of a two-cell starts. -/
abbrev dualStartDart : Fin 6 → Fin 12 := ![0, 0, 0, 1, 1, 4]

/-- The sheet in which the loop of a two-cell starts. -/
abbrev dualStartSheet : Fin 6 → Bool := ![true, true, true, false, true, true]

set_option synthInstance.maxSize 8000 in
set_option maxRecDepth 8000 in
/-- The two-cells dual to the six edges, projected with one diagonal below the other. -/
def dualSystem : doubledTetrahedron.PlaquetteSystem (Fin 6) where
  trivalent := by decide
  mid := dualMid
  corner := fun _ => 0
  chord := ⟨dualChord, dualChord, by decide, by decide⟩
  start p := ⟨dualStartDart p, false, dualStartSheet p,
    ⟨![0, 1, 2, 0, 1, 2] p, by revert p; decide⟩⟩
  chord_chord := by decide
  chord_ne := by decide
  chord_vert := by decide
  chord_sheet := by decide
  noncrossing := by decide
  start_mid := by decide
  once := once_of_periodic _ _ 4 (by decide) (by decide) (by decide)
  cover := cover_of_periodic _ _ 4 (by decide) (by decide) (by decide)

end DoubledTetrahedron

end CombinatorialMapB
