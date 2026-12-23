/-
What strands of a disc gain against the ways to the regions on its rim.
-/
import Canon.JonesUnknot.Proofs.Halves.PeeledDiscs
import Canon.JonesUnknot.Proofs.Halves.ShortestStrands
import Canon.JonesUnknot.Proofs.Halves.SmoothedRim

/-!
# Profiles of discs

A strand enters a disc of a knot diagram and passes above some of its crossings.  It gains `t` at a
region on the rim if a way from the arc behind these crossings to this region crosses fewer arcs,
the difference being `t`.  In a diagram with the least number of crossings the gains on both sides
of the rim have no positive sum.

The gains of a disc are found crossing by crossing.

## Main definitions and results

* `RefinedNotions.JonesUnknot.Disc.Gains`: the gains of a disc.
* `RefinedNotions.JonesUnknot.Disc.IsGrown.gains_attach`,
  `RefinedNotions.JonesUnknot.Disc.IsGrown.gains_attach_new`: those of a disc with one more crossing.
* `RefinedNotions.JonesUnknot.Draws.add_nonpos`: the gains of the two discs of a diagram.
* `RefinedNotions.JonesUnknot.Disc.IsGrown.shrinks_of_gains`: gains that one disc cannot have.
-/

open Diagram
open scoped Manifold

namespace RefinedNotions.JonesUnknot

section Diagram

variable {P : PD} {b : Bool} {x y z : P.Dart} {l l' : ℕ} {s t : ℤ} {f : P.Dart → ℤ}

/-- The value at a corner is the value across the arc behind it. -/
theorem IsHeight.edge_eq (h : IsHeight P f) (x : P.Dart) : f (P.edge x) = f (P.rot x) := by
  have := h.nextCorner (P.edge x)
  change f (P.rot (P.edge (P.edge x))) = _ at this
  rw [P.edge_edge] at this
  exact this.symm

/-- Crossing an arc changes the value by at most one in either direction. -/
theorem IsHeight.neg (h : IsHeight P f) : IsHeight P fun x => -f x where
  nextCorner x := by rw [h.nextCorner]
  edge_le x := by
    have := h.edge_le (P.edge x)
    rw [P.edge_edge] at this
    omega

/-- A strand goes on. -/
theorem Passes.trans (h : Passes P b x l y) (h' : Passes P b y l' z) :
    Passes P b x (l + l') z := by
  induction h' with
  | nil => exact h
  | concat _ hb ih => exact ih.concat hb

/-- A strand passes one crossing. -/
theorem passes_one (h : P.isOver x = b) : Passes P b (P.edge x) 1 (P.opp x) := by
  have h1 := Passes.concat (P := P) (b := b) (x := P.edge x) .nil (by rwa [P.edge_edge])
  rwa [P.edge_edge] at h1

/-- A strand is run through from its other end. -/
theorem Passes.reverse (h : Passes P b x l y) : Passes P b (P.edge y) l (P.edge x) := by
  induction h with
  | nil => exact .nil
  | @concat l y h hb ih =>
    have h1 := passes_one (x := P.opp (P.edge y))
      (((P.isOver_add_natCast (P.edge y).1 (P.edge y).2 2).trans (Bool.xor_false _)).trans hb)
    rw [show P.opp (P.opp (P.edge y)) = P.edge y from
      Prod.ext rfl ((add_assoc _ 2 2).trans (add_zero _))] at h1
    rw [add_comm]
    exact h1.trans ih

/-- A strand that begins with the arc at the dart `x` passes above some crossings in a row, or below
them, and a way from the arc behind them to the region at `y` crosses fewer arcs, the difference
being at least `t`. -/
def Gains (P : PD) (b : Bool) (x : P.Dart) (t : ℤ) (y : P.Dart) : Prop :=
  ∃ l z s, Passes P b x l z ∧ (s = z ∨ s = P.edge z) ∧ ∀ f, IsHeight P f → f y + t ≤ f s + l

/-- A way to the region at `y` goes on. -/
theorem Gains.of_le (h : Gains P b x t y) (hf : ∀ f, IsHeight P f → f z + s ≤ f y + t) :
    Gains P b x s z := by
  obtain ⟨l, w, u, hp, hu, h⟩ := h
  exact ⟨l, w, u, hp, hu, fun f h' => (hf f h').trans (h f h')⟩

/-- A strand that comes from other crossings gains more. -/
theorem Passes.gains (h : Passes P b x l y) (h' : Gains P b y t z) : Gains P b x (t + l) z := by
  obtain ⟨k, w, u, hp, hu, h'⟩ := h'
  refine ⟨l + k, w, u, h.trans hp, hu, fun f hf => ?_⟩
  have := h' f hf
  push_cast
  omega

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : P.Orientation}

/-- **In a diagram with the least number of crossings nothing is gained** on both sides of an arc
together. -/
theorem Gains.add_nonpos (h : Gains P b x t y) (h' : Gains P b (P.edge x) s y)
    (hK : P.IsDiagramOfSphere o K)
    (hmin : ∀ (Q : PD) (q : Q.Orientation), Q.IsDiagramOfSphere q K →
      P.numCrossings ≤ Q.numCrossings) : t + s ≤ 0 := by
  obtain ⟨l, z, u, hp, hu, h⟩ := h
  obtain ⟨k, w, v, hq, hv, h'⟩ := h'
  have h0 : IsHeight P 0 := ⟨fun _ => rfl, fun _ => zero_le_one⟩
  have h1 := h 0 h0
  have h2 := h' 0 h0
  simp only [Pi.zero_apply, zero_add] at h1 h2
  have hq' := hq.reverse
  rw [P.edge_edge] at hq'
  have key := (hq'.trans hp).le (s := v) (t := u) (n := (l + k - t - s).toNat) hK hmin
    (by rw [P.edge_edge]; exact hv.symm) hu fun f hf => by
      have h3 := h _ hf.neg
      have h4 := h' f hf
      omega
  omega

end Diagram

namespace Disc

/-- The dart at a place of the rim. -/
def dart (A : Disc) (e : ℕ) : ℕ := A.rim.getD (e % A.rim.length) 0

variable {A B : Disc} {P : PD} {φ ψ : ℕ → P.Dart} {f : P.Dart → ℤ} {m r i e : ℕ} {b : Bool}

/-- The places of the rim are counted cyclically. -/
theorem dart_mod (A : Disc) (e : ℕ) : A.dart (e % A.rim.length) = A.dart e := by
  rw [dart, Nat.mod_mod, dart]

/-- The rim is read from another place. -/
theorem dart_rotate (A : Disc) (p e : ℕ) : (A.rotate p).dart e = A.dart (e + p) := by
  rcases Nat.eq_zero_or_pos A.rim.length with h | h
  · simp [dart, rotate, List.length_eq_zero_iff.1 h]
  · have h1 := Nat.mod_lt e h
    rw [dart, length_rim_rotate, rotate, List.getD_eq_getElem _ _ (by rwa [List.length_rotate]),
      List.getElem_rotate, dart, List.getD_eq_getElem _ _ (Nat.mod_lt _ h)]
    congr 1
    rw [Nat.mod_add_mod]

/-- The ends of a new crossing take the first places. -/
theorem dart_attach_of_lt (he : e < 4 - r) (b : Bool) :
    (A.attach r b).dart e = 4 * A.size + (r + e) := by
  rw [dart, Nat.mod_eq_of_lt (by rw [length_rim_attach]; omega), getD_rim_attach_of_lt he,
    add_assoc]

/-- The old ends that are left come after them. -/
theorem dart_attach_of_le (h4 : r ≤ 4) (hr : r ≤ e) (he : e < A.rim.length) (b : Bool) :
    (A.attach r b).dart (e + 4 - 2 * r) = A.dart e := by
  rw [dart, Nat.mod_eq_of_lt (by rw [length_rim_attach]; omega),
    getD_rim_attach_of_le h4 (by omega), dart, Nat.mod_eq_of_lt he]
  congr 1
  omega

/-- The arcs by which a new crossing is joined to a disc. -/
theorem IsPlaced.edge_attach (h : (A.attach r b).IsPlaced P φ) (hr : r ≤ A.rim.length) {i : ℕ}
    (hi : i < r) : P.edge (φ (4 * A.size + i)) = φ (A.dart (r - 1 - i)) := by
  rw [dart, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem _ _ (by omega),
    ← h.edge_rim (by omega) hr, show r - 1 - (r - 1 - i) = i by omega]

/-- The darts of a crossing follow each other. -/
theorem IsPlaced.rot (h : A.IsPlaced P φ) {c : ℕ} (hc : c < A.size) {i : ℕ} (hi : i < 4) :
    P.rot (φ (4 * c + i)) = φ (4 * c + (i + 1) % 4) := by
  rw [h.turn c hc i hi, h.turn c hc _ (Nat.mod_lt _ four_pos)]
  refine Prod.ext rfl ?_
  change (φ (4 * c)).2 + i + 1 = (φ (4 * c)).2 + ((i + 1) % 4 : ℕ)
  rw [add_assoc, ← Nat.cast_add_one, ← ZMod.natCast_mod (i + 1) 4]

/-- The region on the left of an end of a disc is the region on the right of the next one. -/
theorem IsGrown.height_edge (hA : A.IsGrown m) (h : A.IsPlaced P φ) (hf : IsHeight P f) (e : ℕ) :
    f (P.edge (φ (A.dart e))) = f (φ (A.dart (e + 1))) := by
  induction hA generalizing e with
  | single b =>
    have h1 : ∀ e, (Disc.single b).dart e = 4 * 0 + e % 4 := by
      intro e
      have : ∀ e < 4, [0, 1, 2, 3].getD e 0 = 4 * 0 + e := by decide
      exact this _ (Nat.mod_lt e four_pos)
    rw [h1, h1, hf.edge_eq, h.rot Nat.one_pos (Nat.mod_lt e four_pos), Nat.mod_add_mod]
  | @rotate A hA p ih =>
    rw [dart_rotate, dart_rotate, ih { h with toIsWellFormed := hA.isWellFormed },
      add_right_comm]
  | @attach A hA r h0 h4 hr b hm ih =>
    have h1 := ((isPlaced_attach_iff hA.isWellFormed h4.le hr.le).1 h).1
    have hl := length_rim_attach_sub (b := b) h4.le hr.le
    have hlt : A.size < (A.attach r b).size := Nat.lt_succ_self _
    have hedge := fun i hi => h.edge_attach hr.le (i := i) hi
    have hrot : ∀ i < 4, f (P.edge (φ (4 * A.size + i))) = f (φ (4 * A.size + (i + 1) % 4)) :=
      fun i hi => by rw [hf.edge_eq, h.rot hlt hi]
    -- the regions at the new crossing
    have hfirst : f (φ (4 * A.size + r)) = f (φ (A.dart 0)) := by
      have h2 := hrot (r - 1) (by omega)
      rw [hedge (r - 1) (by omega), Nat.sub_self, Nat.sub_add_cancel h0, Nat.mod_eq_of_lt h4] at h2
      exact h2.symm
    have hlast : f (φ (4 * A.size)) = f (φ (A.dart r)) := by
      have h2 := ih h1 (r - 1)
      rw [Nat.sub_add_cancel h0, ← Nat.sub_zero (r - 1), ← hedge 0 h0, P.edge_edge] at h2
      exact h2
    have key : ∀ e < A.rim.length + 4 - 2 * r,
        f (P.edge (φ ((A.attach r b).dart e))) = f (φ ((A.attach r b).dart (e + 1))) := by
      intro e he
      rcases lt_or_ge e (4 - r) with h2 | h2
      · rw [dart_attach_of_lt h2, hrot _ (by omega)]
        rcases lt_or_ge (e + 1) (4 - r) with h3 | h3
        · rw [Nat.mod_eq_of_lt (by omega), dart_attach_of_lt h3, ← add_assoc r]
        · rw [show r + e + 1 = 4 by omega, Nat.mod_self, add_zero, hlast,
            ← dart_attach_of_le h4.le le_rfl hr b]
          congr 3
          omega
      · have h3 := dart_attach_of_le (A := A) h4.le (e := e + 2 * r - 4) (by omega) (by omega) b
        rw [show e + 2 * r - 4 + 4 - 2 * r = e by omega] at h3
        rw [h3, ih h1]
        rcases lt_or_ge (e + 2 * r - 4 + 1) A.rim.length with h5 | h5
        · rw [← dart_attach_of_le h4.le (by omega) h5 b]
          congr 3
          omega
        · rw [← dart_mod A, show e + 2 * r - 4 + 1 = A.rim.length by omega, Nat.mod_self, ← hfirst,
            ← dart_mod (A.attach r b), hl, show e + 1 = A.rim.length + 4 - 2 * r by omega,
            Nat.mod_self, dart_attach_of_lt (by omega), add_zero]
    have h2 := key (e % (A.attach r b).rim.length) (hl ▸ Nat.mod_lt _ (by omega))
    rwa [dart_mod, ← dart_mod _ (_ + 1), Nat.mod_add_mod, dart_mod] at h2

/-- The label of a new crossing. -/
theorem IsWellFormed.over_attach (hA : A.IsWellFormed) (r : ℕ) (b : Bool) :
    (A.attach r b).over[A.size]? = some b := by
  rw [← hA.length_over]
  exact List.getElem?_concat_length

/-- A strand passes above a crossing of a disc, or below it. -/
theorem IsPlaced.passes (h : A.IsPlaced P φ) {c : ℕ} (hb : A.over[c]? = some b) (hi : i < 4) :
    Passes P (b == (i % 2 == 1)) (P.edge (φ (4 * c + i))) 1 (φ (4 * c + (i + 2) % 4)) := by
  have hc : c < A.size := h.length_over ▸ (List.getElem?_eq_some_iff.1 hb).1
  have h1 := h.isOver c b hb
  rw [h.turn c hc 1 (by norm_num), P.isOver_add_natCast] at h1
  have h2 : P.opp (φ (4 * c + i)) = φ (4 * c + (i + 2) % 4) := by
    rw [h.turn c hc i hi, h.turn c hc _ (Nat.mod_lt _ four_pos)]
    refine Prod.ext rfl ?_
    change (φ (4 * c)).2 + i + 2 = (φ (4 * c)).2 + ((i + 2) % 4 : ℕ)
    rw [ZMod.natCast_mod, Nat.cast_add, ← add_assoc, Nat.cast_ofNat]
  rw [← h2]
  refine passes_one ?_
  rw [h.turn c hc i hi, P.isOver_add_natCast]
  rcases Nat.mod_two_eq_zero_or_one i with h3 | h3 <;> rw [h3] <;>
    cases b <;> simp_all

/-- In each diagram with the disc `A`, a strand that enters it at the end `e` and passes above some
crossings of the disc, or below them, gains at least `t` at the region before the end `g`. -/
def Gains (A : Disc) (b : Bool) (e : ℕ) (t : ℤ) (g : ℕ) : Prop :=
  ∀ ⦃P : PD⦄ ⦃φ : ℕ → P.Dart⦄, A.IsPlaced P φ →
    JonesUnknot.Gains P b (P.edge (φ (A.dart e))) t (φ (A.dart g))

variable {o : Bool} {g n : ℕ} {t s : ℤ}

/-- The places of the rim are counted cyclically. -/
theorem gains_mod : A.Gains o (e % A.rim.length) t (g % A.rim.length) ↔ A.Gains o e t g := by
  simp only [Gains, dart_mod]

/-- The ends and the regions are counted cyclically. -/
theorem Gains.of_eq (h : A.Gains o e t g) {e' g' : ℕ}
    (he : e' = e ∨ e' = e + A.rim.length ∨ e = e' + A.rim.length)
    (hg : g' = g ∨ g' = g + A.rim.length ∨ g = g' + A.rim.length) : A.Gains o e' t g' := by
  have key : ∀ {a b : ℕ}, a = b ∨ a = b + A.rim.length ∨ b = a + A.rim.length →
      a % A.rim.length = b % A.rim.length := by
    rintro a b (rfl | rfl | rfl) <;> simp
  rwa [← gains_mod, key he, key hg, gains_mod]

/-- The rim is read from another place. -/
theorem Gains.rotate (h : A.Gains o (e + n) t (g + n)) (hA : A.IsWellFormed) :
    (A.rotate n).Gains o e t g := fun P φ h' => by
  rw [dart_rotate, dart_rotate]
  exact h { h' with toIsWellFormed := hA }

/-- A smaller number. -/
theorem Gains.of_le (h : A.Gains o e t g) (hs : s ≤ t) : A.Gains o e s g := fun _ _ h' =>
  (h h').of_le fun _ _ => by omega

/-- Nothing is gained on both sides of the end at which a strand enters the disc. -/
theorem IsGrown.gains_self (hA : A.IsGrown m) (o : Bool) (e : ℕ) :
    A.Gains o e 0 e ∧ A.Gains o e 0 (e + 1) :=
  ⟨fun P φ h => ⟨0, _, _, .nil, Or.inr (P.edge_edge _).symm, fun f _ => le_rfl⟩,
    fun P φ h => ⟨0, _, _, .nil, Or.inl rfl, fun f hf => by rw [hA.height_edge h hf]; simp⟩⟩

/-- There is one arc between two regions next to each other. -/
theorem IsGrown.gains_next (hA : A.IsGrown m) : (A.Gains o e t g → A.Gains o e (t - 1) (g + 1)) ∧
    (A.Gains o e t (g + 1) → A.Gains o e (t - 1) g) := by
  refine ⟨fun h P φ h' => (h h').of_le fun f hf => ?_,
    fun h P φ h' => (h h').of_le fun f hf => ?_⟩
  · have h1 := hf.edge_le (φ (A.dart g))
    rw [hA.height_edge h' hf] at h1
    omega
  · have h1 := hf.edge_le (P.edge (φ (A.dart g)))
    rw [P.edge_edge, hA.height_edge h' hf] at h1
    omega

/-- A strand that goes on to another end of the disc gains the crossing that it passes. -/
theorem IsGrown.gains_one (hA : A.IsGrown m) (h : ∀ ⦃P : PD⦄ ⦃φ : ℕ → P.Dart⦄, A.IsPlaced P φ →
    Passes P o (P.edge (φ (A.dart e))) 1 (φ (A.dart g))) :
    A.Gains o e 1 g ∧ A.Gains o e 1 (g + 1) :=
  ⟨fun P φ h' => ⟨1, _, _, h h', Or.inl rfl, fun f _ => le_rfl⟩,
    fun P φ h' => ⟨1, _, _, h h', Or.inr rfl, fun f hf => by rw [hA.height_edge h' hf]; simp⟩⟩

/-- The gains of a single crossing. -/
theorem gains_single (he : e < 4) (b : Bool) :
    (single b).Gains (b == (e % 2 == 1)) e 1 ((e + 2) % 4) ∧
      (single b).Gains (b == (e % 2 == 1)) e 1 ((e + 2) % 4 + 1) := by
  have key : ∀ i < 4, (single b).dart i = 4 * 0 + i := by
    intro i hi
    have : ∀ i < 4, [0, 1, 2, 3].getD (i % 4) 0 = 4 * 0 + i := by decide
    exact this i hi
  refine (IsGrown.single (m := 4) b).gains_one fun P φ h => ?_
  rw [key e he, key _ (Nat.mod_lt _ four_pos)]
  exact h.passes rfl he

section Attach

variable (hA : A.IsGrown m) (h0 : 0 < r) (h4 : r < 4) (hr : r < A.rim.length)
  (hm : (A.attach r b).rim.length ≤ m)
include hA h0 h4 hr hm

/-- The regions that are left when a crossing is added have new places. -/
theorem IsGrown.gains_place (h : (A.attach r b).IsPlaced P φ) (hg : r ≤ g)
    (hg' : g ≤ A.rim.length) {x : P.Dart} (h' : JonesUnknot.Gains P o x t (φ (A.dart g))) :
    JonesUnknot.Gains P o x t (φ ((A.attach r b).dart (g + 4 - 2 * r))) := by
  rcases hg'.lt_or_eq with h1 | rfl
  · rwa [dart_attach_of_le h4.le hg h1]
  · rw [show A.rim.length = A.rim.length - 1 + 1 by omega] at h' ⊢
    refine h'.of_le fun f hf => ?_
    rw [← hA.height_edge ((isPlaced_attach_iff hA.isWellFormed h4.le hr.le).1 h).1 hf,
      show A.rim.length - 1 + 1 + 4 - 2 * r = A.rim.length - 1 + 4 - 2 * r + 1 by omega,
      ← (hA.attach h0 h4 hr b hm).height_edge h hf, dart_attach_of_le h4.le (by omega) (by omega)]

/-- **The gains of the old ends** of a disc with a new crossing. -/
theorem IsGrown.gains_attach (he : r ≤ e) (he' : e < A.rim.length) (hg : r ≤ g)
    (hg' : g ≤ A.rim.length) (h : A.Gains o e t g) :
    (A.attach r b).Gains o (e + 4 - 2 * r) t (g + 4 - 2 * r) := fun P φ h' => by
  refine hA.gains_place h0 h4 hr hm h' hg hg' ?_
  rw [dart_attach_of_le h4.le he he']
  exact h ((isPlaced_attach_iff hA.isWellFormed h4.le hr.le).1 h').1

/-- **The gains of the new ends**, where a strand passes the new crossing. -/
theorem IsGrown.gains_attach_new (he : e < 4 - r) (ho : (b == ((r + e) % 2 == 1)) = o) :
    (r ≤ (r + e + 2) % 4 → (A.attach r b).Gains o e 1 ((r + e + 2) % 4 - r) ∧
      (A.attach r b).Gains o e 1 ((r + e + 2) % 4 - r + 1)) ∧
      ∀ {t g}, (r + e + 2) % 4 < r → r ≤ g → g ≤ A.rim.length →
        A.Gains o (r - 1 - (r + e + 2) % 4) t g →
          (A.attach r b).Gains o e (t + 1) (g + 4 - 2 * r) := by
  have h2 := fun (P : PD) (φ : ℕ → P.Dart) (h' : (A.attach r b).IsPlaced P φ) =>
    h'.passes (i := r + e) (hA.isWellFormed.over_attach r b) (by omega)
  simp only [ho, ← dart_attach_of_lt (A := A) he b] at h2
  refine ⟨fun hi => ?_, fun hi hg hg' h P φ h' => hA.gains_place h0 h4 hr hm h' hg hg' ?_⟩
  · refine (hA.attach h0 h4 hr b hm).gains_one fun P φ h' => ?_
    rw [dart_attach_of_lt (e := (r + e + 2) % 4 - r) (by omega), Nat.add_sub_of_le hi]
    exact h2 P φ h'
  · refine (h2 P φ h').gains ?_
    rw [← P.edge_edge (φ (4 * A.size + _)), h'.edge_attach hr.le hi]
    exact h ((isPlaced_attach_iff hA.isWellFormed h4.le hr.le).1 h').1

end Attach

end Disc

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {A B : Disc}
  {m e g : ℕ} {o : Bool} {t s : ℤ}

/-- **The two discs of a diagram gain nothing together**, at the same end and the same region. -/
theorem Draws.add_nonpos (h : Draws K A B) (hB : B.IsGrown m) (he : e < A.rim.length)
    (hg : g < A.rim.length) (hs : A.Gains o e s g)
    (ht : B.Gains o (A.rim.length - 1 - e) t (A.rim.length - g)) : s + t ≤ 0 := by
  obtain ⟨P, q, φ, ψ, hK, hP, hmin⟩ := h
  have hl : B.rim.length = A.rim.length := by simpa using congrArg List.length hP.rim
  have hrim : ∀ i < A.rim.length, ψ (B.dart (A.rim.length - 1 - i)) = P.edge (φ (A.dart i)) := by
    intro i hi
    have h1 := List.getElem_of_eq hP.rim (i := A.rim.length - 1 - i) (by simp; omega)
    simp only [List.getElem_map, List.getElem_reverse, List.length_map,
      show A.rim.length - 1 - (A.rim.length - 1 - i) = i by omega] at h1
    rwa [Disc.dart, Nat.mod_eq_of_lt (by omega), Disc.dart, Nat.mod_eq_of_lt hi,
      List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]
  have ht := ht hP.right
  rw [hrim e he, P.edge_edge] at ht
  refine Gains.add_nonpos (hs hP.left) ?_ hK fun Q q hQ => (hmin Q q hQ).1
  rw [P.edge_edge]
  refine ht.of_le fun f hf => ?_
  rw [show A.rim.length - g = A.rim.length - 1 - g + 1 by omega, ← hB.height_edge hP.right hf,
    hrim g hg, P.edge_edge]

/-- **A strand that gains something beside its own end** can be made shorter. -/
theorem Disc.IsGrown.shrinks_of_gains (hA : A.IsGrown m) (h : A.Gains o e t g) (ht : 0 < t)
    (hg : g = e ∨ g = e + 1) : A.Shrinks := fun K B hK => by
  obtain ⟨P, q, φ, ψ, hK, hP, hmin⟩ := hK
  have h1 := Gains.add_nonpos (s := 0) (h hP.left) (by
    rw [P.edge_edge]
    rcases hg with rfl | rfl
    exacts [⟨0, _, _, .nil, Or.inl rfl, fun f _ => le_rfl⟩,
      ⟨0, _, _, .nil, Or.inr rfl, fun f hf => by simp [hA.height_edge hP.left hf]⟩]) hK
    fun Q q hQ => (hmin Q q hQ).1
  omega

end RefinedNotions.JonesUnknot
