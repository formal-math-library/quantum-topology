/-
The regions and the strings of a tangle, and their states in a bipartite graph.
-/
import Canon.Lemmas.Checks.GraphPlanarAlgebra.Rows

/-!
# States of a tangle

For Jones and Penneys a state of a tangle puts a vertex of the graph on every region and an edge on
every string, so that the edge on a string goes from the vertex of the unshaded region on one of
its sides to the vertex of the shaded region on the other.

A tangle in standard form is a list of slices.  Its regions are the classes of the places beside
the strands, two places being in one region when one is straight above the other with no disc and
no extremum in between; its strings are the classes of the places on the strands.

## Main definitions

* `Checks.GraphStates.Region`, `Checks.GraphStates.Strand`: the regions and the strings.
* `Checks.GraphStates.State`: the states.
* `Checks.GraphStates.State.row`: the row of a state at a height.

## Main results

* `Checks.GraphStates.State.isBelow_row`: neighbouring rows fit the slice between them.
* `Checks.GraphStates.State.isLoop_disc`: a state puts a loop around every disc.
-/

open ShadedPlanar BipartiteMultigraph DartWalk Checks.GraphEdges

namespace Checks.GraphStates

universe u

variable {V : Type u} {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y)

/-- The number of strands in the row above the first `t` slices. -/
def strands (t : Fin (T.word.length + 1)) : ℕ :=
  (T.word.take t).foldl (fun c g => c - g.inp + g.out X) 0

/-- The places beside the strands: a row and the number of strands on the left. -/
abbrev Gap : Type :=
  Σ t : Fin (T.word.length + 1), Fin (strands T t + 1)

/-- The places on the strands: a row and the number of strands on the left. -/
abbrev Point : Type :=
  Σ t : Fin (T.word.length + 1), Fin (strands T t)

/-- The place `b` is straight above the place `a`, beside the slice between their rows. -/
def GapAbove (a b : Gap T) : Prop :=
  ∃ t : Fin T.word.length, a.1 = t.castSucc ∧ b.1 = t.succ ∧
    ((a.2 : ℕ) ≤ (T.word.get t).pos ∧ (b.2 : ℕ) = a.2 ∨
      (T.word.get t).pos + (T.word.get t).inp ≤ a.2 ∧
        (b.2 : ℕ) + (T.word.get t).inp = a.2 + (T.word.get t).out X)

/-- The regions of a tangle. -/
def Region : Type :=
  Quot (GapAbove T)

/-- The strand goes on from the place `a` to the place `b`: straight up beside a slice, or through
a minimum or a maximum. -/
def PointAbove (a b : Point T) : Prop :=
  ∃ t : Fin T.word.length,
    (a.1 = t.castSucc ∧ b.1 = t.succ ∧
      ((a.2 : ℕ) < (T.word.get t).pos ∧ (b.2 : ℕ) = a.2 ∨
        (T.word.get t).pos + (T.word.get t).inp ≤ a.2 ∧
          (b.2 : ℕ) + (T.word.get t).inp = a.2 + (T.word.get t).out X)) ∨
    (b.1 = a.1 ∧ (b.2 : ℕ) = a.2 + 1 ∧
      (T.word.get t = Slice.min a.2 ∧ a.1 = t.succ ∨
        T.word.get t = Slice.max a.2 ∧ a.1 = t.castSucc))

/-- The strings of a tangle. -/
def Strand : Type :=
  Quot (PointAbove T)

/-- A state of a tangle: vertices on the regions and edges on the strings.  Unshaded regions carry
even and shaded ones odd vertices, and the edge on a string goes from the vertex of the unshaded
region beside it to that of the shaded one. -/
@[ext]
structure State (G : BipartiteMultigraph V) where
  /-- The vertex on a region. -/
  vertex : Region T → V
  /-- The edge on a string. -/
  edge : Strand T → Edge G
  side_vertex : ∀ a : Gap T, G.side (vertex (Quot.mk _ a)) = shade Y.1 a.2
  src_edge : ∀ (t) (k : Fin (strands T t)) (a : Fin (strands T t + 1)),
    a = k.castSucc ∨ a = k.succ → shade Y.1 a = false →
      (edge (Quot.mk _ ⟨t, k⟩)).1.src = vertex (Quot.mk _ ⟨t, a⟩)
  dst_edge : ∀ (t) (k : Fin (strands T t)) (a : Fin (strands T t + 1)),
    a = k.castSucc ∨ a = k.succ → shade Y.1 a = true →
      (edge (Quot.mk _ ⟨t, k⟩)).1.dst = vertex (Quot.mk _ ⟨t, a⟩)

variable {T} {G : BipartiteMultigraph V}

/-! ### The rows of a state -/

/-- Each slice of a valid list fits above the strands which the slices below it leave. -/
theorem fits_get {s : Bool} {a b : ℕ} {w : List (Slice ι)} (hw : Valid X s a w b)
    (t : Fin w.length) :
    (w.get t).Fits X s ((w.take t).foldl (fun c g => c - g.inp + g.out X) a) := by
  induction w generalizing a with
  | nil => exact t.elim0
  | cons g w ih => exact Fin.cases hw.1 (ih hw.2) t

/-- The number of strands above a slice. -/
theorem strands_succ (t : Fin T.word.length) : strands T t.succ =
    strands T t.castSucc - (T.word.get t).inp + (T.word.get t).out X := by
  rw [strands, strands, Fin.val_succ, ← List.take_append_getElem t.2, List.foldl_append]
  rfl

/-- Each slice of a tangle fits above the row below it. -/
theorem fits (t : Fin T.word.length) : (T.word.get t).Fits X Y.1 (strands T t.castSucc) :=
  fits_get T.valid t

namespace State

variable (σ : State T G)

/-- The edge on a strand, run through from left to right. -/
def dart (a : Point T) : G.Dart :=
  if shade Y.1 a.2 then (σ.edge (Quot.mk _ a)).1.rev else (σ.edge (Quot.mk _ a)).1

/-- The edge on a strand starts at the vertex on the left. -/
theorem src_dart (t) (k : Fin (strands T t)) :
    (σ.dart ⟨t, k⟩).src = σ.vertex (Quot.mk _ ⟨t, k.castSucc⟩) := by
  rw [dart]
  split_ifs with h
  · exact σ.dst_edge t k _ (Or.inl rfl) h
  · exact σ.src_edge t k _ (Or.inl rfl) (Bool.eq_false_of_not_eq_true h)

/-- The edge on a strand ends at the vertex on the right. -/
theorem dst_dart (t) (k : Fin (strands T t)) :
    (σ.dart ⟨t, k⟩).dst = σ.vertex (Quot.mk _ ⟨t, k.succ⟩) := by
  have h1 : shade Y.1 (k.succ : ℕ) = !shade Y.1 (k : ℕ) := by
    simp [shade, Nat.bodd_succ]
  rw [dart]
  split_ifs with h
  · exact σ.src_edge t k _ (Or.inr rfl) (by rw [h1]; simp at h; simp [h])
  · exact σ.dst_edge t k _ (Or.inr rfl) (by rw [h1]; simp at h; simp [h])

/-- The row of a state at a height: the vertex of the far-left region and the edges on the
strands. -/
def row (t : Fin (T.word.length + 1)) : G.Row :=
  (σ.vertex (Quot.mk _ ⟨t, 0⟩), List.ofFn fun k => σ.dart ⟨t, k⟩)

/-- The end of a list of edges between given vertices. -/
theorem endV_take_ofFn {n : ℕ} (v : Fin (n + 1) → V) (D : Fin n → G.Dart)
    (h2 : ∀ k, (D k).dst = v k.succ) (a : Fin (n + 1)) :
    endV Dart.dst (v 0) ((List.ofFn D).take a) = v a := by
  induction n with
  | zero => rw [Subsingleton.elim (α := Fin 1) a 0]; rfl
  | succ n ih =>
    refine Fin.cases rfl (fun a => ?_) a
    rw [List.ofFn_succ, Fin.val_succ, List.take_succ_cons, endV_cons, h2]
    exact ih (fun a => v a.succ) (fun k => D k.succ) (fun k => h2 _) a

/-- Edges between consecutive vertices form a path. -/
theorem isWalk_ofFn {n : ℕ} (v : Fin (n + 1) → V) (D : Fin n → G.Dart)
    (h1 : ∀ k, (D k).src = v k.castSucc) (h2 : ∀ k, (D k).dst = v k.succ) :
    IsWalk Dart.src Dart.dst (v 0) (List.ofFn D) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.ofFn_succ, isWalk_cons, h2]
    exact ⟨h1 0, ih (fun a => v a.succ) (fun k => D k.succ) (fun k => h1 _) fun k => h2 _⟩

/-- The vertices of the row of a state are those of the regions. -/
theorem vertexAt_row (t : Fin (T.word.length + 1)) (a : Fin (strands T t + 1)) :
    vertexAt (σ.row t) a = σ.vertex (Quot.mk _ ⟨t, a⟩) := by
  rw [row, vertexAt_eq]
  exact endV_take_ofFn (fun a => σ.vertex (Quot.mk _ ⟨t, a⟩)) _ (σ.dst_dart t) a

/-- The row of a state is a path. -/
theorem isWalk_row (t : Fin (T.word.length + 1)) :
    IsWalk Dart.src Dart.dst (σ.row t).1 (σ.row t).2 :=
  isWalk_ofFn (fun a => σ.vertex (Quot.mk _ ⟨t, a⟩)) _ (σ.src_dart t) (σ.dst_dart t)

omit σ in
/-- The strands of a slice are in the row below it. -/
theorem pos_le (t : Fin T.word.length) :
    (T.word.get t).pos + (T.word.get t).inp ≤ strands T t.castSucc := by
  have h := fits t
  cases hg : T.word.get t with
  | min p => rw [hg] at h; exact h
  | max p => rw [hg] at h; exact h
  | disc p i => rw [hg] at h; exact h.1

omit σ in
/-- Slices have an even number of strands below and above them. -/
theorem bodd_inp (g : Slice ι) : g.inp.bodd = false ∧ (g.out X).bodd = false := by
  cases g <;> simp [Slice.inp, Slice.out]

/-- Two places on one string with the same shading on the left carry the same dart. -/
theorem dart_eq {a b : Point T} (h : Quot.mk (PointAbove T) a = Quot.mk _ b)
    (h2 : shade Y.1 a.2 = shade Y.1 b.2) : σ.dart a = σ.dart b := by
  rw [dart, dart, h, h2]

/-- The edges on the left of a slice do not change. -/
theorem take_row (t : Fin T.word.length) :
    (σ.row t.castSucc).2.take (T.word.get t).pos = (σ.row t.succ).2.take (T.word.get t).pos := by
  have h1 := pos_le t
  have h2 := strands_succ t
  refine List.ext_getElem (by simp [row, -List.get_eq_getElem]; omega) fun k hk hk' => ?_
  simp only [row, List.getElem_take, List.getElem_ofFn]
  simp only [List.length_take] at hk
  exact σ.dart_eq (Quot.sound ⟨t, Or.inl ⟨rfl, rfl, Or.inl ⟨by dsimp only; omega, rfl⟩⟩⟩) rfl

/-- The edges on the right of a slice do not change. -/
theorem drop_row (t : Fin T.word.length) :
    (σ.row t.castSucc).2.drop ((T.word.get t).pos + (T.word.get t).inp) =
      (σ.row t.succ).2.drop ((T.word.get t).pos + (T.word.get t).out X) := by
  have h1 := pos_le t
  have h2 := strands_succ t
  have h3 := bodd_inp (X := X) (T.word.get t)
  refine List.ext_getElem (by simp [row, -List.get_eq_getElem]; omega) fun k hk hk' => ?_
  simp only [row, List.getElem_drop, List.getElem_ofFn]
  refine σ.dart_eq (Quot.sound ⟨t, Or.inl ⟨rfl, rfl, Or.inr
    ⟨Nat.le_add_right _ _, by dsimp only; omega⟩⟩⟩) ?_
  simp [shade, Nat.bodd_add, h3, -List.get_eq_getElem]

omit σ in
/-- Two neighbouring entries of a list. -/
theorem take_two_drop_ofFn {α : Type*} {n p : ℕ} (D : Fin n → α) (h : p + 2 ≤ n) :
    ((List.ofFn D).drop p).take 2 = [D ⟨p, by omega⟩, D ⟨p + 1, by omega⟩] := by
  rw [List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
  simp

/-- Neighbouring strands of one string carry one edge, run through back and forth. -/
theorem dart_succ {t} {k : ℕ} (h : k + 1 < strands T t)
    (h2 : Quot.mk (PointAbove T) ⟨t, ⟨k, by omega⟩⟩ = Quot.mk _ ⟨t, ⟨k + 1, h⟩⟩) :
    σ.dart ⟨t, ⟨k + 1, h⟩⟩ = (σ.dart ⟨t, ⟨k, by omega⟩⟩).rev := by
  have h1 : shade Y.1 (k + 1) = !shade Y.1 k := by simp [shade, Nat.bodd_succ]
  rw [dart, dart, h2]
  simp only [h1]
  cases shade Y.1 k
  · rfl
  · exact (Dart.rev_rev _).symm

/-- The far-left region carries one vertex. -/
theorem fst_row (t : Fin T.word.length) : (σ.row t.castSucc).1 = (σ.row t.succ).1 :=
  congrArg σ.vertex (Quot.sound ⟨t, rfl, rfl, Or.inl ⟨by simp, rfl⟩⟩)

/-- **A state puts a loop around every disc**, of the colour of the disc. -/
theorem isLoop_disc {t : Fin T.word.length} {p : ℕ} {i : ι} (hg : T.word.get t = Slice.disc p i) :
    G.IsLoop (X i) (vertexAt (σ.row t.succ) p,
      ((σ.row t.succ).2.drop p).take (2 * (X i).2)) := by
  have h1 := pos_le t
  have h2 := strands_succ t
  have h3 := fits t
  rw [hg] at h1 h2 h3
  simp only [Slice.pos, Slice.inp, Slice.out] at h1 h2
  have h5 := σ.vertexAt_row t.succ ⟨p, by omega⟩
  have h6 := σ.vertexAt_row t.succ ⟨p + 2 * (X i).2, by omega⟩
  have h7 : σ.vertex (Quot.mk _ ⟨t.succ, ⟨p + 2 * (X i).2, by omega⟩⟩) =
      σ.vertex (Quot.mk _ ⟨t.succ, ⟨p, by omega⟩⟩) := by
    refine congrArg σ.vertex (Eq.trans (b := Quot.mk _ ⟨t.castSucc, ⟨p, by omega⟩⟩)
      (Quot.sound ⟨t, rfl, rfl, Or.inr ?_⟩).symm (Quot.sound ⟨t, rfl, rfl, Or.inl ?_⟩))
    · rw [hg]
      exact ⟨le_refl p, rfl⟩
    · rw [hg]
      exact ⟨le_refl p, rfl⟩
  refine ⟨(congrArg G.side h5).trans ((σ.side_vertex _).trans h3.2), by simp [row]; omega, ?_⟩
  have h8 := σ.isWalk_row t.succ
  rw [← List.take_append_drop p (σ.row t.succ).2, isWalk_append,
    ← List.take_append_drop (2 * (X i).2) ((σ.row t.succ).2.drop p), isWalk_append] at h8
  rw [h7, ← h5, vertexAt_eq, vertexAt_eq, List.take_add, endV_append] at h6
  dsimp only
  rw [vertexAt_eq]
  exact isPath_iff.2 ⟨h8.2.1, h6⟩

/-- Neighbouring rows of a state can stand below and above the slice between them. -/
theorem isBelow_row (t : Fin T.word.length) :
    IsBelow X (T.word.get t) (σ.row t.castSucc) (σ.row t.succ) := by
  have h1 := pos_le t
  have h2 := strands_succ t
  refine ⟨(σ.row t.succ).2.take (T.word.get t).pos,
    ((σ.row t.castSucc).2.drop (T.word.get t).pos).take (T.word.get t).inp,
    ((σ.row t.succ).2.drop (T.word.get t).pos).take ((T.word.get t).out X),
    (σ.row t.succ).2.drop ((T.word.get t).pos + (T.word.get t).out X), ?_, ?_, ?_, ?_⟩
  · rw [← take_row, ← drop_row, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    exact Prod.ext (σ.fst_row t) rfl
  · rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  · simp [row, -List.get_eq_getElem]; omega
  · cases hg : T.word.get t with
    | min p =>
      rw [hg] at h1 h2
      simp only [Slice.pos, Slice.inp, Slice.out] at h1 h2 ⊢
      refine ⟨rfl, σ.dart ⟨t.succ, ⟨p, by omega⟩⟩, ?_, ?_⟩
      · rw [src_dart, ← vertexAt_row, vertexAt_eq]
        rfl
      · rw [row, take_two_drop_ofFn _ (by omega), σ.dart_succ]
        exact Quot.sound ⟨t, Or.inr ⟨rfl, rfl, Or.inl ⟨hg, rfl⟩⟩⟩
    | max p =>
      rw [hg] at h1 h2
      simp only [Slice.pos, Slice.inp, Slice.out] at h1 h2 ⊢
      refine ⟨rfl, σ.dart ⟨t.castSucc, ⟨p, by omega⟩⟩, ?_, ?_⟩
      · have h3 := σ.take_row t
        rw [hg] at h3
        rw [src_dart, ← vertexAt_row, vertexAt_eq, ← fst_row]
        exact congrArg _ h3
      · rw [row, take_two_drop_ofFn _ (by omega), σ.dart_succ]
        exact Quot.sound ⟨t, Or.inr ⟨rfl, rfl, Or.inr ⟨hg, rfl⟩⟩⟩
    | disc p i =>
      refine ⟨rfl, ?_⟩
      rw [← vertexAt_eq]
      exact σ.isLoop_disc hg

end State

end Checks.GraphStates
