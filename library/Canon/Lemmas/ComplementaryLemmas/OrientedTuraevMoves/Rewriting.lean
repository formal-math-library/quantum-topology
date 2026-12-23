/-
Chains of moves between layered diagrams of oriented tangles, given by lists of instructions.
-/
import Canon.Diagram.RegularIsotopy

/-!
# Chains of moves between diagrams of oriented tangles

The diagrams of oriented tangles are the sequences of layers of `Diagram.Layered` whose strands are
labelled by truth values, `true` for an upward strand.  A congruence is an equivalence relation
between them that may be used inside a diagram and that allows two pieces side by side to change
their heights.  Pairs of diagrams that are congruent serve as rules, and a list of instructions says
which rule to apply where.

## Main definitions

* `ComplementaryLemmas.OrientedTuraevMoves.IsCongruence`: the congruences.
* `ComplementaryLemmas.OrientedTuraevMoves.run`: a list of instructions is carried out on a diagram.

## Main results

* `ComplementaryLemmas.OrientedTuraevMoves.IsCongruence.holds_of_run`: two diagrams that arise from one
  diagram by rules are congruent.
-/

namespace ComplementaryLemmas.OrientedTuraevMoves

open Diagram.Layered Diagram.Layered.Piece

/-- The pieces of diagrams of oriented tangles. -/
abbrev OPiece : Type := Piece Bool PEmpty.{1}

local instance decidableEqOPiece : DecidableEq OPiece :=
  fun a b => instDecidableEqSum a b

/-- The layers of diagrams of oriented tangles. -/
abbrev OLayer : Type := Layer Bool PEmpty.{1}

/-- The word of the strands that enter a piece. -/
abbrev source (g : OPiece) : List Bool :=
  g.dom not PEmpty.elim

/-- The word of the strands that leave a piece. -/
abbrev target (g : OPiece) : List Bool :=
  g.cod not PEmpty.elim

/-- The layers `M` form a diagram from the word `u` to the word `v`. -/
abbrev IsDiagram (u : List Bool) (M : List OLayer) (v : List Bool) : Prop :=
  IsPath not PEmpty.elim PEmpty.elim u M v

local instance decidableIsDiagram : ∀ (u : List Bool) (M : List OLayer) (v : List Bool),
    Decidable (IsDiagram u M v)
  | u, [], v => inferInstanceAs (Decidable (u = v))
  | u, l :: M, v => by
    have := decidableIsDiagram (l.cod not PEmpty.elim) M v
    exact inferInstanceAs (Decidable (u = l.dom not PEmpty.elim ∧ _))

theorem isDiagram_append {u v : List Bool} {M N : List OLayer} :
    IsDiagram u (M ++ N) v ↔ ∃ w, IsDiagram u M w ∧ IsDiagram w N v := by
  induction M generalizing u with
  | nil => exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨w, hw, h⟩ => (show u = w from hw) ▸ h⟩
  | cons l M ih =>
    refine ⟨fun h => ?_, fun ⟨w, h, h'⟩ => ⟨h.1, ih.2 ⟨w, h.2, h'⟩⟩⟩
    obtain ⟨w, h1, h2⟩ := ih.1 h.2
    exact ⟨w, ⟨h.1, h1⟩, h2⟩

theorem IsDiagram.whisker {u v : List Bool} {M : List OLayer} (h : IsDiagram u M v)
    (p q : List Bool) : IsDiagram (p ++ u ++ q) (M.map (Layer.whisker p q)) (p ++ v ++ q) := by
  induction M generalizing u with
  | nil => exact congrArg (p ++ · ++ q) h
  | cons l M ih =>
    refine ⟨?_, ?_⟩
    · rw [h.1]
      simp only [Layer.dom, Layer.whisker, List.append_assoc]
    · have := ih h.2
      simpa only [Layer.cod, Layer.whisker, List.append_assoc] using this

theorem map_whisker_nil (M : List OLayer) : M.map (Layer.whisker [] []) = M :=
  (List.map_congr_left fun l _ => by simp [Layer.whisker]).trans (List.map_id M)

/-- A nonempty sequence of layers is a diagram between at most one pair of words. -/
theorem IsDiagram.unique {u v u' v' : List Bool} {M : List OLayer} (hM : M ≠ [])
    (h : IsDiagram u M v) (h' : IsDiagram u' M v') : u = u' ∧ v = v' := by
  induction M generalizing u u' with
  | nil => exact (hM rfl).elim
  | cons l M ih =>
    refine ⟨h.1.trans h'.1.symm, ?_⟩
    rcases M with _ | ⟨l', M⟩
    · exact (show _ = v from h.2).symm.trans h'.2
    · exact (ih (by simp) h.2 h'.2).2

/-- A change of heights: the piece `g` is met before the piece `h`, which stands to the right of it
behind the strands `m`, and then `h` is met before `g`. -/
def heights (g h : OPiece) (m : List Bool) : List OLayer × List OLayer :=
  ([([], g, m ++ source h), (target g ++ m, h, [])],
    [(source g ++ m, h, []), ([], g, m ++ target h)])

/-- A **congruence** between diagrams of oriented tangles: an equivalence relation between the
diagrams with the same ends that may be used for consecutive layers with further strands on both
sides, and that allows every change of heights. -/
structure IsCongruence (E : List Bool → List Bool → List OLayer → List OLayer → Prop) : Prop where
  isDiagram {u v : List Bool} {M N : List OLayer} : E u v M N → IsDiagram u M v
  refl {u v : List Bool} {M : List OLayer} : IsDiagram u M v → E u v M M
  symm {u v : List Bool} {M N : List OLayer} : E u v M N → E u v N M
  trans {u v : List Bool} {M N K : List OLayer} : E u v M N → E u v N K → E u v M K
  inside {a b p q u v : List Bool} {B C M N : List OLayer} : IsDiagram a B (p ++ u ++ q) →
    IsDiagram (p ++ v ++ q) C b → E u v M N →
    E a b (B ++ M.map (Layer.whisker p q) ++ C) (B ++ N.map (Layer.whisker p q) ++ C)
  heights (g h : OPiece) (m : List Bool) :
    E (source g ++ m ++ source h) (target g ++ m ++ target h) (heights g h m).1 (heights g h m).2

/-- The two diagrams of a pair are congruent. -/
def Holds (E : List Bool → List Bool → List OLayer → List OLayer → Prop)
    (r : List OLayer × List OLayer) : Prop :=
  ∃ u v, E u v r.1 r.2

/-- In the diagram `M` the first diagram of the pair `r`, which begins at the layer `i` and stands
between the strands `p` and `q`, is replaced by the second one. -/
def replace (r : List OLayer × List OLayer) (p q : List Bool) (i : ℕ) (M : List OLayer) :
    Option (List OLayer) :=
  if M = M.take i ++ r.1.map (Layer.whisker p q) ++ M.drop (i + r.1.length) then
    some (M.take i ++ r.2.map (Layer.whisker p q) ++ M.drop (i + r.1.length))
  else none

/-- One instruction is carried out on the diagram `M`.  The instruction `(0, i)` changes the heights
of the pieces of the layers `i` and `i + 1` when the first of them stands on the left, `(1, i)` when
it stands on the right, and `(k + 2, i)` applies the rule `k` at the layer `i`. -/
def step (rules : List (List OLayer × List OLayer)) (M : List OLayer) :
    ℕ × ℕ → Option (List OLayer)
  | (0, i) =>
    match M.drop i with
    | (p, g, _) :: (p', h, q) :: _ =>
      replace (heights g h (p'.drop (p.length + (target g).length))) p q i M
    | _ => none
  | (1, i) =>
    match M.drop i with
    | (p', h, q) :: (p, g, _) :: _ =>
      replace (heights g h (p'.drop (p.length + (source g).length))).swap p q i M
    | _ => none
  | (k + 2, i) =>
    match rules[k]?, M.drop i with
    | some ((a, g, b) :: K, N), (p, _, q) :: _ =>
      replace ((a, g, b) :: K, N) (p.take (p.length - a.length)) (q.drop b.length) i M
    | _, _ => none

/-- The instructions are carried out one after the other. -/
def run (rules : List (List OLayer × List OLayer)) :
    List (ℕ × ℕ) → List OLayer → Option (List OLayer)
  | [], M => some M
  | c :: cs, M => (step rules M c).bind (run rules cs)

namespace IsCongruence

variable {E : List Bool → List Bool → List OLayer → List OLayer → Prop} (hE : IsCongruence E)
include hE

/-- Congruent diagrams may be used between further layers. -/
theorem append {a b u v : List Bool} {B C M N : List OLayer} (hB : IsDiagram a B u)
    (hC : IsDiagram v C b) (h : E u v M N) : E a b (B ++ M ++ C) (B ++ N ++ C) := by
  have := hE.inside (p := []) (q := []) (by simpa using hB) (by simpa using hC) h
  simpa only [map_whisker_nil] using this

/-- A diagram passes a layer on its left. -/
theorem pass (l : OLayer) {c d : List Bool} {N : List OLayer} (hN : IsDiagram c N d) :
    E (l.dom not PEmpty.elim ++ c) (l.cod not PEmpty.elim ++ d)
      (l.whisker [] c :: N.map (Layer.whisker (l.cod not PEmpty.elim) []))
      (N.map (Layer.whisker (l.dom not PEmpty.elim) []) ++ [l.whisker [] d]) := by
  induction N generalizing c with
  | nil =>
    obtain rfl : c = d := hN
    exact hE.refl ⟨by simp [Layer.dom, Layer.whisker], by simp [Layer.cod, Layer.whisker, IsPath]⟩
  | cons k N ih =>
    obtain ⟨p, g, q⟩ := l
    obtain ⟨p', h, q'⟩ := k
    obtain ⟨rfl, hN⟩ := hN
    have h1 := hE.inside (a := p ++ source g ++ q ++ (p' ++ source h ++ q')) (B := [])
      (b := p ++ target g ++ q ++ d) (p := p) (q := q')
      (C := N.map (Layer.whisker (p ++ target g ++ q) [])) (by simp [IsPath])
      (by simpa [Layer.cod] using IsDiagram.whisker hN (p ++ target g ++ q) [])
      (hE.heights g h (q ++ p'))
    have h2 := hE.append (B := [(p ++ source g ++ q ++ p', h, q')]) (C := [])
      (a := p ++ source g ++ q ++ (p' ++ source h ++ q'))
      (by simp [IsPath, Layer.dom, Layer.cod]) rfl (ih hN)
    simp only [OrientedTuraevMoves.heights, Layer.whisker, List.map_cons, List.map_nil,
      List.nil_append, List.append_nil, List.append_assoc, List.cons_append, Layer.dom,
      Layer.cod] at h1 h2 ⊢
    exact hE.trans h1 h2

/-- Two diagrams side by side may exchange their heights. -/
theorem exchange {a b c d : List Bool} {M N : List OLayer} (hM : IsDiagram a M b)
    (hN : IsDiagram c N d) :
    E (a ++ c) (b ++ d) (M.map (Layer.whisker [] c) ++ N.map (Layer.whisker b []))
      (N.map (Layer.whisker a []) ++ M.map (Layer.whisker [] d)) := by
  induction M generalizing a with
  | nil =>
    obtain rfl : a = b := hM
    simpa using hE.refl (IsDiagram.whisker hN a [])
  | cons l M ih =>
    obtain ⟨rfl, hM⟩ := hM
    have h1 := hE.append (B := [l.whisker [] c]) (C := []) (a := l.dom not PEmpty.elim ++ c)
      (by simp [IsPath, Layer.dom, Layer.cod, Layer.whisker]) rfl (ih hM)
    have h2 := hE.append (B := []) (C := M.map (Layer.whisker [] d)) rfl
      (IsDiagram.whisker hM [] d) (hE.pass l hN)
    simp only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append] at h1 h2
    exact hE.trans h1 h2

/-- A pair of congruent diagrams may be used inside a diagram. -/
theorem context {M N : List OLayer} (h : Holds E (M, N)) (h0 : M ≠ []) {B C : List OLayer}
    {p q u v : List Bool} (hM : IsDiagram u (B ++ M.map (Layer.whisker p q) ++ C) v) :
    E u v (B ++ M.map (Layer.whisker p q) ++ C) (B ++ N.map (Layer.whisker p q) ++ C) := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨d, hM, hC⟩ := isDiagram_append.1 hM
  obtain ⟨c, hB, hM⟩ := isDiagram_append.1 hM
  obtain ⟨rfl, rfl⟩ := IsDiagram.unique (by simpa using h0) hM ((hE.isDiagram h).whisker p q)
  exact hE.inside hB hC h

theorem replace {r : List OLayer × List OLayer} (hr : Holds E r) (h0 : r.1 ≠ [])
    {p q u v : List Bool} {i : ℕ} {M N : List OLayer} (hM : IsDiagram u M v)
    (h : replace r p q i M = some N) : E u v M N := by
  rw [OrientedTuraevMoves.replace] at h
  split_ifs at h with e
  rw [← Option.some.inj h]
  rw [e] at hM
  have := hE.context hr h0 hM
  rwa [← e] at this

theorem step {rules : List (List OLayer × List OLayer)} (hr : ∀ r ∈ rules, Holds E r)
    {u v : List Bool} {M N : List OLayer} (hM : IsDiagram u M v) {c : ℕ × ℕ}
    (h : step rules M c = some N) : E u v M N := by
  obtain ⟨k, i⟩ := c
  rcases k with _ | _ | k <;> rw [OrientedTuraevMoves.step] at h <;> split at h
  · exact hE.replace ⟨_, _, hE.heights _ _ _⟩ (by simp [OrientedTuraevMoves.heights]) hM h
  · cases h
  · exact hE.replace ⟨_, _, hE.symm (hE.heights _ _ _)⟩ (by simp [OrientedTuraevMoves.heights]) hM h
  · cases h
  · rename_i e _
    exact hE.replace (hr _ (List.mem_of_getElem? e)) (by simp) hM h
  · cases h

theorem run {rules : List (List OLayer × List OLayer)} (hr : ∀ r ∈ rules, Holds E r)
    {u v : List Bool} {cs : List (ℕ × ℕ)} {M N : List OLayer} (hM : IsDiagram u M v)
    (h : run rules cs M = some N) : E u v M N := by
  induction cs generalizing M with
  | nil => exact Option.some.inj h ▸ hE.refl hM
  | cons c cs ih =>
    obtain ⟨K, hK, h⟩ := Option.bind_eq_some_iff.1 h
    have := hE.step hr hM hK
    exact hE.trans this (ih (hE.isDiagram (hE.symm this)) h)

/-- Two diagrams are congruent when rules lead to both of them from one diagram `W`. -/
theorem holds_of_run {rules : List (List OLayer × List OLayer)} (hr : ∀ r ∈ rules, Holds E r)
    (W : List OLayer) (u v : List Bool) (cs cs' : List (ℕ × ℕ)) {M N : List OLayer}
    (h : IsDiagram u W v ∧ OrientedTuraevMoves.run rules cs W = some M ∧
      OrientedTuraevMoves.run rules cs' W = some N) : Holds E (M, N) :=
  ⟨u, v, hE.trans (hE.symm (hE.run hr h.1 h.2.1)) (hE.run hr h.1 h.2.2)⟩

end IsCongruence

end ComplementaryLemmas.OrientedTuraevMoves
