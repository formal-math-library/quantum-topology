import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.FlatResolution
import Canon.Lemmas.Diagram.FlatDots
import Canon.Lemmas.FoamCategories.Sl2.SmoothedConstant
import Canon.Lemmas.Khovanov.MarkedBasis

/-!
# The marked basis of a resolution

The lines of a tangle diagram without ends are lines of the flat word of each state.  So a system
of dots on flat words gives one operator to each arc of the code of the diagram in each state,
which is constant on the circles of the state.  If one vector generates under the dots, these
square to zero and the dimension is two to the number of circles, then the labellings of the
circles form a basis on which the operator of an arc is the marking of its circle.

## Main results

* `CautisKamnitzer.FlatResolution.exists_marked_basis`
-/

namespace CautisKamnitzer.FlatResolution

open Diagram Diagram.Layered Diagram.Sliced FoamCat

/-- The flat word of two sequences of layers. -/
theorem flatWord_append : ∀ (P Q : List TangleLayer) (σ : ℕ → Bool),
    flatWord (P ++ Q) σ = flatWord P (fun n => σ (n + crossings Q)) ++ flatWord Q σ
  | [], _, _ => rfl
  | l :: P, Q, σ => by
    simp only [List.cons_append, flatWord, flatWord_append P Q σ, List.append_assoc]
    simp [crossings, List.countP_append]

/-- A path of layers goes on from the top of each layer. -/
theorem isTanglePath_after : ∀ {P S : List TangleLayer} {l : TangleLayer} {u v : List Bool},
    IsTanglePath u (P ++ l :: S) v → IsTanglePath (l.cod Bool.not PEmpty.elim) S v
  | [], _, _, _, _, h => h.2
  | _ :: _, _, _, _, _, h => isTanglePath_after h.2

/-- The ends of the row of a layer are those of the layer. -/
theorem simpleEnds_layerRow (l : TangleLayer) :
    simpleEnds (layerRow l) true = (l.cod Bool.not PEmpty.elim).length ∧
      simpleEnds (layerRow l) false = (l.dom Bool.not PEmpty.elim).length := by
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  all_goals first
    | (simp [layerRow, elementaryPiece, simpleEnds, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
        Elementary.ends]; done)
    | (simp [layerRow, elementaryPiece, simpleEnds, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
        Elementary.ends]; omega)
    | (cases over <;> simp [layerRow, elementaryPiece, simpleEnds, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, Elementary.ends] <;> omega)

/-- The crossings of rows are those of their layers. -/
theorem sum_countP_layerRow : ∀ S : List TangleLayer,
    ((S.map layerRow).map fun s => s.countP Elementary.isCross).sum = crossings S
  | [] => rfl
  | l :: S => by
    simp only [List.map_cons, List.sum_cons, sum_countP_layerRow S, countP_isCross_layerRow]
    simp only [crossings, List.countP_cons, List.countP_nil]
    omega

/-- The point of the flat word at a point of a line of the diagram, the line `k` having `k`
layers over it. -/
def flatPoint (ls : List TangleLayer) (σ : ℕ → Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  ((flatWord (ls.drop (ls.length - p.1)) σ).length, p.2)

theorem flatPoint_after (P S : List TangleLayer) (l : TangleLayer) (σ : ℕ → Bool) (a : ℕ) :
    flatPoint (P ++ l :: S) σ (S.length, a) = ((flatWord S σ).length, a) := by
  rw [flatPoint, show (P ++ l :: S).length - S.length = (P ++ [l]).length by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega,
    show P ++ l :: S = (P ++ [l]) ++ S by simp, List.drop_left]

theorem flatPoint_before (P S : List TangleLayer) (l : TangleLayer) (σ : ℕ → Bool) (a : ℕ) :
    flatPoint (P ++ l :: S) σ (S.length + 1, a) =
      ((pieceSteps l.1.length (σ (crossings S)) l.2.1).length + (flatWord S σ).length, a) := by
  rw [flatPoint, show (P ++ l :: S).length - (S.length + 1) = P.length by
      simp only [List.length_append, List.length_cons]; omega,
    List.drop_left, flatWord, List.length_append]

variable {D : TangleDiagram [] []} {σ : ℕ → Bool}

/-- Each row of the diagram is that of a layer. -/
theorem exists_layer_of_lt {j : ℕ} (hj : j < D.toSliced.length) :
    ∃ P l S, D.1 = P ++ l :: S ∧ S.length = j ∧ D.toSliced[j]? = some (layerRow l) ∧
      crossingsBefore D.toSliced j [] = crossings S := by
  have hlen : D.toSliced.length = D.1.length := by simp [TangleDiagram.toSliced]
  set i := D.1.length - 1 - j with hi
  have hi' : i < D.1.length := by omega
  refine ⟨D.1.take i, D.1[i], D.1.drop (i + 1), ?_, by simp; omega, ?_, ?_⟩
  · rw [List.getElem_cons_drop, List.take_append_drop]
  all_goals
    have hw : D.toSliced = ((D.1.drop (i + 1)).map layerRow).reverse ++
        (layerRow D.1[i] :: ((D.1.take i).map layerRow).reverse) := by
      have hsplit : D.1 = D.1.take i ++ D.1[i] :: D.1.drop (i + 1) := by
        rw [List.getElem_cons_drop, List.take_append_drop]
      rw [TangleDiagram.toSliced]
      conv_lhs => rw [hsplit]
      simp only [List.map_append, List.map_cons, List.reverse_append, List.reverse_cons,
        List.append_assoc, List.singleton_append]
    have hj' : j = ((D.1.drop (i + 1)).map layerRow).reverse.length := by simp; omega
  · rw [hw, hj', List.getElem?_append_right le_rfl]
    simp
  · rw [crossingsBefore, hw, hj', List.take_left, List.map_reverse, List.sum_reverse,
      sum_countP_layerRow]
    simp

variable {K : Type*} [Ring K] {V : List (Bool × ℕ) → Type*} [∀ w, AddCommGroup (V w)]
  [∀ w, Module K (V w)] {x : ∀ w, ℕ × ℕ → Module.End K (V w)}

/-- Dots at the lines of a diagram are constant along its smoothed pieces. -/
theorem isConstantAlong_dots (hx : FlatWord.IsDotSystem x) (σ : ℕ → Bool) :
    IsConstantAlong D.toSliced σ fun p => x (flatWord D.1 σ) (flatPoint D.1 σ p) := by
  refine isConstantAlong_of_pad fun j hj => ?_
  obtain ⟨P, l, S, hD, rfl, hrow, hcr⟩ := exists_layer_of_lt hj
  have hW : FlatWord.IsPath 0 (flatWord D.1 σ) 0 := isPath_flatWord σ D.2
  have hS : FlatWord.IsPath (l.cod Bool.not PEmpty.elim).length (flatWord S σ) 0 :=
    isPath_flatWord σ (isTanglePath_after (P := P) (v := []) (hD ▸ D.2))
  obtain ⟨B, hB⟩ : ∃ B, flatWord D.1 σ =
      B ++ (pieceSteps l.1.length (σ (crossings S)) l.2.1 ++ flatWord S σ) :=
    ⟨_, by rw [hD, flatWord_append, flatWord]⟩
  refine ⟨l.1.length, l.2.2.length, elementaryPiece l.2.1, by simpa [layerRow, pad] using hrow, ?_⟩
  rw [hcr]
  simp only [linePoint]
  have hpoint : ∀ {A C : List (Bool × ℕ)} {k a : ℕ}, flatWord D.1 σ = A ++ C →
      FlatWord.IsPath k C 0 → a < k → FlatWord.IsPoint (flatWord D.1 σ) (C.length, a) :=
    fun hAC hC ha => hAC ▸ (FlatWord.isPoint_iff hC).2 ha
  obtain ⟨p, f | y | y | ⟨y, z, over⟩, q⟩ := l
  · exact f.elim
  all_goals dsimp only at hB hS ⊢
  · -- a maximum
    simp only [pieceSteps, List.singleton_append] at hB
    have hcod : (Layer.cod Bool.not PEmpty.elim ((p, .inr (.inl y), q) : TangleLayer)).length =
        p.length + q.length := by simp [Layer.cod, Piece.cod]
    have h₁ : ∀ a, flatPoint D.1 σ (S.length + 1, a) = ((flatWord S σ).length + 1, a) := fun a => by
      rw [hD, flatPoint_before]; simp [pieceSteps, Nat.add_comm]
    have h₀ : ∀ a, flatPoint D.1 σ (S.length, a) = ((flatWord S σ).length, a) := fun a => by
      rw [hD, flatPoint_after]
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun ⟨side, loc⟩ hl => ?_⟩
    · simp only [h₀, h₁]
      exact (hx.left hW hB ha).symm
    · simp only [h₀, h₁, elementaryPiece, Elementary.ends, Nat.add_zero]
      have := hx.right (a := p.length + a) hW hB (Nat.le_add_right _ _)
        (hpoint (A := B ++ [(true, p.length)]) (by simpa using hB) hS (by rw [hcod]; omega))
      simp only [if_true] at this
      rw [show p.length + 2 + a = p.length + a + 2 by omega]
      exact this.symm
    · have hp := hx.pair hW hB
      simp only [if_true] at hp
      cases side <;> simp [elementaryPiece, Elementary.ends] at hl
      interval_cases loc <;>
        simp [elementaryPiece, smoothThrough, Elementary.through, h₁, hp]
  · -- a minimum
    simp only [pieceSteps, List.singleton_append] at hB
    have hcod : (Layer.cod Bool.not PEmpty.elim
        ((p, .inr (.inr (.inl y)), q) : TangleLayer)).length = p.length + q.length + 2 := by
      simp [Layer.cod, Piece.cod]; omega
    have hdom : FlatWord.IsPath (p.length + q.length) ((false, p.length) :: flatWord S σ) 0 :=
      ⟨Nat.le_add_right _ _, hcod ▸ hS⟩
    have h₁ : ∀ a, flatPoint D.1 σ (S.length + 1, a) = ((flatWord S σ).length + 1, a) := fun a => by
      rw [hD, flatPoint_before]; simp [pieceSteps, Nat.add_comm]
    have h₀ : ∀ a, flatPoint D.1 σ (S.length, a) = ((flatWord S σ).length, a) := fun a => by
      rw [hD, flatPoint_after]
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun ⟨side, loc⟩ hl => ?_⟩
    · simp only [h₀, h₁]
      exact (hx.left hW hB ha).symm
    · simp only [h₀, h₁, elementaryPiece, Elementary.ends, Nat.add_zero]
      have := hx.right (a := p.length + a) hW hB (Nat.le_add_right _ _)
        (hpoint (A := B) hB hdom (by omega))
      simp only [Bool.false_eq_true, if_false] at this
      rw [show p.length + 2 + a = p.length + a + 2 by omega]
      exact this.symm
    · have hp := hx.pair hW hB
      simp only [Bool.false_eq_true, if_false] at hp
      cases side <;> simp [elementaryPiece, Elementary.ends] at hl
      interval_cases loc <;>
        simp [elementaryPiece, smoothThrough, Elementary.through, h₀, hp]
  · -- a crossing
    have hcod : (Layer.cod Bool.not PEmpty.elim
        ((p, .inr (.inr (.inr (y, z, over))), q) : TangleLayer)).length =
          p.length + q.length + 2 := by
      simp [Layer.cod, Piece.cod]; omega
    have h₀ : ∀ a, flatPoint D.1 σ (S.length, a) = ((flatWord S σ).length, a) := fun a => by
      rw [hD, flatPoint_after]
    by_cases hs : σ (crossings S) = over
    · simp only [pieceSteps, if_pos hs, List.cons_append, List.nil_append] at hB
      have h₁ : ∀ a, flatPoint D.1 σ (S.length + 1, a) = ((flatWord S σ).length + 2, a) :=
        fun a => by rw [hD, flatPoint_before]; simp [pieceSteps, hs, Nat.add_comm]
      have hB' : flatWord D.1 σ =
          (B ++ [(true, p.length)]) ++ (false, p.length) :: flatWord S σ := by simpa using hB
      refine ⟨fun a ha => ?_, fun a ha => ?_, fun ⟨side, loc⟩ hl => ?_⟩
      · simp only [h₀, h₁]
        exact (hx.left hW hB' ha).symm.trans (hx.left hW hB ha).symm
      · have hmid : FlatWord.IsPath (p.length + q.length)
            ((false, p.length) :: flatWord S σ) 0 :=
          ⟨Nat.le_add_right _ _, hcod ▸ hS⟩
        have h' := hpoint (a := p.length + a) hB' hmid (by omega)
        have hlow := hx.right (a := p.length + a) hW hB (Nat.le_add_right _ _) h'
        have hup := hx.right (a := p.length + a) hW hB' (Nat.le_add_right _ _) h'
        simp only [if_true, List.length_cons] at hlow
        simp only [Bool.false_eq_true, if_false] at hup
        have he : ∀ b, (elementaryPiece
            (.inr (.inr (.inr (y, z, over))) : Piece Bool PEmpty.{1})).ends b = 2 := fun b => by
          cases over <;> simp [elementaryPiece, Elementary.ends]
        simp only [h₀, h₁, he]
        rw [show p.length + 2 + a = p.length + a + 2 by omega]
        exact hup.symm.trans hlow.symm
      · have hlow := hx.pair hW hB
        have hup := hx.pair hW hB'
        simp only [if_true, List.length_cons] at hlow
        simp only [Bool.false_eq_true, if_false] at hup
        have hl : loc < 2 := by cases over <;> simpa [elementaryPiece, Elementary.ends] using hl
        rw [hs]
        cases over <;> cases side <;> interval_cases loc <;>
          simp [elementaryPiece, smoothThrough, h₀, h₁, hlow, hup]
    · simp only [pieceSteps, if_neg hs, List.nil_append] at hB
      have h₁ : ∀ a, flatPoint D.1 σ (S.length + 1, a) = ((flatWord S σ).length, a) :=
        fun a => by rw [hD, flatPoint_before]; simp [pieceSteps, hs]
      refine ⟨fun a ha => ?_, fun a ha => ?_, fun ⟨side, loc⟩ hl => ?_⟩
      · simp only [h₀, h₁]
      · simp only [h₀, h₁]
        cases over <;> simp [elementaryPiece, Elementary.ends]
      · have hl : loc < 2 := by cases over <;> simpa [elementaryPiece, Elementary.ends] using hl
        rw [show σ (crossings S) = !over by cases over <;> simpa using hs]
        cases over <;> cases side <;> interval_cases loc <;>
          simp [elementaryPiece, smoothThrough, h₀, h₁]

/-- The suffixes of a flat word begin at lines of the diagram or inside a smoothed crossing. -/
theorem exists_line_of_suffix : ∀ {ls : List TangleLayer} {C : List (Bool × ℕ)},
    C <:+ flatWord ls σ →
    (∃ S, S <:+ ls ∧ C = flatWord S σ) ∨
      ∃ S l i, l :: S <:+ ls ∧ flatWord (l :: S) σ = (true, i) :: C ∧
        C = (false, i) :: flatWord S σ
  | [], C, h => Or.inl ⟨[], List.suffix_rfl, List.eq_nil_of_suffix_nil h⟩
  | l :: ls, C, h => by
    have hrec : C <:+ flatWord ls σ →
        (∃ S, S <:+ l :: ls ∧ C = flatWord S σ) ∨ ∃ S l' i, l' :: S <:+ l :: ls ∧
          flatWord (l' :: S) σ = (true, i) :: C ∧ C = (false, i) :: flatWord S σ := fun hC =>
      (exists_line_of_suffix hC).imp
        (fun ⟨S, h₁, h₂⟩ => ⟨S, h₁.trans (List.suffix_cons l ls), h₂⟩)
        fun ⟨S, l', i, h₁, h₂⟩ => ⟨S, l', i, h₁.trans (List.suffix_cons l ls), h₂⟩
    have whole : C = flatWord (l :: ls) σ →
        (∃ S, S <:+ l :: ls ∧ C = flatWord S σ) ∨ ∃ S l' i, l' :: S <:+ l :: ls ∧
          flatWord (l' :: S) σ = (true, i) :: C ∧ C = (false, i) :: flatWord S σ := fun hC =>
      Or.inl ⟨l :: ls, List.suffix_rfl, hC⟩
    obtain ⟨p, f | y | y | ⟨y, z, over⟩, q⟩ := l
    · exact f.elim
    all_goals simp only [flatWord, pieceSteps] at h whole
    · rcases List.suffix_cons_iff.1 h with h | h
      exacts [whole h, hrec h]
    · rcases List.suffix_cons_iff.1 h with h | h
      exacts [whole h, hrec h]
    · split_ifs at h whole with hs
      · rcases List.suffix_cons_iff.1 h with h | h
        · exact whole h
        rcases List.suffix_cons_iff.1 h with h | h
        · exact Or.inr ⟨ls, _, p.length, List.suffix_rfl,
            by simp [flatWord, pieceSteps, hs, h], h⟩
        · exact hrec h
      · exact hrec h

/-- **Every dot of the flat word of a state is the dot at an end of the diagram.** -/
theorem exists_end_of_dot (hx : FlatWord.IsDotSystem x) {y : Module.End K (V (flatWord D.1 σ))}
    (hy : y ∈ FlatWord.dots x (flatWord D.1 σ)) :
    ∃ g, IsEnd D.toSliced g ∧ y = x _ (flatPoint D.1 σ (linePoint g)) := by
  obtain ⟨⟨t, a⟩, hp, rfl⟩ := hy
  -- a point on a line of the diagram is the lower end of the row over it
  have key : ∀ (S : List TangleLayer) a, S <:+ D.1 →
      FlatWord.IsPoint (flatWord D.1 σ) ((flatWord S σ).length, a) →
      ∃ g, IsEnd D.toSliced g ∧ x (flatWord D.1 σ) ((flatWord S σ).length, a) =
        x _ (flatPoint D.1 σ (linePoint g)) := by
    rintro (_ | ⟨l, S⟩) a ⟨P, hP⟩ hpt
    · obtain ⟨A, C, k, -, hl, hC, ha⟩ := hpt
      obtain rfl := List.eq_nil_of_length_eq_zero hl
      obtain rfl : k = 0 := hC
      exact absurd ha (Nat.not_lt_zero a)
    have hdom : FlatWord.IsPath (l.dom Bool.not PEmpty.elim).length (flatWord (l :: S) σ) 0 :=
      FlatWord.isPath_append.2 ⟨_, isPath_pieceSteps l _,
        isPath_flatWord σ (isTanglePath_after (P := P) (v := []) (hP ▸ D.2))⟩
    have hW : flatWord D.1 σ =
        flatWord P (fun n => σ (n + crossings (l :: S))) ++ flatWord (l :: S) σ := by
      rw [← hP, flatWord_append]
    have hj : S.length < D.toSliced.length := by
      simp [TangleDiagram.toSliced, ← hP]
    obtain ⟨P', l', S', hD', hS', hrow, -⟩ := exists_layer_of_lt hj
    obtain ⟨-, hlS⟩ := List.append_inj' (hP.trans hD') (by simp [hS'])
    obtain ⟨rfl, rfl⟩ := List.cons.inj hlS
    refine ⟨(S.length, false, a), ?_, ?_⟩
    · show a < simpleEnds (layer D.toSliced S.length) false
      rw [layer_eq_of_getElem? hrow, (simpleEnds_layerRow l).2]
      rw [hW] at hpt
      exact (FlatWord.isPoint_iff hdom).1 hpt
    · simp only [linePoint, Bool.false_eq_true, if_false]
      rw [← hP, flatPoint_before, flatWord, List.length_append]
  obtain ⟨A, C, k, hAC, rfl, hC, ha⟩ := hp
  obtain ⟨S, hS, rfl⟩ | ⟨S, l, i, hlS, hW, hC'⟩ :=
    exists_line_of_suffix (σ := σ) (ls := D.1) ⟨A, hAC.symm⟩
  · exact key S a hS ⟨A, _, k, hAC, rfl, hC, ha⟩
  · obtain ⟨P, hP⟩ := hlS
    have he : flatWord D.1 σ =
        flatWord P (fun n => σ (n + crossings (l :: S))) ++ (true, i) :: C := by
      rw [← hP, flatWord_append, hW]
    obtain ⟨a', hp', hxa⟩ := hx.exists_below (isPath_flatWord σ D.2) he (a := a)
      ⟨A, C, k, hAC, rfl, hC, ha⟩ fun h => Bool.noConfusion h
    have hlen : C.length + 1 = (flatWord (l :: S) σ).length := by rw [hW]; rfl
    rw [hlen] at hp' hxa
    rw [hxa]
    exact key _ a' ⟨P, hP⟩ hp'

/-- An end of the diagram is a point of the flat word of every state. -/
theorem isPoint_flatPoint {g : ℕ × Bool × ℕ} (hg : IsEnd D.toSliced g) :
    FlatWord.IsPoint (flatWord D.1 σ) (flatPoint D.1 σ (linePoint g)) := by
  obtain ⟨j, side, a⟩ := g
  obtain ⟨P, l, S, hD, rfl, hrow, -⟩ := exists_layer_of_lt (lt_length_of_lt_simpleEnds hg)
  have ha : a < simpleEnds (layerRow l) side := layer_eq_of_getElem? hrow ▸ hg
  have hS : FlatWord.IsPath (l.cod Bool.not PEmpty.elim).length (flatWord S σ) 0 :=
    isPath_flatWord σ (isTanglePath_after (P := P) (v := []) (hD ▸ D.2))
  cases side
  · simp only [linePoint, Bool.false_eq_true, if_false]
    rw [hD, flatPoint_before, flatWord_append]
    refine ⟨_, flatWord (l :: S) σ, _, rfl, by simp [flatWord],
      FlatWord.isPath_append.2 ⟨_, isPath_pieceSteps l _, hS⟩, ?_⟩
    rwa [(simpleEnds_layerRow l).2] at ha
  · simp only [linePoint, if_true, Nat.add_zero]
    rw [hD, flatPoint_after, show P ++ l :: S = (P ++ [l]) ++ S by simp, flatWord_append]
    refine ⟨_, flatWord S σ, _, rfl, rfl, hS, ?_⟩
    rwa [(simpleEnds_layerRow l).1] at ha

/-- **The marked basis of a resolution.** -/
theorem exists_marked_basis {K : Type*} [Field K] {V : List (Bool × ℕ) → Type*}
    [∀ w, AddCommGroup (V w)] [∀ w, Module K (V w)] {x : ∀ w, ℕ × ℕ → Module.End K (V w)}
    (hx : FlatWord.IsDotSystem x) (st : (toPD D.toSliced).State)
    (pt : (toPD D.toSliced).Edge → ℕ × ℕ)
    (hpt : ∀ e, ∃ g, IsEnd D.toSliced g ∧ IsArcAt D.toSliced g e ∧ pt e = linePoint g)
    {v : V (flatWord D.1 (stateBit st))} (hv : FlatWord.IsCyclicVector (FlatWord.dots x _) v)
    (hsq : ∀ y ∈ FlatWord.dots x (flatWord D.1 (stateBit st)), y * y = 0)
    (hdim : Module.finrank K (V (flatWord D.1 (stateBit st))) =
      2 ^ FlatWord.numCircles (flatWord D.1 (stateBit st))) :
    ∃ b : Module.Basis ((toPD D.toSliced).Circle st → Bool) K (V (flatWord D.1 (stateBit st))),
      b (fun _ => false) = v ∧ KhovanovB.CubeCommutes.ActsByMarking
        ((toPD D.toSliced).circleOf st)
        (fun e => x _ (flatPoint D.1 (stateBit st) (pt e))) b := by
  have hw : IsSliced D.toSliced 0 0 := isSliced_map_layerRow D.2
  have hW : FlatWord.IsPath 0 (flatWord D.1 (stateBit st)) 0 := isPath_flatWord _ D.2
  have hmem : ∀ e, x (flatWord D.1 (stateBit st)) (flatPoint D.1 (stateBit st) (pt e)) ∈
      FlatWord.dots x _ := fun e => by
    obtain ⟨g, hg, -, he⟩ := hpt e
    exact ⟨_, he ▸ isPoint_flatPoint hg, rfl⟩
  refine KhovanovB.CubeCommutes.exists_labelling_basis ((toPD D.toSliced).circleOf_surjective st)
    _ (fun e => hsq _ (hmem e)) (fun e e' => ?_) (fun e e' h => ?_) v (fun S hvS hS => ?_) ?_
  · obtain ⟨g, hg, -, he⟩ := hpt e
    obtain ⟨g', hg', -, he'⟩ := hpt e'
    simp only [he, he']
    exact hx.comm hW (isPoint_flatPoint hg) (isPoint_flatPoint hg')
  · obtain ⟨g, hg, hge, he⟩ := hpt e
    obtain ⟨g', hg', hge', he'⟩ := hpt e'
    simp only [he, he']
    exact hge.eq_of_constant hw rfl (isConstantAlong_dots hx _) hg hg' hge' h
  · refine hv S hvS fun y hy u hu => ?_
    obtain ⟨g, hg, rfl⟩ := exists_end_of_dot hx hy
    obtain ⟨e, he⟩ := exists_isArcAt hw rfl hg
    obtain ⟨g', hg', hge', he'⟩ := hpt e
    rw [he.eq_of_constant hw rfl (isConstantAlong_dots hx _) hg hg' hge' rfl, ← he']
    exact hS e u hu
  · rw [hdim, ← card_circle_eq_numCircles D st]

end CautisKamnitzer.FlatResolution
