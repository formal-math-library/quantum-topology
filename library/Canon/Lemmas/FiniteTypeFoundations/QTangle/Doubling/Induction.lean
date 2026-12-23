/-
Doubles of the diagrams of marked words of slabs.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Generators
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Moves
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Same

/-!
# Doubles of words of slabs

If every generator of a marked word of slabs has a double, then every diagram of the word with the
marked strands doubled is a double of every diagram of the word that has arcs only.

## Main results

* `FiniteTypeFoundations.isDouble_of_slabWord_eq`
-/

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich StrandChord
open Autonomous.WordCat (Slab Gen IsPath)
open TangleB (RibbonCat)

/-- Every list of marked signs is that of a word. -/
theorem exists_markedSigns_eq (l : List (Bool × Bool)) :
    ∃ w : NonAssocWord (Bool × Bool), markedSigns w = l := by
  induction l with
  | nil => exact ⟨1, rfl⟩
  | cons s l ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨.of (!s.1, s.2) * w, by rw [markedSigns_mul, markedSigns_of, Bool.not_not]; rfl⟩

/-- A path of marked slabs is one without the marks. -/
theorem isPath_plainSlab {W : List (Slab markedSig)} {u v : List (Bool × Bool)}
    (h : IsPath u W v) : IsPath (u.map Prod.fst) (W.map plainSlab) (v.map Prod.fst) := by
  induction W generalizing u with
  | nil => exact congrArg (List.map Prod.fst) h
  | cons s W ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨L, g, R⟩ := s
    refine ⟨?_, ?_⟩
    · rcases g with g | x | x <;> simp [Slab.src, plainSlab, plainGen, Gen.dom]
    · have := ih h
      rcases g with g | x | x <;> simpa [Slab.tgt, plainSlab, plainGen, Gen.cod] using this

/-- The slabs of a doubled generator. -/
theorem isPath_doubleGen (g : Gen markedSig) :
    IsPath (g.dom.flatMap copies) (doubleGen g) (g.cod.flatMap copies) := by
  rcases g with ⟨p, ⟨s, _ | _⟩, t, _ | _⟩ | ⟨s, _ | _⟩ | ⟨s, _ | _⟩ <;>
    simp [doubleGen, doubleBox, IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod, copies]

/-- A path of marked slabs is one with the marked strands doubled. -/
theorem isPath_doubleSlab {W : List (Slab markedSig)} {u v : List (Bool × Bool)}
    (h : IsPath u W v) :
    IsPath (u.flatMap copies) (W.flatMap doubleSlab) (v.flatMap copies) := by
  induction W generalizing u with
  | nil => exact congrArg (List.flatMap copies) h
  | cons s W ih =>
    obtain ⟨rfl, h⟩ := h
    refine IsPath.append (Y := s.tgt.flatMap copies) ?_ (ih h)
    have := ((isPath_doubleGen s.gen).addRight (s.right.flatMap copies)).addLeft
      (s.left.flatMap copies)
    simpa [Slab.src, Slab.tgt, doubleSlab, Function.comp_def] using this

variable {X Y Z : Type}

/-- The parts of a stack without circles have no circles. -/
theorem QTangleDecomposition.IsLinkedStack.closed_eq_false {D : QTangleDecomposition X}
    {A : QTangleDecomposition Y} {B : QTangleDecomposition Z} {c : X → List (Y ⊕ Z)}
    (h : D.IsLinkedStack A B c) (hD : ∀ x, D.closed x = false) :
    (∀ y, A.closed y = false) ∧ ∀ z, B.closed z = false := by
  have key : ∀ u, Sum.elim A.closed B.closed u = false := fun u => by
    obtain ⟨x, hx⟩ := h.joining.toIsCutting.cover u
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rcases i with _ | i
    · have := (h.linkage.arc x (hD x)).1
      rw [List.head_eq_getElem] at this
      generalize (c x)[0] = u at this
      rcases u with y | z
      · exact this.1
      · exact this.1
    · exact (List.isChain_iff_getElem.mp (h.linkage.chain x) i hi).interval.2
  exact ⟨fun y => key (.inl y), fun z => key (.inr z)⟩

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {R : Type*}
  [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

omit [Fintype X] [DecidableEq X] in
/-- A diagram with an empty word of slabs only moves brackets. -/
theorem QTangleDecomposition.isMove_of_slabWord_eq_nil {D : QTangleDecomposition X}
    (h : D.slabWord = []) : ∀ l ∈ D.levels, IsMove l := by
  intro l hl
  by_contra hno
  obtain ⟨s, hs⟩ := exists_levelSlab_eq_some hno
  rw [QTangleDecomposition.slabWord, List.flatten_eq_nil_iff] at h
  have := h (levelSlab l).toList (List.mem_reverse.2 (List.mem_map.2 ⟨l, hl, rfl⟩))
  simp [hs] at this

/-- Vertical strands have doubles, whatever the brackets. -/
theorem exists_isDouble_nil (h : IsAssociator R Φ) {t b : NonAssocWord (Bool × Bool)}
    (hs : markedSigns t = markedSigns b) :
    ∃ (m n : ℕ) (D : QTangleDecomposition (Fin m)) (D' : QTangleDecomposition (Fin n)),
      D.slabWord = [] ∧ D'.slabWord = [] ∧ D.IsDouble Φ (turnUnit h) t b D' := by
  obtain ⟨m, D, hw, ht, hb⟩ := exists_slabWord_eq (t := plainWord t) (b := plainWord b) (W := [])
    (by rw [boundarySigns_plainWord, boundarySigns_plainWord, hs]; rfl)
  obtain ⟨n, D', hw', ht', hb'⟩ :=
    exists_slabWord_eq (t := doubleWord t) (b := doubleWord b) (W := [])
      (by rw [boundarySigns_doubleWord, boundarySigns_doubleWord, hs]; rfl)
  exact ⟨m, n, D, D', hw, hw', QTangleDecomposition.isDouble_of_moves h _ hs
    (QTangleDecomposition.isMove_of_slabWord_eq_nil hw)
    (QTangleDecomposition.isMove_of_slabWord_eq_nil hw') ht hb ht' hb'⟩

/-- A diagram with the value of one without circles has no circles. -/
theorem QTangleDecomposition.SameValue.closed_eq_false {D : QTangleDecomposition X}
    {D' : QTangleDecomposition Y} (h : D.SameValue Φ D') (hD' : ∀ y, D'.closed y = false) (x : X) :
    D.closed x = false := by
  obtain ⟨π, hπ, -⟩ := h.exists_matching
  rw [← π.apply_symm_apply x, hπ.closed, hD']

/-- Doubles of the parts of a word give doubles of the word. -/
theorem QTangleDecomposition.IsDouble.stack_slabWord {Y₁ Y₂ Z₁ Z₂ : Type} [Fintype Y₁]
    [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype Z₁] [DecidableEq Z₁] [Fintype Z₂]
    [DecidableEq Z₂] (h : IsAssociator R Φ) {t m b : NonAssocWord (Bool × Bool)}
    {A : QTangleDecomposition Y₁} {A' : QTangleDecomposition Y₂} {B : QTangleDecomposition Z₁}
    {B' : QTangleDecomposition Z₂} (hA : A.IsDouble Φ (turnUnit h) t m A')
    (hB : B.IsDouble Φ (turnUnit h) m b B') {D : QTangleDecomposition X}
    {D' : QTangleDecomposition Y} (hD : ∀ x, D.closed x = false)
    (hw : D.slabWord = B.slabWord ++ A.slabWord) (hw' : D'.slabWord = B'.slabWord ++ A'.slabWord)
    (ht : D.top = plainWord t) (hb : D.bottom = plainWord b) (ht' : D'.top = doubleWord t)
    (hb' : D'.bottom = doubleWord b) : D.IsDouble Φ (turnUnit h) t b D' := by
  obtain ⟨_, E, c, hE, hEw, hEt, hEb⟩ := exists_stack A B (hA.bottom.trans hB.top.symm)
  obtain ⟨_, E', c', hE', hEw', hEt', hEb'⟩ := exists_stack A' B' (hA.bottom'.trans hB.top'.symm)
  have s : SameValue Φ E D := sameValue_of_slabWord_eq h _ _ _ E D rfl (hEw.trans hw.symm)
    (hEt.trans (hA.top.trans ht.symm)) (hEb.trans (hB.bottom.trans hb.symm))
  have s' : SameValue Φ E' D' := sameValue_of_slabWord_eq h _ _ _ E' D' rfl (hEw'.trans hw'.symm)
    (hEt'.trans (hA.top'.trans ht'.symm)) (hEb'.trans (hB.bottom'.trans hb'.symm))
  exact (IsDouble.stack (pullU_turnUnit h) hE hE' (s.closed_eq_false hD) hA hB).congr
    (pullU_turnUnit h) s s'

/-- The parts of a diagram without circles have no circles, whatever the brackets between them. -/
theorem QTangleDecomposition.closed_eq_false_of_slabWord_eq (h : IsAssociator R Φ)
    {D : QTangleDecomposition X} (hD : ∀ x, D.closed x = false) {Y Z : Type} [Fintype Y]
    [DecidableEq Y] [Fintype Z] [DecidableEq Z] {A : QTangleDecomposition Y}
    {B : QTangleDecomposition Z} (hw : D.slabWord = B.slabWord ++ A.slabWord)
    (ht : A.top = D.top) (hm : A.bottom = B.top) (hb : B.bottom = D.bottom) :
    (∀ y, A.closed y = false) ∧ ∀ z, B.closed z = false := by
  obtain ⟨_, E, c, hE, hEw, hEt, hEb⟩ := exists_stack A B hm
  have s : SameValue Φ E D := sameValue_of_slabWord_eq h _ _ _ E D rfl (hEw.trans hw.symm)
    (hEt.trans ht) (hEb.trans hb)
  exact hE.closed_eq_false (s.closed_eq_false hD)

/-- All diagrams of the word `W` with the marked strands doubled are doubles of the diagrams of the
word without the marks, as long as these have arcs only. -/
def WordDoubles (h : IsAssociator R Φ) (W : List (Slab markedSig)) : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (t b : NonAssocWord (Bool × Bool)) (_ : IsPath (markedSigns b) W (markedSigns t))
    (D : QTangleDecomposition X) (D' : QTangleDecomposition Y), (∀ x, D.closed x = false) →
      D.slabWord = W.map plainSlab → D'.slabWord = W.flatMap doubleSlab → D.top = plainWord t →
        D.bottom = plainWord b → D'.top = doubleWord t → D'.bottom = doubleWord b →
          D.IsDouble Φ (turnUnit h) t b D'

theorem wordDoubles_nil (h : IsAssociator R Φ) : WordDoubles h [] :=
  fun _ _ _ _ _ _ _ _ hp _ _ _ hw hw' ht hb ht' hb' =>
    QTangleDecomposition.isDouble_of_moves h _ (Eq.symm hp)
      (QTangleDecomposition.isMove_of_slabWord_eq_nil hw)
      (QTangleDecomposition.isMove_of_slabWord_eq_nil hw') ht hb ht' hb'

theorem WordDoubles.append {h : IsAssociator R Φ} {W₁ W₂ : List (Slab markedSig)}
    (h₁ : WordDoubles h W₁) (h₂ : WordDoubles h W₂) : WordDoubles h (W₁ ++ W₂) := by
  intro X Y _ _ _ _ t b hp D D' hD hw hw' ht hb ht' hb'
  obtain ⟨M, hp₁, hp₂⟩ := Autonomous.WordCat.isPath_append_iff.1 hp
  obtain ⟨m, rfl⟩ := exists_markedSigns_eq M
  rw [List.map_append] at hw
  rw [List.flatMap_append] at hw'
  have e := boundarySigns_plainWord
  have e' := boundarySigns_doubleWord
  obtain ⟨_, A, hA, hAt, hAb⟩ := exists_slabWord_eq (t := plainWord t) (b := plainWord m)
    (by rw [e, e]; exact isPath_plainSlab hp₂)
  obtain ⟨_, B, hB, hBt, hBb⟩ := exists_slabWord_eq (t := plainWord m) (b := plainWord b)
    (by rw [e, e]; exact isPath_plainSlab hp₁)
  obtain ⟨_, A', hA', hAt', hAb'⟩ := exists_slabWord_eq (t := doubleWord t) (b := doubleWord m)
    (by rw [e', e']; exact isPath_doubleSlab hp₂)
  obtain ⟨_, B', hB', hBt', hBb'⟩ := exists_slabWord_eq (t := doubleWord m) (b := doubleWord b)
    (by rw [e', e']; exact isPath_doubleSlab hp₁)
  obtain ⟨cA, cB⟩ := QTangleDecomposition.closed_eq_false_of_slabWord_eq h hD
    (by rw [hw, hA, hB]) (hAt.trans ht.symm) (hAb.trans hBt.symm) (hBb.trans hb.symm)
  have dA := h₂ _ _ t m hp₂ A A' cA hA hA' hAt hAb hAt' hAb'
  have dB := h₁ _ _ m b hp₁ B B' cB hB hB' hBt hBb hBt' hBb'
  exact dA.stack_slabWord h dB hD (by rw [hw, hA, hB]) (by rw [hw', hA', hB']) ht hb ht' hb'

/-- A generator with a double, between passive strands. -/
theorem wordDoubles_singleton (h : IsAssociator R Φ) {s : Slab markedSig}
    (hs : HasDouble h s.gen) : WordDoubles h [s] := by
  intro X Y _ _ _ _ t b hp D D' hD hw hw' ht hb ht' hb'
  obtain ⟨t₀, b₀, i, j, D₀, D₀', et₀, eb₀, hw₀, hw₀', hd⟩ := hs
  obtain ⟨l, hl⟩ := exists_markedSigns_eq s.left
  obtain ⟨r, hr⟩ := exists_markedSigns_eq s.right
  obtain ⟨_, _, Q, Q', hQ, hQ', dQ⟩ := exists_isDouble_nil h (t := l) (b := l) rfl
  obtain ⟨_, _, P, P', hP, hP', dP⟩ := exists_isDouble_nil h (t := r) (b := r) rfl
  obtain ⟨M, hM⟩ := QTangleDecomposition.exists_isBeside D₀ P
  obtain ⟨M', hM'⟩ := QTangleDecomposition.exists_isBeside D₀' P'
  obtain ⟨N, hN⟩ := QTangleDecomposition.exists_isBeside Q M
  obtain ⟨N', hN'⟩ := QTangleDecomposition.exists_isBeside Q' M'
  have dN := dQ.beside (pullU_turnUnit h) hN hN' (hd.beside (pullU_turnUnit h) hM hM' dP)
  have hNw : N.slabWord = [plainSlab s] := by
    rw [hN.slabWord_eq, hM.slabWord_eq, hQ, hP, hw₀, dQ.bottom, dP.top, boundarySigns_plainWord,
      boundarySigns_plainWord, hl, hr]
    simp [plainSlab, Slab.addLeft, Slab.addRight]
  have hNw' : N'.slabWord = doubleSlab s := by
    rw [hN'.slabWord_eq, hM'.slabWord_eq, hQ', hP', hw₀', dQ.bottom', dP.top',
      boundarySigns_doubleWord, boundarySigns_doubleWord, hl, hr]
    simp [doubleSlab]
  have et : markedSigns t = markedSigns (l * (t₀ * r)) := by
    rw [markedSigns_mul, markedSigns_mul, hl, hr, et₀]
    exact hp.2.symm
  have eb : markedSigns (l * (b₀ * r)) = markedSigns b := by
    rw [markedSigns_mul, markedSigns_mul, hl, hr, eb₀]
    exact hp.1.symm
  obtain ⟨_, _, E, E', hE, hE', dE⟩ := exists_isDouble_nil h et
  obtain ⟨_, _, B, B', hB, hB', dB⟩ := exists_isDouble_nil h eb
  obtain ⟨_, F, hF, hFt, hFb⟩ := exists_slabWord_eq (t := plainWord (l * (t₀ * r)))
    (b := plainWord b) (by
      rw [boundarySigns_plainWord, boundarySigns_plainWord, ← et]; exact isPath_plainSlab hp)
  obtain ⟨_, F', hF', hFt', hFb'⟩ := exists_slabWord_eq (t := doubleWord (l * (t₀ * r)))
    (b := doubleWord b) (by
      rw [boundarySigns_doubleWord, boundarySigns_doubleWord, ← et]; exact isPath_doubleSlab hp)
  obtain ⟨-, cF⟩ := QTangleDecomposition.closed_eq_false_of_slabWord_eq h hD (A := E) (B := F)
    (by rw [hw, hE, hF, List.append_nil]) (dE.top.trans ht.symm) (dE.bottom.trans hFt.symm)
    (hFb.trans hb.symm)
  have dF := dN.stack_slabWord h dB cF (by rw [hF, hB, hNw]; rfl)
    (by rw [hF', hB', hNw']; simp) hFt hFb hFt' hFb'
  exact dE.stack_slabWord h dF hD (by rw [hw, hE, hF, List.append_nil])
    (by rw [hw', hE', hF', List.append_nil]) ht hb ht' hb'

/-- **Every diagram of a marked word with the marked strands doubled is a double** of every diagram
of the word without the marks that has arcs only. -/
theorem isDouble_of_slabWord_eq (h : IsAssociator R Φ) {W : List (Slab markedSig)}
    (hW : ∀ s ∈ W, HasDouble h s.gen) {t b : NonAssocWord (Bool × Bool)}
    (hp : IsPath (markedSigns b) W (markedSigns t)) {D : QTangleDecomposition X}
    {D' : QTangleDecomposition Y} (hD : ∀ x, D.closed x = false) (hw : D.slabWord = W.map plainSlab)
    (hw' : D'.slabWord = W.flatMap doubleSlab) (ht : D.top = plainWord t)
    (hb : D.bottom = plainWord b) (ht' : D'.top = doubleWord t) (hb' : D'.bottom = doubleWord b) :
    D.IsDouble Φ (turnUnit h) t b D' := by
  have key : WordDoubles h W := by
    clear hp hw hw'
    induction W with
    | nil => exact wordDoubles_nil h
    | cons s W ih =>
      exact (wordDoubles_singleton h (hW s List.mem_cons_self)).append
        (ih fun s hs => hW s (List.mem_cons_of_mem _ hs))
  exact key X Y t b hp D D' hD hw hw' ht hb ht' hb'

end FiniteTypeFoundations

end
