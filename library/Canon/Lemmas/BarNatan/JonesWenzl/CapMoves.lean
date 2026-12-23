/-
A cap or a cup passing one crossing (the kink) and two crossings (the pair move).
-/
import Canon.Lemmas.BarNatan.JonesWenzl.CapZigzag
import Canon.Lemmas.BarNatan.JonesWenzl.SignedCrossing

/-!
# The kink and the pair move

For a crossing of either kind in any shape whose differentials step by one:

* a cap at `i` on the crossing at `i` is homotopy equivalent to the cap, in the degree of the
  generator with the shift `s + 2` when the crossing is identity to generator, and `s - 1` when it
  is generator to identity (`BarNatan.nonempty_homotopyEquiv_kink_cap`);
* a cap at `i` on the crossings at `j` and `i`, `|i - j| = 1`, is homotopy equivalent to the cap
  at `j` in the sum of the two degrees with the shift `2 * s + 1`
  (`BarNatan.nonempty_homotopyEquiv_pairMove_cap`);
* the same for a cup below (`BarNatan.nonempty_homotopyEquiv_pairMove_cup`).
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)
open ShiftedDotted (IsSaddleHom isSaddleHom_crossingEdge)

variable {R : Type} [CommRing R] {n i j a b c : ℕ} {sh : ComplexShape ℤ}

variable (R) in
/-- The cap at `i`, `i + 1` shifted by `s`. -/
def capObj (i : ℕ) (h : i + 1 < n) (s : ℤ) : ShiftedDotted R (n + (n - 2)) :=
  ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i h)) s

variable (R) in
/-- The cup at `i`, `i + 1` shifted by `s`. -/
def cupObj (i : ℕ) (h : i + 1 < n) (s : ℤ) : ShiftedDotted R (n - 2 + n) :=
  ShiftedDotted.of R (Smoothing.ofDiagram (cupDiagram n i h)) s

/-- The cup at `i` below the generator at `i` closes one circle and leaves the cup. -/
theorem cupDiagram_comp_cupCap (hi : i + 1 < n) :
    (cupDiagram n i hi).comp (Diagram.cupCap i hi) = cupDiagram n i hi ∧
      (cupDiagram n i hi).loops (Diagram.cupCap i hi) = 1 := by
  rw [cupDiagram, ← Diagram.flip_cupCap i hi, ← Diagram.flip_comp, Diagram.loops_flip,
    (cupCap_comp_capDiagram hi).1, (cupCap_comp_capDiagram hi).2]
  exact ⟨rfl, rfl⟩

/-- The cup at `i` below the generator at a neighbouring place `j` is the cup at `j`. -/
theorem cupDiagram_comp_cupCap_of_adjacent (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : j + 1 = i ∨ i + 1 = j) :
    (cupDiagram n i hi).comp (Diagram.cupCap j hj) = cupDiagram n j hj ∧
      (cupDiagram n i hi).loops (Diagram.cupCap j hj) = 0 := by
  rw [cupDiagram, cupDiagram, ← Diagram.flip_cupCap j hj, ← Diagram.flip_comp, Diagram.loops_flip,
    (cupCap_comp_capDiagram_of_adjacent hi hj hij).1,
    (cupCap_comp_capDiagram_of_adjacent hi hj hij).2]
  exact ⟨rfl, rfl⟩

/-- The diagram and circles of a stack of two pairings, from those of their diagrams. -/
theorem stackObj_of_diagrams {X : ShiftedDotted R (b + c)} {Y : ShiftedDotted R (a + b)}
    {D : Diagram b c} {E : Diagram a b} {P : Diagram a c} {l : ℕ}
    (hX : X.smoothing.toDiagram = D ∧ X.smoothing.loopCount = 0)
    (hY : Y.smoothing.toDiagram = E ∧ Y.smoothing.loopCount = 0)
    (h : E.comp D = P ∧ E.loops D = l) :
    (stackObj X Y).smoothing.toDiagram = P ∧ (stackObj X Y).smoothing.loopCount = l := by
  rw [toDiagram_stackObj, loopCount_stackObj, hX.1, hX.2, hY.1, hY.2, h.1, h.2, zero_add,
    zero_add]
  exact ⟨rfl, rfl⟩

/-- The diagram and circles of a cap. -/
theorem capObj_diagram (h : i + 1 < n) (s : ℤ) :
    (capObj R i h s).smoothing.toDiagram = capDiagram n i h ∧
      (capObj R i h s).smoothing.loopCount = 0 :=
  ⟨Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _⟩

/-- The diagram and circles of a cup. -/
theorem cupObj_diagram (h : i + 1 < n) (s : ℤ) :
    (cupObj R i h s).smoothing.toDiagram = cupDiagram n i h ∧
      (cupObj R i h s).smoothing.loopCount = 0 :=
  ⟨Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _⟩

/-- The diagram and circles of a smoothed crossing. -/
theorem crossingObj_diagram (h : i + 1 < n) (o b : Bool) (s : ℤ) :
    (crossingObj R i h o b s).smoothing.toDiagram = crossingDiagram i h o b ∧
      (crossingObj R i h o b s).smoothing.loopCount = 0 :=
  ⟨toDiagram_crossingObj i h o b s, loopCount_crossingObj i h o b s⟩

/-- An equivalence with a one-term complex leads to every shifted smoothing with the same diagram
and shift. -/
theorem nonempty_homotopyEquiv_single_of_diagram
    {K : HomologicalComplex (Mat_ (ShiftedDotted R (a + c))) sh} {K' : HomologicalComplex
      (Mat_ (ShiftedDotted R (a + c))) sh} {X Y : ShiftedDotted R (a + c)} {p : ℤ} {D : Diagram a c}
    (e : K ≅ K') (E : HomotopyEquiv K' ((HomologicalComplex.single _ sh p).obj
      ((Mat_.embedding _).obj X)))
    (hX : X.smoothing.toDiagram = D ∧ X.smoothing.loopCount = 0)
    (hY : Y.smoothing.toDiagram = D ∧ Y.smoothing.loopCount = 0) (hs : X.shift = Y.shift) :
    Nonempty (HomotopyEquiv K ((HomologicalComplex.single _ sh p).obj
      ((Mat_.embedding _).obj Y))) :=
  ⟨(HomotopyEquiv.ofIso e).trans (E.trans (HomotopyEquiv.ofIso
    ((HomologicalComplex.single _ sh p).mapIso ((Mat_.embedding _).mapIso
      (ShiftedDotted.isoOfDiagram X Y (hX.1.trans hY.1.symm) (hX.2.trans hY.2.symm) hs)))))⟩

/-- Two degrees related by a shape that steps by one differ. -/
theorem StepsByOne.ne_of_rel (hc : StepsByOne sh) {p q : ℤ} (h : sh.Rel p q) : p ≠ q := by
  obtain ⟨e, ho, he⟩ := hc.exists_step
  have := he p q h
  have e0 : e ≠ 0 := fun h => Int.not_odd_zero (h ▸ ho)
  omega

section Moves

variable (hc : StepsByOne sh) (o : Bool) (s : ℤ) {p q : ℤ} (hpq : sh.Rel p q)

include hc in
/-- **The kink under a cap.** -/
theorem nonempty_homotopyEquiv_kink_cap (h : i + 1 < n) :
    Nonempty (HomotopyEquiv
      (((stackTop n (capObj R i h 0)).mapMat_.mapHomologicalComplex sh).obj
        (signedCrossing R i h o s hpq))
      ((HomologicalComplex.single _ sh (bif o then p else q)).obj
        ((Mat_.embedding _).obj (capObj R i h (bif o then s - 1 else s + 2))))) := by
  have hd := fun b l => stackObj_of_diagrams (P := capDiagram n i h) (l := l)
    (capObj_diagram (R := R) h 0) (crossingObj_diagram (R := R) h o b (bif b then s + 1 else s))
  have eG := mapTwoTermIso (stackTop n (capObj R i h 0)) (crossingEdge R i h o s) hpq
    (hc.ne_of_rel hpq)
  cases o
  · have hX := hd false 0 ⟨Diagram.id_comp _, Diagram.loops_id_left _⟩
    have hZ := hd true 1 (cupCap_comp_capDiagram h)
    obtain ⟨W, hW⟩ := exists_twoSummands_inl
      ((stackTop n (capObj R i h 0)).map (crossingEdge R i h false s))
      ((isSaddleHom_crossingEdge i h false s).stackRight (capObj R i h 0) (capObj_diagram h 0).2
        (Or.inl hX.2))
      _ hX hZ (by simp [stackTop, shift_stackObj, shift_crossingObj, capObj,
        ShiftedDotted.shift_of])
    obtain ⟨E⟩ := nonempty_homotopyEquiv_twoTerm_inl hc _ hpq W hW
    exact nonempty_homotopyEquiv_single_of_diagram eG E hX (capObj_diagram h _)
      (by simp [stackTop, shift_stackObj, shift_crossingObj, capObj,
        ShiftedDotted.shift_of]; ring)
  · have hX := hd true 0 ⟨Diagram.id_comp _, Diagram.loops_id_left _⟩
    have hZ := hd false 1 (cupCap_comp_capDiagram h)
    obtain ⟨W, hW⟩ := exists_twoSummands_snd
      ((stackTop n (capObj R i h 0)).map (crossingEdge R i h true s))
      ((isSaddleHom_crossingEdge i h true s).stackRight (capObj R i h 0) (capObj_diagram h 0).2
        (Or.inr hX.2))
      _ hX hZ (by simp [stackTop, shift_stackObj, shift_crossingObj, capObj,
        ShiftedDotted.shift_of])
    obtain ⟨E⟩ := nonempty_homotopyEquiv_twoTerm_snd hc _ hpq W hW
    exact nonempty_homotopyEquiv_single_of_diagram eG E hX (capObj_diagram h _)
      (by simp [stackTop, shift_stackObj, shift_crossingObj, capObj,
        ShiftedDotted.shift_of])

/-- **The pair move under a cap.** -/
theorem nonempty_homotopyEquiv_pairMove_cap (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : j + 1 = i ∨ i + 1 = j)
    (hX : boundedAbove (((stackTop n (capObj R i hi 0)).mapMat_.mapHomologicalComplex sh).obj
      (signedCrossing R j hj o s hpq)))
    (hY : boundedAbove (signedCrossing R i hi o s hpq)) :
    Nonempty (HomotopyEquiv
      (stackComplex hc (((stackTop n (capObj R i hi 0)).mapMat_.mapHomologicalComplex sh).obj
        (signedCrossing R j hj o s hpq)) (signedCrossing R i hi o s hpq) hX hY)
      ((HomologicalComplex.single _ sh (p + q)).obj
        ((Mat_.embedding _).obj (capObj R j hj (2 * s + 1))))) := by
  set f := (stackTop n (capObj R i hi 0)).map (crossingEdge R j hj o s)
  set g := crossingEdge R i hi o s
  have hf := boundedAbove_twoTermOf f hpq
  let eM : stackComplex hc (((stackTop n (capObj R i hi 0)).mapMat_.mapHomologicalComplex sh).obj
      (signedCrossing R j hj o s hpq)) (signedCrossing R i hi o s hpq) hX hY ≅
      stackComplex hc (twoTermOf f hpq) (twoTermOf g hpq) hf hY :=
    boundedAboveMapIso (boundedAbove_stackFamily hX hY) (boundedAbove_stackFamily hf hY)
      isSlotAdditive_stackOp hc fun l => match l with
        | ⟨0, _⟩ => mapTwoTermIso _ _ hpq (hc.ne_of_rel hpq)
        | ⟨1, _⟩ => Iso.refl _
  -- the corners of the upper factor
  have htop := fun b (P : Diagram n (n - 2)) => stackObj_of_diagrams (P := P) (l := 0)
    (capObj_diagram (R := R) hi 0) (crossingObj_diagram (R := R) hj o b (bif b then s + 1 else s))
  have hlow := fun b => crossingObj_diagram (R := R) hi o b (bif b then s + 1 else s)
  have hedge := isSaddleHom_crossingEdge (R := R) j hj o s
  cases o
  · have hA₀ := htop false _ ⟨Diagram.id_comp _, Diagram.loops_id_left _⟩
    have hB₀ := htop true _ (cupCap_comp_capDiagram_of_adjacent hi hj hij)
    have h00 := stackObj_of_diagrams hA₀ (hlow false) ⟨Diagram.id_comp _, Diagram.loops_id_left _⟩
    have h01 := stackObj_of_diagrams hA₀ (hlow true) (cupCap_comp_capDiagram hi)
    have h11 := stackObj_of_diagrams hB₀ (hlow true)
      (cupCap_comp_capDiagram_of_adjacent hj hi hij.symm)
    have h10 := stackObj_of_diagrams hB₀ (hlow false) ⟨Diagram.id_comp _, Diagram.loops_id_left _⟩
    have hfs : IsSaddleHom f := hedge.stackRight _ (capObj_diagram hi 0).2 (Or.inl hA₀.2)
    obtain ⟨_, W, φ, hW, hφ⟩ := exists_twoSummands_of_saddles _ _
      ((isSaddleHom_crossingEdge i hi false s).stackRight _ hA₀.2 (Or.inl h00.2))
      (hfs.stackLeft _ (hlow true).2 (Or.inr h11.2)) _ h00 h01 h11
      (by simp [shift_stackObj, shift_crossingObj, capObj, ShiftedDotted.shift_of]; ring)
      (by simp [stackTop, shift_stackObj, shift_crossingObj, capObj, ShiftedDotted.shift_of]; ring)
    obtain ⟨E⟩ := nonempty_homotopyEquiv_square_lower hc f g hpq hpq hf hY W hW φ hφ
    exact nonempty_homotopyEquiv_single_of_diagram eM E h10 (capObj_diagram hj _)
      (by simp [stackTop, shift_stackObj, shift_crossingObj, capObj, ShiftedDotted.shift_of]; ring)
  · have hA₀ := htop false _ (cupCap_comp_capDiagram_of_adjacent hi hj hij)
    have hB₀ := htop true _ ⟨Diagram.id_comp _, Diagram.loops_id_left _⟩
    have h00 := stackObj_of_diagrams hA₀ (hlow false)
      (cupCap_comp_capDiagram_of_adjacent hj hi hij.symm)
    have h10 := stackObj_of_diagrams hB₀ (hlow false) (cupCap_comp_capDiagram hi)
    have h11 := stackObj_of_diagrams hB₀ (hlow true) ⟨Diagram.id_comp _, Diagram.loops_id_left _⟩
    have h01 := stackObj_of_diagrams hA₀ (hlow true) ⟨Diagram.id_comp _, Diagram.loops_id_left _⟩
    have hfs : IsSaddleHom f := hedge.stackRight _ (capObj_diagram hi 0).2 (Or.inl hA₀.2)
    obtain ⟨_, W, φ, hW, hφ⟩ := exists_twoSummands_of_saddles _ _
      (hfs.stackLeft _ (hlow false).2 (Or.inl h00.2))
      ((isSaddleHom_crossingEdge i hi true s).stackRight _ hB₀.2 (Or.inr h11.2)) _ h00 h10 h11
      (by simp [stackTop, shift_stackObj, shift_crossingObj, capObj, ShiftedDotted.shift_of]; ring)
      (by simp [stackTop, shift_stackObj, shift_crossingObj, capObj, ShiftedDotted.shift_of]; ring)
    obtain ⟨E⟩ := nonempty_homotopyEquiv_square_upper hc f g hpq hpq hf hY W hW φ hφ
    exact nonempty_homotopyEquiv_single_of_diagram eM E h01 (capObj_diagram hj _)
      (by simp [stackTop, shift_stackObj, shift_crossingObj, capObj, ShiftedDotted.shift_of]; ring)

/-- **The pair move above a cup.** -/
theorem nonempty_homotopyEquiv_pairMove_cup (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : j + 1 = i ∨ i + 1 = j) (hX : boundedAbove (signedCrossing R i hi o s hpq))
    (hY : boundedAbove (((stackBot n (cupObj R i hi 0)).mapMat_.mapHomologicalComplex sh).obj
      (signedCrossing R j hj o s hpq))) :
    Nonempty (HomotopyEquiv
      (stackComplex hc (signedCrossing R i hi o s hpq)
        (((stackBot n (cupObj R i hi 0)).mapMat_.mapHomologicalComplex sh).obj
          (signedCrossing R j hj o s hpq)) hX hY)
      ((HomologicalComplex.single _ sh (p + q)).obj
        ((Mat_.embedding _).obj (cupObj R j hj (2 * s + 1))))) := by
  set f := crossingEdge R i hi o s
  set g := (stackBot n (cupObj R i hi 0)).map (crossingEdge R j hj o s)
  have hg := boundedAbove_twoTermOf g hpq
  let eM : stackComplex hc (signedCrossing R i hi o s hpq)
      (((stackBot n (cupObj R i hi 0)).mapMat_.mapHomologicalComplex sh).obj
        (signedCrossing R j hj o s hpq)) hX hY ≅
      stackComplex hc (twoTermOf f hpq) (twoTermOf g hpq) hX hg :=
    boundedAboveMapIso (boundedAbove_stackFamily hX hY) (boundedAbove_stackFamily hX hg)
      isSlotAdditive_stackOp hc fun l => match l with
        | ⟨0, _⟩ => Iso.refl _
        | ⟨1, _⟩ => mapTwoTermIso _ _ hpq (hc.ne_of_rel hpq)
  -- the corners of the lower factor
  have hbot := fun b (P : Diagram (n - 2) n) => stackObj_of_diagrams (P := P) (l := 0)
    (crossingObj_diagram (R := R) hj o b (bif b then s + 1 else s)) (cupObj_diagram (R := R) hi 0)
  have htop := fun b => crossingObj_diagram (R := R) hi o b (bif b then s + 1 else s)
  have hedge := isSaddleHom_crossingEdge (R := R) j hj o s
  cases o
  · have hA₁ := hbot false _ ⟨Diagram.comp_id _, Diagram.loops_id_right _⟩
    have hB₁ := hbot true _ (cupDiagram_comp_cupCap_of_adjacent hi hj hij)
    have h00 := stackObj_of_diagrams (htop false) hA₁ ⟨Diagram.comp_id _, Diagram.loops_id_right _⟩
    have h10 := stackObj_of_diagrams (htop true) hA₁ (cupDiagram_comp_cupCap hi)
    have h11 := stackObj_of_diagrams (htop true) hB₁
      (cupDiagram_comp_cupCap_of_adjacent hj hi hij.symm)
    have h01 := stackObj_of_diagrams (htop false) hB₁ ⟨Diagram.comp_id _, Diagram.loops_id_right _⟩
    have hgs : IsSaddleHom g := hedge.stackLeft _ (cupObj_diagram hi 0).2 (Or.inl hA₁.2)
    obtain ⟨_, W, φ, hW, hφ⟩ := exists_twoSummands_of_saddles _ _
      ((isSaddleHom_crossingEdge i hi false s).stackLeft _ hA₁.2 (Or.inl h00.2))
      (hgs.stackRight _ (htop true).2 (Or.inr h11.2)) _ h00 h10 h11
      (by simp [shift_stackObj, shift_crossingObj, cupObj, ShiftedDotted.shift_of]; ring)
      (by simp [stackBot, shift_stackObj, shift_crossingObj, cupObj, ShiftedDotted.shift_of]; ring)
    obtain ⟨E⟩ := nonempty_homotopyEquiv_square_upper hc f g hpq hpq hX hg W hW φ hφ
    exact nonempty_homotopyEquiv_single_of_diagram eM E h01 (cupObj_diagram hj _)
      (by simp [stackBot, shift_stackObj, shift_crossingObj, cupObj, ShiftedDotted.shift_of]; ring)
  · have hA₁ := hbot false _ (cupDiagram_comp_cupCap_of_adjacent hi hj hij)
    have hB₁ := hbot true _ ⟨Diagram.comp_id _, Diagram.loops_id_right _⟩
    have h00 := stackObj_of_diagrams (htop false) hA₁
      (cupDiagram_comp_cupCap_of_adjacent hj hi hij.symm)
    have h01 := stackObj_of_diagrams (htop false) hB₁ (cupDiagram_comp_cupCap hi)
    have h11 := stackObj_of_diagrams (htop true) hB₁ ⟨Diagram.comp_id _, Diagram.loops_id_right _⟩
    have h10 := stackObj_of_diagrams (htop true) hA₁ ⟨Diagram.comp_id _, Diagram.loops_id_right _⟩
    have hgs : IsSaddleHom g := hedge.stackLeft _ (cupObj_diagram hi 0).2 (Or.inl hA₁.2)
    obtain ⟨_, W, φ, hW, hφ⟩ := exists_twoSummands_of_saddles _ _
      (hgs.stackRight _ (htop false).2 (Or.inl h00.2))
      ((isSaddleHom_crossingEdge i hi true s).stackLeft _ hB₁.2 (Or.inr h11.2)) _ h00 h01 h11
      (by simp [stackBot, shift_stackObj, shift_crossingObj, cupObj, ShiftedDotted.shift_of]; ring)
      (by simp [stackBot, shift_stackObj, shift_crossingObj, cupObj, ShiftedDotted.shift_of]; ring)
    obtain ⟨E⟩ := nonempty_homotopyEquiv_square_lower hc f g hpq hpq hX hg W hW φ hφ
    exact nonempty_homotopyEquiv_single_of_diagram eM E h10 (cupObj_diagram hj _)
      (by simp [stackBot, shift_stackObj, shift_crossingObj, cupObj, ShiftedDotted.shift_of]; ring)

end Moves

end BarNatan

end
