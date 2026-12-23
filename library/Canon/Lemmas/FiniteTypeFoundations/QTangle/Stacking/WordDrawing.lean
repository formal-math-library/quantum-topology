import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Kinked

/-!
# Diagrams and the classes of their words

A framed tangle that a diagram presents is a member of the class of the word of slabs of the
diagram. Conversely, the members of this class are presented by diagrams with the same levels, for
every naming of their components.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.Presents.isClassOf_slabWord`: the class of the word.
* `FiniteTypeFoundations.QTangleDecomposition.exists_presents_of_isClassOf`: its members are drawn.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set TangleB
open Kontsevich (Level)
open Autonomous.WordCat (Slab IsPath)

variable {X Y : Type} {a c : ℕ}

namespace DrawnTangle.IsCut

variable {T : TangleB a c} {t b : NonAssocWord Bool} {ls : List Level} {z : ℕ → ℝ}

/-- A cut tangle reads the word of the levels, between the signs of the two boundary words. -/
theorem isMorseWord (h : IsCut T t b ls z) :
    T.IsMorseWord (ls.map fun l => (levelSlab l).toList).reverse.flatten ∧
      T.botWord = boundarySigns b ∧ T.topWord = boundarySigns t := by
  have key : ∀ d j, j + d = ls.length → T.IsWordIn 0 T.width 0 (z j) []
      ((ls.drop j).map fun l => (levelSlab l).toList).reverse.flatten := by
    intro d
    induction d with
    | zero =>
      intro j hj
      obtain rfl : j = ls.length := by omega
      simpa using h.below
    | succ d ih =>
      intro j hj
      have hw := (ih (j + 1) (by omega)).append ((h.mem_Ioo (j := j + 1) (by omega)).1.le)
        (h.lt j (by omega)).le (h.window ⟨j, by omega⟩)
      rw [List.drop_eq_getElem_cons (by omega : j < ls.length), List.map_cons, List.reverse_cons,
        List.flatten_append, List.flatten_singleton]
      exact hw
  have hword : T.IsMorseWord (ls.map fun l => (levelSlab l).toList).reverse.flatten := by
    have hw := (key ls.length 0 (by omega)).append (h.mem_Ioo (Nat.zero_le _)).1.le
      h.lt_height.le h.above
    simpa [TangleB.IsMorseWord] using hw
  have hbot : (QTangle.dirs t ls).getD ls.length [] = Level.signList b := by
    have e := congrArg (fun l => l.getLast?) h.joins
    simp only [List.getLast?_concat] at e
    rw [List.getLast?_eq_getElem?] at e
    simp only [List.length_cons, List.length_map, Nat.add_sub_cancel] at e
    rw [QTangle.dirs, List.getD_eq_getElem?_getD, List.getElem?_map, ← e]
    rfl
  have h0 := h.below.isPath (h.mem_Ioo le_rfl).1.le le_rfl (h.mem_Ioo le_rfl).2.le
    hword.isLevelWord_botWord (h.level _ le_rfl)
  have h1 := h.above.isPath h.lt_height.le (h.mem_Ioo (Nat.zero_le _)).1.le le_rfl
    (h.level 0 (Nat.zero_le _)) hword.isLevelWord_topWord
  rw [hbot] at h0
  refine ⟨hword, h0, h1.symm.trans ?_⟩
  simp [QTangle.dirs, boundarySigns]

end DrawnTangle.IsCut

namespace QTangleDecomposition

variable {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}

/-- The levels at which a tangle is drawn cut it. -/
theorem Draws.exists_isCut {T : TangleB a c} (h : D.Draws e T) :
    ∃ z, DrawnTangle.IsCut T D.top D.bottom D.levels z := by
  obtain ⟨-, z, hz, hz0, hzH, htop, hbot, hwin, hcut⟩ := h
  exact ⟨z, D.joins, hz, hz0, hzH, htop, hbot, hwin,
    fun j hj => (hcut ⟨j, Nat.lt_succ_of_le hj⟩).1⟩

/-- A framing is its own shift by zero. -/
theorem isShifted_zero (T : FramedTangleB a c) : IsShifted T 0 T :=
  ⟨rfl, by simp, by simp⟩

/-- **A presented tangle has the class of the word of the diagram.** -/
theorem Presents.isClassOf_slabWord {L : FramedTangleB a c} (hD : D.Presents e L) :
    (FramedHom.stacking.wordClass D.slabWord D.isPath_slabWord).IsClassOf L := by
  obtain ⟨T, T₁, hb, hdr, hR, F, hF, h0, h1⟩ := hD
  obtain ⟨z, hz⟩ := hdr.exists_isCut
  obtain ⟨hW, hbot, -⟩ := hz.isMorseWord
  obtain ⟨T', hb', hv, hiso, hkeep⟩ :=
    exists_verticalEnds hb hz.pos hz.lt_height hz.below hz.above
  have h' : T.FreeEndIsotopic T' := hiso 0 T T' (isShifted_zero T) (isShifted_zero T')
  have hW' : T'.toTangleB.IsMorseWord D.slabWord := hkeep [] _ (by simp) hW
  exact (FramedHom.stacking.isClassOf_wordClass_of_botWord_eq _ T' hb' hv hW' D.isPath_slabWord
    (h'.botWord_eq.symm.trans hbot)).of_freeEndIsotopic
      (h'.symm.trans ((isShifted_zero T).freeEndIsotopic_of_chain hR hF h0 h1 (isShifted_zero L)))

/-- **The members of the class of the word of a diagram are presented by diagrams with its
levels**, for every naming of their components. -/
theorem exists_presents_of_isClassOf (D₀ : QTangleDecomposition Y) (e : X ≃ Fin a ⊕ Fin c)
    {S : FramedTangleB a c} {W : List (Slab RibbonCat.sig)} (hW : D₀.slabWord = W)
    {v w : List Bool} (hv : boundarySigns D₀.bottom = v) (hw : boundarySigns D₀.top = w)
    {hp : IsPath v W w} (hS : (FramedHom.stacking.wordClass W hp).IsClassOf S) :
    ∃ D : QTangleDecomposition X, D.levels = D₀.levels ∧ D.top = D₀.top ∧ D.bottom = D₀.bottom ∧
      D.Presents e S := by
  subst hW hv hw
  obtain ⟨a', c', T, hb, hv, ⟨hbot, htop⟩, hM⟩ := exists_isMorseWord_of_isPath _ hp
  have hT := FramedHom.stacking.isClassOf_wordClass_of_botWord_eq _ T hb hv hM hp hbot
  obtain ⟨rfl, rfl⟩ := hT.components hS
  obtain ⟨σ, τ, T₁, hR, hF⟩ := exists_numbered_of_freeEndIsotopic (hT.freeEndIsotopic hS)
  obtain ⟨z, hC⟩ := DrawnTangle.exists_isCut_of_levels (T := (renumbered T σ τ).toTangleB)
    D₀.joins (isMorseWord_renumbered hM) ((faceWord_renumbered true).trans htop).symm
  obtain ⟨D, hl, ht, hb', hdr⟩ := hC.exists_draws e
  exact ⟨D, hl, ht, hb', _, T₁, isBlackboard_renumbered hb, hdr, hR, hF⟩

end QTangleDecomposition

end FiniteTypeFoundations

end
