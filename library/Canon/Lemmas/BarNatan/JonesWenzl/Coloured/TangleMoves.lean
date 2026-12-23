/-
Moves inside tangle diagrams and their coloured complexes.
-/
import Canon.BarNatan.OrientedTangle
import Canon.Khovanov.ColouredTangle
import Canon.Lemmas.BarNatan.JonesWenzl.AboveFunctoriality
import Canon.Lemmas.BarNatan.JonesWenzl.AboveShift
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedEquiv
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TangleIso
import Canon.Lemmas.BarNatan.MovieDegree
import Canon.Lemmas.BarNatan.MovieLocal
import Canon.Lemmas.BarNatan.TangleRecord

/-!
# Moves that keep the writhe

A boxed complex that is composed from those of the pieces takes moves in a piece to homotopy
equivalences, so only the second and the third move in small disks have to be checked.

## Main results

* `BarNatan.OrientedTangleDiagram.nonempty_homotopyEquiv_of_rMove`.
-/

open CategoryTheory

namespace BarNatan

namespace OrientedTangleDiagram

open ArcDiagram

variable (R : Type) [CommRing R] (m : ℕ)
  (C : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ) (hC : boundedAbove C)

/-- The complex of every composite is the operation of a diagram, depending only on the outer
diagram, on the complexes of the pieces and further copies of `C`. -/
def CompositesCompose : Prop :=
  ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcCode (Fin d) ss s),
    ∃ (κ : Type) (_ : Fintype κ) (_ : LinearOrder κ)
      (Dm : ArcDiagram (Fin d ⊕ₗ κ) (cutSizes (fun i => (ss i).length * m) fun _ => m)
        (s.length * m)) (hDm : Dm.IsDrawable),
      ∀ (T : ∀ i, OrientedTangleDiagram (ss i)) {n : ℕ} (J : D.PieceRegion T → Fin n)
        (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)
        (Ω : ∀ c, CochainComplex (Mat_ (ShiftedDotted R
          (cutSizes (fun i => (ss i).length * m) (fun _ => m) c))) ℤ)
        (hΩ : ∀ c, boundedAbove (Ω c)),
        (∀ i, Ω (toLex (Sum.inl i)) = (T i).boxedBracket R m C hC) →
        (∀ j, Ω (toLex (Sum.inr j)) = C) →
        Nonempty (HomotopyEquiv ((D.composite T J ν hJ).boxedBracket R m C hC)
          (Dm.aboveComplexOp hDm (Or.inl rfl) Ω hΩ))

/-- The numbers of crossings of either sign of a composite diagram are the sums over its
pieces. -/
theorem numPositive_composite {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : OrientedPlanarArcCode (Fin d) ss s) (T : ∀ i, OrientedTangleDiagram (ss i)) {n : ℕ}
    (J : D.PieceRegion T → Fin n) (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (hJ : D.IsRegionGluing T J) :
    (D.composite T J ν hJ).numPositive = ∑ i, (T i).numPositive ∧
      (D.composite T J ν hJ).numNegative = ∑ i, (T i).numNegative :=
  ⟨D.toPlanarArcCode.toArcDiagram.numPositive_wireActOriented D.toPlanarArcCode.isRegions.1
      D.oriented T,
    D.toPlanarArcCode.toArcDiagram.numNegative_wireActOriented D.toPlanarArcCode.isRegions.1
      D.oriented T⟩

/-- A sum over the holes in which only the term of one hole changes. -/
theorem sum_add_eq_sum_add {d : ℕ} (f g : Fin d → ℕ) (i : Fin d) (h : ∀ j, j ≠ i → f j = g j) :
    ∑ j, f j + g i = ∑ j, g j + f i := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
  have h3 : ∑ j ∈ Finset.univ.erase i, f j = ∑ j ∈ Finset.univ.erase i, g j :=
    Finset.sum_congr rfl fun j hj => h j (Finset.ne_of_mem_erase hj)
  omega

/-- What the holes of `Dm` get from the pieces, before the shifts. -/
noncomputable def compositeSlots {d : ℕ} {ss : Fin d → List Bool} {κ : Type}
    (T : ∀ i, OrientedTangleDiagram (ss i)) :
    ∀ c : Fin d ⊕ₗ κ, CochainComplex (Mat_ (ShiftedDotted R
      (cutSizes (fun i => (ss i).length * m) (fun _ => m) c))) ℤ
  | Sum.inl i => (T i).boxedBracket R m C hC
  | Sum.inr _ => C

/-- The quantum shift in a hole. -/
def slotShift {d : ℕ} {ss : Fin d → List Bool} {κ : Type}
    (T : ∀ i, OrientedTangleDiagram (ss i)) : Fin d ⊕ₗ κ → ℤ
  | Sum.inl i => (m * m : ℤ) * ((T i).numPositive - 2 * (T i).numNegative)
  | Sum.inr _ => 0

/-- The homological shift in a hole. -/
def slotDegree {d : ℕ} {ss : Fin d → List Bool} {κ : Type}
    (T : ∀ i, OrientedTangleDiagram (ss i)) : Fin d ⊕ₗ κ → ℤ
  | Sum.inl i => -((m * m : ℤ) * (T i).numNegative)
  | Sum.inr _ => 0

/-- What the holes get from the pieces is bounded above. -/
theorem boundedAbove_compositeSlots {d : ℕ} {ss : Fin d → List Bool} {κ : Type}
    (T : ∀ i, OrientedTangleDiagram (ss i)) :
    ∀ c : Fin d ⊕ₗ κ, boundedAbove (compositeSlots R m C hC T c)
  | Sum.inl i => boundedAbove_boundedAboveOperation _
      (isSlotAdditive_shiftedDotOp R _ ((T i).isDrawable_colouredArcs m)) (Or.inl rfl) _ _
  | Sum.inr _ => hC

/-- When composites compose, the shifted boxed complex of a composite is the operation on the
shifted boxed complexes of the pieces, `C` being in the further holes. -/
theorem exists_homotopyEquiv_boxedTangleComplex_composite (hcomp : CompositesCompose R m C hC)
    {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcCode (Fin d) ss s) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : LinearOrder κ)
      (Dm : ArcDiagram (Fin d ⊕ₗ κ) (cutSizes (fun i => (ss i).length * m) fun _ => m)
        (s.length * m)) (hDm : Dm.IsDrawable),
      ∀ (T : ∀ i, OrientedTangleDiagram (ss i)) {n : ℕ} (J : D.PieceRegion T → Fin n)
        (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J),
        Nonempty (HomotopyEquiv ((D.composite T J ν hJ).boxedTangleComplex R m C hC)
          (Dm.aboveComplexOp hDm (Or.inl rfl) (fun c => shiftedComplex
              (ShiftedDotted.shiftBy R _ (slotShift m T c)) (slotDegree m T c) (Or.inl rfl)
              (compositeSlots R m C hC T c))
            fun c => boundedAbove_shiftedComplex _ _ _
              (boundedAbove_compositeSlots R m C hC T c))) := by
  obtain ⟨κ, _, _, Dm, hDm, hop⟩ := hcomp D
  refine ⟨κ, inferInstance, inferInstance, Dm, hDm, fun T {n} J ν hJ => ?_⟩
  have hΩ := boundedAbove_compositeSlots R m C hC (κ := κ) T
  obtain ⟨g⟩ := hop T J ν hJ (compositeSlots R m C hC T) hΩ (fun _ => rfl) fun _ => rfl
  obtain ⟨φ⟩ := nonempty_boundedAboveOperation_shift
    (fun c => ShiftedDotted.shiftBy R _ (slotShift m T c))
    (ShiftedDotted.shiftBy R (s.length * m) (∑ c, slotShift (κ := κ) m T c))
    (Dm.shiftedDotOpShiftIso hDm (slotShift m T)) (isSlotAdditive_shiftedDotOp R Dm hDm)
    (isSlotAdditive_shiftedDotOp R Dm hDm) (Or.inl rfl) (slotDegree m T)
    (compositeSlots R m C hC T) hΩ
  obtain ⟨hp, hn⟩ := numPositive_composite D T J ν hJ
  have hs : ∑ c, slotShift (κ := κ) m T c = (m * m : ℤ) *
      ((D.composite T J ν hJ).numPositive - 2 * (D.composite T J ν hJ).numNegative) := by
    rw [← (toLex : Fin d ⊕ κ ≃ Fin d ⊕ₗ κ).sum_comp, Fintype.sum_sum_type, hp, hn]
    change ∑ i, (m * m : ℤ) * ((T i).numPositive - 2 * (T i).numNegative) + ∑ _j : κ, (0 : ℤ) = _
    simp [Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  have ha : ∑ c, slotDegree (κ := κ) m T c =
      -((m * m : ℤ) * (D.composite T J ν hJ).numNegative) := by
    rw [← (toLex : Fin d ⊕ κ ≃ Fin d ⊕ₗ κ).sum_comp, Fintype.sum_sum_type, hn]
    change ∑ i, -((m * m : ℤ) * (T i).numNegative) + ∑ _j : κ, (0 : ℤ) = _
    simp [Finset.mul_sum]
  rw [hs, ha] at φ
  obtain ⟨g'⟩ := nonempty_homotopyEquiv_shiftedComplex (ShiftedDotted.shiftBy R _ _)
    (-((m * m : ℤ) * (D.composite T J ν hJ).numNegative)) (Or.inl rfl) ⟨g⟩
  exact ⟨g'.trans (HomotopyEquiv.ofIso φ).symm⟩

/-- **Moves that keep the writhe** keep the boxed complex up to homotopy equivalence, when
composites compose and the second and third move in small disks do. -/
theorem nonempty_homotopyEquiv_of_rMove (hcomp : CompositesCompose R m C hC)
    (h2 : ∀ a c, Nonempty (HomotopyEquiv ((bigon a c).boxedTangleComplex R m C hC)
      ((parallel a c).boxedTangleComplex R m C hC)))
    (h3 : ∀ h a b c, Nonempty (HomotopyEquiv ((triangle h a b c).boxedTangleComplex R m C hC)
      ((triangle' h a b c).boxedTangleComplex R m C hC)))
    {s : List Bool} {T T' : OrientedTangleDiagram s} (h : RMove T T')
    (hw : (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative) :
    Nonempty (HomotopyEquiv (T.boxedTangleComplex R m C hC)
      (T'.boxedTangleComplex R m C hC)) := by
  suffices H : ∀ {s : List Bool} {T T' : OrientedTangleDiagram s}, RMove T T' →
      T.numPositive + T'.numNegative ≠ T'.numPositive + T.numNegative ∨
        Nonempty (HomotopyEquiv (T.boxedTangleComplex R m C hC)
          (T'.boxedTangleComplex R m C hC)) by
    exact (H h).resolve_left fun hne => hne (by omega)
  clear h hw
  intro s T T' h
  induction h with
  | r1 b a =>
    exact Or.inl ((by decide : ∀ b a : Bool, (kink b a).numPositive + (strand a).numNegative ≠
      (strand a).numPositive + (kink b a).numNegative) b a)
  | r2 a c => exact Or.inr (h2 a c)
  | r3 h a b c => exact Or.inr (h3 h a b c)
  | symm _ ih => exact ih.imp Ne.symm fun ⟨e⟩ => ⟨e.symm⟩
  | @relabel s T T' T'' _ hiso ih =>
    obtain ⟨hn, hneg⟩ := hiso.numNegative_eq
    have hp := T'.numPositive_add_numNegative
    have hp' := T''.numPositive_add_numNegative
    rcases ih with ih | he
    · exact Or.inl (by omega)
    · obtain ⟨e⟩ := he
      obtain ⟨e'⟩ := hiso.nonempty_homotopyEquiv_boxedTangleComplex R m C hC
      exact Or.inr ⟨e.trans e'⟩
  | @act d ss s D T T' i n n' J ν hJ J' ν' hJ' _ hj ih =>
    rcases ih with ih | he
    · left
      have h1 := numPositive_composite D T J ν hJ
      have h2 := numPositive_composite D T' J' ν' hJ'
      have h3 := sum_add_eq_sum_add (fun j => (T j).numPositive) (fun j => (T' j).numPositive) i
        fun j hji => by rw [hj j hji]
      have h4 := sum_add_eq_sum_add (fun j => (T j).numNegative) (fun j => (T' j).numNegative) i
        fun j hji => by rw [hj j hji]
      omega
    · right
      obtain ⟨κ, _, _, Dm, hDm, hop⟩ :=
        exists_homotopyEquiv_boxedTangleComplex_composite R m C hC hcomp D
      obtain ⟨g⟩ := hop T J ν hJ
      obtain ⟨g'⟩ := hop T' J' ν' hJ'
      refine ⟨g.trans ((Classical.choice (nonempty_homotopyEquiv_boundedAboveOperation _ _ _ _
        fun c => ?_)).trans g'.symm)⟩
      rcases c with j | k
      · by_cases hji : j = i
        · subst hji
          exact he
        · change Nonempty (HomotopyEquiv ((T j).boxedTangleComplex R m C hC)
            ((T' j).boxedTangleComplex R m C hC))
          rw [hj j hji]
          exact ⟨HomotopyEquiv.refl _⟩
      · exact ⟨HomotopyEquiv.refl _⟩

end OrientedTangleDiagram

end BarNatan
