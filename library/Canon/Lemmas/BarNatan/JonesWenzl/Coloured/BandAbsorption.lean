/-
Complexes killed by caps inside a band absorb the boxes on the band.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CableMoves
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.PadCaps
import Canon.Lemmas.BarNatan.JonesWenzl.Uniqueness
import Canon.Lemmas.TemperleyLieb.ColouredStack

/-!
# Boxes on bands of strands

The places of `N` strands are cut into bands of `m`.  A box on a band is a complex whose only
summand without a turnback in the band is the unshifted identity in degree `0`, whose other
strands are straight and which is killed by caps in its band, as a projector on the band is.
Whatever a cap in a band kills absorbs a box on the band stacked on top of it.

## Main results

* `BarNatan.BddTangleComplex.nonempty_stack_of_arcs`: absorption above.
* `BarNatan.BddTangleComplex.KilledAt.stack_left`, `BarNatan.BddTangleComplex.KilledAt.stack_right`:
  killed complexes in products.
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R] {N M : ℕ}

/-- An arc between two top points under which two strands run straight down is an arc between
their bottom points. -/
theorem comp_apply_inl_of_straight {D : Diagram N N} {E : Diagram N M} {u v : Fin N}
    (hu : D.1 (Sum.inl u) = Sum.inr u) (hv : D.1 (Sum.inl v) = Sum.inr v)
    (huv : E.1 (Sum.inl u) = Sum.inl v) : (D.comp E).1 (Sum.inl u) = Sum.inl v := by
  classical
  have hmid : ∀ (T : Type) (w : T → Prop) (f : T → T), (∀ x, w x → w (f x)) →
      (∀ x, f (f x) = x) → ∀ x, decide (w (f x)) = decide (w x) := fun T w f hf hf' x =>
    decide_eq_decide.2 ⟨fun h => hf' x ▸ hf _ h, hf x⟩
  have hD : TemperleyLiebB.Compat D.1 (Sum.elim (fun x => decide (x = u ∨ x = v))
      (fun x => decide (x = u ∨ x = v))) := fun x => by
    have := hmid _ (fun x => x = Sum.inl u ∨ x = Sum.inr u ∨ x = Sum.inl v ∨ x = Sum.inr v) D.1
      (by
        rintro x (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl hu)
        · exact Or.inl (by rw [← hu, D.2.1])
        · exact Or.inr (Or.inr (Or.inr hv))
        · exact Or.inr (Or.inr (Or.inl (by rw [← hv, D.2.1])))) D.2.1 x
    rcases x with x | x <;> rcases hx : D.1 _ with y | y <;> rw [hx] at this <;> simpa using this
  have hE : TemperleyLiebB.Compat E.1 (Sum.elim (fun x => decide (x = u ∨ x = v))
      (fun _ : Fin M => false)) := fun x => by
    have := hmid _ (fun x => x = Sum.inl u ∨ x = Sum.inl v) E.1
      (by
        rintro x (rfl | rfl)
        · exact Or.inr huv
        · exact Or.inl (by rw [← huv, E.2.1])) E.2.1 x
    rcases x with x | x <;> rcases hx : E.1 _ with y | y <;> rw [hx] at this <;>
      (simp at this ⊢ <;> exact this)
  have h := TemperleyLiebB.compat_stack D.isPairing E.isPairing hD hE (Sum.inl u)
  change Sum.elim _ _ ((D.comp E).1 (Sum.inl u)) = _ at h
  rcases hx : (D.comp E).1 (Sum.inl u) with y | y <;> rw [hx] at h <;> simp at h
  rcases h with rfl | rfl
  · exact absurd hx ((D.comp E).2.2.1 _)
  · rfl

/-- A shifted smoothing with the arc of a cap at the bottom is a stack on that cap. -/
theorem exists_iso_stack_capDiagram_at (X : ShiftedDotted R (N + M)) (i : ℕ) (hi : i + 1 < N)
    (h : X.smoothing.toDiagram.1 (Sum.inl ⟨i, by omega⟩) = Sum.inl ⟨i + 1, hi⟩) :
    ∃ Z : ShiftedDotted R (N - 2 + M),
      Nonempty (stackObj Z (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram N i hi)) 0)
        ≅ X) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  have hj : i ≤ k := by omega
  let D := X.smoothing.toDiagram
  obtain ⟨O, hO, hOl⟩ := Smoothing.exists_toDiagram
    ((TemperleyLiebB.Diagram.cupAt i hj).comp D) X.smoothing.loopCount
  have hE : (capDiagram (k + 2) i hi).comp ((TemperleyLiebB.Diagram.cupAt i hj).comp D) = D := by
    change (TemperleyLiebB.Diagram.capAt i hj).comp _ = D
    rw [← TemperleyLiebB.Diagram.comp_assoc, (TemperleyLiebB.Diagram.capAt_comp_cupAt i hj).1]
    exact TemperleyLiebB.Diagram.cupCap_comp_of_bottom_arc i hi D h
  have hl : (capDiagram (k + 2) i hi).loops ((TemperleyLiebB.Diagram.cupAt i hj).comp D) = 0 :=
    (TemperleyLiebB.capAtPartner_stack_spec hj
      (g := ((TemperleyLiebB.Diagram.cupAt i hj).comp D).1)
      ⟨((TemperleyLiebB.Diagram.cupAt i hj).comp D).2.1, fun w =>
        ⟨fun h => absurd h (((TemperleyLiebB.Diagram.cupAt i hj).comp D).2.2.1 w),
          fun h => h.elim⟩⟩).2.2
  refine ⟨ShiftedDotted.of R O X.shift, ⟨ShiftedDotted.isoOfDiagram _ _ ?_ ?_ ?_⟩⟩
  · rw [toDiagram_stackObj, ShiftedDotted.smoothing_of, ShiftedDotted.smoothing_of,
      Smoothing.toDiagram_ofDiagram, hO, hE]
  · rw [loopCount_stackObj, ShiftedDotted.smoothing_of, ShiftedDotted.smoothing_of,
      Smoothing.toDiagram_ofDiagram, Smoothing.loopCount_ofDiagram, hO, hl, hOl, add_zero,
      add_zero]
  · rw [shift_stackObj, ShiftedDotted.shift_of, ShiftedDotted.shift_of, add_zero]

variable (R) in
/-- The cap at `i` as a complex in degree `0`. -/
abbrev capAtComplex (i : ℕ) (hi : i + 1 < N) :
    CochainComplex (Mat_ (ShiftedDotted R (N + (N - 2)))) ℤ :=
  diagramComplex R _ (Smoothing.ofDiagram (capDiagram N i hi))

/-- An additive functor keeps a contractible complex contractible. -/
theorem isContractibleOn_map_of_isContractibleComplex {V W : Type*} [Category V] [Category W]
    [Preadditive V] [Preadditive W] (F : V ⥤ W) [F.Additive] {K : CochainComplex V ℤ}
    (h : IsContractibleComplex K) :
    ((F.mapHomologicalComplex _).obj K).IsContractibleOn Set.univ := by
  obtain ⟨H⟩ := h
  exact IsContractibleOn.of_homotopy ((Homotopy.ofEq (by rw [CategoryTheory.Functor.map_id])).trans
    ((F.mapHomotopy H).trans (Homotopy.ofEq (by rw [Functor.map_zero])))) Set.univ

/-- A complex killed by the cap at `i` is killed by a summand with the arc of that cap at the
bottom stacked on top. -/
theorem isContractibleOn_stackTop_of_arcAt {a : ℕ}
    {C : CochainComplex (Mat_ (ShiftedDotted R (a + N))) ℤ} (hC : boundedAbove C) {i : ℕ}
    (hi : i + 1 < N)
    (hcap : IsContractibleComplex (stackComplex (Or.inl rfl) (capAtComplex R i hi) C
      (boundedAbove_diagramComplex R _ _) hC))
    (X : ShiftedDotted R (N + M))
    (hX : X.smoothing.toDiagram.1 (Sum.inl ⟨i, by omega⟩) = Sum.inl ⟨i + 1, hi⟩) :
    (((stackTop a X).mapMat_.mapHomologicalComplex _).obj C).IsContractibleOn Set.univ := by
  obtain ⟨Z, ⟨e⟩⟩ := exists_iso_stack_capDiagram_at X i hi hX
  obtain ⟨H⟩ := hcap
  obtain ⟨col⟩ := nonempty_stackComplex_diagramComplex_top (Or.inl rfl)
    (Smoothing.ofDiagram (capDiagram N i hi)) C (boundedAbove_diagramComplex R _ _) hC
  exact isContractibleOn_mapMat_of_comp (stackTopCompIso Z _ ≪≫ stackTopMapIso a e)
    ((IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv (HomotopyEquiv.ofIso col))

namespace BddTangleComplex

/-- The complex is killed by the cap at `i` stacked on top of it. -/
def KilledAt (X : BddTangleComplex R N) (i : ℕ) : Prop :=
  ∃ hi : i + 1 < N, IsContractibleComplex (stackComplex (Or.inl rfl) (capAtComplex R i hi) X.1
    (boundedAbove_diagramComplex R _ _) X.2)

/-- Being killed depends only on the homotopy type. -/
theorem KilledAt.congr {X Y : BddTangleComplex R N} {i : ℕ} (h : X.KilledAt i)
    (e : Nonempty (HomotopyEquiv X.1 Y.1)) : Y.KilledAt i := by
  obtain ⟨hi, ⟨H⟩⟩ := h
  obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl)
    (boundedAbove_diagramComplex R (ComplexShape.up ℤ) (Smoothing.ofDiagram (capDiagram N i hi)))
    X.2 (boundedAbove_diagramComplex R _ _) Y.2 ⟨HomotopyEquiv.refl _⟩ e
  exact ⟨hi, ((IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv E).nonempty_homotopy⟩

/-- **A killed lower factor that absorbs**: if `A` is zero in positive degrees with the unshifted
identity once in degree `0`, and each of its other summands has at the bottom the arc of a cap
that kills `Y`, then `A ⊗ Y ≃ Y`. -/
theorem nonempty_stack_of_arcs (A Y : BddTangleComplex R N)
    (hpos : ∀ p, 0 < p → IsZero (A.1.X p))
    (hid : ∃ z : (A.1.X 0).ι, ((A.1.X 0).X z).shift = 0 ∧ IsIdentityTangle ((A.1.X 0).X z) ∧
      ∀ y : Σ p, (A.1.X p).ι, y ≠ ⟨0, z⟩ →
        ∃ (i : ℕ) (hi : i + 1 < N), Y.KilledAt i ∧
          ((A.1.X y.1).X y.2).smoothing.toDiagram.1 (Sum.inl ⟨i, by omega⟩) =
            Sum.inl ⟨i + 1, hi⟩) :
    Nonempty (HomotopyEquiv (A.stack Y).1 Y.1) := by
  obtain ⟨z, hs, hz, hy⟩ := hid
  obtain ⟨e⟩ := nonempty_iso_id hz hs
  obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex_top (Or.inl rfl) A.2 Y.2 hpos z fun y hne => by
    obtain ⟨i, hi, ⟨_, hk⟩, harc⟩ := hy y hne
    exact isContractibleOn_stackTop_of_arcAt Y.2 hi hk _ harc
  exact ⟨E.trans (HomotopyEquiv.ofIso
    (mapSummandsIso (stackTopMapIso N e ≪≫ stackTopIdIso) Y.1 ≪≫ mapSummandsIdIso Y.1))⟩

/-- A killed upper factor kills the product. -/
theorem KilledAt.stack_left {A : BddTangleComplex R N} {i : ℕ} (h : A.KilledAt i)
    (Y : BddTangleComplex R N) : (A.stack Y).KilledAt i := by
  obtain ⟨hi, hA⟩ := h
  refine ⟨hi, ?_⟩
  obtain ⟨α⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl)
    (boundedAbove_diagramComplex R (ComplexShape.up ℤ) (Smoothing.ofDiagram (capDiagram N i hi)))
    A.2 Y.2
  refine ((IsContractibleOn.of_homotopyEquiv ?_ (HomotopyEquiv.ofIso α))).nonempty_homotopy
  refine isContractibleOn_boundedAboveOperation isSlotAdditive_stackOp (Or.inl rfl) 0
    (fun _ _ _ _ => Set.mem_univ _) fun x => ?_
  obtain ⟨e⟩ := nonempty_slotZero_complexIso (a := N) (b := N) (d := N - 2)
    (stackComplex (Or.inl rfl) (capAtComplex R i hi) A.1 (boundedAbove_diagramComplex R _ _) A.2)
    (chosenObj (stackFamily _ Y.1) x) _ rfl
  exact ((isContractibleOn_map_of_isContractibleComplex _ hA).of_homotopyEquiv
    (HomotopyEquiv.ofIso e.symm)).mono (Set.subset_univ _)

/-- A killed lower factor kills the product if the upper one leaves the two strands straight. -/
theorem KilledAt.stack_right {Y : BddTangleComplex R N} {i : ℕ} (h : Y.KilledAt i)
    (A : BddTangleComplex R N)
    (hA : ∀ y : Σ p, (A.1.X p).ι, ∀ u : Fin N, ((u : ℕ) = i ∨ (u : ℕ) = i + 1) →
      ((A.1.X y.1).X y.2).smoothing.toDiagram.1 (Sum.inl u) = Sum.inr u) :
    (A.stack Y).KilledAt i := by
  obtain ⟨hi, hY⟩ := h
  refine ⟨hi, ?_⟩
  have hd := boundedAbove_diagramComplex R (ComplexShape.up ℤ)
    (Smoothing.ofDiagram (capDiagram N i hi))
  obtain ⟨α⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) hd A.2 Y.2
  obtain ⟨col⟩ := nonempty_stackComplex_diagramComplex_top (Or.inl rfl)
    (Smoothing.ofDiagram (capDiagram N i hi)) A.1 hd A.2
  let W := ((stackTop N (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram N i hi)) 0)
    ).mapMat_.mapHomologicalComplex _).obj A.1
  have hW : boundedAbove W := boundedAbove_mapMat _ A.2
  refine ((IsContractibleOn.of_homotopyEquiv ?_ (HomotopyEquiv.ofIso
    (stackComplexMapIso (Or.inl rfl) hW Y.2 (boundedAbove_stackComplex _ hd A.2) Y.2 col.symm
      (Iso.refl _) ≪≫ α)))).nonempty_homotopy
  refine isContractibleOn_boundedAboveOperation isSlotAdditive_stackOp (Or.inl rfl) 1
    (fun _ _ _ _ => Set.mem_univ _) fun x => ?_
  obtain ⟨e⟩ := nonempty_slotOne_complexIso (a := N) (b := N) (d := N - 2) Y.1
    (chosenObj (stackFamily W Y.1) x) _ rfl
  refine ((isContractibleOn_stackTop_of_arcAt Y.2 hi hY _ ?_).of_homotopyEquiv
    (HomotopyEquiv.ofIso e.symm)).mono (Set.subset_univ _)
  change (stackObj (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram N i hi)) 0)
    ((A.1.X (x 0).1).X (x 0).2)).smoothing.toDiagram.1 _ = _
  rw [toDiagram_stackObj, ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram]
  exact comp_apply_inl_of_straight (hA ⟨_, (x 0).2⟩ _ (Or.inl rfl))
    (hA ⟨_, (x 0).2⟩ _ (Or.inr rfl)) (capTo_apply_left rfl hi)

end BddTangleComplex

end BarNatan
