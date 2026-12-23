/-
Resolving the crossings of a run above a grid.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.CrossingCapMoves
import Canon.Lemmas.BarNatan.JonesWenzl.TwistSummands
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.FiniteExtension
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.GridSlide

/-!
# Runs of crossings above a grid

A turnback above a grid slides to an arc between two bottom points of the group it comes from.
So a run of crossings on such points above the grid is, up to finitely many summands with such an
arc, the grid alone.

## Main results

* `BarNatan.BottomTurnback`: an arc between two of the first `k` bottom points.
* `BarNatan.isFiniteExtension_word_append`: the resolution for a word whose turnbacks slide down.
* `BarNatan.isFiniteExtension_chain_grid`: the case of a run above a grid.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)
open TwistedSum

variable {R : Type} [CommRing R] {N M : ℕ}

/-- A shifted smoothing of `N` bottom and `M` top points joins two of the first `k` bottom
points. -/
def BottomTurnback (k : ℕ) (X : ShiftedDotted R (N + M)) : Prop :=
  ∃ i j : Fin N, (i : ℕ) < k ∧ (j : ℕ) < k ∧
    (Smoothing.toDiagram (m := N) (n := M) X.smoothing).1 (Sum.inl i) = Sum.inl j

/-- Stacking above keeps the arcs between bottom points. -/
theorem BottomTurnback.stackObj {L k : ℕ} (X : ShiftedDotted R (M + L))
    {Y : ShiftedDotted R (N + M)} (h : BottomTurnback k Y) :
    BottomTurnback k (stackObj X Y) := by
  obtain ⟨i, j, hi, hj, h⟩ := h
  refine ⟨i, j, hi, hj, ?_⟩
  rw [toDiagram_stackObj]
  exact TemperleyLiebB.stack_inl_of_inl _ _ h

/-- A cap among the first `k` bottom points gives such an arc. -/
theorem bottomTurnback_cap {k p : ℕ} (hp : p + 1 < N) (hk : p + 1 < k) (t : ℤ) :
    BottomTurnback k (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram N p hp)) t) := by
  obtain ⟨N, rfl⟩ : ∃ q, N = q + 2 := ⟨N - 2, by omega⟩
  refine ⟨⟨p, by omega⟩, ⟨p + 1, hp⟩, (show p < k by omega), hk, ?_⟩
  rw [ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram]
  change TemperleyLiebB.capAtPartner p (show p ≤ N by omega) (Sum.inl ⟨p, _⟩) = _
  exact TemperleyLiebB.capAtPartner_inl_left _

/-- The turnback of a crossing is a cup on its cap. -/
theorem exists_stack_crossingObj {x : ℕ} (h : x + 1 < N) (o b : Bool) (t : ℤ)
    (hob : (o == b) = false) :
    ∃ Z : ShiftedDotted R (N - 2 + N),
      Nonempty (BarNatan.stackObj Z
        (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram N x h)) 0) ≅
          crossingObj R x h o b t) := by
  refine ⟨ShiftedDotted.of R (Smoothing.ofDiagram (cupDiagram N x h)) t,
    ⟨ShiftedDotted.isoOfDiagram _ _ ?_ ?_ ?_⟩⟩ <;>
    obtain ⟨N, rfl⟩ : ∃ q, N = q + 2 := ⟨N - 2, by omega⟩
  · rw [toDiagram_stackObj, toDiagram_crossingObj, crossingDiagram, hob, cond_false,
      ShiftedDotted.smoothing_of, ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram,
      Smoothing.toDiagram_ofDiagram]
    exact (TemperleyLiebB.Diagram.capAt_comp_cupAt x (by omega)).1
  · rw [loopCount_stackObj, loopCount_crossingObj, ShiftedDotted.smoothing_of,
      ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram, Smoothing.toDiagram_ofDiagram,
      Smoothing.loopCount_ofDiagram, Smoothing.loopCount_ofDiagram]
    simp only [zero_add, add_zero]
    exact (TemperleyLiebB.Diagram.capAt_comp_cupAt x (by omega)).2
  · rw [shift_stackObj, shift_crossingObj, ShiftedDotted.shift_of, ShiftedDotted.shift_of,
      add_zero]

/-- A twisted sum of complexes bounded above is bounded above. -/
theorem boundedAbove_twistedSum {C : Type*} [Category C] [Preadditive C]
    {A B : CochainComplex (Mat_ C) ℤ} (t : Twist A B) (hA : boundedAbove A) (hB : boundedAbove B) :
    boundedAbove (twistedSum t) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ⟨max a b, fun i hi => (Limits.IsZero.iff_id_eq_zero _).2 ?_⟩
  change 𝟙 (sumObj (A.X i) (B.X i)) = 0
  rw [← triHom_id, (ha i (lt_of_le_of_lt (le_max_left a b) hi)).eq_of_src (𝟙 _) 0,
    (hb i (lt_of_le_of_lt (le_max_right a b) hi)).eq_of_src (𝟙 _) 0, triHom_zero]

/-- **Resolving a word of crossings whose turnbacks slide down.** -/
theorem isFiniteExtension_word_append {k : ℕ} (G : List (Fin (N - 1))) :
    ∀ U : List (Fin (N - 1)),
      (∀ x ∈ U, ∃ (p : ℕ) (w' : List ℕ) (d s : ℕ), p + 1 < k ∧
        TwistSlide.Slide N (x : ℕ) (G.map Fin.val) w' p d s) →
      IsFiniteExtension (BottomTurnback k) ((upFamily R N).word (Or.inl rfl) G)
        ((upFamily R N).word (Or.inl rfl) (U ++ G))
  | [], _ => IsFiniteExtension.refl _
  | x :: U, h => by
    have hc : StepsByOne (ComplexShape.up ℤ) := Or.inl rfl
    have hx : (x : ℕ) + 1 < N := by omega
    have hG := (upFamily R N).boundedAbove_word hc G
    have hUG := (upFamily R N).boundedAbove_word hc (U ++ G)
    have hσ := boundedAbove_crossingComplex R (x : ℕ) hx
    obtain ⟨s⟩ := nonempty_crossingSplitting R (n := N) (x : ℕ) hx
    obtain ⟨Z, ⟨eZ⟩⟩ := exists_stack_crossingObj (R := R) hx true false (-1) rfl
    have hid := boundedAbove_oneSummand (c := ComplexShape.up ℤ) 0
      (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id N)) 0)
    have hV := boundedAbove_oneSummand (c := ComplexShape.up ℤ) (-1)
      (crossingObj R (x : ℕ) hx true false (-1))
    -- the crossing above the grid
    have h₁ : IsFiniteExtension (BottomTurnback k) ((upFamily R N).word hc G)
        (stackComplex hc (crossingComplex R (x : ℕ) hx) ((upFamily R N).word hc G) hσ hG) := by
      have hid' : boundedAbove (diagramComplex R (ComplexShape.up ℤ)
        (Smoothing.ofDiagram (Diagram.id N))) := boundedAbove_diagramComplex R _ _
      obtain ⟨e⟩ := nonempty_stackComplex_id_left hc _ hid' hG
      refine IsFiniteExtension.of_splitting ((stackSplittingTop hc s hid hV hσ hG).congr
        (stackComplexMapIso hc hid hG hid' hG
          (diagramIsoOneSummand _).symm (Iso.refl _) ≪≫ e) (Iso.refl _) (Iso.refl _)) ?_
      obtain ⟨p, w', d, t, hp, hslide⟩ := h x (List.mem_cons_self ..)
      obtain ⟨W', -, f⟩ := upFamily_capMoves.slide (R := R) hc hslide G rfl
      obtain ⟨e₁⟩ := f hx hslide.range.2.1 0 0
      obtain ⟨W₀, ⟨eW⟩, hfW, -⟩ := (upFamily R (N - 2)).hasModel_word hc W'
      have hW₀ := boundedAbove_of_finite_support hfW
      obtain ⟨e₂⟩ := nonempty_homotopyEquiv_stackComplex hc
        ((upFamily R (N - 2)).boundedAbove_word hc W') (boundedAbove_oneSummand _ _) hW₀
        (boundedAbove_oneSummand _ _) ⟨eW⟩ ⟨HomotopyEquiv.refl
          (CrossingFamily.CapMoves.capComplex R (ComplexShape.up ℤ) p hslide.range.2.1
            (0 - (d : ℤ)) (0 + -1 * (t : ℤ)))⟩
      obtain ⟨o⟩ := nonempty_stack_oneSummand hc (-1) 0 Z
        (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram N x hx)) 0)
      let o' := o ≪≫ (eqToIso (by rw [add_zero]) : _ ≅ oneSummand (ComplexShape.up ℤ) (-1) _) ≪≫
        oneSummandMapIso (-1) eZ
      have hcap := boundedAbove_oneSummand (c := ComplexShape.up ℤ) 0
        (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram N x hx)) 0)
      have hZ := boundedAbove_oneSummand (c := ComplexShape.up ℤ) (-1) Z
      obtain ⟨α⟩ := nonempty_stackComplex_assoc (hc := hc) hZ hcap hG
      have hB : HasModel (fun _ => BottomTurnback k) (stackComplex hc
          (oneSummand (ComplexShape.up ℤ) 0
            (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram N x hx)) 0))
          ((upFamily R N).word hc G) hcap hG) := by
        refine (HasModel.self (finite_support_stackComplex hc hW₀ (boundedAbove_oneSummand _ _)
          hfW (finite_support_oneSummand _ _)) fun r z => ?_).of_homotopyEquiv (e₁.trans e₂).symm
        obtain ⟨i, a, j, b, -, hz⟩ := exists_summand_stackComplex hc _ _ r z
        rw [hz]
        exact BottomTurnback.stackObj _ (bottomTurnback_cap hslide.range.2.1 hp _)
      have hB' := HasModel.stackBot hc (G' := fun _ => BottomTurnback k) hZ
        (boundedAbove_stackComplex hc hcap hG) (finite_support_oneSummand _ _)
        (fun _ a _ Y hY => hY.stackObj _) hB
      exact hB'.of_homotopyEquiv ((HomotopyEquiv.ofIso α.symm).trans (HomotopyEquiv.ofIso
        (stackComplexMapIso hc (boundedAbove_stackComplex hc hZ hcap) hG hV hG o' (Iso.refl _))))
    -- the crossing above the rest
    obtain ⟨Q, t, hf, hP, ⟨e⟩⟩ := isFiniteExtension_word_append G U fun y hy =>
      h y (List.mem_cons_of_mem x hy)
    have hQ := boundedAbove_of_finite_support hf
    have ht : boundedAbove (twistedSum t) := boundedAbove_twistedSum t hG hQ
    obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex hc hσ hUG hσ ht
      ⟨HomotopyEquiv.refl _⟩ ⟨e⟩
    have hs : boundedAbove (twistedSum s.twist) := boundedAbove_twistedSum _ hid hV
    refine h₁.trans ((IsFiniteExtension.of_splitting
      (stackSplittingBot hc (twistedSumSplitting t) hG hQ ht hσ) ?_).congr
        (HomotopyEquiv.refl _) E.symm)
    refine (HasModel.self (finite_support_stackComplex hc hs hQ ?_ hf)
      fun r z => ?_).of_homotopyEquiv
      (HomotopyEquiv.ofIso (stackComplexMapIso hc hs hQ hσ hQ s.iso.symm (Iso.refl Q)))
    · refine ((finite_support_oneSummand (c := ComplexShape.up ℤ) 0
        (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id N)) 0)).union
          (finite_support_oneSummand (c := ComplexShape.up ℤ) (-1)
            (crossingObj R (x : ℕ) hx true false (-1)))).subset ?_
      rintro i ⟨y | y⟩
      exacts [Or.inl ⟨y⟩, Or.inr ⟨y⟩]
    · obtain ⟨i, a, j, b, -, hz⟩ := exists_summand_stackComplex hc _ _ r z
      rw [hz]
      exact (hP j b).stackObj _

/-- **A run of crossings on the strands from the left above a grid.** -/
theorem isFiniteExtension_chain_grid (n m : ℕ) :
    IsFiniteExtension (BottomTurnback n)
      (braidWordComplex R (finWord (n + m - 1) (gridWord n m)))
      (braidWordComplex R (finWord (n + m - 1) (List.range' m (n - 1) ++ gridWord n m))) := by
  rw [show finWord (n + m - 1) (List.range' m (n - 1) ++ gridWord n m) =
    finWord (n + m - 1) (List.range' m (n - 1)) ++ finWord (n + m - 1) (gridWord n m) from
      List.filterMap_append]
  rw [← upFamily_word, ← upFamily_word]
  refine isFiniteExtension_word_append _ _ fun x hx => ?_
  have hu : ∀ y ∈ List.range' m (n - 1), y < n + m - 1 := fun y hy => by
    have := List.mem_range'_1.1 hy
    omega
  have hxu : (x : ℕ) ∈ List.range' m (n - 1) :=
    map_val_finWord hu ▸ List.mem_map_of_mem (f := Fin.val) hx
  obtain ⟨hx₁, hx₂⟩ := List.mem_range'_1.1 hxu
  refine ⟨(x : ℕ) - m, gridWord (n - 2) m, m, m, (show (x : ℕ) - m + 1 < n by omega), ?_⟩
  rw [map_val_finWord fun y hy => by have := lt_of_mem_gridWord y hy; omega]
  exact (TwistSlide.slide_gridWord_right (N := n + m) (i := (x : ℕ) - m) (by omega) m
    le_rfl).congr (by omega) rfl rfl rfl rfl rfl

end BarNatan

end
