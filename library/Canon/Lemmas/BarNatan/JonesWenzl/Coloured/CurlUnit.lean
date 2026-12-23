/-
A cabled curl is the identity up to finitely many turnbacks.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ClosureComplex
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlDepth
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.PadCrossings
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedStacks
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TraceComposition
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TraceTurnback

/-!
# The cabled curl is the identity up to turnbacks

The strands of the partial trace of a grid are closed one at a time.  The crossing at the closed
strand becomes the identity shifted by `1`, and the other crossings of its chain are resolved
upwards from the grid, each turnback sliding down to an arc between bottom points.

## Main results

* `BarNatan.nonempty_traceComplex_kink_word`: one strand closed.
* `BarNatan.isFiniteExtension_traceWord_gridWord`: the trace of a grid.
* `BarNatan.exists_curlComplex_unit`: the cabled curl.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)
open TwistedSum
open ShiftedDotted (shiftBy)

attribute [local instance] additive_mapMat

variable (R : Type) [CommRing R]

/-- The identity tangle in degree `0` with shift `s`. -/
abbrev shiftedId (n : ℕ) (s : ℤ) : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ :=
  oneSummand (ComplexShape.up ℤ) 0
    (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id n)) s)

/-- A turnback of a shifted smoothing on `n` strands. -/
abbrev Turns (n : ℕ) (X : ShiftedDotted R (n + n)) : Prop :=
  HasTurnback (Smoothing.toDiagram (m := n) (n := n) X.smoothing)

variable {R}

/-- **The last strand of a word closed**: the crossing at it becomes a shift by `1`. -/
theorem nonempty_traceComplex_kink_word {N L : ℕ} (hN : L + 1 = N) {u g : List ℕ}
    (hu : ∀ x ∈ u, x < N - 1) (hg : ∀ x ∈ g, x < N - 1) :
    Nonempty (HomotopyEquiv
      (traceComplex (a := N) (b := N) (l := 1)
        (braidWordComplex R (finWord (N + 1 - 1) (u ++ L :: g))))
      (((shiftBy R (N + N) 1).mapMat_.mapHomologicalComplex _).obj
        (braidWordComplex R (finWord (N - 1) (u ++ g))))) := by
  have hc : StepsByOne (ComplexShape.up ℤ) := Or.inl rfl
  have hL : L + 1 < N + 1 := by omega
  rw [show finWord (N + 1 - 1) (u ++ L :: g) =
      finWord (N + 1 - 1) u ++ (⟨L, by omega⟩ : Fin (N + 1 - 1)) :: finWord (N + 1 - 1) g by
    rw [finWord, List.filterMap_append,
      List.filterMap_cons_some (dif_pos (by omega : L < N + 1 - 1))]
    rfl,
    show finWord (N - 1) (u ++ g) = finWord (N - 1) u ++ finWord (N - 1) g from
      List.filterMap_append]
  obtain ⟨w₁⟩ := (upFamily R (N + 1)).nonempty_word_append hc (finWord (N + 1 - 1) u)
    ((⟨L, by omega⟩ : Fin (N + 1 - 1)) :: finWord (N + 1 - 1) g)
  simp only [upFamily_word] at w₁
  obtain ⟨pu⟩ := nonempty_padRight_braidWord (R := R) N 1 hu
  obtain ⟨pg⟩ := nonempty_padRight_braidWord (R := R) N 1 hg
  let Wu := braidWordComplex R (finWord (N - 1) u)
  let Wg := braidWordComplex R (finWord (N - 1) g)
  let X := crossingComplex R L hL
  have hWu : boundedAbove Wu := boundedAbove_braidWordComplex R _
  have hWg : boundedAbove Wg := boundedAbove_braidWordComplex R _
  have hX : boundedAbove X := boundedAbove_crossingComplex R L hL
  have hPu := boundedAbove_mapMat (padRight R N N 1) hWu
  have hPg := boundedAbove_mapMat (padRight R N N 1) hWg
  have hXg := boundedAbove_stackComplex hc hX hPg
  -- the complexes before tracing
  let e₀ := stackComplexMapIso hc (boundedAbove_braidWordComplex R (finWord (N + 1 - 1) u))
    (boundedAbove_stackComplex hc hX (boundedAbove_braidWordComplex R (finWord (N + 1 - 1) g)))
    hPu hXg pu.symm (stackComplexMapIso hc hX (boundedAbove_braidWordComplex R _) hX hPg
      (Iso.refl _) pg.symm)
  have : (traceFunctor N N 1 R).mapMat_.Additive := additive_mapMat _
  obtain ⟨t₁⟩ := nonempty_traceComplex_stack_top (a := N) (b := N) (c := N) (l := 1) hc Wu
    (stackComplex hc X (((padRight R N N 1).mapMat_.mapHomologicalComplex _).obj Wg) hX hPg)
    hPu hXg hWu (boundedAbove_traceComplex R hXg)
  obtain ⟨t₂⟩ := nonempty_traceComplex_stack_bot (a := N) (b := N) (c := N) (l := 1) hc X Wg
    hX hPg (boundedAbove_traceComplex R hX) hWg
  obtain ⟨k⟩ := nonempty_homotopyEquiv_traceComplex_crossingComplex (R := R) hN
  obtain ⟨k'⟩ := nonempty_homotopyEquiv_stackComplex hc (boundedAbove_traceComplex R hX) hWg
    (boundedAbove_oneSummand 0 _) hWg ⟨k⟩ ⟨HomotopyEquiv.refl Wg⟩
  obtain ⟨s₁⟩ := nonempty_stackComplex_shiftedId_top (R := R) hc 1 hWg
  have hS := boundedAbove_mapMat (shiftBy R (N + N) 1) hWg
  obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex hc hWu (boundedAbove_traceComplex R hXg)
    hWu hS
    ⟨HomotopyEquiv.refl Wu⟩
    ⟨((HomotopyEquiv.ofIso t₂).trans k').trans (HomotopyEquiv.ofIso s₁)⟩
  obtain ⟨s₂⟩ := nonempty_stackComplex_shiftBy_bot (R := R) hc 1 hWu hWg hS
  obtain ⟨w₂⟩ := (upFamily R N).nonempty_word_append hc (finWord (N - 1) u)
    (finWord (N - 1) g)
  simp only [upFamily_word] at w₂
  exact ⟨(((((traceFunctor N N 1 R).mapMat_.mapHomotopyEquiv
    (w₁.trans (HomotopyEquiv.ofIso e₀))).trans (HomotopyEquiv.ofIso t₁)).trans E).trans
      (HomotopyEquiv.ofIso s₂)).trans
        ((shiftBy R (N + N) 1).mapMat_.mapHomotopyEquiv w₂.symm)⟩

variable (R) in
/-- **The trace of a grid** is the shifted identity up to finitely many turnbacks. -/
theorem isFiniteExtension_traceWord_gridWord (n : ℕ) : ∀ m : ℕ, (n = 0 → m = 0) →
    IsFiniteExtension (Turns R n) (shiftedId R n (m : ℤ)) (traceWord R n m (gridWord n m))
  | 0, _ => by
    obtain ⟨e⟩ := nonempty_traceComplex_zero (a := n) (b := n)
      (braidWordComplex R (finWord (n + 0 - 1) (gridWord n 0)))
    exact (IsFiniteExtension.refl _).congr (HomotopyEquiv.refl _)
      (HomotopyEquiv.ofIso (e ≪≫ diagramIsoOneSummand _).symm)
  | m + 1, hn => by
    obtain ⟨n, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by
      have : n ≠ 0 := fun h => Nat.succ_ne_zero m (hn h)
      omega⟩
    have ih := isFiniteExtension_traceWord_gridWord (n + 1) m
      fun h => absurd h (Nat.succ_ne_zero n)
    have hu : ∀ x ∈ List.range' m n, x < n + 1 + m - 1 := fun x hx => by
      have := List.mem_range'_1.1 hx
      omega
    have hg : ∀ x ∈ gridWord (n + 1) m, x < n + 1 + m - 1 := fun x hx => by
      have := lt_of_mem_gridWord x hx
      omega
    obtain ⟨k⟩ := nonempty_traceComplex_kink_word (R := R) (N := n + 1 + m) (L := m + n)
      (by omega)
      hu hg
    obtain ⟨e⟩ := nonempty_traceComplex_succ (a := n + 1) (b := n + 1) (l := m)
      (braidWordComplex R (finWord (n + 1 + (m + 1) - 1) (gridWord (n + 1) (m + 1))))
    have hw : gridWord (n + 1) (m + 1) = List.range' m n ++ (m + n) :: gridWord (n + 1) m := by
      rw [gridWord, List.range'_concat, List.append_assoc, Nat.one_mul]
      rfl
    have : (traceFunctor (n + 1) (n + 1) m R).mapMat_.Additive := additive_mapMat _
    have h₁ := (isFiniteExtension_chain_grid (R := R) (n + 1) m).map
      (traceFunctor (n + 1) (n + 1) m R) (P' := Turns R (n + 1))
      fun X hX => hasTurnback_traceFunctor X hX
    have h₂ := (ih.trans h₁).map (shiftBy R (n + 1 + (n + 1)) 1) (P' := Turns R (n + 1))
      fun X hX => hX
    refine h₂.congr (HomotopyEquiv.ofIso (shiftByOneSummandIso 0 1 (m : ℤ) _ ≪≫
      eqToIso (by rw [Nat.cast_succ]))) ?_
    refine (HomotopyEquiv.ofIso (traceComplexShiftByIso 1 _).symm).trans ?_
    refine ((traceFunctor (n + 1) (n + 1) m R).mapMat_.mapHomotopyEquiv k.symm).trans
      (HomotopyEquiv.ofIso ?_)
    rw [← hw]
    exact e.symm

variable (R) in
/-- **A cabled curl is the unshifted identity up to finitely many turnbacks.** -/
theorem exists_curlComplex_unit (n : ℕ) :
    ∃ (Q : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ) (t : Twist (idSummand R n) Q),
      {i | Nonempty (Q.X i).ι}.Finite ∧
      (∀ i x, HasTurnback ((Q.X i).X x).smoothing.toDiagram) ∧
      Nonempty (HomotopyEquiv (curlComplex R n) (twistedSum t)) := by
  obtain ⟨e⟩ := nonempty_stackComplex_shiftedId_top (R := R) (sh := ComplexShape.up ℤ)
    (Or.inl rfl)
    (-(n : ℤ)) (boundedAbove_traceWord R n n (gridWord n n))
  exact ((isFiniteExtension_traceWord_gridWord R n n fun h => h).map
    (shiftBy R (n + n) (-(n : ℤ))) (P' := Turns R n) fun X hX => hX).congr
      (HomotopyEquiv.ofIso (shiftByOneSummandIso 0 (-(n : ℤ)) (n : ℤ) _ ≪≫
        eqToIso (by rw [add_neg_cancel]))) (HomotopyEquiv.ofIso e.symm)

end BarNatan

end
