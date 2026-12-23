/-
A cabled curl in a box is a curl in the diagram.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlCable
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlComplex
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlShift
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlTangle
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.RefineHole

/-!
# A cabled curl in a box against a curl in the diagram

The complex of a cabled curl stacked below a box is the operation of a diagram with this box and a
grid of crossings, moved in both degrees.  Put into a box of the cut cable it gives the cut cable
of the code with a negative curl on the component of the box.

## Main results

* `Diagram.PD.nonempty_cutCableComplex_curlAt`: the complexes.
* `Diagram.PD.exists_curl_insertion`: the code with the curl and its homology.
-/

open CategoryTheory BarNatan BarNatan.ArcDiagram

noncomputable section

namespace BarNatan

variable (R : Type) [CommRing R]

/-- A bottom point of the numbering of the edges. -/
theorem boundaryEquiv_inl {N M : ℕ} (a : Fin N) : boundaryEquiv N M (Sum.inl a) = a.castAdd M :=
  finSumFinEquiv_apply_left a

/-- A top point of the numbering of the edges. -/
theorem boundaryEquiv_inr {N M : ℕ} (p : Fin M) :
    boundaryEquiv N M (Sum.inr p.rev) = p.natAdd N := by
  simp [boundaryEquiv]

/-- **A complex above a cabled curl** is the moved operation of a diagram with a box and a grid
of crossings, with the arcs of the cable of a curl. -/
theorem exists_boxGrid (N : ℕ) :
    ∃ (B : ArcDiagram (Fin (N * N + 1)) (slotSizes (N + N)) (N + N))
      (hB : B.IsDrawable), B.loops = 0 ∧
      (∀ q, B.pair (Sum.inl q) = Sum.inr (Diagram.PD.curlPin N q)) ∧
      (∀ a : Fin N, B.pair (Sum.inr ⟨0, Fin.castAdd N a⟩) =
        Sum.inr ⟨(finProdFinEquiv (a, (⟨0, Fin.pos a⟩ : Fin N))).succ, (3 : Fin 4)⟩) ∧
      (∀ a a' b : Fin N, (a : ℕ) + 1 = a' →
        B.pair (Sum.inr ⟨(finProdFinEquiv (a, b)).succ, (2 : Fin 4)⟩) =
          Sum.inr ⟨(finProdFinEquiv (a', b)).succ, (0 : Fin 4)⟩) ∧
      (∀ a b b' : Fin N, (b : ℕ) + 1 = b' →
        B.pair (Sum.inr ⟨(finProdFinEquiv (a, b)).succ, (1 : Fin 4)⟩) =
          Sum.inr ⟨(finProdFinEquiv (a, b')).succ, (3 : Fin 4)⟩) ∧
      (∀ a b : Fin N, (a : ℕ) + 1 = N →
        B.pair (Sum.inr ⟨(finProdFinEquiv (a, b)).succ, (2 : Fin 4)⟩) =
          Sum.inr ⟨(finProdFinEquiv (b, a)).succ, (1 : Fin 4)⟩) ∧
      ∀ (Y : CochainComplex (Mat_ (ShiftedDotted R (N + N))) ℤ) (hY : boundedAbove Y),
        Nonempty (stackComplex (Or.inl rfl) Y (curlComplex R N) hY
            (boundedAbove_curlComplex R N) ≅
          shiftedComplex (ShiftedDotted.shiftBy R (N + N) (-((N : ℤ) + N * N)))
            (-((N : ℤ) * N)) (Or.inl rfl)
            (boundedAboveOperation (B.shiftedDotOp hB) (isSlotAdditive_shiftedDotOp R B hB)
              (Or.inl rfl) (curlBoxFamily R N Y (crossingBracket R true))
              (boundedAbove_curlBoxFamily hY (boundedAbove_crossingBracket R true)))) := by
  refine ⟨curlBoxArcs N, isDrawable_curlBoxArcs N, loops_curlBoxArcs N, fun q => ?_, fun a => ?_,
    fun a a' b h => curlBoxArcs_pair_under b h.symm, fun a b b' h => curlBoxArcs_pair_over a h.symm,
    fun a b h => curlBoxArcs_pair_turn b h h, nonempty_stackComplex_curlComplex N⟩
  · induction q using Fin.addCases with
    | left b =>
      rw [← boundaryEquiv_inl, curlBoxArcs_pair_bottom b (a := ⟨0, b.pos⟩) rfl, boundaryEquiv_inl,
        Diagram.PD.curlPin, Fin.addCases_left]
    | right p =>
      rw [← boundaryEquiv_inr, curlBoxArcs_pair_top, boundaryEquiv_inr, Diagram.PD.curlPin,
        Fin.addCases_right]
  · rw [← boundaryEquiv_inl]
    exact curlBoxArcs_pair_box a rfl

end BarNatan

namespace Diagram

namespace PD

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R] {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k)
  (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o) (t : P.Dart ⊕ Fin P.loops)
  (ht : ∀ a, t = Sum.inl a → o.out a = true)

/-- **The complexes with a cabled curl in a box and with a curl in the code**, given the cabled
curl below a box as the operation of one diagram. -/
theorem nonempty_cutCableComplex_curlAt {j : Fin k} (hj : e (curlTarget t) = j)
    (hcut : ∀ a, t = Sum.inl a → ∃ q, cut.dart q = a)
    (B : ArcDiagram (Fin (n j * n j + 1)) (slotSizes (n j + n j)) (n j + n j))
    (hB : B.IsDrawable) (hloops : B.loops = 0)
    (hpin : ∀ q, B.pair (Sum.inl q) = Sum.inr (curlPin (n j) q))
    (hbox : ∀ a : Fin (n j), B.pair (Sum.inr ⟨0, Fin.castAdd (n j) a⟩) =
      Sum.inr ⟨(finProdFinEquiv (a, (⟨0, Fin.pos a⟩ : Fin (n j)))).succ, (3 : Fin 4)⟩)
    (hcol : ∀ a a' b : Fin (n j), (a : ℕ) + 1 = a' →
      B.pair (Sum.inr ⟨(finProdFinEquiv (a, b)).succ, (2 : Fin 4)⟩) =
        Sum.inr ⟨(finProdFinEquiv (a', b)).succ, (0 : Fin 4)⟩)
    (hrow : ∀ a b b' : Fin (n j), (b : ℕ) + 1 = b' →
      B.pair (Sum.inr ⟨(finProdFinEquiv (a, b)).succ, (1 : Fin 4)⟩) =
        Sum.inr ⟨(finProdFinEquiv (a, b')).succ, (3 : Fin 4)⟩)
    (hturn : ∀ a b : Fin (n j), (a : ℕ) + 1 = n j →
      B.pair (Sum.inr ⟨(finProdFinEquiv (a, b)).succ, (2 : Fin 4)⟩) =
        Sum.inr ⟨(finProdFinEquiv (b, a)).succ, (1 : Fin 4)⟩)
    (hstack : ∀ (Y : CochainComplex (Mat_ (ShiftedDotted R (n j + n j))) ℤ) (hY : boundedAbove Y),
      Nonempty (stackComplex (Or.inl rfl) Y (curlComplex R (n j)) hY
          (boundedAbove_curlComplex R (n j)) ≅
        shiftedComplex (ShiftedDotted.shiftBy R (n j + n j) (-((n j : ℤ) + n j * n j)))
          (-((n j : ℤ) * n j)) (Or.inl rfl)
          (boundedAboveOperation (B.shiftedDotOp hB) (isSlotAdditive_shiftedDotOp R B hB)
            (Or.inl rfl) (curlBoxFamily R (n j) Y (crossingBracket R true))
            (boundedAbove_curlBoxFamily hY (boundedAbove_crossingBracket R true)))))
    (X : ∀ l, CochainComplex (Mat_ (ShiftedDotted R (n l + n l))) ℤ) (hX : ∀ l, boundedAbove (X l))
    (hX' : ∀ l, boundedAbove (Function.update X j (stackComplex (Or.inl rfl) (X j)
      (curlComplex R (n j)) (hX j) (boundedAbove_curlComplex R (n j))) l)) :
    Nonempty (cutCableComplex e n hn cut (Function.update X j (stackComplex (Or.inl rfl) (X j)
        (curlComplex R (n j)) (hX j) (boundedAbove_curlComplex R (n j)))) hX' ≅
      shiftedComplex (ShiftedDotted.shiftBy R 0 (-((n j : ℤ) + n j * n j)))
        (-((n j : ℤ) * n j)) (Or.inl rfl)
        (cutCableComplex ((curlComponentEquiv t).trans e) n hn (curlCutPoints t cut ht) X hX)) := by
  obtain ⟨α⟩ := hstack (X j) (hX j)
  refine nonempty_boundedAboveOperation_refineHole (cutCable e n hn cut)
    (isDrawable_cutCable e n hn cut) (i₀ := toLex (Sum.inr j)) B hB (curlPin (n j)) hpin
    (curlHole e n t hj) (cutSizes_curlHole e n t hj) _
    (isDrawable_cutCable ((curlComponentEquiv t).trans e) n hn (curlCutPoints t cut ht))
    (cutCable_curlAt_pair_outer e hn t cut ht hj hcut)
    (fun y y' hy =>
      cutCable_curlAt_pair_inner e hn t cut ht hj B hpin hbox hcol hrow hturn y y' hy)
    ((loops_cutCable_curlAt e hn t cut ht).trans (by rw [hloops]; rfl))
    (Or.inl rfl) _ _ _ (boundedAbove_cutSlots R _ n hX') _
    (boundedAbove_cutSlots R _ n hX) (curlBoxFamily R (n j) (X j) (crossingBracket R true))
    (boundedAbove_curlBoxFamily (hX j) (boundedAbove_crossingBracket R true)) (fun i hi => ?_)
    (fun x => ?_)
    (eqToIso (Function.update_self _ _ _) ≪≫ α)
  · match i, hi with
    | Sum.inl c, _ =>
      exact heq_of_eq (congrArg (crossingBracket R) (oddOver_curlHole_old e t hj c))
    | Sum.inr l, hl =>
      show HEq (X l) (Function.update X j _ l)
      rw [Function.update_of_ne fun h => hl (congrArg (fun l => toLex (Sum.inr l)) h)]
  · induction x using Fin.cases with
    | zero => exact HEq.rfl
    | succ m =>
      exact heq_of_eq (congrArg (crossingBracket R) (oddOver_curlHole_new e t hj m).symm)

/-- **A negative curl in the diagram is a cabled curl in a box**: for every component there is a
code with one negative curl more on it whose homology with any boxes is that of the code with a
cabled curl below the box of the component, a shift of the quantum degree apart. -/
theorem exists_curl_insertion
    (j : Fin k) :
    ∃ (P' : PD) (o' : P'.Orientation) (e' : P'.Component ≃ Fin k) (cut' : P'.CutPoints o'),
      (∃ d : P'.Dart, P'.edge d = P'.rot d ∧ o'.out d = false ∧
        P'.isOver (P'.rot d) = false ∧ e' (P'.componentOf d) = j ∧
        P'.ErasesCarryingTo [d.1] P (LabelledCode.track ⟨P', o', e', e'.injective⟩)
          (LabelledCode.track ⟨P, o, e, e.injective⟩)) ∧
      ∀ (X : ∀ l, CochainComplex (Mat_ (ShiftedDotted R (n l + n l))) ℤ)
        (hX : ∀ l, boundedAbove (X l))
        (hX' : ∀ l, boundedAbove (Function.update X j (stackComplex (Or.inl rfl) (X j)
          (curlComplex R (n j)) (hX j) (boundedAbove_curlComplex R (n j))) l)) (i q : ℤ),
        Nonempty (boxedHomology e' n hn cut' X hX i q ≅
          boxedHomology e n hn cut (Function.update X j (stackComplex (Or.inl rfl) (X j)
            (curlComplex R (n j)) (hX j) (boundedAbove_curlComplex R (n j)))) hX' i
            (q + (n j : ℤ) * ((n j : ℤ) - 1))) := by
  obtain ⟨t, hj, ht, hcut⟩ : ∃ t : P.Dart ⊕ Fin P.loops, e (curlTarget t) = j ∧
      (∀ a, t = Sum.inl a → o.out a = true) ∧ ∀ a, t = Sum.inl a → ∃ q, cut.dart q = a := by
    obtain ⟨c, rfl⟩ := e.surjective j
    rcases c with q | l
    · refine ⟨Sum.inl (cut.dart q), congrArg e (congrArg Sum.inl (cut.mk_dart q)),
        fun a h => Sum.inl_injective h ▸ cut.out_dart q, fun a h => ⟨q, Sum.inl_injective h⟩⟩
    · exact ⟨Sum.inr l, rfl, fun a h => absurd h Sum.inr_ne_inl,
        fun a h => absurd h Sum.inr_ne_inl⟩
  obtain ⟨B, hB, hloops, hpin, hbox, hcol, hrow, hturn, hstack⟩ := exists_boxGrid R (n j)
  refine ⟨P.curlAt t, curlOrientation t o ht, (curlComponentEquiv t).trans e,
    curlCutPoints t cut ht, ⟨(Fin.last P.numCrossings, 1), curlEdge_last_one _, ?_, ?_, ?_,
      erasesCarryingTo_curlAt t e e.injective ht⟩, fun X hX hX' i q =>
    nonempty_colouredHomology_iso_of_curlAt e n hn cut t ht hj hX hX'
      (nonempty_cutCableComplex_curlAt e n hn cut t ht hj hcut B hB hloops hpin hbox hcol hrow
        hturn hstack X hX hX') i q⟩
  · rw [curlOrientation_out_last]; decide
  · exact (curlAt_isOver_last t ((1 : ZMod 4) + 1)).trans (decide_eq_false (by decide))
  · rw [Equiv.trans_apply, curlComponentEquiv_componentOf, curlDartComponent_last, hj]

end PD

end Diagram

end
