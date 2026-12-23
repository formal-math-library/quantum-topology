/-
A disoriented smoothing without circles and marks is a nonzero object.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ClosedValue

/-!
# Smoothings without curves

The empty surfaces to and from a smoothing without circles and marks glue to a closed surface of
value one, so the identity of such a smoothing is not zero modulo the local relations.

## Main statements

* `ClarkMorrisonWalker.DisCob.id_ne_zero_of_isEmpty`: the identity is not zero.
-/

namespace ClarkMorrisonWalker

open CategoryTheory

/-- The surface with nothing in it between two smoothings without curves. -/
def emptySurface (S T : DisorientedSmoothing) [IsEmpty (EndMark S T)] [IsEmpty S.Circle]
    [IsEmpty T.Circle] : DisorientedSurface S T where
  Seam := PEmpty
  Region := PEmpty
  seamOf := isEmptyElim
  regionOf := isEmptyElim
  regionOf_step p := isEmptyElim p
  euler := PEmpty.elim
  dots := PEmpty.elim
  seam_ends z := z.elim
  exists_genus r := r.elim

namespace DisCob

variable {R : Type} [CommRing R] [Algebra R (ZMod 2)] (ω : Rˣ)

/-- The identity of a smoothing without circles and marks is not zero. -/
theorem id_ne_zero_of_isEmpty (S : DisorientedSmoothing) [IsEmpty S.Circle] [IsEmpty S.Source]
    [IsEmpty S.Sink] : 𝟙 (of S : DisCob R ω) ≠ 0 := by
  intro h
  have : IsEmpty (EndMark DisorientedSmoothing.empty S) :=
    ⟨fun m => m.elim (fun a => a.elim PEmpty.elim PEmpty.elim) (fun b => b.elim isEmptyElim isEmptyElim)⟩
  have : IsEmpty (EndMark S DisorientedSmoothing.empty) :=
    ⟨fun m => m.elim (fun a => a.elim isEmptyElim isEmptyElim) (fun b => b.elim PEmpty.elim PEmpty.elim)⟩
  have : IsEmpty DisorientedSmoothing.empty.Circle := inferInstanceAs (IsEmpty PEmpty)
  let e := emptySurface DisorientedSmoothing.empty S
  let e' := emptySurface S DisorientedSmoothing.empty
  have hzero : (ofCobordism ((DisorientedCobordism.mk e).comp (DisorientedCobordism.mk e')) :
      (of DisorientedSmoothing.empty : DisCob R ω) ⟶ of DisorientedSmoothing.empty) = 0 := by
    rw [← ofCobordism_comp, ← Category.comp_id (ofCobordism (DisorientedCobordism.mk e)), h,
      Limits.comp_zero, Limits.zero_comp]
  refine ofCobordism_notMem_ofDegree ω one_ne_zero _ ?_ (hzero ▸ Submodule.zero_mem _)
  have : IsEmpty (e.comp e').Region :=
    ⟨fun c => Quot.inductionOn c fun r => r.elim PEmpty.elim PEmpty.elim⟩
  have : IsEmpty (e.comp e').Component :=
    ⟨fun c => Quot.inductionOn c isEmptyElim⟩
  refine if_pos ⟨?_, isEmptyElim⟩
  rw [Nat.card_of_isEmpty]
  show ∑ᶠ r, (e.comp e').euler r - _ = _
  rw [finsum_of_isEmpty, Nat.card_of_isEmpty]
  simp

end DisCob

end ClarkMorrisonWalker
