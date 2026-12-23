/-
Compatibility with trivialisations of Serre automorphisms in the two encodings.
-/
import Canon.Bridge.Proofs.Bord2.CalabiYau.Serre
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauBicategory
import Canon.Lemmas.Bicategory.CalabiYauHom

/-!
# Compatibility with trivialisations in the two encodings

Lifts of a 1-cell to the duals for `Canon.Bridge.symMonData C` are transports of duality data in
`C`. Hence an equivalence is compatible with trivialisations of Serre automorphisms in `C` exactly
when some lift of it to the duals makes the square of the unbundled structure commute.

## Main definitions and results

* `Canon.Bridge.fromEvalLift`: a lift to the duals as a transport of duality data.
* `Canon.Bridge.isCompatible_iff_exists_evalLift`: the two notions of compatibility agree.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

variable {C : SymMonBicat.{w, v, u}}

attribute [local instance] symMonData

/-- A lift of a 1-cell to the duals, as a transport of duality data along it. -/
def fromEvalLift {D D' : C.AdjointDualPair} {f : D.pair.left ⟶ D'.pair.left}
    (l : SerreData.EvalLift f (toSerreData C D) (toSerreData C D')) : D.TransportAlong D' f :=
  ⟨l.dualMap, (ρ_ _).symm ≪≫ l.evSquare.symm, l.evRightSquare.symm ≪≫ λ_ _, by
    simpa using l.isMate⟩

/-- A lift is recovered from its transport. -/
theorem toEvalLift_fromEvalLift {D D' : C.AdjointDualPair} {f : D.pair.left ⟶ D'.pair.left}
    (l : SerreData.EvalLift f (toSerreData C D) (toSerreData C D')) :
    toEvalLift (fromEvalLift l) = l := by
  obtain ⟨g, e, e', hm⟩ := l
  simp only [toEvalLift, fromEvalLift, SymMonBicat.AdjointDualPair.TransportAlong.evSq,
    SymMonBicat.AdjointDualPair.TransportAlong.evRSq,
    SymMonBicat.AdjointDualPair.TransportAlong.right,
    SymMonBicat.AdjointDualPair.TransportAlong.evIso,
    SymMonBicat.AdjointDualPair.TransportAlong.evRIso]
  congr 1 <;> ext <;> simp

/-- An equivalence is compatible with trivialisations in a bundled structure exactly when some
lift of it to the duals is compatible with them in the unbundled structure. -/
theorem isCompatible_iff_exists_evalLift {X Y : C.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (hf : Bicategory.IsEquivalence f) :
    X.IsCompatible Y f ↔
      ∃ l : SerreData.EvalLift f (toSerreData C X.dual) (toSerreData C Y.dual),
        BicatSquare.IsCompatible (serreSquare l).symm (BicatSquare.id f) X.triv Y.triv := by
  have key : ∀ T : X.dual.TransportAlong Y.dual f,
      BicatSquare.IsCompatible (serreSquare (toEvalLift T)).symm (BicatSquare.id f) X.triv
          Y.triv ↔
        f ◁ Y.triv.hom ≫ (ρ_ f).hom = T.serreNaturality.hom ≫ X.triv.hom ▷ f ≫ (λ_ f).hom := by
    intro T
    simp only [BicatSquare.IsCompatible, serreSquare, serrePasting_toEvalLift,
      BicatSquare.id, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq]
    rfl
  constructor
  · intro h
    obtain ⟨T⟩ := SymMonBicat.AdjointDualPair.nonempty_transportAlong
      (D := X.dual) (D' := Y.dual) hf
    exact ⟨toEvalLift T, (key T).2 (h.eq_of_transport T)⟩
  · rintro ⟨l, hl⟩
    rw [← toEvalLift_fromEvalLift l] at hl
    exact .of_transport hf _ ((key _).1 hl)

end Canon.Bridge
