/-
The signs of the values of a step and of the same step beside a still record.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.UnionSign
import Canon.Lasagna.KhovanovTheory.Proofs.IntegralFunctor
import Canon.Lasagna.KhovanovTheory.Proofs.Split.Beside

/-!
# The signs of a step beside a still record

The value of a cobordism that shows a step is a sign times the map of the step, and the sign is
fixed by the value of the entry of the step at the colours on the left and by the phases.  For the
step beside a still record the entry is multiplied by a sign and the phases by that of the still
record, so the two values differ from the two maps by signs with that sign as quotient.

## Main results

* `Lasagna.DrawnRecord.exists_sign_value_beside`.
-/

noncomputable section

open CategoryTheory BarNatan
open scoped Manifold

namespace Lasagna.DrawnRecord

variable (so : StateOrders) {X X' Y : DrawnRecord} {W W' : OrientedTangleDiagram []}
  (u : X.diagram.Union Y.diagram W) (u' : X'.diagram.Union Y.diagram W') (h : X.IsLeftOf Y)
  (h' : X'.IsLeftOf Y)

/-- **The signs of a shown step and of the same step beside a still record.** -/
theorem exists_sign_value_beside {σ : MovieStep X.diagram X'.diagram} {τ : MovieStep W W'}
    {E : Knot.LinkCobordism X.link X'.link}
    {E' : Knot.LinkCobordism (X.beside Y u h).link (X'.beside Y u' h').link}
    (hσ : σ.toKnot.IsShownBy X.frame X'.frame E)
    (hτ : τ.toKnot.IsShownBy (X.beside Y u h).frame (X'.beside Y u' h').frame E') {c : ℤ}
    (hc : c * c = 1)
    (hentry : ∀ z : Cob3.freeOf
          (X.diagram.smoothing (X.diagram.toCode.1.orientedState X.diagram.toCode.2)) ⟶
        Cob3.freeOf (X'.diagram.smoothing (X'.diagram.toCode.1.orientedState X'.diagram.toCode.2)),
      (Cob3l.quotient 0).map z = σ.entry (X.diagram.toCode.1.orientedState X.diagram.toCode.2)
          (X'.diagram.toCode.1.orientedState X'.diagram.toCode.2) →
        τ.entry
            (u.state (X.diagram.toCode.1.orientedState X.diagram.toCode.2)
              (Y.diagram.toCode.1.orientedState Y.diagram.toCode.2))
            (u'.state (X'.diagram.toCode.1.orientedState X'.diagram.toCode.2)
              (Y.diagram.toCode.1.orientedState Y.diagram.toCode.2)) =
          c • (Cob3l.quotient 0).map
            ((Finsupp.mapDomain (fun C => (C.disjointUnion (Y.diagram.cubeCob
                (Y.diagram.toCode.1.orientedState Y.diagram.toCode.2)
                (Y.diagram.toCode.1.orientedState Y.diagram.toCode.2))).transport
                (u.smoothingIso _ _) (u'.smoothingIso _ _))
              (z : BarNatan.Cobordism _ _ →₀ ℤ) : BarNatan.Cobordism _ _ →₀ ℤ) :
              Cob3.freeOf _ ⟶ Cob3.freeOf _)) :
    ∃ ε : ℤˣ,
      (∀ r, value so X X' E r =
        (ε : ℤ) • (((Movie.nil X.diagram).snoc σ).homologyMap khFunctor so r).hom) ∧
      ∀ r, value so (X.beside Y u h) (X'.beside Y u' h') E' r =
        ((ε : ℤ) * c) • (((Movie.nil W).snoc τ).homologyMap khFunctor so r).hom := by
  obtain ⟨ε, hE, hε⟩ := ClarkMorrisonWalker.exists_isIntegralValue_stepSign (so := so) hσ
  obtain ⟨ε', hE', hε'⟩ := ClarkMorrisonWalker.exists_isIntegralValue_stepSign (so := so) hτ
  have hp := ClarkMorrisonWalker.stepPairing_union (so := so) u u' X.shows' X'.shows'
    (X.beside Y u h).shows' (X'.beside Y u' h').shows' hentry
  have hZ := u.recordPhase_eq X.shows' Y.shows' (X.beside Y u h).shows'
  have hZ' := u'.recordPhase_eq X'.shows' Y.shows' (X'.beside Y u' h').shows'
  erw [hp, hZ, hZ', Units.val_mul, Units.val_mul] at hε'
  have hne : ClarkMorrisonWalker.stepPairing so σ X.frame X'.frame *
      (ClarkMorrisonWalker.recordPhase X.diagram X.frame : GaussianInt) ≠ 0 := fun h0 =>
    (ClarkMorrisonWalker.recordPhase X'.diagram X'.frame).ne_zero
      (hε.symm.trans (by rw [mul_assoc, h0, mul_zero]))
  have hsign : (ε' : ℤ) = (ε : ℤ) * c := by
    have h1 : ((ε' : ℤ) * c : GaussianInt) = ((ε : ℤ) : GaussianInt) :=
      mul_right_cancel₀ hne (mul_right_cancel₀
        (ClarkMorrisonWalker.recordPhase Y.diagram Y.frame).ne_zero (by
          linear_combination hε' -
            (ClarkMorrisonWalker.recordPhase Y.diagram Y.frame : GaussianInt) * hε))
    have h2 : (ε' : ℤ) * c = ε := by exact_mod_cast h1
    linear_combination c * h2 - (ε' : ℤ) * hc
  refine ⟨ε, fun r => congrFun ((isIntegralValue_value so E).eq hE) r, fun r => ?_⟩
  rw [← hsign]
  exact congrFun ((isIntegralValue_value so E').eq hE') r

end Lasagna.DrawnRecord

end
