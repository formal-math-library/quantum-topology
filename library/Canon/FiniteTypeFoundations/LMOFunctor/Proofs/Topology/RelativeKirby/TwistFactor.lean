/-
A twist pair factors through the turned cable with an encircling circle.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Twist.AffineChart
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Twist.RowPosition
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Twist.Slabs
import Canon.Lemmas.StatementNotions.BlowDown.EncircledSlab

/-!
# A twist pair factors through the turned cable with an encircling circle

The two tangles of a twist pair are, after one circle of the first is given the sense of the
twist, the values of two morphisms of the presented ribbon category that differ by the factor
`twistedCircle` only.

Route: standard position, row position, cut into slabs, the class of the encircled slab.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsTwistPair.exists_factorisation`
-/

open CategoryTheory MonoidalCategory
open TangleB (RibbonCat FramedHom)

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {a k : ℕ}

/-- An isotopy with fixed ends can be run with circles of the first tangle reversed; no arc is
reversed then. -/
theorem exists_fixedEndIsotopic_reverse_circles {T T' : FramedTangleB a k}
    (h : T.FixedEndIsotopic T') (r : Fin k → Bool) :
    ∃ r', (T.reverse (fun _ => false) r).FixedEndIsotopic (T'.reverse (fun _ => false) r') := by
  obtain ⟨s', r', h'⟩ := h.exists_reverse (fun _ => false) r
  suffices hs : s' = fun _ => false by
    subst hs
    exact ⟨r', h'⟩
  funext i
  refine TangleB.IsReparam.eq_false_of_reverse_of_faceWord_eq (T := T'.toTangleB)
    (TangleB.IsReparam.refl (T'.toTangleB.reverse s' r')) (fun top => ?_) i
  cases top
  · exact h'.isotopic.freeEndIsotopic.botWord_eq.symm.trans h.isotopic.freeEndIsotopic.botWord_eq
  · exact h'.isotopic.freeEndIsotopic.topWord_eq.symm.trans h.isotopic.freeEndIsotopic.topWord_eq

/-- **A twist pair factors through the turned cable with an encircling circle.** -/
theorem IsTwistPair.exists_factorisation {S : FramedTangleB a (k + 1)}
    {S' : FramedTangleB a k} (h : IsTwistPair S S') :
    ∃ (r : Fin (k + 1) → Bool) (ε : ℤ) (v t w p : List Bool)
      (L : RibbonCat.ofList v ⟶ RibbonCat.ofList w ⊗ RibbonCat.ofList p)
      (U : RibbonCat.ofList w ⊗ RibbonCat.ofList p ⟶ RibbonCat.ofList t),
      (ε = 1 ∨ ε = -1) ∧
      (FramedHom.stacking.real
        (L ≫ RibbonCat.twistedCircle ε w ▷ RibbonCat.ofList p ≫ U)).IsClassOf
          (S.reverse (fun _ => false) r) ∧
      (FramedHom.stacking.real (L ≫ U)).IsClassOf S' := by
  obtain ⟨S₁, S₁', j, ε, x₀, r₀, z₀, d₀, h1, h1', hstd⟩ := h.exists_standard
  obtain ⟨S₂, S₂', j₁, x₁, r₁, z₁, d₁, cable, Rc, h2, h2', hS⟩ := hstd.exists_row
  obtain ⟨rv, v, t, w, p, L, U, hLU, hLU'⟩ :=
    hS.exists_factorisation_of_model fun X hw hh hoc hfr =>
      StatementNotions.BlowDown.isClassOf_encircled hS.sign hS.sorted hS.cable_mem
        (hw.symm ▸ hS.right_mem) hS.pos.1 hS.pos.2.1 hS.inside.1 (hw.symm ▸ hS.inside.2.1)
        hS.pos.2.2 (by linarith [hS.pos.2.2]) hh hoc hfr
  obtain ⟨r, hr⟩ := exists_fixedEndIsotopic_reverse_circles (h1.trans h2).symm rv
  exact ⟨r, ε, v, t, w, p, L, U, hS.sign,
    hLU.of_freeEndIsotopic hr.isotopic.freeEndIsotopic,
    hLU'.of_freeEndIsotopic (h1'.trans h2').symm.isotopic.freeEndIsotopic⟩

end FiniteTypeFoundations.RelativeKirby

end
