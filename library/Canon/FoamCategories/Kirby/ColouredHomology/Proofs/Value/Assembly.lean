/-
Kirby-coloured homology as the sum over parities of cabled homologies.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Presentations.Change
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Assembly
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.SphereTubes
import Canon.Lemmas.Lasagna.CabledHomology.TubeInvariance

/-!
# Kirby-coloured homology in terms of cabled homology

The value at the Kirby colour is the product over the parities of the values at the halves.  The
presentation of a framed link can be chosen so that an isotopy of the sphere carries a given
framing tube to it, and cabled homology does not notice the isotopy.  So it is enough to compare,
for tubes of links of space, the value at the halves with cabled homology.

## Main results

* `FoamCat.KirbyColour.hasCabledValue_of_halves`: the reduction to the halves.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Lasagna
open scoped Manifold

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- **Kirby-coloured homology is the sum over parities of cabled homologies**, if along each tube
of space the value at the halves of each parity is the cabled homology at its class. -/
theorem hasCabledValue_of_halves (A : Theory.{0} k 2)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (d : (Fin n → ZMod 2) → ℤ × ℤ)
    (halves : ∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (T : Knot.Tube K)
      (Φ : MultilinearFunctor k n), IsCablingFunctor A T Φ d →
      ∀ {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)},
      IsColourExtension Φ.toFunctor Ψ → ∀ (a : Fin n → Fin 2) (p : ℤ × ℤ),
        Nonempty (((Ψ ⋙ GradedObject.eval p).obj fun l => kirbyColourPart k (a l).val) ≃ₗ[k]
          ↥(CabledHomology.gradedPiece A T.toSphere (fun i => ((a i).val : ℤ))
            (p - d fun i => ((a i).val : ZMod 2))))) :
    HasCabledValue A L d := by
  intro T hT H hH p
  obtain ⟨K, T', Ξ, hK, hfr, hi, hΞ⟩ := exists_spaceTube_carried L hT
  obtain ⟨Φ, hΦ, Ψ, hΨ, hH'⟩ := hH.exists_cablingFunctor T' hK hfr
  simp only [Finset.notMem_empty, ↓reduceIte] at hH'
  exact ⟨((hH' p).some ≪≫ (nonempty_kirbyValue_iso hΨ p).some).toLinearEquiv.trans
    (LinearEquiv.piCongrRight fun a =>
      ((nonempty_partsValue_iso hΨ p fun l => (a l).val).some.symm.toLinearEquiv.trans
        (halves K T' Φ hΦ hΨ a p).some).trans
      (CabledHomology.nonempty_gradedPiece_equiv_of_isotopic A _ hi hΞ _).some.symm)⟩

end FoamCat.KirbyColour

end
