import Canon.Bridge.Proofs.CGP.Picture.WordsDrawn
import Canon.Bridge.Proofs.CGP.Torsion.EulerCanonical
import Canon.Bridge.Proofs.CGP.Torsion.EulerReading
import Canon.Bridge.Proofs.CGP.Torsion.GeneralValue
import Canon.Bridge.Proofs.CGP.Torsion.ValueAssembly
import Canon.CGP.ReducedInvariant.Statements
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Proofs.Comparison

/-!
# The invariant `Z₂` is the refined torsion, up to a root of unity: the proof

Torsion, invariant and quadratic correction are read in the other part of the library, where the formula is
proved.
-/

namespace CGP

open QuantumGroup UnrolledSl2 AlgebraicTopology
open scoped Manifold ContDiff

/-- The torsion twisted by the class is the invariant at `r = 2` times a root of unity.

Route: the source takes a computable surgery presentation, inserts Turaev's surgery formula for
the torsion, turns charges into Chern vectors, compares the product with the value of the
invariant by its formula through the Alexander–Conway function, identifies the last factor by
formula (27), and takes the independence of (27) of the presentation from Deloup and Massuyeau.
Here the computation with charges is the theorem `Canon.turaevTorsion_eq_renormalizedTwo_proved` of
the other part of the library: the presentation and its value are
`Canon.ColouredTriple.exists_isRenormalizedTwo_ofClosed` and
`Canon.ColouredTriple.IsRenormalizedTwo.exists_closedFormula`, the charges
`Canon.Link.IsSurgeryGluing.exists_hasCharge` and `Canon.chernVectorOfCharge`, the surgery formula
`Canon.SpatialFramedLink.IsMeridianLift.isTuraevTorsion_of_hasCharge` and the independence
`Canon.SpatialFramedLink.IsSpincPhase.unique`; departure: these last two are proved there by
cutting along the cores and on presentations in general position instead of cited.  It is carried
to the notions of the statement by `CGP.exists_values_of_copy`: every word is drawn
(`CGP.wordsAreDrawn`); the torsion of the smooth Euler structure is Turaev's torsion
(`SmoothEulerStructure.IsCanonical.exists_torsion_reading`); and the quadratic correction is the
last factor (`FurtherNotions.isQuadraticCorrection_iff_isSpincPhase`).  For the latter, all 4-manifolds
with the given boundary give one correction (`ComparisonTheorems.QuadraticLinking.isLinkingValue_iff`),
the products of formula (27) in the 4-manifold of a surgery are those of the linking matrix
(`FurtherNotions.QuadraticCorrection.discriminantFunction_eq`), and the Chern class of an extension
takes on the closed cores of the handles the values of the Chern vector of a charge
(`ComparisonTheorems.QuadraticLinking.exists_capValue_eq`); departure: this is proved on the fields
themselves, by their turning along the cores and the meridian discs, instead of cited.  That the
reduced Kirby colours give the general invariant is Proposition 6.20 of the source; here it is
`CGP.isSurgeryValue_two_iff_of_support_eq_empty`; departure: every choice of summands of the Kirby
colours gives a value of `Z₂`, and there is only one. -/
theorem isRefinedTorsion_classCharacter_eq_isReducedValue_mul_proved {M : Type}
    [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (σ : SmoothEulerStructure (𝓡 3) M)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (hw : w ≠ 0)
    (T : RibbonGraphB.InManifold (WeightModuleB 2) o) (hT : T.support = ∅) :
    ∃ τ z ψ : ℂ,
      (∀ t : ℂ, Manifold3.IsRefinedTorsion o (classCharacter w) σ t ↔ t = τ) ∧
      (∀ x : ℂ, IsReducedValue T
        (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
          ⟨Subtype.val, continuous_subtype_val⟩ w) x ↔ x = z) ∧
      (Export.IsNotIntegral w → ∀ x : ℂ, IsSurgeryValue 2 T
        (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
          ⟨Subtype.val, continuous_subtype_val⟩ w) x ↔
        z = 1 / 2 * (1 / 4) ^ (bettiNumber 1 M).toNat * x) ∧
      (∀ y : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ), FurtherNotions.IsQuadraticCorrection o σ w y ↔
        y = (ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) ∧
      (∀ y : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ),
        (∃ p r : ℂ, FurtherNotions.HasSurgeryProducts o σ w p r ∧
          y = ((-(1 / 8) * p - 1 / 4 * r : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) ↔
        y = (ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) ∧
      τ = z * Complex.exp (Real.pi * Complex.I / 2 *
        (1 + ((bettiNumber 1 M).toNat : ℂ) + 4 * ψ)) := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Quotient.exists_rep σ
  let X : Canon.ClosedOrientedManifold 3 := ⟨M, o.toOther⟩
  have : ConnectedSpace X.carrier := ‹ConnectedSpace M›
  let e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := Diffeomorph.refl (𝓡 3) M ∞
  have he : Canon.IsOrientationPreserving X.orientation o.toOther e :=
    Canon.isOrientationPreserving_id _
  obtain ⟨c, hc₀, hc⟩ := exists_loopClass e hw
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨τ, z, ψ, hτ, hz, hψ, h⟩ := exists_values_of_copy (wordsAreDrawn 2) o _ w hw T hT
    X.orientation e he hc₀ hc (SmoothEulerStructure.pullField e v hv) x (exists_canonicalData o _)
    fun ωM hω S cw fin E hE =>
      hE.exists_torsion_reading (cw := cw) (fin := fin) o ωM hω X e he v hv rfl w c hc x
  rw [SmoothEulerStructure.pullField_refl ⟨v, hv.1, hv.2.1⟩ hv] at hψ
  have hq := fun y => (FurtherNotions.isQuadraticCorrection_iff_isSpincPhase o hv hc).trans (hψ y)
  refine ⟨τ, z, ψ, hτ, hz, fun ⟨y, γ, hγ⟩ => isSurgeryValue_two_iff_of_support_eq_empty hT hz ?_,
    hq, fun y =>
      (FurtherNotions.isQuadraticCorrection_iff_hasSurgeryProducts o _ w y).symm.trans (hq y),
    h⟩
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap γ
  obtain rfl : ℓ 1 = y := by simpa using hℓ 0
  obtain rfl : FundamentalGroup.circleLoop ℓ = γ := Path.ext (funext hℓ)
  exact ⟨ℓ, hγ⟩

end CGP
