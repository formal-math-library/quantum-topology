import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.CotangentComplex.Proofs.UniversalTriangles
import Canon.DerivedGeometry.EtaleLift.Proofs.EtaleAlgebrasLift
import Canon.DerivedGeometry.EtaleLift.Statements
import Canon.Lemmas.DerivedGeometry.EtaleLift.CotangentEtale
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleCotangent
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothCotangent

/-!
# Étale and smooth algebras over animated algebras: the proof

In characteristic zero animated algebras are connective commutative dg algebras, so étale algebras
lift from `π₀` by semifree models, and étale and smooth maps are recognised by the cotangent
complex.

## Main results

* `DerivedGeometry.etale_algebras_lift_from_piZero_proved`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace DerivedGeometry

/-- A smooth map has a finitely generated projective cotangent complex. -/
theorem exists_isCotangentComplex_isFiniteProjective_of_isSmooth {k : Type u} [Field k]
    [CharZero k] {f : (animatedAlgebraMaps k) _⦋0⦌}
    (hs : animatedAlgebras.IsSmooth (SSet.yonedaEquiv (SSet.homOfVertex f))) :
    ∃ d : (derivationsOf f) _⦋0⦌, IsCotangentComplex f d ∧
      animatedModules.IsFiniteProjective (derivationsOf.pair d) := by
  have hu := exists_isStronglyInitial_underObjects_squareZeroTriangle (k := k)
  obtain ⟨x, hx⟩ := hu (SSet.diagramVertex (Cotangent.topTriangle f))
  obtain ⟨d, hd⟩ := Cotangent.exists_isCotangentComplex_of_initial x hx
  exact ⟨d, hd, Cotangent.isFiniteProjective_of_isSmooth (isEquivalence_toAnimated k) hu hs hd⟩

/-- Étale algebras over an animated algebra `A` over a field of characteristic zero are those over
`π₀ A`; a map of finite presentation on `π₀` is étale exactly when its cotangent complex vanishes,
and smooth exactly when it is finitely generated projective.

Route: the source proves its Theorem 7.5.0.6 for E_k-rings through E_1-rings (§7.5.1 to §7.5.4)
and notes that for k = ∞ deformation theory gives a direct proof.  We argue directly too, on
commutative dg algebras, which are animated algebras by `isEquivalence_toAnimated`, but with
explicit models in place of deformation theory: an étale algebra over `H₀` has as many equations
as variables and an invertible Jacobian, which gives an extension by cells
(`CommDGAlgCat.exists_standard_model`) whose edge is coCartesian for π₀
(`SquareExtension.isCoCartesianEdge`).  Lifting along π₀ (Theorem 7.5.0.6) is
`animatedAlgebras.isEquivalence_piZeroEtale_of_toAnimated`, with étale maps coCartesian for π₀ by
`animatedAlgebras.isCoCartesianEdge_of_isEtale`.  Cotangent complexes exist by
`exists_isStronglyInitial_underObjects_squareZeroTriangle`.  Vanishing for an étale map is
`Cotangent.exists_isCotangentComplex_isZero_of_isEtale`; the converse criteria are
`isEtale_of_isZero_cotangentComplex` and `isSmooth_of_isFiniteProjective_cotangentComplex`, by
null tests on cell extensions.  For a smooth map the cotangent complex is a retract of a free
module (`Cotangent.isFiniteProjective_of_isSmooth`), by lifting maps of arrows
(`animatedAlgebras.liftsArrowMaps_of_isSmooth`) instead of passing to standard smooth covers. -/
theorem etale_algebras_lift_from_piZero_proved (k : Type u) [Field k] [CharZero k] :
    (∀ A : (animatedAlgebras k) _⦋0⦌,
      InfinityCat.IsEquivalence (animatedAlgebras.piZeroEtale A)) ∧
    ∀ f : (animatedAlgebraMaps k) _⦋0⦌,
      animatedAlgebras.IsPiZeroFinitePresentation (SSet.yonedaEquiv (SSet.homOfVertex f)) →
        (animatedAlgebras.IsEtale (SSet.yonedaEquiv (SSet.homOfVertex f)) ↔
          ∃ d : (derivationsOf f) _⦋0⦌, IsCotangentComplex f d ∧
            animatedModules.IsZero (derivationsOf.pair d)) ∧
        (animatedAlgebras.IsSmooth (SSet.yonedaEquiv (SSet.homOfVertex f)) ↔
          ∃ d : (derivationsOf f) _⦋0⦌, IsCotangentComplex f d ∧
            animatedModules.IsFiniteProjective (derivationsOf.pair d)) := by
  have hT := isEquivalence_toAnimated k
  refine ⟨fun A => animatedAlgebras.isEquivalence_piZeroEtale_of_toAnimated hT A,
    fun f hfp => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact fun he => Cotangent.exists_isCotangentComplex_isZero_of_isEtale hT he
  · rintro ⟨d, hd, hz⟩
    exact isEtale_of_isZero_cotangentComplex hT hfp hd hz
  · exact exists_isCotangentComplex_isFiniteProjective_of_isSmooth
  · rintro ⟨d, hd, hp⟩
    exact isSmooth_of_isFiniteProjective_cotangentComplex hT hfp hd hp

end DerivedGeometry
