/-
The second Steenrod square of the torus knot T(3, 4) on the spectra of the flow category.
-/
import Canon.Khovanov.Spectrum.Proofs.TorusKnot
import Canon.Lemmas.Khovanov.SpectrumFlow

/-!
# The torus knot `T(3, 4)` and the framed Khovanov flow category

* `KhovanovB.exists_sq_two_ne_zero_torusKnot_three_four_of_isFlowSpectrum`: the theorem on the
  second Steenrod square of `T(3, 4)` holds word for word for the spectra made from the framed
  Khovanov flow category.
-/

open scoped Manifold

open CategoryTheory StatementNotions

namespace KhovanovB

-- `ZMod 2` as a commutative ring, as in the statement: the field structure is not found first.
attribute [local instance high] ZMod.commRing CommSemiring.toSemiring CommRing.toCommSemiring
  CommRing.toRing

/-- **The second Steenrod square of `T(3, 4)` on the spectra of the flow category.** The theorem
`KhovanovB.exists_sq_two_ne_zero_torusKnot_three_four` holds for the Khovanov spectra that realise
the framed Khovanov flow category: they exist, their cohomology is Khovanov homology, `Sq²` is not
zero on them, and none of them is stably equivalent to a wedge of Moore spectra. -/
theorem exists_sq_two_ne_zero_torusKnot_three_four_of_isFlowSpectrum :
    (∃ i : ℤ, ∀ (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o (Knot.torusKnot 3 4 (by decide)) →
        (∃ X, IsFlowSpectrum D o {11} X) ∧
        ∀ X, IsFlowSpectrum D o {11} X →
          Nonempty (X.reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
            homology (ZMod 2) D o i 11) ∧
          Nonempty (X.reducedCohomology (ZMod 2) (ZMod 2) (i + 2) ≃ₗ[ZMod 2]
            homology (ZMod 2) D o (i + 2) 11) ∧
          Topology.FormalSuspension.sq 2 X i ≠ 0) ∧
    ∀ (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o (Knot.torusKnot 3 4 (by decide)) →
        ∀ X, IsFlowSpectrum D o {11} X →
          ¬ ∃ (ι : Type) (M : ι → PointedTopCat.{0}) (c : Limits.Cofan M)
            (_ : Limits.IsColimit c) (d : ℤ),
            (∀ a, ∃ (G : Type) (_ : AddCommGroup G) (n : ℕ),
              Topology.IsMooreSpace G n (M a).right) ∧
            X.StablyEquivalent ⟨c.pt, d⟩ := by
  obtain ⟨-, ⟨i, hi⟩, h⟩ := exists_sq_two_ne_zero_torusKnot_three_four_proved
  refine ⟨⟨i, fun D o hD => ⟨exists_isFlowSpectrum D o {11}, fun X hX => ?_⟩⟩, ?_⟩
  · obtain ⟨⟨Y, hY⟩, hi⟩ := hi D o hD
    obtain ⟨⟨a⟩, ⟨b⟩, hs⟩ := hi Y hY
    obtain ⟨e, he⟩ := hY.exists_linearEquiv_sq_of_isFlowSpectrum hX
    refine ⟨⟨(e i).symm.trans a⟩, ⟨(e (i + 2)).symm.trans b⟩, fun h0 => hs ?_⟩
    refine LinearMap.ext fun x => (e (i + 2)).injective ((he 2 i x).trans ?_)
    rw [h0, LinearMap.zero_apply, LinearMap.zero_apply, _root_.map_zero]
  · rintro D o hD X hX ⟨ι, M, c, hc, d, hM, hXc⟩
    obtain ⟨Y, hY⟩ := exists_isSpectrum D o {11}
    exact h D o hD Y hY ⟨ι, M, c, hc, d, hM, (hY.stablyEquivalent_of_isFlowSpectrum hX).trans hXc⟩

end KhovanovB
