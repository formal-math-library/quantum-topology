/-
Three generators for the skein module of the figure-eight complement over the meridian.
-/
import Canon.Bridge.Proofs.Diagram.Code
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.FigureEightSkein.PlatSpan
import Canon.Bridge.Proofs.Knot.SmallTwistKnots
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Skein.LocalizedSkein
import Canon.Knot.FigureEight
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TwistKnotPlats
import Canon.Lemmas.Skein.MeridianOperator.Existence
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalPlat
import Canon.Skein.PeripheralAction

/-!
# Three generators for the skein module of the figure-eight complement

The standard diagram of the figure-eight knot is the closure of the rational tangle of the list
`[0, 2, 1, 1]`, so the knot is carried by an orientation preserving diffeomorphism of the sphere
onto the plat of that twist word, whose skein module three elements span over the meridian.

## Main results

* `Knot.exists_diffeomorph_figureEight_plat`
* `Skein.exists_span_three_peripheralAction`
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Module.AEval'

variable {R N N' : Type*} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup N']
  [Module R N']

/-- An equivalence that intertwines two endomorphisms carries a spanning family over their
polynomials to a spanning family. -/
theorem span_range_eq_top_of_linearEquiv {ι : Type*} {f : Module.End R N} {f' : Module.End R N'}
    (Ψ : N ≃ₗ[R] N') (h : ∀ z, Ψ (f z) = f' (Ψ z)) {S : ι → N}
    (hS : Submodule.span (Polynomial R) (range fun j => Module.AEval'.of f (S j)) = ⊤) :
    Submodule.span (Polynomial R) (range fun j => Module.AEval'.of f' (Ψ (S j))) = ⊤ := by
  let g : Module.AEval' f →ₗ[Polynomial R] Module.AEval' f' :=
    LinearMap.ofAEval f (Ψ.trans (Module.AEval'.of f')).toLinearMap fun z => by
      show Module.AEval'.of f' (Ψ (f z)) = _
      rw [h, ← Module.AEval'.X_smul_of]
      rfl
  have hg : Function.Surjective g := fun w =>
    ⟨Module.AEval'.of f (Ψ.symm ((Module.AEval'.of f').symm w)), by
      show Module.AEval'.of f' (Ψ _) = w
      simp⟩
  have := congrArg (Submodule.map g) hS
  rwa [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2 hg, ← range_comp] at this

end Module.AEval'

namespace Knot

set_option maxRecDepth 10000 in
/-- The code of the 2-bridge diagram of the list `[2, 2]` is that of the closure of the rational
tangle of the list `[0, 2, 1, 1]`. -/
theorem isIso_twoBridge_two_two :
    (Diagram.twoBridge [2, 2]).toUnoriented.IsIso
      (Canon.UnorientedVirtualTangleDiagram.denominatorClosure
        (Canon.UnorientedVirtualTangleDiagram.rationalTangle [0, 2, 1, 1])) :=
  ⟨rfl, Equiv.refl (Fin 4), ![true, true, true, true], by decide +kernel⟩

/-- An orientation preserving diffeomorphism of the sphere carries a figure-eight knot onto a knot
on the plat of the twist word `[0, 2, 1, 1]`. -/
theorem exists_diffeomorph_figureEight_plat
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB figureEight.toSphere) :
    ∃ (g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (K' : Canon.Knot),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
        g '' K.carrier = K'.1.sphereImage ∧
        K'.1.image = Canon.PlatModel.platSet (Canon.PlatModel.twistWord true [0, 2, 1, 1]) := by
  have hd := isDiagramOf_twoBridge_figureEightCurve figureEight fun t => rfl
  obtain ⟨K', hiso, himg⟩ := Canon.PlatModel.exists_knot_image_platSet_twistWord
    (K := figureEight.toPeriodOneKnot) (hd.represents_toUnoriented isIso_twoBridge_two_two)
    (by decide +kernel)
  obtain ⟨e, he⟩ := Link.exists_isotopicB_ofPeriodOne hiso
  have hKK : K.IsotopicB (Link.ofPeriodOne K'.1 e).toSphere :=
    hK.trans (Link.isotopic_toSphere_iff.2 he)
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hKK.exists_diffeomorph_family_sphere
  refine ⟨ψ 1, K', (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1,
    ?_, himg⟩
  rw [Link.sphereImage_eq_carrier_toSphere K'.1 e, ← Link.carrier_mapDiffeo,
    show K.mapDiffeo (ψ 1) = (Link.ofPeriodOne K'.1 e).toSphere from Link.ext hψ1]

end Knot

namespace Skein

/-- **Three generators.** Over the polynomials in the meridian three elements span the skein module
of the complement of a figure-eight knot, for every ring and every `A`. -/
theorem exists_span_three_peripheralAction
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {R : Type} [CommRing R] (A : Rˣ)
    {ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[R] Module.End R (KnotSkeinModule K R A)}
    (hρ : IsKnotPeripheralAction K A ρ) :
    ∃ S : Fin 3 → KnotSkeinModule K R A,
      Submodule.span (Polynomial R) (range fun j =>
        Module.AEval'.of (ρ (QuantumTorus.threaded A detForm (1, 0))) (S j)) = ⊤ := by
  obtain ⟨T, -, h, rfl⟩ := hρ
  obtain ⟨g, K', hgo, hg, himg⟩ := Knot.exists_diffeomorph_figureEight_plat hK
  obtain ⟨μ, X, Ψ, hμ, hX, hΨ⟩ := OtherBridge.exists_meridianOperators g hgo hg A
  obtain ⟨S, -, hS⟩ := Canon.PlatModel.exists_span_three_figureEightPlat himg X hX
  have hspan := Module.AEval'.span_range_eq_top_of_linearEquiv Ψ hΨ hS
  have e : peripheralAction h R A (QuantumTorus.threaded A detForm (1, 0)) = μ := by
    show collarAction h R A ((torusIdentification R A).symm _) = _
    rw [← torusIdentification_torusThreaded, AlgEquiv.symm_apply_apply]
    exact (isMeridianOperator_iff.1 (isMeridianOperator_collarAction h R A)).trans
      (isMeridianOperator_iff.1 hμ).symm
  rw [e]
  exact ⟨_, hspan⟩

end Skein

end
