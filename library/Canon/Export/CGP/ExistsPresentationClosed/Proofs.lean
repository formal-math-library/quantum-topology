import Canon.Export.CGP.ExistsPresentationClosed.Statements
import Canon.Bridge.Proofs.CGP.Torsion.ValueExists
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorFields
import Canon.Bridge.Proofs.Export.CGP.MeridianHomology

/-!
# Proof of the presentations with all degrees non-zero

A connected manifold with a non-zero class is surgery on a non-empty link in the cube along
positive straight tubes, with the class non-zero on some meridian of each component, and all
meridians of a component are homologous off the link.
-/

universe u

open CategoryTheory Set
open scoped Manifold ContDiff Real
open AlgebraicTopology

noncomputable section

namespace Export

/-- A connected closed oriented 3-manifold with a non-zero class modulo two is integral surgery
on a non-empty framed link on whose meridians the class is nowhere zero.

Route: the source proves it from the Lickorish–Wallace theorem and slides of components.  Here
this is the older theorem `Canon.ColouredTriple.exists_presents_ofClosed`, in the form
`Canon.ColouredTriple.exists_cube_gluing` (the link moved into the cube, with positive straight
tubes), on a copy of the manifold in the lowest universe (`CGP.exists_smallModel`,
`CGP.exists_loopClass`).  The gluing is the surgery map of the statement
(`Canon.SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing`), the circle of a disc of the tube is
a positive meridian (`Canon.Link.IsOpenTubeFamily.exists_isMeridianLoop_tubeSign`) and meridians
of a component are homologous (`Export.loopHomologyClass_meridian_eq`). -/
theorem exists_surgery_meridians_ne_zero_proved {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (hw : w ≠ 0) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L.toLink) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      n ≠ 0 ∧ IsSurgeryAlong L Tb o φ ∧
      ∀ i : Fin n, ∃ μ : C(Circle, M), (∀ z : Circle, μ z = φ (Tb i (0, (z : ℂ)))) ∧
        loopValue w μ ≠ 0 := by
  suffices H : ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      n ≠ 0 ∧ Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ ∧
      ∀ i : Fin n, ∃ μ : C(Circle, M), (∀ z : Circle, μ z = φ (Tb i (0, (z : ℂ)))) ∧
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop μ) w ≠ 0 by
    obtain ⟨n, L, Tb, φ, h0, h1, h2⟩ := H
    exact ⟨n, ⟨L, fun i => (Tb.corePair i).sphereLinkingNumber 0 1⟩, Tb, φ, h0,
      ⟨fun _ => rfl, h1⟩, h2⟩
  obtain ⟨X₀, e, he⟩ := CGP.exists_smallModel o
  have : ConnectedSpace X₀.carrier :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  obtain ⟨c, hc0, hc⟩ := CGP.exists_loopClass e hw
  obtain ⟨F, τ, ε, ψ, σ, hn, -, -, -, hpos, hg, hval⟩ :=
    Canon.ColouredTriple.exists_cube_gluing X₀ hc0
  set o₀ := Manifold.Orientation.ofOther X₀.orientation
  have hg' : F.toLink.IsSurgeryGluing o₀.toOther τ ψ σ := by
    rwa [Manifold.Orientation.toOther_ofOther]
  have he' : o₀.Preserves o e := (Manifold.Orientation.preserves_toOther_iff o₀ o e).1
    (by rwa [Manifold.Orientation.toOther_ofOther])
  have hmap := (Canon.SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing hg' hpos).comp_diffeomorph
    e he'
  refine ⟨_, _, _, _, hn, hmap, fun i => ?_⟩
  obtain ⟨γ, γ', hγ, hγ', hne⟩ := hval i
  obtain ⟨δ, hδ, hδτ⟩ := hg.tubes.exists_isMeridianLoop_tubeSign i
  -- the surgery map off the link, read in space
  let j : C(↥(F.toLink.image)ᶜ, X₀.carrier) :=
    ⟨fun x => ψ (Canon.toSphereThree (x : EuclideanSpace ℝ (Fin 3))),
      continuous_iff_continuousAt.2 fun x => ContinuousAt.comp
        (hg.exterior_localDiffeomorph _ fun h => x.2
          (Canon.toSphereThree_injective.mem_set_image.1 h)).contMDiffAt.continuousAt
        (Canon.continuous_toSphereThree.comp continuous_subtype_val).continuousAt⟩
  refine ⟨(ContinuousMap.mk e e.continuous).comp (j.comp δ), fun z => ?_, ?_⟩
  · show e (ψ (Canon.toSphereThree (δ z : EuclideanSpace ℝ (Fin 3)))) =
      e (ψ (Knot.stereoInv (τ i ((2 * π)⁻¹ * 0, (z : ℂ)))))
    rw [hδτ, hg.tubes.tubeSign_eq_one hpos i, one_mul, mul_zero, Knot.toSphereThree_eq_stereoInv]
  · rw [← hc, ← Canon.singularHomologyMap_loopHomologyClass,
      loopHomologyClass_meridian_eq hg.tubes i hδ hγ,
      Canon.singularHomologyMap_loopHomologyClass]
    rwa [show j.comp γ = γ' from ContinuousMap.ext fun z => (hγ' z).symm]

end Export

end
