/-
Walker's invariant is unique.
-/
import Canon.Bridge.Proofs.Lescop.SurgeryChain
import Canon.Lemmas.Casson.WalkerData

/-!
# Uniqueness of Walker's invariant

Every oriented rational homology sphere is reached from the 3-sphere by orientation preserving
diffeomorphisms and surgeries on knots between rational homology spheres.  For every tube of
such a knot the data of Walker's surgery formula exist, so the formula fixes each step, and two
functions with the properties of Walker's invariant are equal.

## Main results

* `Casson.IsWalkerInvariant.eq`: two Walker invariants are equal.
* `Manifold3.IsRationalHomologySphere.of_homeomorph`: being a rational homology sphere is carried
  by homeomorphisms.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- A closed 3-manifold homeomorphic to a rational homology sphere is one. -/
theorem IsRationalHomologySphere.of_homeomorph {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (hM : IsRationalHomologySphere (𝓡 3) M) (e : M ≃ₜ N) :
    IsRationalHomologySphere (𝓡 3) N := by
  obtain ⟨h3, hT, hC, -, hconn, hfin⟩ := hM
  exact ⟨h3, e.t2Space, e.compactSpace, inferInstance,
    e.surjective.connectedSpace e.continuous,
    Finite.of_equiv _ ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e)).toLinearEquiv.toEquiv)⟩

end Manifold3

namespace Casson.IsWalkerInvariant

/-- **Walker's invariant is unique.**  Two functions of oriented rational homology spheres with
the properties of Walker's invariant are equal. -/
theorem eq {lam lam' : ∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ℚ}
    (h : IsWalkerInvariant lam) (h' : IsWalkerInvariant lam') : lam = lam' := by
  funext M hM
  refine Lescop.rationalHomologySphere_induction (P := fun M => ∀ hM, lam M hM = lam' M hM)
    (fun o hS => (h.2.1 o hS).trans (h'.2.1 o hS).symm) ?_ ?_ M hM hM
  · intro M N hd hP hN
    obtain ⟨f, hf⟩ := hd
    have hM := hN.of_homeomorph f.toHomeomorph.symm
    rw [← h.1 M N hM hN ⟨f, hf⟩, hP hM, h'.1 M N hM hN ⟨f, hf⟩]
  · intro M N hM _ K T b hs hP hN
    obtain ⟨x, y, δ, φ, hφ, Δ, hl, hΔ⟩ := exists_data M.orientation hM T
    have h1 := h.2.2.1 M N hM hN K T b x y δ φ hφ Δ hs hl hΔ
    have h2 := h'.2.2.1 M N hM hN K T b x y δ φ hφ Δ hs hl hΔ
    linarith [hP hM]

end Casson.IsWalkerInvariant
