/-
The Euler structure of the parallel field of the three-torus.
-/
import Canon.Lemmas.EulerStructure.CanonicalBall
import Canon.Lemmas.EulerStructure.TorusKuhnCanonical

/-!
# The correspondence of Turaev for the parallel field of the three-torus

## Main results

* `TorusKuhn.isOfClass_triangulation`: the torus cut into cubes and simplices is triangulated
  smoothly.
* `TorusKuhn.isCanonical_mk`: an Euler chain through the barycentres inside a ball and a field
  without zeros that is the singular field outside the ball correspond to each other.
* `TorusKuhn.exists_eulerChain_isCanonical_torusFrame`: the parallel field corresponds to an
  Euler structure given by a chain inside a cube.
* `TorusKuhn.exists_isCanonical_torusFrame`: the parallel field of the three-torus corresponds
  to a combinatorial Euler structure of this triangulation.
-/

open scoped Manifold
open Topology Topology.CWComplex AlgebraicTopology

namespace TorusKuhn

attribute [local instance] torusKuhnCW finite_torusKuhnCW

/-- The torus cut into cubes and simplices is triangulated with class `C¹`. -/
theorem isOfClass_triangulation (d : ℕ) : (triangulation d).IsOfClass (𝓡 d) 1 :=
  ⟨le_rfl, fun _ hs => homeomorph_smooth 1 hs⟩

/-- **The correspondence in the triangulated torus**: an Euler chain through the barycentres
inside the image of the unit ball under an open embedding `φ`, and coefficients without zeros
which outside this image are those of the singular field, correspond to each other. -/
theorem isCanonical_mk [ConnectedSpace (Manifold.FlatTorus 3)]
    {ξ : EulerChain (Manifold.FlatTorus 3)}
    (hξ : ∀ k, ξ.point k = (triangulation 3).barycentre k.2.down.1 k.2.down.2.1)
    {φ : EuclideanSpace ℝ (Fin 3) → Manifold.FlatTorus 3} (hφ : IsOpenEmbedding φ)
    (hζ : ∃ ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of
          ↥(φ '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))).X 1,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(φ '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1), Manifold.FlatTorus 3)))).f
              1).hom ζ = ξ.chain)
    {c : Manifold.FlatTorus 3 → EuclideanSpace ℝ (Fin 3)} (hc : Continuous c)
    (hc0 : ∀ q, c q ≠ 0)
    (hout : ∀ q, q ∉ φ '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → c q = singularCoeff q)
    {σ : SmoothEulerStructure (𝓡 3) (Manifold.FlatTorus 3)}
    (hσ : SmoothEulerStructure.mk _ (isRelativeVectorField_coeff hc hc0) = σ) :
    SmoothEulerStructure.IsCanonical (𝓡 3) (triangulation 3) (EulerStructure.mk ξ) σ := by
  refine SmoothEulerStructure.isCanonical_iff_exists_ball.2 ⟨isOfClass_triangulation 3, ?_, ?_, ξ,
    rfl, ?_, φ, hφ, hζ, _, isRelativeVectorField_coeff hc hc0, hσ, ?_⟩
  · rintro n ⟨s⟩
    exact ⟨s.1, s.2.1, s.2.2, TriangulationB.closedCell_cwComplex s⟩
  · intro s hs
    have hcard := Finset.card_pos.2 hs.1
    exact ⟨s.card - 1, ULift.up ⟨s, hs, (Nat.sub_add_cancel hcard).symm⟩,
      (Nat.sub_add_cancel hcard).symm, TriangulationB.closedCell_cwComplex _⟩
  · rintro ⟨n, ⟨t⟩⟩ s hs hcell
    obtain rfl : t.1 = s := TriangulationB.eq_of_simplex_eq t.2.1 hs
      ((TriangulationB.closedCell_cwComplex t).symm.trans hcell)
    exact ⟨(triangulation 3).barycentreCoord t.1 t.2.1, fun i => rfl, (hξ ⟨n, ⟨t⟩⟩).symm⟩
  · intro s hs g hg y hy hA L hL
    show c _ = _
    rw [hout _ hA]
    have h := singularCoeff_eq hs hg y hy hL
    rw [hg y hy] at h
    exact h

/-- **The correspondence for the parallel field**: an Euler chain through the barycentres inside
the image of the unit ball under the cube chart represents an Euler structure that corresponds to
the parallel field. -/
theorem exists_eulerChain_isCanonical_torusFrame [ConnectedSpace (Manifold.FlatTorus 3)] :
    ∃ ξ : EulerChain (Manifold.FlatTorus 3),
      (∀ k, ξ.point k = (triangulation 3).barycentre k.2.down.1 k.2.down.2.1) ∧
      (∃ ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of
            ↥(Manifold.FlatTorus.cubeChart cubeCentre ''
              Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))).X 1,
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ :
              C(↥(Manifold.FlatTorus.cubeChart cubeCentre ''
                Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1), Manifold.FlatTorus 3)))).f 1).hom
                  ζ = ξ.chain) ∧
      SmoothEulerStructure.IsCanonical (𝓡 3) (triangulation 3) (EulerStructure.mk ξ)
        (SmoothEulerStructure.mk _ (SmoothEulerStructure.isRelativeVectorField_torusFrame 0)) := by
  obtain ⟨ξ, c, hξ, hζ, hc, hc0, hout, hhom⟩ := exists_eulerChain_torusKuhn
  exact ⟨ξ, hξ, hζ, isCanonical_mk hξ (Manifold.FlatTorus.isOpenEmbedding_cubeChart _) hζ hc hc0
    hout (Quot.sound hhom)⟩

/-- **The parallel field of the three-torus in the triangulation**: a combinatorial Euler
structure of the torus cut into cubes and simplices corresponds to it. -/
theorem exists_isCanonical_torusFrame [ConnectedSpace (Manifold.FlatTorus 3)] :
    ∃ e : EulerStructure (Manifold.FlatTorus 3),
      SmoothEulerStructure.IsCanonical (𝓡 3) (triangulation 3) e
        (SmoothEulerStructure.mk _ (SmoothEulerStructure.isRelativeVectorField_torusFrame 0)) :=
  let ⟨ξ, _, _, h⟩ := exists_eulerChain_isCanonical_torusFrame
  ⟨EulerStructure.mk ξ, h⟩

end TorusKuhn
