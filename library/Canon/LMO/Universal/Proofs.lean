import Canon.LMO.Universal.Statements
import Canon.Bridge.Proofs.Kontsevich.Modified
import Canon.Bridge.Proofs.LMO.Universal
import Canon.Bridge.Proofs.Manifold3.YFiltration.Straight

/-!
# Universality of the LMO invariant: proof

The series `Ω(M)` corresponds to the LMO invariant for framed links of period one, and the
filtration by Y-graphs to the filtration by the standard Y-graphs in the handlebody, for which
universality is known.
-/

open scoped Manifold ContDiff

noncomputable section

namespace LMO

open Jacobi

/-- The LMO invariant is universal among rational finite type invariants of homology spheres for
the filtration by Y-graphs.

Route: Le's proof, carried out in `Canon.lmo_universality`. The invariant is a function of the
classes by `Canon.FiniteType.LMO.exists_forall_isLMOInvariant`, from surgery presentations
(`Canon.OrientedHomologySphere.exists_isSurgeryPresentation`) and Theorem 3.7 of Le, Murakami and
Ohtsuki (`Canon.FiniteType.LMO.omega_topological_invariant`), which rests on Kirby's theorem
(`Canon.SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isKirbyEquivalent`).
Its low terms vanish deep in the filtration (`Canon.yGraphFiltration_le_ker_lmo`); the surjection
of diagrams onto the graded pieces, due to Garoufalidis and Ohtsuki, to Habiro and to Goussarov,
is replaced by `Canon.BraidGroup.yGraphFiltration_odd_le` and
`Canon.BraidGroup.yGraphFiltration_le_span_matchingBracket`, and inverted by
`Canon.linearCombination_lmo_matchingBracket`. Departures: clasper calculus is replaced by pure
braids with Borromean insertions. The result is moved here by
`LMO.isIotaValue_iotaClass_modifiedIntegral`, by the bijection of classes
`Manifold3.HomologySphereClass.otherEquiv`, and by `Clasper.map_yFiltration_eq`, which turns the
cores of an embedded Y-clasper into the standard Y-graph of the handlebody by an isotopy. -/
theorem omegaSeries_universal_proved :
    (∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier → ∃ z, IsValue M z) ∧
    (∃ Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ,
      ∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
        IsValue M z → Space.Completed.baseChange (algebraMap ℚ ℂ)
          (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = z) ∧
    ∀ Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ,
      (∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
        IsValue M z → Space.Completed.baseChange (algebraMap ℚ ℂ)
          (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = z) →
      ∀ d : ℕ,
        (∀ f : (Space.Completed ℚ ⧸
              GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 2 + 1)) →ₗ[ℚ] ℚ,
            Manifold3.IsFiniteTypeOfDegree (Manifold3.yFiltration ℚ) d
              (f ∘ₗ (GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 2 + 1)).mkQ ∘ₗ Z)) ∧
        ∀ v : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] ℚ,
          Manifold3.IsFiniteTypeOfDegree (Manifold3.yFiltration ℚ) d v →
            ∃ f : (Space.Completed ℚ ⧸
                GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 2 + 1)) →ₗ[ℚ] ℚ,
              v = f ∘ₗ (GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 2 + 1)).mkQ ∘ₗ Z := by
  have he := fun (M : BordismB.ClosedOrientedManifold 3)
      (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) =>
    Manifold3.HomologySphereClass.toOther_mk M hM
  have hY := fun d => Clasper.map_yFiltration_eq ℚ d
  refine ⟨fun M hM => ?_, ?_, fun Z hZ d => ?_⟩
  · obtain ⟨k, L, hL, hS⟩ := exists_isMorse_isSurgery M hM
    exact ⟨omegaSeries M L hL hS, k, L, hL, hS, rfl⟩
  · obtain ⟨Z, hZ⟩ :=
      exists_linearMap_baseChange_eq_omegaSeries (@isIotaValue_iotaClass_modifiedIntegral)
      Manifold3.HomologySphereClass.otherEquiv he
    refine ⟨Z, fun M hM z => ?_⟩
    rintro ⟨k, L, hL, hS, rfl⟩
    exact hZ M hM k L hL hS
  · have hZ' : ∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (k : ℕ)
        (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsMorse)
        (hS : Kirby.IsSurgery L.toSphere M.carrier M.orientation),
          Space.Completed.baseChange (algebraMap ℚ ℂ)
            (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = omegaSeries M L hL hS :=
      fun M hM k L hL hS => hZ M hM _ ⟨k, L, hL, hS, rfl⟩
    exact ⟨isFiniteTypeOfDegree_comp_mkQ (@isIotaValue_iotaClass_modifiedIntegral)
        Manifold3.HomologySphereClass.otherEquiv he hY hZ' d,
      exists_eq_comp_mkQ (@isIotaValue_iotaClass_modifiedIntegral)
        Manifold3.HomologySphereClass.otherEquiv he hY hZ' d⟩

end LMO
