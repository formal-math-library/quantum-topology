/-
The chain of admissible data at all points of the manifold.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Independence
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.PointClass

/-!
# The class of admissible data at the points of the manifold

The class of the signed chain of admissible data at every point of the manifold is the standard
class there, times the universal unit of an affine tetrahedron.

## Main results

* `Hyperbolic.AdmissibleData.relativeClass_imageChain_eq_smul`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree CuspChains
  SingularSubdivision
open scoped MatrixGroups

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The chain of admissible data at every point of the manifold.** -/
theorem AdmissibleData.relativeClass_imageChain_eq_smul (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (D : AdmissibleData S.Γ) {c : ℤ}
    (hc : ∀ u ∈ openSimplex, simplexClass u = c • stdClass u)
    {ν : ClassFamily 3 (CuspCompactification S.Γ)}
    (hν : ∀ p : UpperHalfSpace, Carries stdClass ν (projCoord S) p.coordinates)
    (hfam : IsFamilyOn ν
      (range fun p => CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) p)))
    {y : CuspCompactification S.Γ}
    (hy : y ∈ range fun p => CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)) :
    relativeClass ({y}ᶜ : Set _) D.imageChain = c • ν y := by
  have : Nonempty (CuspCompactification S.Γ) := ⟨y⟩
  obtain ⟨y₀, hy₀⟩ := D.dense_openCells.nonempty
  obtain ⟨t, ht⟩ := mem_iUnion.1 hy₀
  obtain ⟨u, hu, hyu⟩ := ht
  have hp := (D.idealization.lift_spec t _ (simplexRetract_ne_vertex hu)).trans hyu
  exact h.relativeClass_eq_smul_of_eq hΓ (OrderedGluing.sbdry_imageChain D.isOrientation_sign _)
    hfam c ⟨_, hp⟩ hy (D.relativeClass_image hc hy₀ hp fun γ _ => hν (γ _)).2

end Hyperbolic

end
