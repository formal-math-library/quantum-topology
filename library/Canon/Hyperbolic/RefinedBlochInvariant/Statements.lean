/-
Neumann's refined Bloch invariant.
-/
import Canon.Hyperbolic.RefinedBlochInvariant

/-!
# The refined Bloch invariant is well defined
-/

noncomputable section

namespace Hyperbolic

universe u

/-- The refined Bloch invariant of an oriented complete hyperbolic 3-manifold `M ≅ H³/Γ` of finite
volume, closed or cusped. (a) There are continuous maps of degree one from glued tetrahedra to the
cusp compactification, with points at infinity assigned to the vertices. Each of them, with its
vertices moved to these points, is a degree-one ideal triangulation of `M`, and it has admissible
flattenings, even strong ones. (b) For each degree-one ideal triangulation with an admissible choice
of flattenings the sum `∑ εⱼ (zⱼ; pⱼ, qⱼ)` is in the extended Bloch group, and it does not depend on
the triangulation, on the assignment of points at infinity, on the flattenings or on the choice of
`Γ` in its conjugacy class. (c) Forgetting the integers gives `∑ εⱼ [zⱼ]`, which is the Bloch
invariant of Neumann and Yang: for every degree-one ideal triangulation it is the class of every
triangulation of the compactification with an idealization.

First proved or stated (we believe): Neumann (1998), Hilbert's 3rd problem and invariants of 3-manifolds [announcement]; Neumann (2004), Extended Bloch group and the Cheeger–Chern–Simons class [proof].
See more: neumann-extended-bloch-group p.42
Convention: as in the source, `1/(1 - z)` and `w₁` belong to the edges `v₀v₃`, `v₁v₂` and the parity along every closed normal path is zero; with the other attachment the edge equations contradict each other, and without parity the sum is not independent; a lifted tetrahedron has the sign of its interior.
Catalogue: qt-thm-w-neumann-s-refined-bloch-invariant-in-the-extende -/
theorem refinedBlochInvariant_wellDefined {M : Type u} [TopologicalSpace M]
    (S : CompleteStructure M) (hS : S.IsOriented) (hvol : S.volume < ⊤) :
    (∃ (K : OrderedGluing) (ε : Fin K.numTet → ℤ) (f : C(K.Space, CuspCompactification S.Γ)),
      HasDegreeOne K ε f ∧ Nonempty (IdealizationData S.Γ K f)) ∧
    (∀ (K : OrderedGluing) (ε : Fin K.numTet → ℤ) (f : C(K.Space, CuspCompactification S.Γ))
      (D : IdealizationData S.Γ K f), HasDegreeOne K ε f →
      ∃ (R : DegreeOneTriangulation S.Γ) (F : Fin R.gluing.numTet → FlattenedBloch.Flattening),
        R.IsStraightening ε D ∧ R.IsAdmissible F ∧
          FlattenedBloch.IsStrongFlattening R.gluing R.sign F) ∧
    (∀ (R : DegreeOneTriangulation S.Γ) F, R.IsAdmissible F →
      FlattenedBloch.flatteningClass R.sign F ∈ FlattenedBloch.blochGroup) ∧
    (∀ (R R' : DegreeOneTriangulation S.Γ) F F', R.IsAdmissible F → R'.IsAdmissible F' →
      FlattenedBloch.flatteningClass R.sign F = FlattenedBloch.flatteningClass R'.sign F') ∧
    (∀ S' : CompleteStructure M, S.IsConjugate S' →
      ∀ (R : DegreeOneTriangulation S.Γ) (R' : DegreeOneTriangulation S'.Γ) F F',
        R.IsAdmissible F → R'.IsAdmissible F' →
        FlattenedBloch.flatteningClass R'.sign F' = FlattenedBloch.flatteningClass R.sign F) ∧
    (∀ (R : DegreeOneTriangulation S.Γ) F, R.IsAdmissible F →
      FlattenedBloch.toPreBloch (FlattenedBloch.flatteningClass R.sign F) = R.blochClass) ∧
    ∀ (R : DegreeOneTriangulation S.Γ) (D : AdmissibleData S.Γ),
      D.idealization.blochClass = R.blochClass := by
  sorry

end Hyperbolic

end
