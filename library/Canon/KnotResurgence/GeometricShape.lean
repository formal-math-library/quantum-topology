/-
The shapes of the complete hyperbolic structure on an ideally triangulated space.
-/
import Canon.Hyperbolic.Manifold
import Canon.Hyperbolic.StructureHolonomy
import Canon.KnotResurgence.CuspLoop
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Skein.Cluster.FockGoncharov.Polygon

/-!
# The shapes of the complete hyperbolic structure

An ideal triangulation of a cusped manifold is regular for the discrete faithful representation
when that representation is the holonomy developed by some shapes; these are then the geometric
shapes.  The space is triangulated with its cusp tori, and the hyperbolic manifold is what is left
when they are taken away.  Nothing here refers to an embedding: for a knot the space is the
exterior of a tube, and the same definition applies to every triangulated manifold.

## Main definitions

* `TuraevViro.GluedTetrahedra.IsGeometricShape`: the shapes of the complete structure.
-/

noncomputable section

open scoped MatrixGroups

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The shapes `z` are **the shapes of the complete hyperbolic structure**, so the triangulation
is regular: they solve the gluing and completeness equations, their developing map has as holonomy
a holonomy representation of a complete hyperbolic structure of finite volume on the complement of
the cusp tori, and their Bloch–Wigner values have positive sum, which is then the volume
(`TuraevViro.GluedTetrahedra.IsGeometricShape.exists_sum_blochWigner`).  For a hyperbolic manifold
of finite volume these are the shapes of positive volume whose developing map has as holonomy a
discrete faithful representation of finite covolume
(`TuraevViro.GluedTetrahedra.isGeometricShape_iff_exists_injective`).  The last condition takes the
orientation of the numbering, with which `0, 1, 2, 3` at `∞, 0, 1, z` has positive volume for
`Im z > 0`, as that of the manifold, and so excludes the conjugate shapes.  That a hyperbolic
manifold has such a triangulation is a theorem, not part of the definition.  There is at most one
family of such shapes (`TuraevViro.GluedTetrahedra.IsGeometricShape.unique`).

See more: dimofte-garoufalidis-quantum-content-gluing p.19 ; dimofte-garoufalidis-quantum-content-gluing p.3
Convention: the manifold is the space less its cusp tori, oriented by the numbering; an ambient orientation, as of the 3-sphere for a knot, is not compared with it; the structure is any complete one of finite volume (unique by Mostow rigidity, not used). -/
def IsGeometricShape (z : T.Tet → ℂ) : Prop :=
  T.IsCompleteShape z ∧ 0 < ∑ t, Complex.blochWigner (z t) ∧
  ∃ (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) (x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ)
    (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
    S.volume < ⊤ ∧
    S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) ∧
    T.HasDevelopingHolonomy z ρ

end TuraevViro.GluedTetrahedra

end
