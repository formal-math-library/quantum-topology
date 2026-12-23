import Canon.Geometry.Manifold.GeometricStructure.SmillieAffine

namespace PseudogroupSmillieTie

/-- For a simple quadrilateral `v`, Smillie's torus `SmillieTorus v` has an affine structure
modelled on `ℂ` (following Thurston): the one built in `SmillieAffine.smillieAffineStructure`.
Catalogue: qt-con-smillie-s-quadrilateral-construction. -/
theorem nonempty_affineStructure_smillieTorus (v : Fin 4 → ℂ) (hv : IsSimpleQuadrilateral v) :
    Nonempty (AffineStructure ℂ (SmillieTorus v)) :=
  ⟨SmillieAffine.smillieAffineStructure v hv⟩

end PseudogroupSmillieTie
