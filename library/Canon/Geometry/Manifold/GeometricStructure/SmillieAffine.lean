import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Chart

namespace SmillieAffine

open Filter Topology

attribute [local instance] AffineEquiv.applyMulAction

variable {v : Fin 4 → ℂ}

theorem owed : Owed where
  dichotomy _ hv := dichotomy hv
  regionTriangles _ h := regionTriangles h
  edgeHalfDisc _ hv := edgeHalfDisc hv
  cornerSector _ hv hA := cornerSector hv hA
  angleSum _ hv hA := angleSum hv hA
  conesTile := conesTile
  vertexDisc _ hv := vertexDisc hv
  fibres _ hv := fibres hv
  chartOfDevelopedDisc v := chartOfDevelopedDisc v
  chartComp v := chartComp v
  chartAt _ hv := chartAt hv
  tubeLemma _ hv := tubeLemma hv

def smillieAffineStructure (v : Fin 4 → ℂ) (hv : IsSimpleQuadrilateral v) :
    AffineStructure ℂ (SmillieTorus v) :=
  smillieAffineStructureOf v (chartAt hv) (tubeLemma hv)

theorem smillieAffineStructure_atlas (hv : IsSimpleQuadrilateral v) :
    (smillieAffineStructure v hv).atlas = smillieAtlas v := rfl

theorem smillieAffineStructure_eq_from (hv : IsSimpleQuadrilateral v) :
    smillieAffineStructure v hv = smillieAffineStructureFrom owed hv := rfl

theorem smillieAffineStructure_compat (hv : IsSimpleQuadrilateral v) :
    ∀ z : quadrilateralRegion v, ∃ φ ∈ (smillieAffineStructure v hv).atlas,
      proj v z ∈ φ.source ∧
      (∀ᶠ y in 𝓝 (z : ℂ), ∀ hy : y ∈ quadrilateralRegion v, φ (proj v ⟨y, hy⟩) = y) ∧
      ((z : ℂ) ∈ segment ℝ (v 0) (v 1) → ∀ᶠ u in 𝓝 (z : ℂ),
        ∀ hu : σ₁ v u ∈ quadrilateralRegion v, φ (proj v ⟨σ₁ v u, hu⟩) = u) ∧
      ((z : ℂ) ∈ segment ℝ (v 0) (v 3) → ∀ᶠ u in 𝓝 (z : ℂ),
        ∀ hu : σ₂ v u ∈ quadrilateralRegion v, φ (proj v ⟨σ₂ v u, hu⟩) = u) :=
  chartAt hv

end SmillieAffine
