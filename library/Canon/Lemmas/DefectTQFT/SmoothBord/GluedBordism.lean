/-
Glued triangulated bordisms with smoothed coordinates.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedTriangulation
import Canon.Lemmas.Triangulation.Amalgam

/-!
# Glued triangulated bordisms

A triangulated bordism with smoothed coordinates is glued from two others along a common end if its
vertices, its simplices and its coordinates are those of the two parts.

## Main definition

* `DefectTQFT.SmoothedBordism.IsGlued`
-/

open Function

namespace DefectTQFT

variable {m : ℕ} {X Y P : BordismB.ClosedOrientedManifold m} {s : SmoothedTriangulation X}
  {t : SmoothedTriangulation Y} {r : SmoothedTriangulation P}

/-- The triangulated bordism `u` is glued from `u₁` and `u₂`, whose vertices it numbers by `g₁` and
`g₂`. -/
structure SmoothedBordism.IsGlued {W₁ : BordismB X Y} {W₂ : BordismB Y P} {V : BordismB X P}
    (u : SmoothedBordism V s r) (u₁ : SmoothedBordism W₁ s t) (u₂ : SmoothedBordism W₂ t r)
    (j₁ : W₁.carrier → V.carrier) (j₂ : W₂.carrier → V.carrier)
    (g₁ : Fin u₁.toTriangulation.numVertices → Fin u.toTriangulation.numVertices)
    (g₂ : Fin u₂.toTriangulation.numVertices → Fin u.toTriangulation.numVertices) : Prop where
  isAmalgam : TriangulationB.IsAmalgam u.toTriangulation j₁ j₂ u₁.outVertex u₂.inVertex g₁ g₂
  inVertex : ∀ v, u.inVertex v = g₁ (u₁.inVertex v)
  outVertex : ∀ v, u.outVertex v = g₂ (u₂.outVertex v)
  coord_left : ∀ x, u.coord (j₁ x) = extend g₁ (u₁.coord x) 0
  coord_right : ∀ x, u.coord (j₂ x) = extend g₂ (u₂.coord x) 0

end DefectTQFT
