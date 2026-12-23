/-
A 3-morphism on manifolds with smooth strata is a vector on one sphere.
-/
import Canon.Lemmas.DefectTQFT.Gray.ThreeMorphismsLimit
import Canon.Lemmas.DefectTQFT.SmoothBord.Gray.Limit

/-!
# 3-morphisms on one sphere

The 3-morphisms of a theory on decorated manifolds with smooth strata are families of vectors on
spheres.  A family is determined by its member on any sphere, which may be any vector there.

## Main result

* `DefectTQFT.smoothThreeMorphisms_bijective_apply`
-/

open CategoryTheory

namespace DefectTQFT

universe v u

variable {D : DefectData.{u} 3} {F : (adjacencyLevel.{u} 3).Maps D.Label} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {a b : A.data.D3} {f g : SurfaceWord A.data a b} {glyph : Glyph A G} {X X' : StepSequence G f g}

/-- The space of 3-morphisms is isomorphic to the value of the theory on every sphere with smooth
strata between the two diagrams. -/
theorem smoothThreeMorphisms_bijective_apply (H : TriangulationsMatch D F) {k : Type v} [Field k]
    (Z : DecoratedClosed F ⥤ ModuleCat.{v} k) [Z.Braided] (S : SmoothSphere F glyph X X') :
    Function.Bijective fun φ : smoothThreeMorphisms glyph Z X X' => φ.1 S := by
  let r := S.someDrawing
  have e : IsIso (r.comparison H) := inferInstanceAs (IsIso (H.matching.iso _ _).hom)
  have h := ((ConcreteCategory.isIso_iff_bijective (Z.map (r.comparison H))).1 inferInstance).comp
    ((threeMorphisms.bijective_apply r.1).comp (smoothLimitEquiv H Z X X').bijective)
  convert h using 2 with φ
  exact (map_comparison_smoothLimitEquiv H Z φ r).symm

end DefectTQFT
