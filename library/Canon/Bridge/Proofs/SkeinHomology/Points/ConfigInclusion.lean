/-
Morphisms inside planes of a family, included in a larger open subset.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.ReadingNatural
import Canon.Bridge.Proofs.SkeinHomology.Points.ConfigIso
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.MotionInclusion

/-!
# Morphisms inside planes along inclusions

Objects inside the planes of a family do not depend on the open subset around the planes, so
neither do the morphisms between them that come from morphisms in copies of the plane.

## Main statements

* `RibbonGraphB.arrow_mk_map_inPlanes`: morphisms inside planes.
-/

open CategoryTheory Set TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w zM uS

private theorem arrow_mk_map_of_comp_eq {B D D' : Type*} [Category B] [Category D] [Category D']
    {F : B ⥤ D} {I : D ⥤ D'} {F' : B ⥤ D'} (h : F ⋙ I = F') {P Q : B} (f : P ⟶ Q) :
    Arrow.mk (I.map (F.map f)) = Arrow.mk (F'.map f) := by
  subst h
  rfl

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {M : Type zM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U U' : Opens M} (hU : U ≤ U') {r : ℕ}
  {g g' : TamePlanes (orientedSurface.{uS} M) r} (hg : PlanesWithin U g)
  (hg' : PlanesWithin U' g') (e : g' = g)

include e in
/-- **Morphisms inside planes** in a larger open subset. -/
theorem arrow_mk_map_inPlanes {P Q : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)}
    (f : P ⟶ Q) :
    Arrow.mk ((SkeinCat.inclusion k θ hU).map
        ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily g) hg).map f)) =
      Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily g') hg').map f) := by
  subst e
  exact arrow_mk_map_of_comp_eq ((Functor.assoc _ _ _).trans (congrArg (_ ⋙ ·)
    (SkeinCat.juxtaposeFamily_comp_inclusion k θ hU hg (pairwiseDisjoint_planeFamily g')))) f

end RibbonGraphB

end
