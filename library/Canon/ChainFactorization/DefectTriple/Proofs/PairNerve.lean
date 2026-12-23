/-
Continuous functors as simplicial functors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.CoherentNerve
import Canon.Bridge.Proofs.FactorizationHomology.Finality.UnderlyingNerve

/-!
# Simplicial functors of continuous functors

A functor of topological categories that is continuous on spaces of maps is a simplicial functor
of their singular enrichments, so gives a map of coherent nerves.

## Main definitions

* `FieldTheoryResults.DefectTriple.continuousFunctor`: the simplicial functor of a continuous functor.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory InfinityCat
open InfinityCat.OperadicNerve (Objects)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {C C' : Type 1} [Category.{0} C] [Category.{0} C']

variable [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]

variable {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The value of a functor at an object with its enrichments. -/
def objMap (G : C ⥤ C') (X : Objects hC) : Objects hC' :=
  G.obj X

/-- The map of spaces of maps of a continuous functor. -/
def homMapTop (G : C ⥤ C') (hG : ∀ X Y : C, Continuous fun f : X ⟶ Y => G.map f)
    (X Y : Objects hC) :
    (X ⟶[TopCat.{0}] Y) ⟶ (objMap (hC' := hC') G X ⟶[TopCat.{0}] objMap (hC' := hC') G Y) :=
  TopCat.ofHom ⟨_, hG X Y⟩

/-- The simplicial functor of a functor that is continuous on spaces of maps. -/
def continuousFunctor (G : C ⥤ C') (hG : ∀ X Y : C, Continuous fun f : X ⟶ Y => G.map f) :
    EnrichedFunctor SSet.{0} (Objects hC) (Objects hC') where
  obj := objMap G
  map X Y := TopCat.toSSet.map (homMapTop G hG X Y)
  map_id X := by
    show (Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map (eId TopCat X)) ≫ _ =
      Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map (eId TopCat _)
    rw [Category.assoc, ← Functor.map_comp]
    congr 2
    ext
    exact G.map_id X
  map_comp X Y Z := by
    show (Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map (eComp TopCat X Y Z)) ≫ _ =
      _ ≫ Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map (eComp TopCat _ _ _)
    rw [Category.assoc, ← Functor.map_comp, Functor.LaxMonoidal.μ_natural_assoc,
      ← Functor.map_comp]
    congr 2
    ext p
    exact G.map_comp p.1 p.2

end FieldTheoryResults.DefectTriple

end
