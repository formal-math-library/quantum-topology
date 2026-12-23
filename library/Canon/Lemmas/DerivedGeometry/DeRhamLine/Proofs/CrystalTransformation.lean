import Canon.Lemmas.DerivedGeometry.DeRhamLine.CrystalMaps
import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.StrictModelsTransformation

/-!
# Free modules mapped to the crystal along a diagram of points

Along a diagram of points, compatible cycles in the base changes give a natural transformation
from the strict base changes of the free module on them to the crystal, which fixes the algebras
and the positions: a section of vertical arrows in the family of modules.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.crystalTransformation`: the natural transformation.
* `DerivedGeometry.DeRhamLine.exists_crystalSection`: its section of arrows.
-/

noncomputable section

universe u

open CategoryTheory InfinityCat

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] [CharZero k] (W : ConnectionModule (lineDerivation k))
  {R : CommDGAlgCat.{u} k} {ι : Type u} {J : Type (u + 1)} [SmallCategory J]
  (d : J ⥤ LinePoint k)
  (φ : (Functor.const J).obj R ⟶ (d ⋙ pointsModel k) ⋙ inducedFunctor _)
  (v : ∀ j, ι → W.toSemifree.basis →₀ (d.obj j).alg)
  (hv : ∀ j l, v j l ∈ (fibreAt W (d.obj j).pt).toDGModule.deg 0)
  (hd : ∀ j l, (fibreAt W (d.obj j).pt).toDGModule.d (v j l) = 0)
  (hnat : ∀ {i j : J} (g : i ⟶ j) (l : ι), pushLin W (d.map g).toAlgHom (d.obj j).pt
    (displacement (d.map g)) (v i l) = v j l)

/-- The natural transformation given by compatible cycles. -/
def crystalTransformation :
    StrictModels.strictFamily φ (freeModule R ι) ⟶ d ⋙ crystalFunctor W where
  app j := crystalHom W (d.obj j) (φ.app j) (v j) (hv j) (hd j)
  naturality i j g :=
    changeTupleHom_crystalHom (d.map g) (StrictModels.app_comp_map φ g) (hnat g)

/-- **Compatible cycles give a section of arrows into the crystal.** -/
theorem exists_crystalSection :
    ∃ η : nerve J ⟶ sectionArrows (moduleFamilyProj k) (StrictModels.strictSection φ (freeModule R ι))
        (CoherentNerve.nerveToCoherent ((d ⋙ crystalFunctor W) ⋙ tupleConstantForms k)),
      η ≫ sectionArrows.proj _ _ _ = 𝟙 _ ∧
        sectionArrows.arrow η = CoherentNerve.transformationCylinder (Functor.whiskerRight
          (crystalTransformation W d φ v hv hd hnat) (tupleConstantForms k)) :=
  SemifreeTuples.exists_transformationSection _ (fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩

end DerivedGeometry.DeRhamLine
