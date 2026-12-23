/-
The ∞-category of the operad of little cubes.
-/
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan
import Canon.Lemmas.ComplementaryLemmas.FiniteSetOperad.LittleCubes
import Canon.Lemmas.InfinityCat.CoherentNerveMap

/-!
# The ∞-category of the operad of little cubes

The category of operators of the little `k`-cubes is isomorphic to the category of families of
cubes, as a category with spaces of morphisms. So the ∞-category `TopCat.OperadData.nerve` of the
operad of little cubes is the ∞-operad `InfinityCat.LittleCubesOperad k`.
-/

noncomputable section

open CategoryTheory InfinityCat

namespace ComplementaryLemmas.FiniteSetOperad

variable (k : ℕ)

/-- The functor from the operators of the little cubes to the families of cubes. It is continuous on
the spaces of morphisms. -/
def operatorEnriched :
    EnrichedFunctor TopCat.{0} (littleCubes k).OperatorCategory (CubeFam k) where
  obj n := n
  map (m n : ℕ) := TopCat.ofHom (X := (littleCubes k).Operators m n) (Y := CubeFam.Hom k m n)
    ⟨toCubeHom, continuous_toCubeHom⟩
  map_id _ := rfl
  map_comp _ _ _ := by
    ext p
    exact toCubeHom_operatorComp p.1 p.2

/-- The functor from the families of cubes to the operators of the little cubes. -/
def operatorInverse :
    EnrichedFunctor TopCat.{0} (CubeFam k) (littleCubes k).OperatorCategory where
  obj n := n
  map (m n : ℕ) := TopCat.ofHom (X := CubeFam.Hom k m n) (Y := (littleCubes k).Operators m n)
    ⟨ofCubeHom, continuous_ofCubeHom⟩
  map_id n := by
    ext p
    exact toCubeHom_injective (toCubeHom_ofCubeHom (CubeFam.Hom.id k n))
  map_comp _ _ _ := by
    ext p
    refine toCubeHom_injective ((toCubeHom_ofCubeHom _).trans ?_)
    exact ((toCubeHom_operatorComp _ _).trans (congrArg₂ CubeFam.Hom.comp (toCubeHom_ofCubeHom p.1)
      (toCubeHom_ofCubeHom p.2))).symm

theorem map_comp_inverse (m n : ℕ) :
    (operatorEnriched k).map m n ≫ (operatorInverse k).map m n = 𝟙 _ := by
  ext x
  exact (operatorsHomeomorph k m n).left_inv x

theorem inverse_comp_map (m n : ℕ) :
    (operatorInverse k).map m n ≫ (operatorEnriched k).map m n = 𝟙 _ := by
  ext x
  exact (operatorsHomeomorph k m n).right_inv x

/-- The ∞-category of the operad of little `k`-cubes is `LittleCubesOperad k`. -/
def nerveIso : (littleCubes k).nerve ≅ LittleCubesOperad k where
  hom := CoherentNerve.mapOfEnriched
    ((operatorEnriched k).transportEnrichment TopCat.toSSet)
  inv := CoherentNerve.mapOfEnriched
    ((operatorInverse k).transportEnrichment TopCat.toSSet)
  hom_inv_id := by
    ext d S
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.comp_id _))
    exact congrArg (S.map i j ≫ ·) ((TopCat.toSSet.map_comp _ _).symm.trans
      ((congrArg TopCat.toSSet.map (map_comp_inverse k _ _)).trans (TopCat.toSSet.map_id _)))
  inv_hom_id := by
    ext d S
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.comp_id _))
    exact congrArg (S.map i j ≫ ·) ((TopCat.toSSet.map_comp _ _).symm.trans
      ((congrArg TopCat.toSSet.map (inverse_comp_map k _ _)).trans (TopCat.toSSet.map_id _)))

end ComplementaryLemmas.FiniteSetOperad
