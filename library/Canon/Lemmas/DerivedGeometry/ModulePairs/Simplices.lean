import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Canon.Lemmas.DerivedGeometry.ModulePairs.Forms
import Canon.Lemmas.DerivedGeometry.ModulePairs.Nerve
import Canon.Lemmas.InfinityCat.CoherentRetract

/-!
# Simplices of maps of semifree pairs as maps into forms

An `m`-simplex of maps from a semifree algebra `R` with a semifree module `M` to `(S, N)` is a map
of pairs from `(R, M)` to `(S ⊗ Ω(Δᵐ), N ⊗ Ω(Δᵐ))`.

## Main definitions and results

* `DerivedGeometry.pairs.simplexMap`: the map between the forms that a simplex of maps gives;
* `DerivedGeometry.pairs.simplex_ext`, `DerivedGeometry.pairs.exists_simplex`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat CoherentNerve

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SemifreePair

variable (X : SemifreePair k) {m m' : SimplexCategoryᵒᵖ}

theorem toTuple_map_levelMap (θ : m ⟶ m') :
    (ModulePair.toTuple k).map (X.levelMap θ) = X.tuple.levelMap θ :=
  ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl

theorem toTuple_map_toLevel (m : SimplexCategoryᵒᵖ) :
    (ModulePair.toTuple k).map (X.toLevel m) = X.tuple.constants m :=
  ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl

end SemifreePair

namespace pairs

variable {X Y Z : (pairs k).Obj} {m m' : SimplexCategoryᵒᵖ}

theorem exists_toTuple_map_eq_app (F : (sHom X Y).obj m) :
    ∃ g : SemifreePair.level X m ⟶ SemifreePair.level Y m,
      (ModulePair.toTuple k).map g = F.1.app m (𝟙 m) :=
  ModulePair.exists_toTuple_map_eq (X := SemifreePair.level X m) (Y := SemifreePair.level Y m)
    (F.1.app m (𝟙 m)) (F.2.2 m (𝟙 m))

/-- The map between the forms on a simplex that a simplex of maps gives. -/
noncomputable def simplexMap (F : (sHom X Y).obj m) :
    SemifreePair.level X m ⟶ SemifreePair.level Y m :=
  (exists_toTuple_map_eq_app F).choose

theorem toTuple_map_simplexMap (F : (sHom X Y).obj m) :
    (ModulePair.toTuple k).map (simplexMap F) = F.1.app m (𝟙 m) :=
  (exists_toTuple_map_eq_app F).choose_spec

theorem simplexMap_sId : simplexMap (sId X m) = 𝟙 _ :=
  (ModulePair.toTuple k).map_injective ((toTuple_map_simplexMap _).trans
    ((ModulePair.toTuple k).map_id (SemifreePair.level X m)).symm)

theorem simplexMap_sComp (F : (sHom X Y).obj m) (G : (sHom Y Z).obj m) :
    simplexMap (sComp F G) = simplexMap F ≫ simplexMap G :=
  (ModulePair.toTuple k).map_injective ((toTuple_map_simplexMap _).trans
    ((congrArg₂ (· ≫ ·) (toTuple_map_simplexMap F) (toTuple_map_simplexMap G)).symm.trans
      ((ModulePair.toTuple k).map_comp _ _).symm))

theorem levelMap_simplexMap (θ : m ⟶ m') (F : (sHom X Y).obj m) :
    SemifreePair.levelMap X θ ≫ simplexMap ((sHom X Y).map θ F) =
      simplexMap F ≫ SemifreePair.levelMap Y θ := by
  have h : (SemifreePair.tuple X).levelMap θ ≫ F.1.app m' θ =
      F.1.app m (𝟙 m) ≫ (SemifreePair.tuple Y).levelMap θ :=
    (congrArg (fun t => (SemifreePair.tuple X).levelMap θ ≫ F.1.app m' t)
      (Category.id_comp θ).symm).trans (F.1.naturality θ (𝟙 m))
  refine (ModulePair.toTuple k).map_injective ((ModulePair.toTuple k).map_comp _ _ |>.trans
    (Eq.trans ?_ ((ModulePair.toTuple k).map_comp _ _).symm))
  refine (congrArg₂ (· ≫ ·) (SemifreePair.toTuple_map_levelMap X θ)
    (toTuple_map_simplexMap _)).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) (toTuple_map_simplexMap F)
      (SemifreePair.toTuple_map_levelMap Y θ)).symm)
  exact (congrArg (fun t => (SemifreePair.tuple X).levelMap θ ≫ F.1.app m' t)
    (Category.comp_id θ)).trans h

/-- Simplices of maps that agree on constants are equal. -/
theorem simplex_ext {F G : (sHom X Y).obj m} (h : SemifreePair.toLevel X m ≫ simplexMap F =
    SemifreePair.toLevel X m ≫ simplexMap G) : F = G := by
  have h' : (SemifreePair.tuple X).constants m ≫ F.1.app m (𝟙 m) =
      (SemifreePair.tuple X).constants m ≫ G.1.app m (𝟙 m) := by
    refine Eq.trans ?_ ((congrArg (ModulePair.toTuple k).map h).trans ?_)
    · exact (congrArg₂ (· ≫ ·) (SemifreePair.toTuple_map_toLevel X m)
        (toTuple_map_simplexMap F)).symm.trans ((ModulePair.toTuple k).map_comp _ _).symm
    · exact ((ModulePair.toTuple k).map_comp _ _).trans (congrArg₂ (· ≫ ·)
        (SemifreePair.toTuple_map_toLevel X m) (toTuple_map_simplexMap G))
  have hA : (algebraPart (SemifreePair.tuple X) (SemifreePair.tuple Y)).app m F.1 =
      (algebraPart (SemifreePair.tuple X) (SemifreePair.tuple Y)).app m G.1 :=
    congrArg Subtype.val ((mapsUnderFormsEquiv (SemifreePair.tuple X).alg.1
      (SemifreePair.tuple Y).alg.1 m).injective
        (a₁ := ⟨_, F.2.1⟩) (a₂ := ⟨_, G.2.1⟩) (congrArg ModuleTuple.Hom.algHom h'))
  exact Subtype.ext (tupleSimplex_ext hA (SemifreeTuple.hom_ext_constants
    (congrArg (fun H => H.app m (𝟙 m)) hA) ((F.2.2 m (𝟙 m)).trans (G.2.2 m (𝟙 m)).symm) h'))

/-- Every map of pairs to the forms is the constants of a simplex of maps. -/
theorem exists_simplex (v : (ModulePair.ofSemifree k).obj X ⟶ SemifreePair.level Y m) :
    ∃ F : (sHom X Y).obj m, SemifreePair.toLevel X m ≫ simplexMap F = v := by
  let X' : SemifreePair k := X
  let Y' : SemifreePair k := Y
  let ψ : (sHom (tensorForms X'.alg.1) (tensorForms Y'.alg.1)).obj m :=
    simplexOfMap (ModulePair.algMap v)
  let G : X'.level m ⟶ Y'.level m := SemifreePair.extendLevel (ψ.app m (𝟙 m)) v
    (underlyingMap_simplexOfMap (ModulePair.algMap v))
  obtain ⟨F, hF, hFG⟩ := exists_tupleSimplex (X := X'.tuple) (Y := Y'.tuple) ψ
    ((ModulePair.toTuple k).map G) rfl
  have hI : ∀ (n : SimplexCategoryᵒᵖ) (θ : m ⟶ n), (F.app n θ).indexHom = 𝟙 (FinPtd.of.{u} 1) :=
    fun n θ => ((congrArg (fun t => (F.app n t).indexHom) (Category.id_comp θ).symm).trans
      (indexHom_restrict k F (𝟙 m) θ)).trans (congrArg ModuleTuple.Hom.indexHom hFG)
  have hmem : F ∈ (tupleMaps X'.tuple Y'.tuple).obj m := by
    show (algebraPart X'.tuple Y'.tuple).app m F ∈ (mapsUnderForms _ _).obj m
    rw [hF]
    exact simplexOfMap_mem _
  have hG : simplexMap (X := X) (Y := Y) ⟨F, hmem, hI⟩ = G :=
    (ModulePair.toTuple k).map_injective ((toTuple_map_simplexMap _).trans hFG)
  exact ⟨⟨F, hmem, hI⟩, (congrArg (X'.toLevel m ≫ ·) hG).trans
    (SemifreePair.toLevel_extendLevel (ψ.app m (𝟙 m)) v _)⟩

/-- The constant simplices of maps are the maps of forms. -/
theorem toLevel_simplexMap_constSimplex {X Y : SemifreePair k} (f : X ⟶ Y)
    (m : SimplexCategoryᵒᵖ) :
    X.toLevel m ≫ simplexMap (constSimplex ((SemifreePair.toPairs k).map f) m) =
      (ModulePair.ofSemifree k).map f ≫ Y.toLevel m := by
  refine (ModulePair.toTuple k).map_injective (((ModulePair.toTuple k).map_comp _ _).trans
    (Eq.trans ?_ ((ModulePair.toTuple k).map_comp _ _).symm))
  refine (congrArg₂ (· ≫ ·) (X.toTuple_map_toLevel m) (toTuple_map_simplexMap _)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (Y.toTuple_map_toLevel m)).symm)
  exact constants_tupleExtension (SemifreePair.tupleHom f) m

end pairs

end DerivedGeometry
