import Canon.Lemmas.DerivedGeometry.AnimatedDG.MapsToPoints
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveModel
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.InfinityCat.PathObjects.Basic

/-!
# Path objects of semifree algebras

Let `k` be a `ℚ`-algebra.  An `m`-simplex of maps of semifree algebras `R → S` is a map
`R → S ⊗ Ω(Δᵐ)` of dg algebras, but `S ⊗ Ω(Δᵐ)` is not semifree.  Its functorial semifree resolution
is: these are functorial path objects of the simplicial category of semifree algebras.

## Main definitions

* `DerivedGeometry.simplexFormsMap`: the map of algebras of forms of an operator and a simplex.
* `DerivedGeometry.semifreePathObjects k`: the path objects.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory CoherentNerve

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {X Y Z : (semifreeAlgebras k).Obj} {m m' m'' : SimplexCategory}

/-- The map of algebras of forms that an operator and a simplex of maps give. -/
def simplexFormsMap (θ : m' ⟶ m) (y : (sHom Y Z).obj (op m')) :
    (tensorForms Y.1).obj (op m) ⟶ (tensorForms Z.1).obj (op m') :=
  (tensorForms Y.1).map θ.op ≫ y.1.app (op m') (𝟙 _)

theorem simplexFormsMap_id (Y : (semifreeAlgebras k).Obj) (m : SimplexCategory) :
    simplexFormsMap (𝟙 m) (sId Y (op m)) = 𝟙 _ :=
  (Category.comp_id _).trans ((tensorForms Y.1).map_id _)

theorem simplexFormsMap_comp (θ : m' ⟶ m) (x : (sHom X Y).obj (op m')) (θ' : m'' ⟶ m')
    (y : (sHom Y Z).obj (op m'')) :
    simplexFormsMap (θ' ≫ θ) (sComp ((sHom X Y).map θ'.op x) y) =
      simplexFormsMap θ x ≫ simplexFormsMap θ' y := by
  have h : x.1.app (op m') (𝟙 _) ≫ (tensorForms Y.1).map θ'.op =
      (tensorForms X.1).map θ'.op ≫ ((sHom X Y).map θ'.op x).1.app (op m'') (𝟙 _) := by
    refine (x.1.naturality θ'.op (𝟙 _)).symm.trans ?_
    exact congrArg (fun t => (tensorForms X.1).map θ'.op ≫ x.1.app (op m'') t)
      ((Category.id_comp θ'.op).trans (Category.comp_id θ'.op).symm)
  refine (congrArg (· ≫ _) ((tensorForms X.1).map_comp θ.op θ'.op)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg ((tensorForms X.1).map θ.op ≫ ·) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ y.1.app (op m'') (𝟙 _)) h.symm)
  exact (Category.assoc _ _ _).symm

/-- The underlying map of a composite with an operator. -/
theorem mapsUnderFormsEquiv_map_sComp (θ : m' ⟶ m) (x : (sHom X Y).obj (op m))
    (y : (sHom Y Z).obj (op m')) :
    mapsUnderFormsEquiv X.1 Z.1 (op m') (sComp ((sHom X Y).map θ.op x) y) =
      mapsUnderFormsEquiv X.1 Y.1 (op m) x ≫ simplexFormsMap θ y := by
  refine (mapsUnderFormsEquiv_sComp _ _).trans ?_
  refine (congrArg (· ≫ y.1.app (op m') (𝟙 _)) (mapsUnderFormsEquiv_map θ.op x)).trans ?_
  exact Category.assoc _ _ _

variable (k) in
/-- The semifree resolutions of the algebras of forms are functorial path objects. -/
def semifreePathObjects [Algebra ℚ k] : PathObjects (semifreeAlgebras k).Obj where
  obj Y m := resolvedAlgebra ((tensorForms Y.1).obj (op m))
  ev Y m := (mapsUnderFormsEquiv _ _ (op m)).symm (resolutionProj _)
  map θ y := homOfMap (X := resolvedAlgebra _) (Y := resolvedAlgebra _)
    (resolutionMap (simplexFormsMap θ y))
  map_id Y m := by
    rw [simplexFormsMap_id, resolutionMap_id]
    exact homOfMap_id
  map_comp {X Y Z m m' m''} θ x θ' y := by
    rw [simplexFormsMap_comp, resolutionMap_comp]
    exact homOfMap_comp (X := resolvedAlgebra ((tensorForms X.1).obj (op m)))
      (Y := resolvedAlgebra ((tensorForms Y.1).obj (op m')))
      (Z := resolvedAlgebra ((tensorForms Z.1).obj (op m''))) _ _
  map_ev {Y Z m m'} θ y := by
    apply (mapsUnderFormsEquiv _ _ (op m')).injective
    refine (mapsUnderFormsEquiv_constSimplex_sComp
      (X := resolvedAlgebra ((tensorForms Y.1).obj (op m)))
      (Y := resolvedAlgebra ((tensorForms Z.1).obj (op m'))) _ _ _ _).trans ?_
    refine Eq.trans ?_ (mapsUnderFormsEquiv_map_sComp
      (X := resolvedAlgebra ((tensorForms Y.1).obj (op m))) _ _ _).symm
    rw [Equiv.apply_symm_apply]
    refine (resolutionMap_proj _).trans (congrArg (· ≫ simplexFormsMap θ y) ?_)
    exact (Equiv.apply_symm_apply _ _).symm

end DerivedGeometry

end
