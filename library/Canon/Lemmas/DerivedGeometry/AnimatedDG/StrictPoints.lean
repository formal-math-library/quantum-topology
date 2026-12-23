import Canon.Lemmas.DerivedGeometry.AnimatedDG.PointsFamily
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.DerivedGeometry.DG.Comparison

/-!
# The space of strict families of points

For a diagram `p` of polynomial algebras and a commutative dg algebra `S` the strict families of
points of `p` in `S` form a simplicial set: an `m`-simplex is a family of points in the cycles of
degree zero of `(S ⊗ Ω(Δᵐ)) ⊗ Ω(Δ^•)`.

* `DerivedGeometry.cycleAlgebraMap f`: the map of simplicial algebras of cycles given by a map.
* `DerivedGeometry.strictPoints p S`: the simplicial set of strict families.
* `DerivedGeometry.strictPointsRestrict f`: restriction along a map of shapes.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The map of simplicial algebras of cycles given by a map of dg algebras. -/
def cycleAlgebraMap {R S : CommDGAlgCat.{u} k} (f : R ⟶ S) : cycleAlgebra R ⟶ cycleAlgebra S :=
  Functor.whiskerRight (tensorFormsHom f) CommDGAlgCat.degreeZeroCycles

theorem cycleAlgebraMap_id (R : CommDGAlgCat.{u} k) : cycleAlgebraMap (𝟙 R) = 𝟙 _ := by
  rw [cycleAlgebraMap, tensorFormsHom_id, Functor.whiskerRight_id']
  rfl

theorem cycleAlgebraMap_comp {R S T : CommDGAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) :
    cycleAlgebraMap (f ≫ g) = cycleAlgebraMap f ≫ cycleAlgebraMap g := by
  rw [cycleAlgebraMap, tensorFormsHom_comp]
  exact Functor.whiskerRight_comp _ _ _

variable {K L : SSet.{u}} (p : K ⟶ nerve (PolynomialAlgebraCat k)) (S : CommDGAlgCat.{u} k)

/-- The simplicial set of strict families of points: an `m`-simplex is a family in the cycles of
`(S ⊗ Ω(Δᵐ)) ⊗ Ω(Δ^•)`. -/
def strictPoints : SSet.{u} where
  obj m := PointsFamily p (cycleAlgebra ((tensorForms S).obj m))
  map θ := ↾fun c => c.postcomp (cycleAlgebraMap ((tensorForms S).map θ))
  map_id m := by
    apply ConcreteCategory.hom_ext
    intro (c : PointsFamily p (cycleAlgebra ((tensorForms S).obj m)))
    show c.postcomp (cycleAlgebraMap ((tensorForms S).map (𝟙 m))) = c
    rw [(tensorForms S).map_id, cycleAlgebraMap_id, PointsFamily.postcomp_id]
  map_comp {m m' m''} θ θ' := by
    apply ConcreteCategory.hom_ext
    intro (c : PointsFamily p (cycleAlgebra ((tensorForms S).obj m)))
    show c.postcomp (cycleAlgebraMap ((tensorForms S).map (θ ≫ θ'))) = _
    rw [(tensorForms S).map_comp, cycleAlgebraMap_comp, PointsFamily.postcomp_comp]
    rfl

variable {p S}

theorem strictPoints_map {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (c : (strictPoints p S).obj m) :
    (strictPoints p S).map θ c =
      PointsFamily.postcomp (cycleAlgebraMap ((tensorForms S).map θ)) c :=
  rfl

/-- Restriction of strict families along a map of shapes. -/
def strictPointsRestrict (f : L ⟶ K) : strictPoints p S ⟶ strictPoints (f ≫ p) S where
  app _ := ↾fun c => PointsFamily.restrict f c
  naturality _ _ _ := rfl

theorem strictPointsRestrict_app (f : L ⟶ K) {m : SimplexCategoryᵒᵖ}
    (c : (strictPoints p S).obj m) :
    (strictPointsRestrict f).app m c = PointsFamily.restrict f c :=
  rfl

end DerivedGeometry
