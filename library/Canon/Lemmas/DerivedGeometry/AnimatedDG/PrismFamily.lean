import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPoints
import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Simplices of strict families of points as families on prisms

A family of points in `S ⊗ Ω(Δᵐ)` is a family on the product of the shape with `Δ[m]` in `S`: at a
pair of a simplex and a simplex `β` of `Δ[m]` the forms on `Δᵐ` are pulled back along `β` and
multiplied with the forms on the simplex.

## Main definitions and results

* `DerivedGeometry.collapseForms S β`: the map `(S ⊗ Ω(Δᵐ)) ⊗ Ω(Δᵈ) ⟶ S ⊗ Ω(Δᵈ)`.
* `DerivedGeometry.prismPoints c`: the family on the prism, natural in the simplex and the shape.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R S : CommDGAlgCat.{u} k} {m m' d d' : SimplexCategoryᵒᵖ}

variable (S) in
/-- Pulling the forms on `Δᵐ` back along a simplex of it and multiplying. -/
def collapseForms (β : m ⟶ d) :
    (tensorForms ((tensorForms S).obj m)).obj d ⟶ (tensorForms S).obj d :=
  descForms ((tensorForms S).map β) ((formsIncl S).app d)

theorem map_collapseForms (β : m ⟶ d) (θ : d ⟶ d') :
    (tensorForms ((tensorForms S).obj m)).map θ ≫ collapseForms S (β ≫ θ) =
      collapseForms S β ≫ (tensorForms S).map θ := by
  refine tensorForms_hom_ext ?_ ?_
  · rw [collapseForms, collapseForms, constants_map_assoc, constants_descForms,
      constants_descForms_assoc, Functor.map_comp]
  · rw [collapseForms, collapseForms, formsIncl_descForms_assoc,
      ← (formsIncl ((tensorForms S).obj m)).naturality_assoc θ, formsIncl_descForms,
      (formsIncl S).naturality θ]

theorem tensorFormsHom_map_collapseForms (γ : m ⟶ m') (β : m' ⟶ d) :
    (tensorFormsHom ((tensorForms S).map γ)).app d ≫ collapseForms S β =
      collapseForms S (γ ≫ β) := by
  refine tensorForms_hom_ext ?_ ?_
  · rw [collapseForms, collapseForms, constants_descForms, ← Category.assoc,
      show constants ((tensorForms S).obj m) d ≫ (tensorFormsHom ((tensorForms S).map γ)).app d =
          (tensorForms S).map γ ≫ constants ((tensorForms S).obj m') d from
        CommDGAlgCat.tensorLeft_tensorMap _ _,
      Category.assoc, constants_descForms, Functor.map_comp]
  · rw [collapseForms, collapseForms, formsIncl_descForms, ← Category.assoc,
      show (formsIncl ((tensorForms S).obj m)).app d ≫
          (tensorFormsHom ((tensorForms S).map γ)).app d =
            𝟙 _ ≫ (formsIncl ((tensorForms S).obj m')).app d from
        CommDGAlgCat.tensorRight_tensorMap _ _,
      Category.id_comp, formsIncl_descForms]

/-- Collapsing the forms after a map to `S ⊗ Ω(Δᵐ)` is the simplex of maps that it gives. -/
theorem tensorFormsHom_collapseForms (h : R ⟶ (tensorForms S).obj m) (β : m ⟶ d) :
    (tensorFormsHom h).app d ≫ collapseForms S β = (simplexOfMap h).app d β := by
  refine tensorForms_hom_ext ?_ ?_
  · rw [← Category.assoc, show constants R d ≫ (tensorFormsHom h).app d =
        h ≫ constants ((tensorForms S).obj m) d from CommDGAlgCat.tensorLeft_tensorMap _ _,
      Category.assoc, collapseForms, constants_descForms]
    exact (constants_descForms _ _).symm
  · rw [← Category.assoc, show (formsIncl R).app d ≫ (tensorFormsHom h).app d =
        𝟙 _ ≫ (formsIncl ((tensorForms S).obj m)).app d from CommDGAlgCat.tensorRight_tensorMap _ _,
      Category.id_comp, collapseForms, formsIncl_descForms]
    exact (formsIncl_descForms _ _).symm

variable {K L : SSet.{u}} {p : K ⟶ nerve (PolynomialAlgebraCat k)} {n n' : SimplexCategory}

/-- The family on the prism of a simplex of strict families. -/
def prismPoints (c : PointsFamily p (cycleAlgebra ((tensorForms S).obj (op n)))) :
    PointsFamily (fst K (SSet.stdSimplex.obj n) ≫ p) (cycleAlgebra S) where
  point {d} z := (CommDGAlgCat.degreeZeroCycles.map
    (collapseForms S (SSet.stdSimplex.objEquiv z.2).op)).hom.comp (c.point z.1)
  map_point {d d'} θ z := by
    have h := congrArg (fun f => (CommDGAlgCat.degreeZeroCycles.map f).hom)
      (map_collapseForms (S := S) (SSet.stdSimplex.objEquiv z.2).op θ)
    simp only [Functor.map_comp, CommAlgCat.hom_comp] at h
    exact (AlgHom.comp_assoc _ _ _).symm.trans
      ((congrArg (fun f => AlgHom.comp f (c.point z.1)) h.symm).trans
        ((AlgHom.comp_assoc _ _ _).trans
          ((congrArg _ (c.map_point θ z.1)).trans (AlgHom.comp_assoc _ _ _).symm)))

theorem prismPoints_point (c : PointsFamily p (cycleAlgebra ((tensorForms S).obj (op n))))
    {d : SimplexCategoryᵒᵖ} (z : (K ⊗ SSet.stdSimplex.obj n : SSet.{u}).obj d) :
    (prismPoints c).point z = (CommDGAlgCat.degreeZeroCycles.map
      (collapseForms S (SSet.stdSimplex.objEquiv z.2).op)).hom.comp (c.point z.1) :=
  rfl

/-- The families on prisms are natural in the simplex. -/
theorem point_restrict_prismPoints (θ : n' ⟶ n)
    (c : PointsFamily p (cycleAlgebra ((tensorForms S).obj (op n)))) {d : SimplexCategoryᵒᵖ}
    (z : (K ⊗ SSet.stdSimplex.obj n' : SSet.{u}).obj d) :
    (prismPoints c).point ((K ◁ SSet.stdSimplex.map θ).app d z) =
      (prismPoints (c.postcomp (cycleAlgebraMap ((tensorForms S).map θ.op)))).point z := by
  have h := congrArg (fun f => (CommDGAlgCat.degreeZeroCycles.map f).hom)
    (tensorFormsHom_map_collapseForms (S := S) θ.op (SSet.stdSimplex.objEquiv z.2).op)
  simp only [Functor.map_comp, CommAlgCat.hom_comp] at h
  rw [prismPoints_point, prismPoints_point]
  refine Eq.trans ?_ (AlgHom.comp_assoc _ _ _)
  exact congrArg (fun f => AlgHom.comp f (c.point z.1)) h.symm

end DerivedGeometry
