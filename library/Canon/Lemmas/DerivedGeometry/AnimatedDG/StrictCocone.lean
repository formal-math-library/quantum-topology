import Canon.Lemmas.DerivedGeometry.AnimatedDG.JointResolution
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PointsFamily
import Canon.Lemmas.InfinityCat.CoherentCoconeCylinder
import Canon.Lemmas.InfinityCat.CoherentPointsCocone
import Canon.DerivedGeometry.DG.Comparison
import Canon.InfinityCat.Colimit

/-!
# The cocone of a family of points

A diagram of polynomial algebras is a diagram of semifree dg algebras in degree zero. A family of
points of it in the degree-zero cycles of `S ⊗ Ω(Δ^•)` is a strict cocone under this diagram, so
gives a cocone with vertex `S` in the infinity-category of dg algebras.

## Main definitions and results

* `DerivedGeometry.polynomialInclusion k`: polynomial algebras as semifree dg algebras.
* `DerivedGeometry.polynomialDiagram p`: the diagram in `DGAlgebra k`.
* `DerivedGeometry.pointsStrictCocone c`: the strict cocone of a family of points.
* `DerivedGeometry.pointsCocone c`: the cocone of a family of points, with
  `DerivedGeometry.ι₀_pointsCocone` and `DerivedGeometry.ι₁_pointsCocone`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

variable {k} in
/-- A map of polynomial algebras, as a map of dg algebras in degree zero. -/
noncomputable def polynomialMap {a b : PolynomialAlgebraCat k} (f : a ⟶ b) :
    (polynomialDGAlgebra k a.arity).1 ⟶ (polynomialDGAlgebra k b.arity).1 :=
  CommDGAlgCat.ofZeroCyclesHom ((show a.Ring →ₐ[k] b.Ring from f).codRestrict _
    fun _ => ⟨CommDGAlgCat.mem_degreeZeroDeg_zero _, rfl⟩)

variable {k} in
theorem polynomialMap_apply {a b : PolynomialAlgebraCat k} (f : a ⟶ b) (x : a.Ring) :
    (polynomialMap f).hom.toAlgHom x = (show a.Ring →ₐ[k] b.Ring from f) x :=
  rfl

variable {k} in
theorem polynomialMap_id (a : PolynomialAlgebraCat k) : polynomialMap (𝟙 a) = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_))
  rfl

variable {k} in
theorem polynomialMap_comp {a b c : PolynomialAlgebraCat k} (f : a ⟶ b) (g : b ⟶ c) :
    polynomialMap (f ≫ g) = polynomialMap f ≫ polynomialMap g := by
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_))
  rfl

/-- Polynomial algebras as semifree dg algebras in degree zero. -/
noncomputable def polynomialInclusion : PolynomialAlgebraCat k ⥤ SemifreeObj k where
  obj a := polynomialDGAlgebra k a.arity
  map {a b} f := homOfMap (X := polynomialDGAlgebra k a.arity) (Y := polynomialDGAlgebra k b.arity)
    (polynomialMap f)
  map_id a := (congrArg (homOfMap (X := polynomialDGAlgebra k a.arity)
    (Y := polynomialDGAlgebra k a.arity)) (polynomialMap_id a)).trans homOfMap_id
  map_comp {a _ c} f g := (congrArg (homOfMap (X := polynomialDGAlgebra k a.arity)
    (Y := polynomialDGAlgebra k c.arity)) (polynomialMap_comp f g)).trans (homOfMap_comp _ _)

variable {k} {K : SSet.{u}} (p : K ⟶ nerve (PolynomialAlgebraCat k))

/-- A diagram of polynomial algebras, in the infinity-category of dg algebras. -/
noncomputable def polynomialDiagram : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ DGAlgebra k where
  app d := ↾fun σ => (CoherentNerve.ofNerve (SemifreeObj k)).app d
    ((p.app d σ.down : ComposableArrows _ _) ⋙ polynomialInclusion k)
  naturality d d' θ := by
    ext σ
    change (CoherentNerve.ofNerve (SemifreeObj k)).app d'
        ((p.app d' (K.map θ σ.down) : ComposableArrows _ _) ⋙ polynomialInclusion k) =
      (SimplicialNerve (SemifreeObj k)).map θ ((CoherentNerve.ofNerve (SemifreeObj k)).app d
        ((p.app d σ.down : ComposableArrows _ _) ⋙ polynomialInclusion k))
    rw [NatTrans.naturality_apply p θ σ.down]
    exact NatTrans.naturality_apply (CoherentNerve.ofNerve (SemifreeObj k)) θ
      ((p.app d σ.down : ComposableArrows _ _) ⋙ polynomialInclusion k)

variable {p} {S : SemifreeObj k}

/-- A point in the cycles of `S ⊗ Ω(Δᵐ)`, as an `m`-simplex of maps to `S`. -/
noncomputable def simplexOfPoint {a : PolynomialAlgebraCat k} {d : SimplexCategoryᵒᵖ}
    (g : a.Ring →ₐ[k] (cycleAlgebra S.1).obj d) :
    (sHom ((polynomialInclusion k).obj a) S).obj d :=
  (mapsUnderFormsEquiv (polynomialDGAlgebra k a.arity).1 S.1 d).symm
    (CommDGAlgCat.ofZeroCyclesHom g)

theorem map_simplexOfPoint {a : PolynomialAlgebraCat k} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (g : a.Ring →ₐ[k] (cycleAlgebra S.1).obj d) :
    (sHom ((polynomialInclusion k).obj a) S).map θ (simplexOfPoint g) =
      simplexOfPoint (((cycleAlgebra S.1).map θ).hom.comp g) := by
  apply (mapsUnderFormsEquiv (polynomialDGAlgebra k a.arity).1 S.1 d').injective
  refine (mapsUnderFormsEquiv_map θ _).trans ?_
  rw [simplexOfPoint, simplexOfPoint, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext rfl)

theorem sComp_simplexOfPoint {a b : PolynomialAlgebraCat k} (f : a ⟶ b) {d : SimplexCategoryᵒᵖ}
    (g : b.Ring →ₐ[k] (cycleAlgebra S.1).obj d) :
    CoherentNerve.sComp (CoherentNerve.constSimplex ((polynomialInclusion k).map f) d)
        (simplexOfPoint g) =
      simplexOfPoint (g.comp f) := by
  apply (mapsUnderFormsEquiv (polynomialDGAlgebra k a.arity).1 S.1 d).injective
  refine (mapsUnderFormsEquiv_sPrecomp (X := polynomialDGAlgebra k a.arity)
    (Y := polynomialDGAlgebra k b.arity) (R := S) _ d (simplexOfPoint g)).trans ?_
  rw [simplexOfPoint, simplexOfPoint, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext rfl)

variable (c : PointsFamily p (cycleAlgebra S.1))

/-- The labelling of the shape by a family of points. -/
noncomputable def pointsLabelling :
    CoherentNerve.PointsLabelling (polynomialInclusion k) S K where
  chain {d} σ := p.app d σ
  chain_map θ σ := NatTrans.naturality_apply p θ σ
  point σ := simplexOfPoint (c.point σ)
  map_point θ σ _ := (map_simplexOfPoint θ _).trans
    ((congrArg simplexOfPoint (c.map_point θ σ)).trans (sComp_simplexOfPoint _ _).symm)

/-- The strict cocone of a family of points. -/
noncomputable def pointsStrictCocone : CoherentNerve.StrictCocone (polynomialDiagram p) S :=
  (pointsLabelling c).toStrictCocone

/-- The cocone of a family of points. -/
noncomputable def pointsCocone :
    SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶ DGAlgebra k :=
  (pointsStrictCocone c).cylinder

/-- The cocone of a family of points lies under the diagram. -/
theorem ι₀_pointsCocone : SSet.ι₀ ≫ pointsCocone c = polynomialDiagram p :=
  (pointsStrictCocone c).ι₀_cylinder

/-- The vertex of the cocone of a family of points is the algebra. -/
theorem ι₁_pointsCocone :
    SSet.ι₁ ≫ pointsCocone c = SSet.const (CoherentNerve.vertexOf S) :=
  (pointsStrictCocone c).ι₁_cylinder

end DerivedGeometry
