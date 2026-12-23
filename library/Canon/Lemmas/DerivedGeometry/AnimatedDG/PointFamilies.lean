import Canon.Lemmas.DerivedGeometry.AnimatedDG.MapsToPoints
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.CycleMaps

/-!
# Families of points of a diagram on the point

A diagram of polynomial algebras on the point is one algebra `a`, which has a tautological family
of points in itself. The strict families of the diagram in `S` are the simplices of maps from `a`
to `S`.

## Main definitions and results

* `DerivedGeometry.tautologicalFamily q`: the tautological family.
* `DerivedGeometry.isIso_mapsToPoints_tautologicalFamily`: maps out of `a` are the strict families.
* `DerivedGeometry.pointsStrictCocone_tautologicalFamily`: its strict cocone consists of
  identities.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (q : (Δ[0] : SSet.{u}) ⟶ nerve (PolynomialAlgebraCat k))

/-- The vertex of the point. -/
abbrev pointVertex : (Δ[0] : SSet.{u}).obj (op ⦋0⦌) :=
  SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))

/-- The algebra of a diagram on the point. -/
abbrev pointAlgebra : PolynomialAlgebraCat k :=
  diagramSource q pointVertex

theorem map_pointVertex {d : SimplexCategoryᵒᵖ} (σ : (Δ[0] : SSet.{u}).obj d) :
    σ = (Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op pointVertex :=
  SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _

/-- All simplices of the point have the same algebra. -/
theorem diagramSource_point {d : SimplexCategoryᵒᵖ} (σ : (Δ[0] : SSet.{u}).obj d) :
    diagramSource q σ = pointAlgebra q := by
  rw [map_pointVertex σ]
  exact diagramSource_map_of_zero q _ _ (Subsingleton.elim (α := Fin 1) _ _)

/-- The chains of a diagram on the point consist of identities. -/
theorem diagramChain_map_point {d : SimplexCategoryᵒᵖ} (σ : (Δ[0] : SSet.{u}).obj d)
    (i j : Fin (d.unop.len + 1)) (h : i ≤ j) :
    ∃ e : (diagramChain q σ).obj i = (diagramChain q σ).obj j,
      (diagramChain q σ).map (homOfLE h) = eqToHom e := by
  rw [map_pointVertex σ, diagramChain_map]
  exact ⟨rfl, (diagramChain q pointVertex).map_id _⟩

/-- The tautological point of a polynomial algebra in the forms with values in it. -/
def tautologicalPoint (a : PolynomialAlgebraCat k) (d : SimplexCategoryᵒᵖ) :
    a.Ring →ₐ[k] (cycleAlgebra (polynomialDGAlgebra k a.arity).1).obj d :=
  ((constants (polynomialDGAlgebra k a.arity).1 d).hom.toAlgHom).codRestrict _
    fun x => CommDGAlgCat.mem_zeroCycles_of_hom _ x

theorem map_tautologicalPoint (a : PolynomialAlgebraCat k) {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') :
    ((cycleAlgebra (polynomialDGAlgebra k a.arity).1).map θ).hom.comp (tautologicalPoint a d) =
      tautologicalPoint a d' :=
  AlgHom.ext fun x => Subtype.ext
    (congrArg (fun f => f.hom.toAlgHom x) (constants_map (R := (polynomialDGAlgebra k a.arity).1) θ))

/-- The tautological point is the identity simplex of maps. -/
theorem simplexOfPoint_tautologicalPoint (a : PolynomialAlgebraCat k) (d : SimplexCategoryᵒᵖ) :
    simplexOfPoint (S := polynomialDGAlgebra k a.arity) (tautologicalPoint a d) =
      CoherentNerve.sId (C := SemifreeObj k) (polynomialDGAlgebra k a.arity) d := by
  apply (mapsUnderFormsEquiv (polynomialDGAlgebra k a.arity).1
    (polynomialDGAlgebra k a.arity).1 d).injective
  refine (Equiv.apply_symm_apply _ _).trans (Eq.trans ?_ (Category.comp_id _).symm)
  exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext rfl)

/-- The tautological family of points of a diagram on the point. -/
def tautologicalFamily :
    PointsFamily q (cycleAlgebra (polynomialDGAlgebra k (pointAlgebra q).arity).1) where
  point {d} σ := (tautologicalPoint (pointAlgebra q) d).comp
    (eqToHom (diagramSource_point q σ) : diagramSource q σ ⟶ pointAlgebra q)
  map_point {d d'} θ σ := by
    rw [← AlgHom.comp_assoc, map_tautologicalPoint]
    refine Eq.trans ?_ (AlgHom.comp_assoc _ _ _).symm
    refine congrArg (tautologicalPoint _ d').comp ?_
    obtain ⟨e, he⟩ := diagramChain_map_point q σ 0 (θ.unop.toOrderHom 0) (Fin.zero_le _)
    change _ = (_ ≫ eqToHom _) ≫ eqToHom _
    rw [he, eqToHom_trans, eqToHom_trans]

variable {q}

/-- A family of points on the point is determined by the point of the vertex. -/
theorem pointsFamily_ext_point {B : SimplicialObject (CommAlgCat.{u} k)}
    {c c' : PointsFamily q B} (h : c.point pointVertex = c'.point pointVertex) : c = c' := by
  refine PointsFamily.ext ?_
  funext d σ
  obtain rfl : σ = (Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op pointVertex :=
    map_pointVertex σ
  have e := (c.map_point (SimplexCategory.const d.unop ⦋0⦌ 0).op pointVertex).symm.trans
    ((congrArg (AlgHom.comp _) h).trans (c'.map_point _ _))
  rw [diagramTransition_of_zero q _ _ (Subsingleton.elim (α := Fin 1) _ _)] at e
  exact comp_eqToHom_injective _ e

variable (q)

/-- Maps out of the algebra of a diagram on the point are its strict families of points. -/
theorem isIso_mapsToPoints_tautologicalFamily (S : CommDGAlgCat.{u} k) :
    IsIso (mapsToPoints (tautologicalFamily q) S) := by
  let a := pointAlgebra q
  let A := (polynomialDGAlgebra k a.arity).1
  have e₀ : ∀ d, ((mapsToPoints (tautologicalFamily q) S).app d : _ → _).Bijective := by
    intro d
    have point_eq : ∀ (f : (mapsUnderForms A S : SSet.{u}).obj d) (x : a.Ring),
        (show a.Ring →ₐ[k] _ from
          PointsFamily.point ((mapsToPoints (tautologicalFamily q) S).app d f) pointVertex) x =
        ⟨(constants ((tensorForms S).obj d) (op ⦋0⦌)).hom.toAlgHom
          ((mapsUnderFormsEquiv A S d f).hom.toAlgHom x),
          CommDGAlgCat.mem_zeroCycles_of_hom (mapsUnderFormsEquiv A S d f ≫ constants _ _) x⟩ :=
      fun f x => Subtype.ext (congrArg
        (fun g : A ⟶ (tensorForms ((tensorForms S).obj d)).obj (op ⦋0⦌) => g.hom.toAlgHom x)
        (CommDGAlgCat.tensorLeft_tensorMap (mapsUnderFormsEquiv A S d f)
          (𝟙 ((polynomialForms k).obj (op ⦋0⦌)))))
    refine ⟨fun f f' h => (mapsUnderFormsEquiv A S d).injective
      (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_))), fun c => ?_⟩
    · refine (bijective_constants_zero ((tensorForms S).obj d)).injective ?_
      exact congrArg Subtype.val ((point_eq f x).symm.trans
        ((congrArg (fun z => (show a.Ring →ₐ[k] _ from PointsFamily.point z pointVertex) x) h).trans
          (point_eq f' x)))
    · let g : A ⟶ (tensorForms S).obj d := CommDGAlgCat.ofZeroCyclesHom
        ((CommDGAlgCat.degreeZeroCycles.map (pointValue ((tensorForms S).obj d))).hom.comp
          (show a.Ring →ₐ[k] _ from PointsFamily.point c pointVertex))
      refine ⟨(mapsUnderFormsEquiv A S d).symm g, pointsFamily_ext_point (AlgHom.ext fun x => ?_)⟩
      refine (point_eq ((mapsUnderFormsEquiv A S d).symm g) x).trans (Subtype.ext ?_)
      rw [Equiv.apply_symm_apply]
      exact congrArg (fun φ => φ.hom.toAlgHom
        ((show a.Ring →ₐ[k] _ from PointsFamily.point c pointVertex) x).1)
          (pointValue_comp_constants ((tensorForms S).obj d))
  have : ∀ d, IsIso ((mapsToPoints (tautologicalFamily q) S).app d) := fun d =>
    (isIso_iff_bijective _).2 (e₀ d)
  exact NatIso.isIso_of_isIso_app _

/-- A diagram on the point is constant at its algebra. -/
theorem polynomialDiagram_point :
    polynomialDiagram q = SSet.const (CoherentNerve.vertexOf (C := SemifreeObj k)
      (polynomialDGAlgebra k (pointAlgebra q).arity)) := by
  ext d ⟨σ⟩
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' s => ?_
  refine Eq.trans ?_ (CoherentNerve.vertexOf_sigma (C := SemifreeObj k) _ _ _ (CoherentNerve.Chains.push
    (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap s)).symm
  have hij : i.down ≤ j.down := ULift.down_le.2 (SimplicialThickening.Path.le (s.obj 0))
  obtain ⟨e, he⟩ := diagramChain_map_point q σ i.down j.down hij
  obtain ⟨e', -⟩ := diagramChain_map_point q σ 0 i.down (Fin.zero_le _)
  refine (show _ = (⟨_, _, CoherentNerve.constSimplex ((polynomialInclusion k).map
      ((diagramChain q σ).map (homOfLE hij))) d'⟩ : Σ A B : SemifreeObj k, (sHom A B).obj d') from
    rfl).trans ?_
  have key : ∀ (x y : PolynomialAlgebraCat k) (f : x ⟶ y) (h : x = y),
      f = eqToHom h → x = pointAlgebra q →
      (⟨(polynomialInclusion k).obj x, (polynomialInclusion k).obj y,
        CoherentNerve.constSimplex ((polynomialInclusion k).map f) d'⟩ :
          Σ A B : SemifreeObj k, (sHom A B).obj d') =
        ⟨_, _, CoherentNerve.sId (C := SemifreeObj k)
          (polynomialDGAlgebra k (pointAlgebra q).arity) d'⟩ := by
    rintro _ _ _ rfl rfl rfl
    rw [eqToHom_refl, (polynomialInclusion k).map_id, CoherentNerve.constSimplex_id]
    rfl
  exact key _ _ _ e he (e'.symm.trans (diagramSource_point q σ))

/-- The strict cocone of the tautological family consists of identities. -/
theorem pointsStrictCocone_tautologicalFamily {d' : SimplexCategoryᵒᵖ}
    (σ : (Δ[0] : SSet.{u}).obj d') (j : ULift.{u} (Fin (d'.unop.len + 1)))
    {d : SimplexCategoryᵒᵖ}
    (s : (CoherentNerve.Chains (↑j : WithTop (ULift.{u} (Fin (d'.unop.len + 1)))) ⊤).obj d) :
    (⟨_, (pointsStrictCocone (S := polynomialDGAlgebra k (pointAlgebra q).arity)
        (tautologicalFamily q)).app σ j s⟩ :
      Σ x : SemifreeObj k, (sHom x _).obj d) =
      ⟨polynomialDGAlgebra k (pointAlgebra q).arity, CoherentNerve.sId _ d⟩ := by
  set θ := CoherentNerve.PointsLabelling.lastOperator s with hθ
  have hj : j.down ≤ θ.unop.toOrderHom 0 := CoherentNerve.PointsLabelling.le_lastOperator s
  obtain ⟨e, he⟩ := diagramChain_map_point q σ j.down (θ.unop.toOrderHom 0) hj
  have key : ∀ (x y : PolynomialAlgebraCat k) (f : x ⟶ y) (h : y = pointAlgebra q) (g : x = y),
      f = eqToHom g →
      (⟨(polynomialInclusion k).obj x, CoherentNerve.sComp (CoherentNerve.constSimplex
          ((polynomialInclusion k).map f) d)
        (simplexOfPoint (S := polynomialDGAlgebra k (pointAlgebra q).arity)
          ((tautologicalPoint (pointAlgebra q) d).comp (eqToHom h : y ⟶ pointAlgebra q)))⟩ :
        Σ x : SemifreeObj k, (sHom x _).obj d) =
        ⟨polynomialDGAlgebra k (pointAlgebra q).arity, CoherentNerve.sId _ d⟩ := by
    rintro _ _ _ rfl rfl rfl
    rw [eqToHom_refl, (polynomialInclusion k).map_id, CoherentNerve.constSimplex_id]
    exact congrArg (Sigma.mk _) ((CoherentNerve.sId_comp (C := SemifreeObj k) _).trans
      (simplexOfPoint_tautologicalPoint (pointAlgebra q) d))
  refine key _ _ _ (diagramSource_point q ((Δ[0] : SSet.{u}).map θ σ))
    (e.trans ((pointsLabelling (S := polynomialDGAlgebra k (pointAlgebra q).arity)
      (tautologicalFamily q)).chain_left θ σ)) ?_
  exact (congrArg (· ≫ _) he).trans (eqToHom_trans _ _)

end DerivedGeometry
