import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointFamilies
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PrecomposedEdgeUniversal
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Representing
import Canon.Lemmas.InfinityCat.SpacesPointsComposition
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PolynomialCycles
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PointsAtObject
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.Subdiagram.Products
import Canon.Lemmas.Quasicategory.CurryEvaluation
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# The restricted Yoneda functor is fully faithful at polynomial algebras

Over a `ℚ`-algebra `k` the functor of points of `k[a]` is representable: the constants give a
point of its value at `a` that is universal for it, and hence, by the Yoneda lemma, universal for
evaluation at `a`.  The same point is universal for the functor `S ↦ points of S at a` on dg
algebras, as maps out of `k[a]` are points.  So `toAnimated k` is an equivalence on mapping
spaces out of `k[a]`.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.1; *Spectral algebraic geometry*,
Proposition 25.1.2.2.

## Main results

* `DerivedGeometry.exists_isUniversalArrow_cyclePoints`: the universal element.
* `DerivedGeometry.exists_isUniversalArrow_evalAt_polynomial`: the Yoneda lemma at `k[a]`.
* `DerivedGeometry.isHomotopyEquivalence_mapSpaceMap_toAnimated`: full faithfulness at `k[a]`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SimplicialCategory SSet
  CoherentNerve InfinityCat
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace InfinityCat

/-- An arrow universal for `K` at the image of `a` under `j` and for a functor equal to the
composite makes `j` an equivalence on the mapping spaces out of `a`. -/
theorem IsUniversalArrow.isHomotopyEquivalence_mapSpaceMap_of_comp_eq {A D S : SSet.{u + 1}}
    [Quasicategory A] [Quasicategory D] [Quasicategory S] (j : A ⟶ D) (K : D ⟶ S) {G : A ⟶ S}
    (hG : j ≫ K = G)
    {s : S _⦋0⦌} {a : A _⦋0⦌} {b : D _⦋0⦌} (hb : j.app _ a = b) (η : SSet.Edge s (K.app _ b))
    (hu : IsUniversalArrow K η)
    (hu' : ∀ e : SSet.Edge s (G.app _ a), e.edge = η.edge → IsUniversalArrow G e) (y : A _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap j a y) := by
  subst hG hb
  exact IsUniversalArrow.isHomotopyEquivalence_mapSpaceMap
    (η' := SSet.Edge.mk η.edge η.src_eq η.tgt_eq) rfl hu (hu' _ rfl) y

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The one-point Kan complex of the point of the spaces. -/
abbrev spacesPointKan : Kan.{u} :=
  SSet.kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩

local instance : ∀ c, Unique (spacesPointKan.{u}.obj.obj c) :=
  fun _ => SSet.stdSimplex.objEquiv.unique

/-- Evaluation at a polynomial algebra after the restricted Yoneda functor is the nerve of the
functor of points. -/
theorem toPresheaves_comp_evalAt (a : PolynomialAlgebraCat k) :
    toPresheaves k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a) =
      mapOfEnriched (enrichedPointsAt a) := by
  ext d σ
  exact toPresheaves_evalAt a d σ

/-- The tautological point of the space of points of `k[a]` at `a`. -/
def tautologicalHom (a : PolynomialAlgebraCat k) :
    spacesPointKan.{u} ⟶ (enrichedPointsAt a).obj ((polynomialInclusion k).obj a) :=
  ObjectProperty.homMk
    { app := fun d => ↾fun _ => tautologicalPoint a d
      naturality := fun d d' θ => by
        ext z
        exact AlgHom.ext fun x => Subtype.ext
          (formsAlgMap_constForms (S := (polynomialDGAlgebra k a.arity).1) θ x).symm }

/-- The point of a composite with the tautological point of a simplex of maps out of `k[a]`. -/
theorem pointValue_sComp_tautologicalHom {a : PolynomialAlgebraCat k} {S : SemifreeObj k}
    {d : SimplexCategoryᵒᵖ} (φ : (sHom ((polynomialInclusion k).obj a) S).obj d) :
    SSet.pointValue (Z := spacesPointKan.{u}.obj) (X := pointsSpace S.1 a)
      (sComp (constSimplex (tautologicalHom a) d)
        (((enrichedPointsAt a).map ((polynomialInclusion k).obj a) S).app d φ)) =
      (CommDGAlgCat.degreeZeroCycles.map (φ.1.app d (𝟙 d))).hom.comp (tautologicalPoint a d) :=
  rfl

/-- A map of simplicial sets that is bijective in each degree is a weak equivalence. -/
theorem isWeakEquivalence_of_bijective {X Y : SSet.{u + 1}} (f : X ⟶ Y)
    (h : ∀ d, Function.Bijective (f.app d)) : Canon.IsWeakEquivalence f := by
  have : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun d => (isIso_iff_bijective _).2 (h d)
  exact Canon.IsWeakEquivalence.of_isIso f

/-- Maps out of `k[a]` are the points of the value at `a`. -/
theorem isWeakEquivalence_pointsAt_map (a : PolynomialAlgebraCat k) (S : SemifreeObj k) :
    Canon.IsWeakEquivalence (liftedMap (enrichedPointsAt a) ((polynomialInclusion k).obj a) S ≫
      liftedPrecomp (tautologicalHom a) ((enrichedPointsAt a).obj S)) := by
  refine isWeakEquivalence_of_bijective _ fun d => ⟨fun φ ψ h => ULift.ext _ _ ?_, fun w => ?_⟩
  · have h' := congrArg (fun w => SSet.pointValue (Z := spacesPointKan.{u}.obj)
      (X := pointsSpace S.1 a) w) (congrArg ULift.down h)
    rw [← simplexOfPoint_postcomp φ.down, ← simplexOfPoint_postcomp ψ.down]
    exact congrArg simplexOfPoint ((pointValue_sComp_tautologicalHom φ.down).symm.trans
      (h'.trans (pointValue_sComp_tautologicalHom ψ.down)))
  · let x := SSet.pointValue (Z := spacesPointKan.{u}.obj) (X := pointsSpace S.1 a) w.down
    refine ⟨ULift.up (simplexOfPoint x), ULift.ext _ _ ?_⟩
    refine Eq.trans (SSet.pointSimplex_pointValue (Z := spacesPointKan.{u}.obj) _).symm
      (Eq.trans (congrArg SSet.pointSimplex ?_) (SSet.pointSimplex_pointValue _))
    exact (pointValue_sComp_tautologicalHom (simplexOfPoint x)).trans
      ((bijective_simplexOfPoint (S := S) a d).1 (simplexOfPoint_postcomp (simplexOfPoint x)))

variable [Algebra ℚ k]

/-- The tautological point is a universal element of the functor of points of `k[a]`. -/
theorem exists_isUniversalArrow_cyclePoints (a : PolynomialAlgebraCat k) :
    ∃ η : SSet.Edge SSet.kanComplexNerve.point.{u}
        ((spacesOfFunctor (cyclePoints (polynomialDGAlgebra k a.arity).1)).app _ (opVertex a)),
      η.edge = precomposedEdge (tautologicalHom a) ∧
        IsUniversalArrow (spacesOfFunctor (cyclePoints (polynomialDGAlgebra k a.arity).1)) η := by
  let G := cyclePoints (polynomialDGAlgebra k a.arity).1
  have hid : ∀ v : (SimplicialNerve Kan.{u}) _⦋0⦌, (SimplicialNerve Kan.{u}).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v := fun v => by
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id_apply]
  have hs : (SimplicialNerve Kan.{u}).δ 1 (precomposedEdge (tautologicalHom a)) =
      CoherentNerve.vertexOf spacesPointKan.{u} := by
    rw [precomposedEdge, ← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
    refine (BottomAction.nerveMap_app_of_zero _ _ _ fun a => ?_).trans ?_
    · obtain ⟨a⟩ := a
      fin_cases a
      rfl
    · exact hid _
  have ht : (SimplicialNerve Kan.{u}).δ 0 (precomposedEdge (tautologicalHom a)) =
      CoherentNerve.vertexOf (G.obj (op a)) := by
    rw [precomposedEdge, ← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
    refine (BottomAction.nerveMap_app_of_one _ _ _ fun a => ?_).trans ?_
    · obtain ⟨a⟩ := a
      fin_cases a
      rfl
    · exact hid _
  have hpt : CoherentNerve.vertexOf spacesPointKan.{u} = SSet.kanComplexNerve.point.{u} :=
    (CoherentNerve.eq_vertexOf_obj _).symm
  have hv : (spacesOfFunctor G).app _ (opVertex a) = CoherentNerve.vertexOf (G.obj (op a)) :=
    CoherentNerve.eq_vertexOf_obj _
  let η : SSet.Edge (CoherentNerve.vertexOf spacesPointKan.{u})
      ((spacesOfFunctor G).app _ (opVertex a)) :=
    SSet.Edge.mk (precomposedEdge (tautologicalHom a)) hs (ht.trans hv.symm)
  have hη : IsUniversalArrow (spacesOfFunctor G) η := by
    refine InfinityCat.isUniversalArrow_ofOrderFunctor (spacesOfFunctor G)
      (AsSmall.down ⋙ G) (fun d σ => rfl) (tautologicalHom a) η rfl fun Y => ?_
    refine isWeakEquivalence_of_bijective _ fun d => ⟨fun g g' h => ?_, fun w => ?_⟩
    · refine ULift.ext _ _ (Quiver.Hom.unop_inj (AlgHom.ext fun z =>
        (bijective_tautologicalPoint a d).1 ?_))
      exact AlgHom.congr_fun (congrArg (fun w => SSet.pointValue (Z := spacesPointKan.{u}.obj)
        (X := pointsSpace (polynomialDGAlgebra k a.arity).1 (AsSmall.down.obj Y).unop) w)
          (congrArg ULift.down h)) z
    · let x := SSet.pointValue (Z := spacesPointKan.{u}.obj)
        (X := pointsSpace (polynomialDGAlgebra k a.arity).1 (AsSmall.down.obj Y).unop) w.down
      let e := AlgEquiv.ofBijective (tautologicalPoint a d) (bijective_tautologicalPoint a d)
      let g : (AsSmall.down.obj Y).unop ⟶ a :=
        e.symm.toAlgHom.comp (show (AsSmall.down.obj Y).unop.Ring →ₐ[k] _ from x)
      refine ⟨AsSmall.up.map g.op, ULift.ext _ _ ?_⟩
      refine Eq.trans (SSet.pointSimplex_pointValue (Z := spacesPointKan.{u}.obj) _).symm
        (Eq.trans (congrArg SSet.pointSimplex ?_) (SSet.pointSimplex_pointValue _))
      exact AlgHom.ext fun z => e.apply_symm_apply _
  have key : ∀ p, CoherentNerve.vertexOf spacesPointKan.{u} = p →
      ∃ η' : SSet.Edge p ((spacesOfFunctor G).app _ (opVertex a)),
        η'.edge = precomposedEdge (tautologicalHom a) ∧
          IsUniversalArrow (spacesOfFunctor G) η' := by
    rintro p rfl
    exact ⟨η, rfl, hη⟩
  exact key _ hpt

/-- **The Yoneda lemma at a polynomial algebra.**  The functor of points of `k[a]` corepresents
evaluation at `a`, by the tautological point. -/
theorem exists_isUniversalArrow_evalAt_polynomial (a : PolynomialAlgebraCat k) :
    ∃ η : SSet.Edge SSet.kanComplexNerve.point.{u}
        ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)).app _
          (diagramVertex (spacesOfFunctor (cyclePoints (polynomialDGAlgebra k a.arity).1)))),
      η.edge = precomposedEdge (tautologicalHom a) ∧
        IsUniversalArrow (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)) η := by
  have : Quasicategory SSet.infinityCategoryOfSpaces.{u} :=
    SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : ∀ n, Small.{u} ((opIndex (PolynomialAlgebraCat k)).obj n) :=
    CoherentNerve.Subdiagram.small_opIndex (PolynomialAlgebraCat k)
  have : ∀ n, Small.{u} ((Δ[0] : SSet.{u + 1}).obj n) := fun n =>
    small_map SSet.stdSimplex.objEquiv
  obtain ⟨η, hη, hu⟩ := exists_isUniversalArrow_cyclePoints a
  obtain ⟨ψ, hψ, hψu⟩ := InfinityCat.exists_universalArrow_evalAt_of_isUniversalArrow
    (opVertex a) _ η hu
    (fun F => hasColimitsAlong_of_hasColimitsOfShape _ hasSmallSimplices_of_small
      (fun _ hK => hasColimitsOfShape_kanComplexNerve hK) F)
    (fun d χ hχ => isColimitCylinder_of_isWeakEquivalence_points _ _ χ rfl
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hχ))
  exact ⟨ψ, hψ.trans hη, hψu⟩

/-- The restricted Yoneda functor is fully faithful at `k[a]`, into all functors. -/
theorem isHomotopyEquivalence_mapSpaceMap_toPresheaves (a : PolynomialAlgebraCat k)
    (y : (DGAlgebra k) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (toPresheaves k)
      (CoherentNerve.vertexOf ((polynomialInclusion k).obj a)) y) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory SSet.infinityCategoryOfSpaces.{u} :=
    SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : ∀ P Q : SemifreeObj k, SSet.KanComplex (sHom P Q) := fun P Q =>
    kanComplex_mapsUnderForms Q.1 P.2
  let v : (DGAlgebra k) _⦋0⦌ := CoherentNerve.vertexOf ((polynomialInclusion k).obj a)
  have hv : (toPresheaves k).app _ v =
      diagramVertex (spacesOfFunctor (cyclePoints (polynomialDGAlgebra k a.arity).1)) :=
    (SSet.diagramVertex_homOfVertex_eq _).symm.trans
      (congrArg diagramVertex (toPresheaves_vertex v))
  obtain ⟨η, hη, hu⟩ := exists_isUniversalArrow_evalAt_polynomial a
  -- the same edge is universal for the composite
  have hu' : ∀ e : SSet.Edge SSet.kanComplexNerve.point.{u}
      ((mapOfEnriched (enrichedPointsAt a)).app _ v),
      e.edge = precomposedEdge (tautologicalHom a) →
        IsUniversalArrow (mapOfEnriched (enrichedPointsAt a)) e := by
    rw [CoherentNerve.eq_vertexOf_obj SSet.kanComplexNerve.point.{u}]
    exact fun e he => InfinityCat.isUniversalArrow_mapOfEnriched (enrichedPointsAt a)
      (tautologicalHom a) e he (isWeakEquivalence_pointsAt_map a)
  exact IsUniversalArrow.isHomotopyEquivalence_mapSpaceMap_of_comp_eq (toPresheaves k) _
    (toPresheaves_comp_evalAt a) hv η hu
    (fun e he => hu' e (he.trans hη)) y

/-- **Full faithfulness at polynomial algebras.**  Over a `ℚ`-algebra the restricted Yoneda
functor to animated algebras is an equivalence on the mapping spaces out of a polynomial
algebra. -/
theorem isHomotopyEquivalence_mapSpaceMap_toAnimated (a : PolynomialAlgebraCat k)
    (y : (DGAlgebra k) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (toAnimated k)
      (CoherentNerve.vertexOf ((polynomialInclusion k).obj a)) y) := by
  have : Quasicategory SSet.infinityCategoryOfSpaces.{u} :=
    SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  refine InfinityCat.MapSpace.isHomotopyEquivalence_of_comp _
    (mapSpaceMap (animatedAlgebras.ι k) _ _)
    (isFullyFaithful_iff.1 (isFullyFaithful_fullSubcomplex_ι _) _ _) ?_
  exact mapSpaceMap_comp (toAnimated k) (animatedAlgebras.ι k) _ y ▸
    isHomotopyEquivalence_mapSpaceMap_toPresheaves a y

end DerivedGeometry

end
