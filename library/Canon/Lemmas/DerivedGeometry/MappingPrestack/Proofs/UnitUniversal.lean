import Canon.Bridge.Proofs.InfinityCat.Presheaves.PrecomposedEdgeUniversal
import Canon.DerivedGeometry.DGCategory
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PolynomialCycles
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnitFrames
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.UnderObjectsSlice
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# The maps from the ground ring to the unit family are corepresented by the polynomial line

A simplex of maps from `k` to a semifree algebra as a module over itself is a cycle of degree
zero with forms, that is, a simplex of maps out of `k[x]`.  So the generator times `x` is a
universal morphism to the unit modules, and the maps from `k` to the unit family have a strongly
initial vertex over `k[x]`.

## Main results

* `DerivedGeometry.exists_isUniversalHom_line`
* `DerivedGeometry.exists_isStronglyInitial_unitGroundMaps`
-/

universe v u

open CategoryTheory Opposite Simplicial MonoidalCategory SimplicialCategory SSet InfinityCat
open CoherentNerve (sComp constSimplex)
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The edge of a morphism goes from its source to its target. -/
theorem precomposedEdge_ends {W m : C} (ξ : W ⟶ m) :
    (SimplicialNerve C).δ 1 (precomposedEdge ξ) = vertexOf W ∧
      (SimplicialNerve C).δ 0 (precomposedEdge ξ) = vertexOf m := by
  have hid : ∀ v : (SimplicialNerve C) _⦋0⦌, (SimplicialNerve C).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v := fun v => by
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id_apply]
  constructor
  · rw [precomposedEdge, ← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
    refine (BottomAction.nerveMap_app_of_zero _ _ _ fun a => ?_).trans ?_
    · obtain ⟨a⟩ := a
      fin_cases a
      rfl
    · exact hid _
  · rw [precomposedEdge, ← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
    refine (BottomAction.nerveMap_app_of_one _ _ _ fun a => ?_).trans ?_
    · obtain ⟨a⟩ := a
      fin_cases a
      rfl
    · exact hid _

end CoherentNerve

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The polynomial algebra in one variable, as a semifree algebra. -/
abbrev lineAlgebra : (semifreeAlgebras k).Obj :=
  (polynomialInclusion k).obj ⟨1⟩

variable {k} [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- **The universal morphism to the unit modules**: the variable of `k[x]`. -/
theorem exists_isUniversalHom_line :
    ∃ η : (show (frameModules k PUnit.{u + 1}).Obj from groundSemifree k) ⟶
        (Frame.functor k PUnit.{u + 1}).obj (lineAlgebra k),
      CoherentNerve.IsUniversalHom (Frame.functor k PUnit.{u + 1}) η := by
  let R := groundSemifree k
  let P : {A : CommDGAlgCat.{u} k // IsSemifree A} := lineAlgebra k
  let a : PolynomialAlgebraCat k := ⟨1⟩
  let M : ∀ d, Matrix PUnit.{u + 1} PUnit.{u + 1} (levelCycles P d) := fun d _ _ =>
    tautologicalPoint a d (MvPolynomial.X (0 : Fin 1))
  obtain ⟨F₀, -, hM₀⟩ := Frame.exists_simplex (ι := PUnit.{u + 1}) (R := R) (S := P)
    (d := op ⦋0⦌) ((mapsUnderFormsEquiv R.1 P.1 (op ⦋0⦌)).symm
      (fromGround _)) (M (op ⦋0⦌))
  let η : (show (frameModules k PUnit.{u + 1}).Obj from R) ⟶
      (Frame.functor k PUnit.{u + 1}).obj P := (homEquiv' _ _).symm F₀
  have hη : ∀ d, constSimplex η d =
      (frameMaps PUnit.{u + 1} R P : SSet.{u}).map (d.unop.const ⦋0⦌ 0).op F₀ := fun d =>
    congrArg ((frameMaps PUnit.{u + 1} R P : SSet.{u}).map (d.unop.const ⦋0⦌ 0).op)
      ((homEquiv' (show (frameModules k PUnit.{u + 1}).Obj from R)
        ((Frame.functor k PUnit.{u + 1}).obj P)).apply_symm_apply F₀)
  have hM : ∀ d, Frame.simplexMatrix (constSimplex η d) = M d := fun d => by
    refine (congrArg Frame.simplexMatrix (hη d)).trans ((Frame.simplexMatrix_map F₀ _).trans ?_)
    rw [hM₀]
    exact Matrix.ext fun i j => Subtype.ext (formsAlgMap_constForms (S := P.1) _ _)
  refine ⟨η, fun Z d => ?_⟩
  let point := fun g : (sHom (lineAlgebra k) Z).obj d =>
    (CommDGAlgCat.degreeZeroCycles.map (g.1.app d (𝟙 d))).hom.comp (tautologicalPoint a d)
  let comp := fun g : (sHom (lineAlgebra k) Z).obj d =>
    sComp (constSimplex η d) (((Frame.functor k PUnit.{u + 1}).map P Z).app d g)
  have hcomp : ∀ (g : (sHom (lineAlgebra k) Z).obj d) (i j : PUnit.{u + 1}),
      Frame.simplexMatrix (comp g) i j = point g (MvPolynomial.X (0 : Fin 1)) := fun g i j => by
    have h₁ : Frame.simplexMatrix (((Frame.functor k PUnit.{u + 1}).map P Z).app d g) = 1 :=
      Frame.matrix_freeLevel (R := P) (S := Z) (g.1.app d (𝟙 d))
    rw [Frame.simplexMatrix_sComp (constSimplex η d)
      (((Frame.functor k PUnit.{u + 1}).map P Z).app d g) (comp g) rfl, h₁, one_mul, hM]
    rfl
  refine ⟨fun g g' e => ?_, fun b => ?_⟩
  · rw [← simplexOfPoint_postcomp (a := a) g, ← simplexOfPoint_postcomp (a := a) g']
    refine congrArg simplexOfPoint (MvPolynomial.algHom_ext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (hcomp g PUnit.unit PUnit.unit).symm.trans
      ((congrArg (fun F => Frame.simplexMatrix F PUnit.unit PUnit.unit) e).trans
        (hcomp g' PUnit.unit PUnit.unit))
  · let Z' : {A : CommDGAlgCat.{u} k // IsSemifree A} := Z
    let x : a.Ring →ₐ[k] (cycleAlgebra Z'.1).obj d := MvPolynomial.aeval (R := k)
      (S₁ := (cycleAlgebra Z'.1).obj d) fun _ => Frame.simplexMatrix b PUnit.unit PUnit.unit
    have hx : point (simplexOfPoint x) = x :=
      (bijective_simplexOfPoint (S := Z) a d).1 (simplexOfPoint_postcomp (simplexOfPoint x))
    refine ⟨simplexOfPoint x, Frame.ext_algebraMapPart (groundAlgebra_hom_ext _ _)
      (Matrix.ext fun i j => ?_)⟩
    refine (hcomp _ i j).trans ((congrArg (fun f => f (MvPolynomial.X (0 : Fin 1))) hx).trans ?_)
    exact MvPolynomial.aeval_X (R := k) (S₁ := (cycleAlgebra Z'.1).obj d)
      (fun _ => Frame.simplexMatrix b PUnit.unit PUnit.unit) 0

/-- **The maps from `k` to the unit family are corepresented by `k[x]`.** -/
theorem exists_isStronglyInitial_unitGroundMaps :
    ∃ x : (groundMapsTo (unitObjectsSection k)).left _⦋0⦌,
      IsStronglyInitial x ∧ (groundMapsTo (unitObjectsSection k)).hom.app _ x =
        CoherentNerve.vertexOf (lineAlgebra k) := by
  have : ∀ P Q : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom P Q) :=
    fun P Q => kanComplex_mapsUnderForms Q.1 P.2
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (SimplicialNerve (frameModules k PUnit.{u + 1}).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  let F := Frame.functor k PUnit.{u + 1}
  obtain ⟨ξ, hξ⟩ := exists_isUniversalHom_line (k := k)
  let η : SSet.Edge (CoherentNerve.vertexOf
      (show (frameModules k PUnit.{u + 1}).Obj from groundSemifree k))
      ((CoherentNerve.mapOfEnriched F).app _ (CoherentNerve.vertexOf (lineAlgebra k))) :=
    SSet.Edge.mk (CoherentNerve.precomposedEdge ξ) (CoherentNerve.precomposedEdge_ends ξ).1
      ((CoherentNerve.precomposedEdge_ends ξ).2.trans (CoherentNerve.eq_vertexOf_obj
        ((CoherentNerve.mapOfEnriched F).app _ (CoherentNerve.vertexOf (lineAlgebra k)))).symm)
  have hu : IsUniversalArrow (CoherentNerve.mapOfEnriched F) η := by
    refine isUniversalArrow_mapOfEnriched F ξ η rfl fun S => ?_
    have : IsIso (CoherentNerve.liftedMap F (lineAlgebra k) S ≫
        CoherentNerve.liftedPrecomp ξ (F.obj S)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      refine ⟨fun g g' e => ULift.ext _ _ ((hξ S d).1 (congrArg ULift.down e)), fun b => ?_⟩
      obtain ⟨g, hg⟩ := (hξ S d).2 b.down
      exact ⟨ULift.up g, ULift.ext _ _ hg⟩
    exact Canon.IsWeakEquivalence.of_isIso _
  have h₁ := underObjects.isStronglyInitial_of_isUniversalArrow hu
  have := mono_unitFrames k
  have hc : (unitFrames k).app _ (CoherentNerve.vertexOf
      (show (frameModules k PUnit.{u + 1}).Obj from groundSemifree k)) = groundSingle k :=
    Subtype.ext ((CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) _).trans
      (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) (groundSingle k).1).symm)
  obtain ⟨Φ, hΦ, hΦb⟩ := underObjects.exists_isIso_of_full (unitFrames k)
    (fun x hx => by
      refine exists_unitFrames_app_eq x fun i => ?_
      obtain ⟨T, hT⟩ := hx i
      exact ⟨(show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
        (frameModules k PUnit.{u + 1}).Obj from T).obj ⟨⟨0⟩⟩,
        (congrArg (fun z : (singleModules k : SSet.{u + 1}) _⦋0⦌ => tupleOf z.1) hT).symm⟩)
    (functor_comp_unitFrames k) hc
  obtain ⟨Ψ, hΨ, hΨb⟩ :=
    underObjects.exists_isIso_pullback_altSlice (unitObjectsSection k) (groundSingle k)
  have h₂ := (isStronglyInitial_app_iff_of_isIso Φ _).2 h₁
  refine ⟨Ψ.app _ (Φ.app _ (underObjects.ofEdge η)),
    (isStronglyInitial_app_iff_of_isIso Ψ _).2 h₂, ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΨb (op ⦋0⦌)) _).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΦb (op ⦋0⦌)) _).trans ?_
  exact underObjects.base_ofEdge η

end DerivedGeometry

end
