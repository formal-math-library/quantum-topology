import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ForgetComparison
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# The crystal at the tautological point and the forgetful functor

The crystal of connections at the tautological point and the underlying modules over the
polynomial algebra are the two ends of a homotopy with coCartesian components over the edge from
the semifree resolution of `k[X]` to the polynomial algebra.

## Main results

* `DerivedGeometry.DeRhamLine.forgetHomotopy` and its two ends;
* `DerivedGeometry.DeRhamLine.isCoCartesianEdge_forgetHomotopy`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.DeRhamLine

variable (k : Type u) [Field k] [CharZero k]

/-- The edge from the resolution of `k[X]` to the polynomial algebra. -/
def tautEdge : SSet.Edge (algebraVertex ((pointsModel k).obj (LinePoint.taut k)))
    (algebraVertex (polynomialDGAlgebra k 1)) :=
  algebraEdge (R := (pointsModel k).obj (LinePoint.taut k)) (S := polynomialDGAlgebra k 1)
    (tautResolution k)

/-- The natural map to the tuples lies over one map of algebras. -/
theorem transformationFunctor_forgetNatTrans :
    transformationFunctor (forgetNatTrans k) ⋙ SemifreeTuples.toAlgebra k =
      CategoryTheory.Prod.fst (Fin 2) (ConnectionTuples (lineDerivation k)) ⋙
        ComposableArrows.mk₁ (InducedCategory.homMk (tautResolution k) :
          @Quiver.Hom (SemifreeAlgebraMaps k) _ ((pointsModel k).obj (LinePoint.taut k))
            (polynomialDGAlgebra k 1)) := by
  have h₀ : ∀ {X Y : ConnectionTuples (lineDerivation k)} (g : X ⟶ Y),
      ((connectionModel k).map
          ((CategoryTheory.Prod.sectR (LinePoint.taut k) _).map g)).hom.algHom =
        𝟙 _ := fun {X Y} g =>
    (congrArg (semifreeResolutionFunctor k).map
      ((congrArg (· ≫ _) (pushTuple_algHom g (LinePoint.taut k))).trans
        ((Category.id_comp _).trans
          ((pointsAlgebra k).map_id (LinePoint.taut k))))).trans
      ((semifreeResolutionFunctor k).map_id _)
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, X⟩
    fin_cases i <;> rfl
  · rintro ⟨i, X⟩ ⟨j, Y⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases j
    · refine heq_of_eq (InducedCategory.hom_ext ?_)
      change 𝟙 _ ≫ ((connectionModel k).map
        ((CategoryTheory.Prod.sectR (LinePoint.taut k) _).map g)).hom.algHom = 𝟙 _
      rw [h₀]
      exact Category.id_comp _
    · refine heq_of_eq (InducedCategory.hom_ext ?_)
      change (forgetMap X).hom.algHom ≫ g.1.1.algHom = tautResolution k
      rw [forgetMap_algHom, g.1.2]
      exact Category.comp_id _
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · refine heq_of_eq (InducedCategory.hom_ext ?_)
      change 𝟙 _ ≫ g.1.1.algHom = 𝟙 _
      rw [g.1.2]
      exact Category.id_comp _

/-- The natural map to the tuples keeps the positions. -/
theorem indexHom_transformationFunctor_forgetNatTrans
    {p q : Fin 2 × ConnectionTuples (lineDerivation k)} (f : p ⟶ q) :
    HEq ((transformationFunctor (forgetNatTrans k)).map f).hom.indexHom f.2.1.1.indexHom := by
  obtain ⟨i, X⟩ := p
  obtain ⟨j, Y⟩ := q
  obtain ⟨f, g⟩ := f
  fin_cases i <;> fin_cases j
  · refine heq_of_eq ?_
    change 𝟙 _ ≫ ((connectionCrystal k).map
      ((CategoryTheory.Prod.sectR (LinePoint.taut k) _).map g)).indexHom = g.1.1.indexHom
    rw [connectionCrystal_map_indexHom]
    exact Category.id_comp _
  · refine heq_of_eq ?_
    change (forgetMap X).hom.indexHom ≫ g.1.1.indexHom = g.1.1.indexHom
    rw [forgetMap_indexHom]
    exact Category.id_comp _
  · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
  · refine heq_of_eq ?_
    change 𝟙 _ ≫ g.1.1.indexHom = g.1.1.indexHom
    exact Category.id_comp _

/-- The homotopy to the tuples. -/
def forgetHomotopy : nerve (ConnectionTuples (lineDerivation k)) ⊗ Δ[1] ⟶ moduleFamily k :=
  nerveHomotopy (forgetNatTrans k) ≫ SemifreeTuples.toFamily k

/-- The start is the crystal at the tautological point. -/
theorem ι₀_forgetHomotopy :
    ι₀ ≫ forgetHomotopy k =
      nerveMap (CategoryTheory.Prod.sectR (LinePoint.taut k)
        (ConnectionTuples (lineDerivation k))) ≫ connectionFamily k :=
  ι₀_nerveHomotopy_assoc _ _

/-- The end is the underlying tuple of modules. -/
theorem ι₁_forgetHomotopy :
    ι₁ ≫ forgetHomotopy k = nerveMap (ConnectionTuples.forget (lineDerivation k)) ≫
      constantForms (polynomialDGAlgebra k 1) ≫
        (Mod (algebraVertex (polynomialDGAlgebra k 1))).ι := by
  refine (ι₁_nerveHomotopy_assoc _ _).trans ?_
  refine Eq.trans ?_ (congrArg (nerveMap (ConnectionTuples.forget (lineDerivation k)) ≫ ·)
    (Subcomplex.lift_ι _ _)).symm
  exact congrArg (fun F => nerveMap (ConnectionTuples.forget (lineDerivation k)) ≫ nerveMap F ≫
    CoherentNerve.ofNerve (moduleTuples k).Obj) (operatorTuples_tupleConstantForms _)

/-- The homotopy lies over the edge of algebras and the positions. -/
theorem forgetHomotopy_proj :
    forgetHomotopy k ≫ moduleFamilyProj k =
      lift (snd _ _ ≫ SSet.yonedaEquiv.symm (tautEdge k).edge)
        (fst _ _ ≫ ConnectionTuples.toNFin (lineDerivation k)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [moduleFamilyProj, Category.assoc, lift_fst, lift_fst]
    refine ((congrArg (nerveHomotopy (forgetNatTrans k) ≫ ·) (tupleConstantForms_toAlgebra (k := k))
      )).trans ?_
    have h := nerveHomotopy_comp_nerveMap (forgetNatTrans k) (SemifreeTuples.toAlgebra k) _
      (transformationFunctor_forgetNatTrans k)
    refine (congrArg (· ≫ nerveMap (algebraConstantForms k) ≫
      CoherentNerve.ofNerve (semifreeAlgebras k).Obj) h).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) ?_)
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans
      (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
    exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
      (nerveMap_app_mk₁ (algebraConstantForms k) _)
  · rw [moduleFamilyProj, Category.assoc, lift_snd, lift_snd]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
      d.unop.len _).trans ?_
    refine CategoryTheory.Functor.hext (fun i => ?_) fun i j f => ?_
    · show FinPtd.of (SemifreeTuple.index ((transformationFunctor (forgetNatTrans k)).obj
        ((stdSimplex.objEquiv x.2).toOrderHom i,
          (show ComposableArrows _ _ from x.1).obj i))).card = _
      generalize (stdSimplex.objEquiv x.2).toOrderHom i = a
      fin_cases a <;> rfl
    · refine HEq.trans (heq_of_eq (tupleExtension_indexHom _ (op ⦋0⦌))) ?_
      exact indexHom_transformationFunctor_forgetNatTrans k _

/-- The components are coCartesian. -/
theorem isCoCartesianEdge_forgetHomotopy
    (X : (nerve (ConnectionTuples (lineDerivation k))) _⦋0⦌) :
    IsCoCartesianEdge (moduleFamilyProj k)
      (SSet.yonedaEquiv (lift (SSet.const X) (𝟙 Δ[1]) ≫ forgetHomotopy k)) := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective X
  refine cast (congrArg (IsCoCartesianEdge (moduleFamilyProj k))
    ((congrArg ((SemifreeTuples.toFamily k).app (op ⦋1⦌))
      (component_nerveHomotopy (forgetNatTrans k) X)).symm)) ?_
  exact isCoCartesianEdge_forgetMap X

end DerivedGeometry.DeRhamLine
