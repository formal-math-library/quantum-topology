import Canon.InfinityCat.UnitAndTensor
import Canon.DerivedGeometry.DG.ConstantForms
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal

/-!
# The unit of the modules over a semifree algebra

The fibre at the empty set is a point, and the nullary multilinear map with value the generator
gives a coCartesian edge from it to the algebra as a module over itself.  So that module is a unit
object.

## Main results

* `DerivedGeometry.isUnitObject_unitObject`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The nullary multilinear map with value the generator. -/
noncomputable def unitNullary (M : Fin 0 → DGModule R.1.obj) (T : Finset (Fin 0)) :
    MultilinearMap (𝟙 R.1.obj) M T (SemifreeModule.unit R.1.obj).toDGModule where
  toFun _ := ((SemifreeModule.unit R.1.obj).gen PUnit.unit).val
  mem' x := by
    rw [show ∑ a ∈ T, (x a).degree = 0 from Finset.sum_eq_zero fun a _ => a.elim0]
    exact (SemifreeModule.unit R.1.obj).gen_mem PUnit.unit
  congr' _ := rfl
  map_add' {a} := a.elim0
  map_smul' {a} := a.elim0
  d_apply' x := ((SemifreeModule.unit R.1.obj).d_gen PUnit.unit).trans
    (Finset.sum_eq_zero fun a _ => a.elim0).symm

/-- The empty tuple. -/
abbrev emptyOperators : SemifreeOperators R.1 :=
  ⟨FinPtd.of 0, fun a => a.elim0⟩

/-- The unit, as a map from the empty tuple. -/
noncomputable def unitOperator :
    emptyOperators R ⟶ (⟨FinPtd.of 1, fun _ => SemifreeModule.unit R.1.obj⟩ :
      SemifreeOperators R.1) :=
  ⟨⟨𝟙 R.1, FinPtd.fold.{u} 0, fun _ => unitNullary R _ _⟩, rfl⟩

/-- There is one tuple of generators at no positions. -/
def unitGensEquiv {A : CommDGAlgCat.{u} k} (M : Fin 0 → SemifreeModule A.obj)
    (T : Finset (Fin 0)) : PUnit.{u + 1} ≃ Gens M T where
  toFun _ a := a.1.elim0
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv _ := funext fun a => a.1.elim0

/-- The unit, as a map of tuples with forms, is strictly coCartesian. -/
theorem isStrictlyCoCartesianPair_unitOperator :
    CoherentNerve.IsStrictlyCoCartesianPair.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) ((constantFormsFunctor R).map (unitOperator R)) := by
  refine isStrictlyCoCartesianPair_of_genTuple _ (fun d j => unitGensEquiv _ _)
    fun d j i => DGModule.Homog.ext ?_ ?_
  · exact Eq.trans rfl
      ((Finset.sum_eq_zero fun a _ => (show Fin 0 from a).elim0 : ∑ a ∈ Koszul.fibre
        (levelExtension (unitOperator R) d).indexHom j,
          (genTuple (M := (emptyOperators R).toTuple.levelModule d)
            (unitGensEquiv _ (Koszul.fibre (levelExtension (unitOperator R) d).indexHom j) i)
              a).degree = (0 : ℤ)))
  let G := levelExtension (unitOperator R) d
  let x : ∀ a : Fin 0, ((emptyOperators R).toTuple.toModuleTuple.obj a).Homog := fun a => a.elim0
  have h := congrArg (fun H => (ModuleTuple.Hom.maps H j).toFun x)
    (constants_levelExtension (unitOperator R) d)
  refine Eq.trans ?_ (((SemifreeTuple.constants_comp_maps G j x).symm.trans h).trans ?_)
  · exact (G.maps j).congr' fun a _ => (a : Fin 0).elim0
  refine (show _ = ((Koszul.crossing _ _ _).negOnePow : ℤ) • _ from rfl).trans ?_
  refine ((congrArg (fun z : ℤ => z • _) ((congrArg (fun c : ℤ => (c.negOnePow : ℤ))
    (Finset.sum_eq_zero (fun a _ => (show Fin 0 from a).elim0))).trans
      (congrArg Units.val Int.negOnePow_zero))).trans (one_smul ℤ _)).trans ?_
  change Finsupp.mapRange.addMonoidHom
      ((constIncl R.1).app d).hom.toAlgHom.toRingHom.toAddMonoidHom (Finsupp.single i 1) =
    Finsupp.single i 1
  rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
  exact congrArg _ (map_one ((constIncl R.1).app d).hom.toAlgHom)

/-- The edge of the unit, in the modules over `R`. -/
noncomputable def unitEdge : (Mod (algebraVertex R) : SSet.{u + 1}) _⦋1⦌ :=
  (constantForms R).app (op ⦋1⦌) (ComposableArrows.mk₁ (unitOperator R))

/-- The fibre of the modules over `R` at the empty set is a point. -/
theorem subsingleton_fibre_zero (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} 0) : SSet.{u + 1}).obj d) := by
  have hN : Subsingleton ((SimplicialNerve (tuplesOver R 0).Obj).obj d) :=
    ⟨fun T T' => CoherentNerve.functor_ext_values (fun _ => funext fun a => a.elim0)
      fun a b e s => memberFunctor_jointly_injective R 0 _ _ e _ _ fun i => i.elim0⟩
  exact ⟨fun x y => ((isIso_iff_bijective ((tupleNerveIso R 0).inv.app d)).1 inferInstance).1
    (Subsingleton.elim _ _)⟩

variable [Algebra ℚ k]

/-- The edge of the unit is coCartesian. -/
theorem isCoCartesianEdge_unitEdge :
    IsCoCartesianEdge (modProj (algebraVertex R)) (unitEdge R) := by
  refine IsCoCartesianEdge.of_isPullback (Prestack.isPullback_mod (algebraVertex R)) ?_
  have e : (Mod (algebraVertex R)).ι.app _ (unitEdge R) =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((constantFormsFunctor R).map (unitOperator R))) :=
    congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [e]
  exact CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map _
    (isStrictlyCoCartesianPair_unitOperator R)

/-- `R` is a unit object of the modules over `R`. -/
theorem isUnitObject_unitObject (h : IsSymmetricMonoidal (modProj (algebraVertex R))) :
    SymmetricMonoidalInfinityCategory.IsUnitObject
      ⟨Mod (algebraVertex R), modProj (algebraVertex R), h⟩ (unitObject R) := by
  have hedge : (modProj (algebraVertex R)).app _ (unitEdge R) = (NFin.fold.{u + 1} 0).edge := by
    refine (CoherentNerve.toNerveApp_ofOrderFunctor _ 1 _).trans ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact (levelExtension_indexHom (unitOperator R) _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  let X : SSet.{u + 1} := Mod (algebraVertex R)
  have h₀ : (modProj (algebraVertex R)).app _ (X.δ 1 (unitEdge R)) = NFin.pt.{u + 1} 0 := by
    refine (SSet.δ_naturality_apply (modProj (algebraVertex R)) 1 (unitEdge R)).trans ?_
    rw [hedge]
    exact (NFin.fold.{u + 1} 0).src_eq
  let z : (fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} 0) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨X.δ 1 (unitEdge R), (mem_ofSimplex_vertex_iff _ _).2 (h₀.trans
      (ConcreteCategory.congr_hom (NFin.{u + 1}.map_id (op ⦋0⦌)) _).symm)⟩
  refine ⟨SSet.const (unitObject R), z,
    ⟨snd _ _ ≫ SSet.yonedaEquiv.symm (unitEdge R), ⟨?_, fun x => ?_⟩, ?_, ?_⟩, rfl⟩
  · rw [Category.assoc]
    exact congrArg (snd _ _ ≫ ·) ((yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm hedge))
  · rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    exact isCoCartesianEdge_unitEdge R
  · have e : X.δ 1 (unitEdge R) =
        (SSet.yonedaEquiv.symm (unitEdge R)).app _ (stdSimplex.obj₀Equiv.symm 0) :=
      congrArg (fun f => X.map f (unitEdge R)) (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))))
    rw [← Category.assoc, show SSet.ι₀ ≫ snd (fibre (modProj (algebraVertex R))
      (NFin.pt.{u + 1} 0) : SSet.{u + 1}) Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm 0) from
        lift_snd _ _, SSet.const_comp, ← e]
    ext d x
    have := subsingleton_fibre_zero R d
    exact congrArg (fun y => (fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} 0)).ι.app d y)
      (Subsingleton.elim ((fibre (modProj (algebraVertex R)) (NFin.pt.{u + 1} 0) :
        SSet.{u + 1}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op z) x)
  · rw [← Category.assoc, show SSet.ι₁ ≫ snd (fibre (modProj (algebraVertex R))
      (NFin.pt.{u + 1} 0) : SSet.{u + 1}) Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm 1) from
        lift_snd _ _, SSet.const_comp, SSet.const_comp]
    have e : X.δ 0 (unitEdge R) =
        (SSet.yonedaEquiv.symm (unitEdge R)).app _ (stdSimplex.obj₀Equiv.symm 1) :=
      congrArg (fun f => X.map f (unitEdge R)) (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))))
    refine congrArg SSet.const (e.symm.trans (Subtype.ext ?_))
    refine (congrArg Subtype.val ((constantForms R).naturality_apply
      (SimplexCategory.δ (0 : Fin 2)).op (ComposableArrows.mk₁ (unitOperator R))).symm).trans ?_
    exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)

end DerivedGeometry
