import Canon.DerivedGeometry.AlgebrasAgree
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.Algebras
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# Modules over a field as connective complexes

Over a field a module is free on a chosen basis, so it is a semifree complex in degree zero and a
linear map is a chain map of these complexes.  This gives the modules in the connective complexes.
The forgetful map from commutative algebra objects takes the diagram of an algebra to the complex
of its underlying module.

## Main definitions and results

* `DerivedGeometry.moduleOperators k`: modules to one-member tuples of complexes;
* `DerivedGeometry.moduleComplexes k`: modules to connective complexes;
* `DerivedGeometry.toAlgebraObjects_forget`: the underlying complex of the diagram of an algebra.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [Field k]

/-- The complex of a module: free on a basis, in degree zero. -/
noncomputable abbrev moduleComplex (V : ModuleCat.{u} k) :
    SemifreeModule (groundAlgebra k).obj :=
  SemifreeModule.free _ fun _ : Module.Free.ChooseBasisIndex k V => (0 : ℤ)

/-- The element given by coordinates. -/
noncomputable def moduleOfCoords (V : ModuleCat.{u} k) :
    (moduleComplex V).toDGModule.carrier →+ V :=
  show (Module.Free.ChooseBasisIndex k V →₀ k) →+ V from
    (Module.Free.chooseBasis k V).repr.symm.toLinearMap.toAddMonoidHom

/-- The coordinates of an element. -/
noncomputable def moduleToCoords (V : ModuleCat.{u} k) :
    V →+ (moduleComplex V).toDGModule.carrier :=
  show V →+ (Module.Free.ChooseBasisIndex k V →₀ k) from
    (Module.Free.chooseBasis k V).repr.toLinearMap.toAddMonoidHom

theorem moduleOfCoords_toCoords (V : ModuleCat.{u} k) (v : V) :
    moduleOfCoords V (moduleToCoords V v) = v :=
  (Module.Free.chooseBasis k V).repr.symm_apply_apply v

theorem moduleToCoords_ofCoords (V : ModuleCat.{u} k)
    (x : (moduleComplex V).toDGModule.carrier) :
    moduleToCoords V (moduleOfCoords V x) = x :=
  (Module.Free.chooseBasis k V).repr.apply_symm_apply x

theorem moduleOfCoords_smul (V : ModuleCat.{u} k) (r : k)
    (x : Module.Free.ChooseBasisIndex k V →₀ k) :
    moduleOfCoords V (r • x) = r • moduleOfCoords V x :=
  map_smul (Module.Free.chooseBasis k V).repr.symm r x

/-- The complex of a module has zero differential. -/
theorem moduleComplex_d (V : ModuleCat.{u} k) (x : (moduleComplex V).toDGModule.carrier) :
    (moduleComplex V).toDGModule.d x = 0 := by
  show SemifreeModule.extendD _ (fun _ => 0) x = 0
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i c =>
    rw [SemifreeModule.extendD_single, smul_zero, add_zero]
    exact Finsupp.single_zero i

/-- The complex of a module sits in degree zero. -/
theorem eq_zero_of_mem_moduleComplex {V : ModuleCat.{u} k} {n : ℤ} (hn : n ≠ 0)
    {x : (moduleComplex V).toDGModule.carrier} (hx : x ∈ (moduleComplex V).toDGModule.deg n) :
    x = 0 :=
  Finsupp.ext fun i => eq_zero_of_mem_groundDeg k (n := n - 0) (by rwa [sub_zero]) (hx i)

/-- Every element of the complex of a module is of degree zero. -/
theorem mem_moduleComplex_zero (V : ModuleCat.{u} k)
    (x : (moduleComplex V).toDGModule.carrier) : x ∈ (moduleComplex V).toDGModule.deg 0 := by
  intro i
  show (_ : k) ∈ groundDeg k (0 - 0)
  simp [groundDeg]

/-- A linear map on coordinates. -/
noncomputable def moduleCoordsMap {V W : ModuleCat.{u} k} (f : V ⟶ W) :
    (moduleComplex V).toDGModule.carrier →+ (moduleComplex W).toDGModule.carrier :=
  (moduleToCoords W).comp (f.hom.toAddMonoidHom.comp (moduleOfCoords V))

theorem moduleCoordsMap_apply {V W : ModuleCat.{u} k} (f : V ⟶ W)
    (x : (moduleComplex V).toDGModule.carrier) :
    moduleCoordsMap f x = moduleToCoords W (f.hom (moduleOfCoords V x)) := rfl

/-- A linear map, as a chain map of the complexes. -/
noncomputable def moduleHomTuple {V W : ModuleCat.{u} k} (f : V ⟶ W) :
    (⟨FinPtd.of 1, fun _ => moduleComplex V⟩ : SemifreeOperators (groundAlgebra k)) ⟶
      ⟨FinPtd.of 1, fun _ => moduleComplex W⟩ :=
  ⟨{ algHom := 𝟙 _
     indexHom := 𝟙 _
     maps := fun j => MultilinearMap.ofSemilinear (𝟙 (groundAlgebra k).obj)
       (fun _ => (moduleComplex V).toDGModule) j (ModuleTuple.fibre_id j) _ (moduleCoordsMap f)
       (fun {n u} hu => by
         by_cases hn : n = 0
         · exact hn ▸ mem_moduleComplex_zero W _
         · obtain rfl : u = 0 := eq_zero_of_mem_moduleComplex hn hu
           exact (congrArg (· ∈ _) (map_zero (moduleCoordsMap f))).mpr (zero_mem _))
       (fun r u => (congrArg (fun v => moduleToCoords W (f.hom v)) (moduleOfCoords_smul V r u)).trans
         ((congrArg (moduleToCoords W) (map_smul f.hom (show k from r) _)).trans
           (map_smul (Module.Free.chooseBasis k W).repr (show k from r) _)))
       (fun u => (congrArg (moduleCoordsMap f) (moduleComplex_d V u)).trans
         ((map_zero (moduleCoordsMap f)).trans (moduleComplex_d W _).symm)) }, rfl⟩

theorem moduleHomTuple_maps {V W : ModuleCat.{u} k} (f : V ⟶ W) (j : Fin 1)
    (x : Fin 1 → (moduleComplex V).toDGModule.Homog) :
    ((moduleHomTuple f).1.maps j).toFun x = moduleCoordsMap f (x j).val :=
  rfl

variable (k)

/-- Modules to one-member tuples of complexes. -/
noncomputable def moduleOperators : ModuleCat.{u} k ⥤ SemifreeOperators (groundAlgebra k) where
  obj V := ⟨FinPtd.of 1, fun _ => moduleComplex V⟩
  map f := moduleHomTuple f
  map_id V := Subtype.ext <| ModuleTuple.Hom.ext rfl rfl fun j x => by
    change moduleCoordsMap (𝟙 V) (x j).val = (x j).val
    exact moduleToCoords_ofCoords V _
  map_comp {U V W} f g := Subtype.ext <| ModuleTuple.Hom.ext (Category.id_comp _).symm
    (Category.id_comp _).symm fun j x => by
      let α : FinPtd.of.{u} 1 ⟶ FinPtd.of 1 := 𝟙 _
      refine Eq.trans ?_ (congrArg (fun c : ℤ => ((c.negOnePow : ℤˣ) : ℤ) •
        moduleCoordsMap g (moduleCoordsMap f (x j).val))
        (Koszul.crossing_id_eq_zero _ _ : Koszul.crossing α _ _ = 0)).symm
      rw [Int.negOnePow_zero, Units.val_one, one_smul]
      change moduleToCoords W (g.hom (f.hom (moduleOfCoords U (x j).val))) =
        moduleToCoords W (g.hom (moduleOfCoords V (moduleToCoords V
          (f.hom (moduleOfCoords U (x j).val)))))
      exact congrArg (fun v => moduleToCoords W (g.hom v))
        (moduleOfCoords_toCoords V (f.hom (moduleOfCoords U (x j).val))).symm

/-- The complexes of modules lie over the set with one point. -/
theorem moduleOperators_toFinPtd :
    moduleOperators k ⋙ SemifreeOperators.toFinPtd (groundAlgebra k) =
      (Functor.const _).obj (FinPtd.of.{u + 1} 1) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Chains of modules as chains of complexes with their forms. -/
noncomputable def moduleForms :
    (nerve (ModuleCat.{u} k) : SSet.{u + 1}) ⟶ (Vect k : SSet.{u + 1}) :=
  nerveMap (moduleOperators k) ≫ constantForms (groundSemifree k)

theorem range_moduleForms_le :
    SSet.Subcomplex.range (moduleForms k) ≤ connectiveVect k := by
  rintro d _ ⟨y, rfl⟩ v a i hi
  rintro x ⟨hx, -⟩
  rw [show x = 0 from eq_zero_of_mem_moduleComplex hi.ne hx]
  exact zero_mem _

/-- The chains of modules are in the fibre over the set with one point. -/
theorem moduleForms_comp_proj :
    SSet.Subcomplex.lift (moduleForms k) (range_moduleForms_le k) ≫ connectiveVectProj k =
      SSet.const (NFin.pt.{u + 1} 1) := by
  change (nerveMap (moduleOperators k) ≫ constantForms (groundSemifree k)) ≫
    modProj (algebraVertex (groundSemifree k)) = _
  rw [Category.assoc, constantForms_comp_toNFin]
  ext d x
  refine (congrArg (fun F => (x : ComposableArrows (ModuleCat.{u} k) d.unop.len) ⋙ F)
    (moduleOperators_toFinPtd k)).trans ?_
  rfl

/-- Modules as connective complexes. -/
noncomputable def moduleComplexes :
    (nerve (ModuleCat.{u} k) : SSet.{u + 1}) ⟶
      (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (SSet.Subcomplex.lift (moduleForms k) (range_moduleForms_le k))
    (range_le_fibre _ _ _ (moduleForms_comp_proj k))

/-- The complexes of modules, among all tuples of complexes. -/
theorem moduleComplexes_ι :
    moduleComplexes k ≫ (InfinityCat.underlying (connectiveVectProj k)).ι ≫ (connectiveVect k).ι =
      moduleForms k :=
  rfl

/-- The underlying module of a commutative algebra. -/
noncomputable def algebraToModule : CommAlgCat.{u} k ⥤ ModuleCat.{u} k :=
  forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)

/-- The one-member tuple of an algebra is the complex of its module. -/
theorem algebraOperators_pt_one :
    Functor.prod' (𝟭 (CommAlgCat.{u} k)) ((Functor.const _).obj (FinPtd.of.{u + 1} 1)) ⋙
        algebraOperators k = algebraToModule k ⋙ moduleOperators k :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun A B g => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun j x => ?_)
    refine (?_ : (productMap g (fibre (𝟙 (FinPtd.of.{u + 1} 1)) j)).toFun x = _)
    change toCoords B (g.hom (∏ a ∈ fibre (𝟙 (FinPtd.of.{u + 1} 1)) j, ofCoords A (x a).val)) = _
    rw [show fibre (𝟙 (FinPtd.of.{u + 1} 1)) j = {j} from ModuleTuple.fibre_id j]
    refine (congrArg (fun v => toCoords B (g.hom v)) (Finset.prod_singleton _ j)).trans ?_
    rfl

variable [CharZero k]

/-- The underlying complex of the diagram of an algebra is the complex of its module. -/
theorem toAlgebraObjects_forget :
    toAlgebraObjects k ≫ commutativeAlgebraForget (connectiveVectProj k) =
      nerveMap (algebraToModule k) ≫ moduleComplexes k := by
  refine (cancel_mono (InfinityCat.underlying (connectiveVectProj k)).ι).1 ?_
  refine (cancel_mono (connectiveVect k).ι).1 ?_
  change ((toAlgebraObjects k ≫ (operadAlgebras (𝟙 NFin.{u + 1}) (connectiveVectProj k)).ι) ≫
    evalVertex _ (NFin.pt 1)) ≫ (connectiveVect k).ι = nerveMap (algebraToModule k) ≫ moduleForms k
  rw [toAlgebraObjects_ι, algebraDiagram]
  change (curry (algebraDiagramLift k) ≫ lift (SSet.const (NFin.pt 1)) (𝟙 _) ≫
    (ihom.ev NFin.{u + 1}).app _) ≫ (connectiveVect k).ι = _
  rw [comp_lift_assoc, SSet.comp_const, Category.comp_id]
  have e : (lift (SSet.const (NFin.pt.{u + 1} 1)) (curry (algebraDiagramLift k)) :
        (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ _) ≫
          (ihom.ev NFin.{u + 1}).app (connectiveVect k : SSet.{u + 1}) =
      lift (SSet.const (NFin.pt.{u + 1} 1)) (𝟙 _) ≫ algebraDiagramLift k := by
    conv_rhs => rw [← uncurry_curry (algebraDiagramLift k), uncurry_eq, lift_whiskerLeft_assoc,
      Category.id_comp]
  rw [e]
  ext d x
  refine congrArg ((constantForms (groundSemifree k)).app d) ?_
  refine Eq.trans ?_ (congrArg
    (fun F => (x : ComposableArrows (CommAlgCat.{u} k) d.unop.len) ⋙ F) (algebraOperators_pt_one k))
  rfl

end DerivedGeometry
