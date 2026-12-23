import Canon.Lemmas.DerivedGeometry.AffineStack.UnitDiagram
import Canon.Lemmas.DerivedGeometry.FlatDescent.ModuleClass
import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexHomology

/-!
# The homology of a diagram of semifree algebras as modules over themselves

The homology of the module at an object of the diagram of modules of a coherent diagram of
semifree algebras is that of the algebra there, semilinearly over the identification of the two
forms of the ring in degree zero, and the arrows act by their maps of algebras.

## Main definitions and results

* `DerivedGeometry.unitDiagram.homologyClass`, with `homologyClass_bijective`,
  `homologyClass_smul` and `homologyClass_homologyMap`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat CoherentNerve CommDGAlgCat

noncomputable section

namespace DerivedGeometry.unitDiagram

variable {k : Type u} [CommRing k] {R : Type (u + 1)} [Category.{u + 1} R]
  (c : nerve R ⟶ DGAlgebra k) {P : Type u} [Category.{u} P] (w : P ⥤ R) (p : P)

/-- The module at an object is the algebra, read off at the generator. -/
def generatorCoeff :
    ((unitDiagram c w).pair p).module.toDGModule.carrier ≃+ (algebra c w p).1.obj.carrier :=
  { toFun := fun x => (show PUnit.{u + 1} →₀ (algebra c w p).1.obj.carrier from x) PUnit.unit
    invFun := fun a =>
      (show PUnit.{u + 1} →₀ (algebra c w p).1.obj.carrier from Finsupp.single PUnit.unit a)
    left_inv := fun _ => Finsupp.ext fun _ => Finsupp.single_eq_same
    right_inv := fun _ => Finsupp.single_eq_same
    map_add' := fun _ _ => rfl }

variable {c w p}

theorem generatorCoeff_mem (n : ℤ) (x : ((unitDiagram c w).pair p).module.toDGModule.carrier) :
    generatorCoeff c w p x ∈ (algebra c w p).1.obj.deg n ↔
      x ∈ ((unitDiagram c w).pair p).module.toDGModule.deg n := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · exact (congrArg (fun z => generatorCoeff c w p x ∈ (algebra c w p).1.obj.deg z)
      (sub_zero n)).mpr h
  · exact (congrArg (fun z => generatorCoeff c w p x ∈ (algebra c w p).1.obj.deg z)
      (sub_zero n)).mp (h PUnit.unit)

theorem generatorCoeff_d (x : ((unitDiagram c w).pair p).module.toDGModule.carrier) :
    generatorCoeff c w p (((unitDiagram c w).pair p).module.toDGModule.d x) =
      (algebra c w p).1.obj.d (generatorCoeff c w p x) := by
  have key : ∀ z : PUnit.{u + 1} →₀ (algebra c w p).1.obj.carrier,
      SemifreeModule.extendD (algebra c w p).1.obj
        (fun _ => (0 : PUnit.{u + 1} →₀ (algebra c w p).1.obj.carrier)) z PUnit.unit =
          (algebra c w p).1.obj.d (z PUnit.unit) := by
    intro z
    rw [Finsupp.unique_single z, SemifreeModule.extendD_single, smul_zero, add_zero,
      Finsupp.single_eq_same, Finsupp.single_eq_same]
  exact key x

theorem generatorCoeff_smul (a : (algebra c w p).1.obj.carrier)
    (x : ((unitDiagram c w).pair p).module.toDGModule.carrier) :
    generatorCoeff c w p (a • x) =
      (𝟙 (algebra c w p).1 : (algebra c w p).1 ⟶ _).hom.toAlgHom a * generatorCoeff c w p x :=
  rfl

/-- The coefficient of the vertex of an element. -/
theorem coefficient_vertexElement (e : ℤ)
    (x : ((unitDiagram c w).pair p).module.toDGModule.deg e) :
    coefficient (op ⦋0⦌) ((unitDiagram c w).vertexElement p e x) =
      ((constIncl (algebra c w p).1).app (op ⦋0⦌)).hom.toAlgHom (generatorCoeff c w p x.1) :=
  rfl

/-- An arrow acts on the generator's coefficient by its map of algebras. -/
theorem generatorCoeff_degreeHom {q : P} (g : p ⟶ q) (e : ℤ)
    (x : ((unitDiagram c w).pair p).module.toDGModule.deg e) :
    generatorCoeff c w q (ModuleDiagram.degreeHom ((unitDiagram c w).arrow g) e x).1 =
      (SemifreePair.algMap ((unitDiagram c w).arrow g)).hom.toAlgHom (generatorCoeff c w p x.1) := by
  refine (DGModule.constIncl_zero_bijective (R := (algebra c w q).1)).1 ?_
  refine ((coefficient_vertexElement e _).symm.trans ?_)
  rw [← (unitDiagram c w).edgeAct_vertexElement g e x]
  refine (coefficient_act (c := c) (w := w) (ComposableArrows.mk₁ g) ⟨0⟩ ⟨1⟩ _ _).trans ?_
  exact congrArg (fun φ => φ.hom.toAlgHom (generatorCoeff c w p x.1))
    ((unitDiagram c w).exists_pairHom g).choose_spec.2.1

variable (c w p)

/-- The homology of the module at an object, as that of the algebra. -/
def homologyClass (e : ℤ) :
    (unitDiagram c w).homologyGroup p e →+ (algebra c w p).1.homologyModule e :=
  moduleClass (generatorCoeff c w p) generatorCoeff_mem generatorCoeff_d e

variable {c w p}

/-- The identification is bijective. -/
theorem homologyClass_bijective (e : ℤ) : Function.Bijective (homologyClass c w p e) :=
  moduleClass_bijective _ _ _ e

set_option synthInstance.maxHeartbeats 100000 in
/-- It is semilinear. -/
theorem homologyClass_smul (e : ℤ) (r : (unitDiagram c w).zeroRing p)
    (x : (unitDiagram c w).homologyGroup p e) :
    homologyClass c w p e (r • x) = (zeroClassEquiv (algebra c w p).1 :) r • homologyClass c w p e x := by
  refine (moduleClass_smul (T := (algebra c w p).1) _ generatorCoeff_mem generatorCoeff_d (𝟙 _)
    generatorCoeff_smul e r x).trans ?_
  refine congrArg₂ (fun (a : (algebra c w p).1.homologyZero)
    (v : (algebra c w p).1.homologyModule e) => a • v) ?_ rfl
  exact Subtype.ext (Quotient.inductionOn
    (motive := fun v => DGAlgCat.homologyMap (𝟙 (algebra c w p).1 : (algebra c w p).1 ⟶ _).hom v = v)
    (zeroClassEquiv (algebra c w p).1 r).1 fun _ => rfl)

/-- An arrow acts by its map of algebras. -/
theorem homologyClass_homologyMap {q : P} (g : p ⟶ q) (e : ℤ)
    (x : (unitDiagram c w).homologyGroup p e) :
    homologyClass c w q e ((unitDiagram c w).homologyMap g e x) =
      homologyModuleMap (SemifreePair.algMap ((unitDiagram c w).arrow g)) e
        (homologyClass c w p e x) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine (moduleClass_mk _ generatorCoeff_mem generatorCoeff_d _).trans ?_
  refine Eq.trans ?_ (congrArg
    (fun v => homologyModuleMap (SemifreePair.algMap ((unitDiagram c w).arrow g)) e v)
    (moduleClass_mk _ generatorCoeff_mem generatorCoeff_d z)).symm
  refine Eq.trans ?_ (homologyModuleMap_toHomologyModule _ e _).symm
  exact congrArg (toHomologyModule (algebra c w q).1 e)
    (Subtype.ext (p := fun v => v ∈ homogeneousCycles (algebra c w q).1 e)
      (a1 := ⟨_, map_mem_homogeneousCycles _ generatorCoeff_mem generatorCoeff_d _⟩)
      (a2 := ⟨_, map_mem_cycles _ (map_mem_homogeneousCycles _ generatorCoeff_mem generatorCoeff_d z)⟩)
      (generatorCoeff_degreeHom g e ⟨z.1, z.2.1⟩))

end DerivedGeometry.unitDiagram

end
