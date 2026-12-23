import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.DerivedGeometry.IndProper.ValueTransport
import Canon.Lemmas.InfinityCat.AssociatedInvertible
import Canon.Lemmas.InfinityCat.AssociatedValue
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Transports in the family of modules

The objects of the fibre of the single modules over a semifree algebra are its semifree modules.
A transport along a map of semifree algebras is, up to isomorphism, base change along it.

## Main definitions and results

* `DerivedGeometry.fibreModule`, `DerivedGeometry.fibreObject`: the semifree module of an object
  of a fibre, and the object at a semifree module.
* `DerivedGeometry.nonempty_hoObj_iso_transport`: transports are base changes.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet InfinityCat
open CartesianMonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

omit [CharZero k] in
/-- The module of the object at a module. -/
theorem moduleOf_moduleObject (M : SemifreeModule R.1.obj) :
    moduleOf R (moduleObject R M) = M := by
  rw [← toModuleCategory_vertexOf, moduleOf]
  change (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
    (semifreeModules R).Obj from (moduleNerveIso R).inv.app _
      ((moduleNerveIso R).hom.app _ (CoherentNerve.vertexOf _))).obj ⟨⟨0⟩⟩ = M
  rw [Iso.hom_inv_id_app_apply]
  rfl

/-- The semifree module of an object of the fibre over `R`. -/
noncomputable def fibreModule
    (x : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌) :
    SemifreeModule R.1.obj :=
  moduleOf R ((moduleFibreIso (algebraVertex R)).hom.app _ x)

/-- The object of the fibre over `R` at a semifree module. -/
noncomputable def fibreObject (M : SemifreeModule R.1.obj) :
    (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌ :=
  (moduleFibreIso (algebraVertex R)).inv.app _ (moduleObject R M)

omit [CharZero k] in
theorem fibreModule_fibreObject (M : SemifreeModule R.1.obj) :
    fibreModule (fibreObject M) = M := by
  rw [fibreModule, fibreObject, Iso.inv_hom_id_app_apply]
  exact moduleOf_moduleObject M

/-- **A transport of modules along a map of algebras is base change along it.** -/
theorem nonempty_hoObj_iso_transport {φ : R.1 ⟶ S.1}
    {f : SSet.Edge (algebraVertex R) (algebraVertex S)} (hf : f.edge = (algebraEdge φ).edge)
    {F : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) ⟶
      InfinityCat.fibre (moduleOneProj k) (algebraVertex S)}
    (hF : IsAssociatedFunctor (moduleOneProj k) f F)
    (x : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (SSet.hoObj (F.app _ x) ≅
      SSet.hoObj (fibreObject ((fibreModule x).baseChange φ.hom))) := by
  have := quasicategory_dgAlgebra k
  let M := fibreModule x
  let b : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋1⦌ :=
    ⟨baseChangeEdge φ 1 fun _ => M, (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.σ 0,
        (congrArg Prod.snd (Prestack.moduleFamilyProj_baseChangeEdge φ M)).symm⟩⟩
  refine hF.nonempty_hoObj_iso
    ((isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj)
    x (e := b) (IsCoCartesianEdge.of_isPullback isPullback_moduleOneProj
      (isCoCartesianEdge_baseChangeEdge_proj φ 1 fun _ => M))
    ((congrArg Prod.fst (Prestack.moduleFamilyProj_baseChangeEdge φ M)).trans hf.symm)
    (Subtype.ext ?_) (Subtype.ext ?_)
  · obtain ⟨X, hX⟩ : ∃ X, x.1.1 = tupleVertex X := ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
    exact (Prestack.δ_one_baseChangeEdge φ M).trans (hX.trans (congrArg tupleVertex
      ((congrArg tupleOf hX).symm.trans
        (tupleOf_moduleCategoryIncl R ((moduleFibreIso _).hom.app _ x))))).symm
  · exact Prestack.δ_zero_baseChangeEdge φ M

end DerivedGeometry
