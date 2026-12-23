import Canon.DerivedGeometry.NegatedSheaves
import Canon.DerivedGeometry.SmoothPoints
import Canon.InfinityCat.EquivalentOver
import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf.ModuleDiagram
import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf.TorsorFrame
import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyLifting
import Canon.Lemmas.DerivedGeometry.DG.ResolvedAlgebras
import Canon.Lemmas.DerivedGeometry.DGModule.OfModule
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Action

/-!
# The sheaf of a representation

A representation `V` of a power `Gⁿ` of an affine group `G = Spec H` has at every trivial torsor
the module `R ⊗ V` over its algebra `R`, and the maps of trivial torsors act through the group.
For a map from the classifying prestack of `Gⁿ` to a prestack, a quasi-coherent sheaf is that of
`V` if its pullback to the trivial torsors is equivalent to these modules.

## Main definitions

* `LanglandsStatement.PowerRepresentation.modules V`: the modules at the trivial torsors;
* `LanglandsStatement.IsRepresentationSheaf η V E`: `E` is the sheaf of `V`.
-/

universe u

open CategoryTheory Simplicial DerivedGeometry CommDGAlgCat InfinityCat SSet
open scoped TensorProduct

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}

namespace PowerRepresentation

open LanglandsTheory.RepresentationAction

variable (V : PowerRepresentation k H n) {o o' o'' : PowerTorsor k H n}

/-- The map of the modules `R ⊗ V` given by a map of trivial torsors, with `f : R ⟶ R'` and the
element `g`: it takes `r ⊗ v` to `g (f r ⊗ v)`. -/
def moduleMap (m : o ⟶ o') : o.base ⊗[k] V.carrier →ₗ[k] o'.base ⊗[k] V.carrier :=
  (V.action o'.base m.elem).restrictScalars k ∘ₗ m.base.hom.toLinearMap.rTensor V.carrier

theorem moduleMap_smul (m : o ⟶ o') (a : o.base) (x : o.base ⊗[k] V.carrier) :
    V.moduleMap m (a • x) = m.base.hom a • V.moduleMap m x := by
  refine Eq.trans (congrArg (V.action o'.base m.elem) ?_) ((V.action o'.base m.elem).map_smul _ _)
  induction x with
  | zero => simp
  | add y z hy hz => simp only [smul_add, map_add, hy, hz]
  | tmul r v => simp [TensorProduct.smul_tmul']

theorem moduleMap_id (o : PowerTorsor k H n) : V.moduleMap (𝟙 o) = LinearMap.id :=
  TensorProduct.ext' fun r v => LinearMap.congr_fun (action_one V) (r ⊗ₜ v)

theorem moduleMap_comp (m : o ⟶ o') (m' : o' ⟶ o'') :
    V.moduleMap (m ≫ m') = V.moduleMap m' ∘ₗ V.moduleMap m :=
  TensorProduct.ext' fun r v => (LinearMap.congr_fun (action_mul V m'.elem _) _).trans
    (congrArg (V.action o''.base m'.elem)
      (action_natural V m'.base m.elem (m.base.hom r ⊗ₜ v))).symm

/-- The modules `R ⊗ V` over the algebras of the trivial torsors, in degree zero. -/
def modules : PowerTorsor k H n ⥤ DGModuleOver.{u} k where
  obj o := ⟨(ofAlgebra k o.base).obj, .ofModule (.of o.base (o.base ⊗[k] V.carrier))⟩
  map m := DGModuleOver.homMk ((degreeZeroAlgebras k).map m.base).hom
    (V.moduleMap m).toAddMonoidHom (V.moduleMap_smul m)
    (fun {d x} hx => by
      rcases eq_or_ne d 0 with rfl | hd
      · exact DGModule.mem_zeroDeg_zero _ _
      · obtain rfl : x = 0 := DGModule.eq_zero_of_mem_zeroDeg _ hd hx
        exact (V.moduleMap m).map_zero.symm ▸ zero_mem _)
    fun _ => map_zero (V.moduleMap m)
  map_id o := DGModuleOver.hom_ext (DGAlgCat.Hom.ext rfl) fun x =>
    LinearMap.congr_fun (V.moduleMap_id o) (show o.base ⊗[k] V.carrier from x)
  map_comp {o _ _} m m' := DGModuleOver.hom_ext (DGAlgCat.Hom.ext rfl) fun x =>
    LinearMap.congr_fun (V.moduleMap_comp m m') (show o.base ⊗[k] V.carrier from x)

end PowerRepresentation

/-- The underlying dg modules of semifree modules over semifree algebras. -/
def underlyingModules (k : Type u) [CommRing k] : SemifreePair k ⥤ DGModuleOver.{u} k where
  obj X := X.toSemifreeOver.toDGModuleOver
  map f := f

variable [Algebra ℚ k] {Y : Prestack k}

/-- **The sheaf of a representation**, by its pullback: along a map `η` from the classifying
prestack of `Gⁿ`, the quasi-coherent sheaf `E` pulls back to the sheaf of the representation `V` of
`Gⁿ`, under the identification of sheaves on the classifying stack with representations.  So the
values of `E` at the trivial torsors are naturally equivalent to the modules `R ⊗ V`, on which maps
of torsors act through the group.

See more: gaitsgory-sheaves-of-categories p.39 ; standard
Convention: `E` corresponds to `V` under QCoh(pt/G) ≃ Rep(G), up to equivalence, for one finite-dimensional `V` and a power of `G`. It is a condition on `η^*E`, for any `η`: away from the trivial torsors `E` is unconstrained (descent fixes it if `η` is a stackification, so for the source's map to the classifying stack). The torsors' algebras are discrete and sheaves have values at points over semifree algebras, so `S` lifts `η` to such points and `P` resolves the modules of `V`; both are unique up to equivalence, and their algebras match those of the torsors in only one way. -/
def IsRepresentationSheaf (η : powerClassifying k H n ⟶ Y.obj) (V : PowerRepresentation k H n)
    (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ (S : nerve (PowerTorsor k H n) ⟶ (Prestack.dgPoints Y : SSet.{u + 1}))
    (P : PowerTorsor k H n ⥤ SemifreePair k) (q : P ⋙ underlyingModules k ⟶ V.modules),
    AreNaturallyEquivalent η.left (S ≫ Prestack.dgPoints.point Y) ∧
    (∀ o, IsHomologyBijective (R := (P.obj o).alg.1) (S := ofAlgebra k o.base)
        (ObjectProperty.homMk (q.app o).algHom) ∧
      DGModule.quasiIsomorphisms _ (q.app o).map) ∧
    AreNaturallyEquivalentOver (moduleFamilyProj k) (S ≫ Prestack.sectionMap Y E)
      (semifreeDiagram P)

end LanglandsStatement

end
