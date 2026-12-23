import Canon.Lemmas.ComplementaryLemmas.SeparateSmash.Cantor
import Canon.AlgebraicTopology.Spectrum.SModule.TorExt

/-!
# Modules without a cell approximation

In the model of separate continuity a cone `CX = X ∧ I` contracts to its base point, so it has no
map to a totally disconnected based space but the one to the base point. Hence a cell module has no
map to a module on such a space but zero, and as a weak equivalence reaches every path component,
a module on a totally disconnected space with two points has no cell approximation. In particular
a discrete monoid with zero and `0 ≠ 1` has none as a module over itself.

## Main results

* `ComplementaryLemmas.SeparateSmash.hom_ext_of_isCellRModule`
* `ComplementaryLemmas.SeparateSmash.isEmpty_cellApprox`
* `ComplementaryLemmas.SeparateSmash.isEmpty_cellApprox_selfRModule`
-/

open CategoryTheory CategoryTheory.Limits CoordinateFree HomotopicalAlgebra unitInterval

noncomputable section

namespace ComplementaryLemmas.SeparateSmash

open BasedSetModel (univR0 V0)
open LSmashStructure.SAlgebra (CellApprox)

/-- The map of based spaces to the base point. -/
def baseMap (M N : Space) : M ⟶ N := homMk (fun _ => pt N) continuous_const rfl

/-- Every map from a cone to a totally disconnected based space is the one to the base point. -/
theorem cone_hom_eq {X : Spectrum.{0, 0} univR0} (C : SmashWithSpace.{0, 0, 0} X (1 : I))
    {N : Space} [TotallyDisconnectedSpace (car N)] (g : idMonad.free.obj C.spectrum ⟶ N) :
    g = baseMap _ N := by
  let z : SpacePairingHom X.obj (1 : I) N.A.obj :=
    { map := fun V => .const _ (N.A.obj.base V)
      map_base_left := fun _ _ => rfl
      map_base_right := fun _ _ => rfl
      map_structureMap := fun V W h p _ => (N.A.obj.structureMap_base V W h p.2).symm }
  refine Monad.Algebra.Hom.ext ((C.universal N.A z).unique (fun V => ?_) fun V => ?_)
  · obtain rfl : V = V0 := Subsingleton.elim _ _
    refine ContinuousMap.ext fun ⟨x, t⟩ => ?_
    have h := eq_of_totallyDisconnectedSpace (X := car N)
      ((g.f.hom.map V0).comp ((C.unit.map V0).comp ((ContinuousMap.const I x).prodMk (.id I)))) t 1
    exact h.trans ((congrArg (fn g) (C.unit.map_base_right V0 x)).trans (fn_base g))
  · obtain rfl : V = V0 := Subsingleton.elim _ _
    rfl

variable {R : separateSmash.SAlgebra}

/-- A free module on a cone has only one map to a module on a totally disconnected space. -/
theorem freeRModule_cone_hom_ext {X : Spectrum.{0, 0} univR0}
    (C : SmashWithSpace.{0, 0, 0} X (1 : I)) {N : R.Mod}
    [TotallyDisconnectedSpace (car N.obj.carrier)]
    (f g : separateSmash.freeRModule R C.spectrum ⟶ N) : f = g := by
  have key (f : separateSmash.freeRModule R C.spectrum ⟶ N) (r : car R.carrier.obj)
      (s : car sphere) (x : car (idMonad.free.obj C.spectrum)) :
      fn f.hom.hom (sm r (sm s x)) = pt N.obj.carrier := by
    let i : idMonad.free.obj C.spectrum ⟶ (separateSmash.freeRModule R C.spectrum).obj.carrier :=
      homMk (fun x => sm r (sm s x)) ((continuous_sm_right r).comp (continuous_sm_right s))
        ((congrArg (sm r) (sm_pt_right s)).trans (sm_pt_right r))
    exact congrArg (fun k => fn k x) (cone_hom_eq C (i ≫ f.hom.hom))
  exact ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext (hom_ext_sm fun r =>
    SmPt.ind fun s x => (key f r s x).trans (key g r s x).symm))

/-- A cell module has only one map to a module on a totally disconnected space. -/
theorem hom_ext_of_isCellRModule {M N : R.Mod} (hM : R.IsCellRModule M)
    [TotallyDisconnectedSpace (car N.obj.carrier)] (f g : M ⟶ N) : f = g := by
  obtain ⟨X, hX, ⟨c⟩⟩ := hM
  exact c.hom_ext (hX.hom_ext _ _) fun γ => freeRModule_cone_hom_ext γ.i.2.2 _ _

/-- A module on a totally disconnected space with two points has no cell approximation. -/
theorem isEmpty_cellApprox (N : R.Mod) [TotallyDisconnectedSpace (car N.obj.carrier)]
    [Nontrivial (car N.obj.carrier)] : IsEmpty (CellApprox R N) := by
  refine ⟨fun Γ => ?_⟩
  let z : Γ.obj ⟶ N := ObjectProperty.homMk ⟨baseMap _ _, hom_ext_sm fun r _ =>
    (congrArg (fn N.obj.act) (sm_pt_right r)).trans (fn_base N.obj.act)⟩
  have hz : Γ.hom = z := hom_ext_of_isCellRModule Γ.isCell _ _
  obtain ⟨y, hy⟩ := exists_ne (pt N.obj.carrier)
  obtain ⟨x, hx⟩ := ((SpectrumEquivalence.isWeakEquivalence_iff _).1 Γ.weq V0).1.2
    (ZerothHomotopy.mk y)
  induction x using ZerothHomotopy.rec with
  | mk x => ?_
  obtain ⟨γ⟩ : Joined (fn Γ.hom.hom.hom x) y := Quotient.exact hx
  have h := eq_of_totallyDisconnectedSpace γ.toContinuousMap 1 0
  refine hy (γ.target.symm.trans (h.trans (γ.source.trans ?_)))
  rw [hz]
  rfl

/-- A discrete monoid with zero and `0 ≠ 1` has no cell approximation as a module over itself. -/
theorem isEmpty_cellApprox_selfRModule (A : Type) [MonoidWithZero A] [Nontrivial A]
    [TopologicalSpace A] [DiscreteTopology A] :
    IsEmpty (CellApprox (alg A) (separateSmash.selfRModule (alg A))) :=
  have : TotallyDisconnectedSpace (car (separateSmash.selfRModule (alg A)).obj.carrier) :=
    inferInstanceAs (TotallyDisconnectedSpace A)
  have : Nontrivial (car (separateSmash.selfRModule (alg A)).obj.carrier) :=
    inferInstanceAs (Nontrivial A)
  isEmpty_cellApprox _

end ComplementaryLemmas.SeparateSmash
