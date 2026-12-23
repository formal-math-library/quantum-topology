import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Adjoint
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Comodule
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.InvariantTheory.Comodule.Points
import Canon.RepresentationTheory.GeometricLanglands.BunG.DeterminantLine
import Canon.RepresentationTheory.Lie.HarishChandraPair

/-!
# The two forms of a Harish-Chandra pair

The group of a Harish-Chandra pair is given by its points in `LieAlgebra.HarishChandraPair` and by
its coordinate ring in `HopfAlgebra.HarishChandraPair`. A pair of the first kind, with an algebraic
group and a finite-dimensional Lie algebra, is a pair of the second kind, with the same modules.

## Main definitions

* `ComplementaryLemmas.HarishChandraPair.toHopf`: the pair over the coordinate ring.
* `ComplementaryLemmas.HarishChandraPair.toModuleStr`, `ComplementaryLemmas.HarishChandraPair.ofModuleStr`: its
  modules.
-/

noncomputable section

open HopfAlgebra TensorProduct LieAlgebra WithConv ComplementaryLemmas.RegularFunctions

universe u w

namespace ComplementaryLemmas.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k K : Type u} [Field k] [Group K] {S : RegularFunctions k K} {V : Type w}
  [AddCommGroup V] [Module k V]

/-- A tensor with a regular function is determined by its values at the points. -/
theorem eq_of_forall_eval {t u : V ⊗[k] S.Ring}
    (h : ∀ κ, TensorProduct.rid k V ((S.eval κ).toLinearMap.lTensor V t) =
      TensorProduct.rid k V ((S.eval κ).toLinearMap.lTensor V u)) : t = u :=
  eq_of_forall_lTensor (fun κ ↦ (S.eval κ).toLinearMap)
    (fun _ hf ↦ Ring.ext fun κ ↦ (hf κ).trans (map_zero _).symm) h

variable {g : Type w} [LieRing g] [LieAlgebra k g]

/-- A comodule over the coordinate ring is compatible with the action of a Lie algebra when the
action of every point is. -/
theorem isLieEquivariant_iff {ad : RightComodule k S.Ring g} {P : RightComodule k S.Ring V}
    [LieRingModule g V] [LieModule k g V] : ad.IsLieEquivariant P ↔
      ∀ κ (x : g) (v : V), P.reynolds (S.eval κ).toLinearMap ⁅x, v⁆ =
        ⁅ad.reynolds (S.eval κ).toLinearMap x, P.reynolds (S.eval κ).toLinearMap v⁆ := by
  have key κ (s : g ⊗[k] S.Ring) (t : V ⊗[k] S.Ring) :
      TensorProduct.rid k V ((S.eval κ).toLinearMap.lTensor V
        (TensorProduct.map (LieModule.toModuleHom k g V : g ⊗[k] V →ₗ[k] V)
          (LinearMap.mul' k S.Ring)
          (TensorProduct.tensorTensorTensorComm k g S.Ring V S.Ring (s ⊗ₜ t)))) =
      ⁅TensorProduct.rid k g ((S.eval κ).toLinearMap.lTensor g s),
        TensorProduct.rid k V ((S.eval κ).toLinearMap.lTensor V t)⁆ := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_lie, add_tmul, hx, hy]
    | tmul x a =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, lie_add, tmul_add, hx, hy]
      | tmul v b => simp [smul_smul, mul_comm]
  refine ⟨fun h κ x v ↦ ?_, fun h ↦ TensorProduct.ext' fun x v ↦ eq_of_forall_eval fun κ ↦
    (h κ x v).trans (key κ _ _).symm⟩
  exact (congrArg (fun t ↦ TensorProduct.rid k V ((S.eval κ).toLinearMap.lTensor V t))
    (LinearMap.congr_fun h (x ⊗ₜ v))).trans (key κ _ _)

variable [FiniteDimensional k g] (P : HarishChandraPair k g K)
  [Algebra.FiniteType k P.regular.Ring]

/-- A Harish-Chandra pair as a pair over the coordinate ring of the group. -/
def toHopf : HopfAlgebra.HarishChandraPair k P.regular.Ring g where
  ad := P.isAlgebraic_Ad.comodule
  ad_bracket := isLieEquivariant_iff.2 fun κ x y ↦ by
    have h (z) := (P.isAlgebraic_Ad.isExpansion_coact z).1 κ
    exact (h _).trans ((P.map_lie κ x y).trans (congrArg₂ _ (h x) (h y)).symm)
  ι := P.lieAlgebra.incl.comp (P.lieEquiv.toLieHom.comp
    (epsDerivations.equivPointDerivation k P.regular.Ring).toLieHom)
  bracket_ι ξ x := ((P.isAlgebraic_Ad.isExpansion_coact x).2
    (epsDerivations.equivPointDerivation k P.regular.Ring ξ)).symm
  isEquivariant ξ := by
    let η := epsDerivations.equivPointDerivation k P.regular.Ring ξ
    let f : PointDerivation k P.regular.Ring →ₗ[k] g :=
      P.lieAlgebra.toSubmodule.subtype ∘ₗ P.lieEquiv.toLinearEquiv.toLinearMap
    refine eq_of_forall_eval fun κ ↦ ((P.isAlgebraic_Ad.isExpansion_coact _).1 κ).trans ?_
    have h (t : PointDerivation k P.regular.Ring ⊗[k] P.regular.Ring) :
        TensorProduct.rid k g ((P.regular.eval κ).toLinearMap.lTensor g (f.rTensor _ t)) =
          f (TensorProduct.rid k _ ((P.regular.eval κ).toLinearMap.lTensor _ t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x a => simp
    exact (P.lieEquiv_adjoint κ η).symm.trans
      ((congrArg f (convAction_adjointComodule_point (P.regular.eval κ) η)).symm.trans (h _).symm)

/-- The action of a point in the pair over the coordinate ring. -/
theorem reynolds_toHopf (κ : K) :
    (toHopf P).ad.reynolds (P.regular.eval κ).toLinearMap = (P.Ad κ : Module.End k g) :=
  LinearMap.ext fun x ↦ (P.isAlgebraic_Ad.isExpansion_coact x).1 κ

variable [LieRingModule g V] [LieModule k g V]

variable {P} in
/-- A module over a pair as a module over the pair with the coordinate ring. -/
def toModuleStr (M : P.GKModule V) : (toHopf P).ModuleStr V where
  coact := M.isAlgebraic.comodule
  equivariant := isLieEquivariant_iff.2 fun κ x v ↦ by
    have h (v) := (M.isAlgebraic.isExpansion_coact v).1 κ
    exact (h _).trans ((M.rep_lie κ x v).trans
      (congrArg₂ _ (LinearMap.congr_fun (reynolds_toHopf P κ) x) (h v)).symm)
  act_ι ξ v := ((M.isAlgebraic.isExpansion_coact v).2
    (epsDerivations.equivPointDerivation k P.regular.Ring ξ)).symm

variable {P} in
/-- A module over the pair with the coordinate ring as a module over the pair. -/
def ofModuleStr (M : (toHopf P).ModuleStr V) : P.GKModule V :=
  have h : P.regular.IsAlgebraic ((ComoduleDerivative.points M.coact).comp P.regular.points)
      fun ξ ↦ LieModule.toEnd k g V (P.lieEquiv ξ) :=
    isAlgebraic_iff_exists_comodule.2 ⟨M.coact, fun _ ↦ rfl, fun ξ ↦ LinearMap.ext
      (M.act_ι ((epsDerivations.equivPointDerivation k P.regular.Ring).symm ξ))⟩
  { rep := (ComoduleDerivative.points M.coact).comp P.regular.points
    locallyFinite := h.locallyFinite
    hasDerivative := h.hasDerivative
    rep_lie κ x v := (isLieEquivariant_iff.1 M.equivariant κ x v).trans
      (congrArg (⁅·, _⁆) (LinearMap.congr_fun (reynolds_toHopf P κ) x)) }

/-- **The two forms of a pair have the same modules**: an action of the group belongs to a module
over the pair exactly when it is the action of the points on a module over the pair with the
coordinate ring. -/
theorem exists_gkModule_iff (ρ : K → Module.End k V) :
    (∃ M : P.GKModule V, ∀ κ, M.rep κ = ρ κ) ↔
      ∃ M : (toHopf P).ModuleStr V, ∀ κ, M.coact.reynolds (P.regular.eval κ).toLinearMap = ρ κ :=
  ⟨fun ⟨M, h⟩ ↦ ⟨toModuleStr M, fun κ ↦ (LinearMap.ext fun v ↦
    (M.isAlgebraic.isExpansion_coact v).1 κ).trans (h κ)⟩, fun ⟨M, h⟩ ↦ ⟨ofModuleStr M, h⟩⟩

end ComplementaryLemmas.HarishChandraPair
