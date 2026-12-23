/-
The constant arcs on the objects of the Kazhdan-Lusztig category.
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.ArcTangent
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.ComoduleOfPoints

/-!
# Constant arcs

A representation of the arc group of `G` is a representation of `G`, by the constant arcs.  On an
object of the Kazhdan-Lusztig category its derivative is the action of the constant loops.

## Main definitions

All names are in `ComplementaryLemmas.WeylModule`.

* `constantArc`: the points of `G` as constant arcs.
* `constantComodule`: the representation of `G`.

## Main results

* `lieAction_constantComodule`: the derivative is the action of the constant loops.
-/

universe u v w

noncomputable section

open WithConv Coalgebra HopfAlgebra LieAlgebra
open scoped TensorProduct PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.WeylModule

open AdjointPoints ArcPair ComodulePoints FormalAffineKacMoody KacMoodyModules LoopAction
open LieModule.Cohomology AlgebraicGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k) in
/-- The constant power series. -/
abbrev constantSeries (R : Type u) [CommRing R] [Algebra k R] : R →ₐ[k] R⟦X⟧ :=
  IsScalarTower.toAlgHom k R R⟦X⟧

/-- Constant series are natural in the coefficients. -/
theorem mapAlgHom_constantSeries {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (φ : R →ₐ[k] R') :
    (PowerSeries.mapAlgHom φ).comp (constantSeries k R) = (constantSeries k R').comp φ :=
  AlgHom.ext fun r => PowerSeries.map_C _ r

variable (k H) in
/-- The points of the group as constant arcs. -/
def constantArc (R : Type u) [CommRing R] [Algebra k R] : Points k H R →* ArcGroup k H R :=
  pointsMap k H (constantSeries k R)

/-- Constant arcs are natural in the coefficients. -/
theorem pointsMap_constantArc {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (φ : R →ₐ[k] R') (g : Points k H R) :
    pointsMap k H (PowerSeries.mapAlgHom φ) (constantArc k H R g) =
      constantArc k H R' (pointsMap k H φ g) :=
  congrArg (fun ψ => pointsMap k H ψ g) (mapAlgHom_constantSeries φ)

/-- The action of the constant arcs is natural. -/
theorem rTensor_act_constantArc {V : Type w} [AddCommGroup V] [Module k V]
    (ρ : ArcGroup.Action k H k V) {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (φ : R →ₐ[k] R') (g : Points k H R) (x : R ⊗[k] V) :
    φ.toLinearMap.rTensor V ((ρ.act R).comp (constantArc k H R) g x) =
      (ρ.act R').comp (constantArc k H R') (pointsMap k H φ g) (φ.toLinearMap.rTensor V x) := by
  refine (ρ.natural φ _ x).trans ?_
  exact congrArg (fun γ => ρ.act _ γ (φ.toLinearMap.rTensor V x)) (pointsMap_constantArc φ g)

/-- A representation of the arc group is a representation of the group, by the constant arcs. -/
def constantComodule {V : Type w} [AddCommGroup V] [Module k V] (ρ : ArcGroup.Action k H k V) :
    RightComodule k H V :=
  ofPoints (a := fun R _ _ => (ρ.act R).comp (constantArc k H R)) (rTensor_act_constantArc ρ)

/-- The points act on the comodule as constant arcs. -/
theorem act_constantComodule {V : Type w} [AddCommGroup V] [Module k V]
    (ρ : ArcGroup.Action k H k V) (R : Type u) [CommRing R] [Algebra k R] (g : Points k H R) :
    act (constantComodule ρ) R g = ρ.act R (constantArc k H R g) :=
  act_ofPoints (a := fun R _ _ => (ρ.act R).comp (constantArc k H R)) (rTensor_act_constantArc ρ) g

section Tangent

/-- The tangent vector `1 + ε ξ` of the group. -/
def tangentPoint (ξ : PointDerivation k H) : Points k H (DualNumber k) :=
  infinitesimalPoint DualNumber.eps DualNumber.eps_mul_eps (1 ⊗ₜ ξ)

/-- The values of a tangent vector. -/
theorem tangentPoint_apply (ξ : PointDerivation k H) (f : H) : (tangentPoint ξ).val.ofConv f =
    algebraMap k (DualNumber k) (counit f) +
      DualNumber.eps * algebraMap k (DualNumber k) (PointDerivation.toForm k H ξ f) := by
  have h := congrArg (fun φ : WithConv (H →ₗ[k] DualNumber k) => φ f)
    (pointForm_infinitesimalPoint (DualNumber.eps : DualNumber k) DualNumber.eps_mul_eps (1 ⊗ₜ ξ))
  refine h.trans ?_
  change algebraMap k (DualNumber k) (counit f) +
    DualNumber.eps * tensorForm k H (DualNumber k) (1 ⊗ₜ ξ) f = _
  rw [tensorForm_tmul, one_mul]

/-- The tangent vector `1 + ε ξ` as a constant arc. -/
theorem constantArc_tangentPoint_mem (ξ : PointDerivation k H) :
    constantArc k H (DualNumber k) (tangentPoint ξ) ∈ ArcGroup.tangent k H := by
  rw [MonoidHom.mem_ker, pointsMap_constantArc]
  have h : pointsMap k H (TrivSqZeroExt.fstHom k k k) (tangentPoint ξ) = 1 := by
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun f => ?_))
    change TrivSqZeroExt.fstHom k k k ((tangentPoint ξ).val.ofConv f) = counit f
    rw [tangentPoint_apply, TrivSqZeroExt.algebraMap_eq_inl]
    simp
  rw [h, map_one]

/-- On an object of the Kazhdan-Lusztig category the derivative of the action of the group through
constant arcs, for any Harish-Chandra pair. -/
theorem lieAction_constantComodule_eq_lie [CharZero k]
    {κ : LinearMap.BilinForm k (PointDerivation k H)} {hκ : κ.lieInvariant (PointDerivation k H)}
    {hs : κ.IsSymm} {P : ArcGroup.HarishChandraPair k H (PointDerivation k H) κ hκ hs}
    (M : ArcGroup.KazhdanLusztig.{u, u, w} k H (PointDerivation k H) κ hκ hs P)
    (ξ : PointDerivation k H) (m : M.carrier) : (constantComodule M.action).lieAction ξ m =
      P.lie ⟨_, constantArc_tangentPoint_mem ξ⟩ • m := by
  have h1 := M.lie_act ⟨_, constantArc_tangentPoint_mem ξ⟩ m
  have h2 := act_infinitesimalPoint (R := DualNumber k) (constantComodule M.action)
    DualNumber.eps DualNumber.eps_mul_eps (1 ⊗ₜ ξ) (1 ⊗ₜ m)
  have h3 := LinearMap.congr_fun (act_constantComodule M.action _ (tangentPoint ξ)) (1 ⊗ₜ m)
  have h4 := h2.symm.trans (h3.trans h1)
  rw [lieAct_tmul, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one, add_right_inj] at h4
  have h5 := congrArg (fun x => TensorProduct.lid k M.carrier
    ((TrivSqZeroExt.sndHom k k).rTensor M.carrier x)) h4
  simpa only [LinearMap.rTensor_tmul, TrivSqZeroExt.sndHom_apply, DualNumber.snd_eps,
    TensorProduct.lid_tmul, one_smul] using h5

variable [Algebra.FiniteType k H]

/-- The loop of the constant tangent vector `1 + ε ξ` is `ξ`. -/
theorem arcLoop_constantArc (ξ : PointDerivation k H) :
    arcLoop ⟨_, constantArc_tangentPoint_mem ξ⟩ = FormalLoopAlgebra.mode k ξ 0 := by
  have h : tangentForm ⟨_, constantArc_tangentPoint_mem ξ⟩ = formsEquiv k H k⟦X⟧ (1 ⊗ₜ ξ) := by
    refine Subtype.ext (LinearMap.ext fun f => ?_)
    change epsCoeff (constantSeries k _ ((tangentPoint ξ).val.ofConv f)) =
      tensorForm k H k⟦X⟧ (1 ⊗ₜ ξ) f
    ext n
    rw [tangentPoint_apply, tensorForm_tmul, one_mul, coeff_epsCoeff]
    change (PowerSeries.coeff n (PowerSeries.C (_ : DualNumber k)) : DualNumber k).snd =
      PowerSeries.coeff n (PowerSeries.C _)
    rw [PowerSeries.coeff_C, PowerSeries.coeff_C, TrivSqZeroExt.algebraMap_eq_inl]
    split_ifs <;> simp
  rw [arcLoop, h, LinearEquiv.symm_apply_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    map_one]
  rfl

/-- On an object of the Kazhdan-Lusztig category the Lie algebra acts through constant loops by the
derivative of the action of the group through constant arcs. -/
theorem lieAction_constantComodule [CharZero k] {κ : LinearMap.BilinForm k (PointDerivation k H)}
    {hG : IsInvariantForm k H κ} {hs : κ.IsSymm}
    (M : ArcGroup.KazhdanLusztig.{u, u, w} k H (PointDerivation k H) κ hG.lieInvariant hs
      (arcPair hG hs)) (ξ : PointDerivation k H) (m : M.carrier) :
    (constantComodule M.action).lieAction ξ m =
      loop k (PointDerivation k H) κ hG.lieInvariant hs (FormalLoopAlgebra.mode k ξ 0) • m :=
  (lieAction_constantComodule_eq_lie M ξ m).trans
    (congrArg (fun u => loop k _ κ hG.lieInvariant hs u • m) (arcLoop_constantArc ξ))

end Tangent

end ComplementaryLemmas.WeylModule
