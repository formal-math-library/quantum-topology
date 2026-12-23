/-
The derivative of the action of the arc group on a module over an affine Kac-Moody algebra.
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.ArcMap

/-!
# Tangent vectors of the arc group

A tangent vector `1 + ε ξ` of the arc group at the unit, `ξ ∈ g[[t]]`, acts on a module over the
affine algebra as `1 + ε ξ`.

## Main results

* `ComplementaryLemmas.WeylModule.isArcMap_tangent`: the action of a tangent vector.
-/

universe u v w w'

noncomputable section

open WithConv Coalgebra HopfAlgebra LieAlgebra
open scoped TensorProduct PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.WeylModule

open AdjointPoints ArcPair ComodulePoints FormalAffineKacMoody KacMoodyModules LoopAction
open LieModule.Cohomology AlgebraicGeometry Sugawara

section Tangent

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A power series over the dual numbers is the sum of its parts. -/
theorem eq_fst_add_eps (p : (DualNumber k)⟦X⟧) :
    p = PowerSeries.mapAlgHom (Algebra.ofId k (DualNumber k))
        (PowerSeries.mapAlgHom (TrivSqZeroExt.fstHom k k k) p) +
      PowerSeries.C DualNumber.eps *
        PowerSeries.mapAlgHom (Algebra.ofId k (DualNumber k)) (epsCoeff p) := by
  refine PowerSeries.ext fun n => ?_
  have h (x : DualNumber k) :
      x = Algebra.ofId k (DualNumber k) x.fst + DualNumber.eps * Algebra.ofId k _ x.snd := by
    refine TrivSqZeroExt.ext ?_ ?_ <;>
      simp [Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl]
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply,
    PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, PowerSeries.coeff_map,
    PowerSeries.coeff_map, coeff_epsCoeff]
  exact h _

/-- An element `u` of `𝔤[[t]]` acts on `R ⊗ V` by `u(0)`. -/
theorem lieAct_constant {V : Type*} [AddCommGroup V] [Module k V] (P : RightComodule k H V)
    (R : Type*) [CommRing R] [Algebra k R] (u : k⟦X⟧ ⊗[k] PointDerivation k H) (v : V) :
    lieAct P R (((atZero k R).comp (PowerSeries.mapAlgHom (Algebra.ofId k R))).toLinearMap.rTensor _
      u) (1 ⊗ₜ v) = 1 ⊗ₜ P.lieAction (FormalLoopAlgebra.evalZero k _
        ((arcMap k).toLinearMap.rTensor _ u)) v := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, TensorProduct.tmul_add]
  | tmul p x =>
    have h : FormalLoopAlgebra.evalZero k _ (arcMap k p ⊗ₜ[k] x) = PowerSeries.coeff 0 p • x := by
      rw [← arcSeries_self]
      change (arcSeries k k p).coeff 0 • x = _
      rw [coeff_arcSeries, if_neg (lt_irrefl 0), Int.natAbs_zero]
    rw [LinearMap.rTensor_tmul, lieAct_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, h, map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one, mul_one, AlgHom.comp_apply,
      atZero_apply]
    rfl

variable [Algebra.FiniteType k H]

/-- The element `ξ` of a tangent vector `1 + ε ξ` of the arc group. -/
def tangentTensor (γ : ArcGroup.tangent k H) : k⟦X⟧ ⊗[k] PointDerivation k H :=
  (formsEquiv k H k⟦X⟧).symm (tangentForm γ)

/-- The constant series `ε` has square zero. -/
theorem map_eps_mul_self {S : Type*} [CommRing S] [Algebra k S] (ψ : (DualNumber k)⟦X⟧ →ₐ[k] S) :
    ψ (PowerSeries.C DualNumber.eps) * ψ (PowerSeries.C DualNumber.eps) = 0 := by
  rw [← map_mul, ← map_mul, DualNumber.eps_mul_eps, map_zero, map_zero]

omit [Algebra.FiniteType k H] in
/-- The point `1 + e u` for two equal elements `e`. -/
theorem infinitesimalPoint_congr {S : Type*} [CommRing S] [Algebra k S] {e e' : S} (he : e * e = 0)
    (he' : e' * e' = 0) (h : e = e') (u : S ⊗[k] PointDerivation k H) :
    infinitesimalPoint e he u = infinitesimalPoint e' he' u := by
  subst h
  rfl

/-- The image of a tangent vector of the arc group is the point `1 + ε ξ`. -/
theorem pointsMap_tangent (γ : ArcGroup.tangent k H) {S : Type*} [CommRing S] [Algebra k S]
    (ψ : (DualNumber k)⟦X⟧ →ₐ[k] S) : pointsMap k H ψ γ.1 =
      infinitesimalPoint (ψ (PowerSeries.C DualNumber.eps)) (map_eps_mul_self ψ)
        ((ψ.comp (PowerSeries.mapAlgHom (Algebra.ofId k (DualNumber k)))).toLinearMap.rTensor _
          (tangentTensor γ)) := by
  refine Units.ext (ofConv_injective (AlgHom.ext fun f => ?_))
  have h1 : PowerSeries.mapAlgHom (TrivSqZeroExt.fstHom k k k) (γ.1.val.ofConv f) =
      algebraMap k k⟦X⟧ (counit f) :=
    LinearMap.congr_fun (congrArg ofConv (fst_tangent γ)) f
  change ψ (γ.1.val.ofConv f) = _
  rw [eq_fst_add_eps (γ.1.val.ofConv f), h1, map_add, map_mul, AlgHom.commutes, AlgHom.commutes,
    infinitesimalPoint, Points.val_ofAlgHom]
  have h2 : tensorForm k H S ((ψ.comp (PowerSeries.mapAlgHom
      (Algebra.ofId k (DualNumber k)))).toLinearMap.rTensor _ (tangentTensor γ)) f =
        ψ (PowerSeries.mapAlgHom (Algebra.ofId k (DualNumber k))
          (epsCoeff (γ.1.val.ofConv f))) := by
    rw [tensorForm_rTensor, tangentTensor, tensorForm_formsEquiv_symm]
    rfl
  rw [← h2]
  rfl

/-- The element `γ⁻¹ D(γ)` of a point `γ = 1 + e u` for a constant `e`. -/
theorem maurerCartan_infinitesimalPoint {S : Type*} [CommRing S] [Algebra k S]
    (D : Derivation k S S) {e : S} (he : e * e = 0) (hD : D e = 0)
    (u : S ⊗[k] PointDerivation k H) : maurerCartan D (infinitesimalPoint e he u) =
      e • (D : S →ₗ[k] S).rTensor _ u := by
  have h : toConv ((D : S →ₗ[k] S) ∘ₗ (pointForm k H S (infinitesimalPoint e he u)).ofConv) =
      e • toConv ((D : S →ₗ[k] S) ∘ₗ tensorForm k H S u) := by
    rw [pointForm_infinitesimalPoint]
    ext f
    change D (algebraMap k S (counit f) + e * tensorForm k H S u f) = e * D (tensorForm k H S u f)
    rw [map_add, D.map_algebraMap, D.leibniz, hD, smul_zero, add_zero, zero_add, smul_eq_mul]
  refine tensorForm_injective (toConv_injective ?_)
  rw [toConv_tensorForm_maurerCartan, h, pointForm_infinitesimalPoint_inv, map_smul, toConv_smul,
    tensorForm_rTensor, sub_mul, one_mul, smul_mul_smul_comm, he, zero_smul, sub_zero]

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The central term of a point `1 + r u` with `r² = 0`. -/
theorem residue_infinitesimalPoint (κ : LinearMap.BilinForm k (PointDerivation k H)) (r : R)
    (hr : algebraMap R (LaurentSeries R) r * algebraMap R (LaurentSeries R) r = 0)
    (u v : LaurentSeries R ⊗[k] PointDerivation k H) :
    residue κ (infinitesimalPoint (algebraMap R (LaurentSeries R) r) hr u) v =
      r * baseCocycle κ R u v := by
  rw [residue_apply, maurerCartan_infinitesimalPoint _ hr ((euler R).map_algebraMap r), map_smul,
    LinearMap.smul_apply, algebraMap_smul, HahnSeries.coeff_smul, smul_eq_mul]
  rfl

end Tangent

section TangentMap

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {κ : LinearMap.BilinForm k (PointDerivation k H)}
  {hκ : κ.lieInvariant (PointDerivation k H)} {hs : κ.IsSymm} {M : Type w} [AddCommGroup M]
  [Module k M] [Module (Enveloping k (PointDerivation k H) κ hκ hs) M]
  [IsScalarTower k (Enveloping k (PointDerivation k H) κ hκ hs) M]
  (hM : IsSmooth k (PointDerivation k H) κ hκ hs M)
  {V : Type v} [AddCommGroup V] [Module k V] {P : RightComodule k H V} {j : V →ₗ[k] M}
  (hj : ∀ u ∈ FormalLoopAlgebra.congruence k (PointDerivation k H) 0, ∀ v,
    loop k (PointDerivation k H) κ hκ hs u • j v =
      j (P.lieAction (FormalLoopAlgebra.evalZero k (PointDerivation k H) u) v))

omit [CharZero k] in
/-- The loop of a tangent vector `1 + ε ξ` of the arc group. -/
theorem arcLoopPoint_tangent (γ : ArcGroup.tangent k H)
    (h : algebraMap (DualNumber k) (LaurentSeries (DualNumber k)) DualNumber.eps *
      algebraMap (DualNumber k) (LaurentSeries (DualNumber k)) DualNumber.eps = 0) :
    arcLoopPoint γ.1 = infinitesimalPoint
      (algebraMap (DualNumber k) (LaurentSeries (DualNumber k)) DualNumber.eps) h
      (baseLoop (DualNumber k) (arcLoop γ)) := by
  have e1 : arcSeries k (DualNumber k) (PowerSeries.C DualNumber.eps) =
      algebraMap (DualNumber k) (LaurentSeries (DualNumber k)) DualNumber.eps := by
    rw [HahnSeries.algebraMap_apply]
    exact HahnSeries.ofPowerSeries_C _
  have e2 : ((arcSeries k (DualNumber k)).comp (PowerSeries.mapAlgHom
      (Algebra.ofId k (DualNumber k)))).toLinearMap.rTensor _ (tangentTensor γ) =
        baseLoop (DualNumber k) (arcLoop γ) := by
    rw [← seriesMap_arcSeries, arcSeries_self, baseLoop, arcLoop, ← LinearMap.rTensor_comp_apply]
    rfl
  have e3 := pointsMap_tangent γ (arcSeries k (DualNumber k))
  rw [e2] at e3
  exact e3.trans (infinitesimalPoint_congr _ _ e1 _)

/-- The action of loops twisted by a tangent vector `1 + ε ξ` of the arc group. -/
theorem twisted_tangent (γ : ArcGroup.tangent k H) (u : formalLoopAlgebra k (PointDerivation k H))
    (w : DualNumber k ⊗[k] M) :
    twisted hM (arcLoopPoint γ.1) (baseLoop (DualNumber k) u) w =
      loopAction (DualNumber k) hM (baseLoop (DualNumber k) u) w +
        (DualNumber.eps : DualNumber k) •
          (loopAction (DualNumber k) hM (baseLoop (DualNumber k) ⁅arcLoop γ, u⁆) w +
            TrivialLieModule.equiv k _ k (cocycleMap k _ κ hκ hs (arcLoop γ) u) • w) := by
  have h : algebraMap (DualNumber k) (LaurentSeries (DualNumber k)) DualNumber.eps *
      algebraMap (DualNumber k) (LaurentSeries (DualNumber k)) DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  rw [arcLoopPoint_tangent γ h, twisted_apply, adjointPoints_infinitesimalPoint,
    residue_infinitesimalPoint, algebraMap_smul, map_add, map_smul, ← baseLoop_lie,
    baseCocycle_baseLoop _ κ hκ hs, smul_add, LinearMap.add_apply, LinearMap.smul_apply, add_assoc,
    mul_smul, algebraMap_smul]

/-- The map `m ↦ m + ε (u m)` for a loop `u`. -/
def tangentMap (u : formalLoopAlgebra k (PointDerivation k H)) : M →ₗ[k] DualNumber k ⊗[k] M :=
  TensorProduct.mk k (DualNumber k) M 1 + TensorProduct.mk k (DualNumber k) M DualNumber.eps ∘ₗ
    DistribSMul.toLinearMap k M (loop k (PointDerivation k H) κ hκ hs u)

omit [Algebra.FiniteType k H] in
/-- The value of the map. -/
theorem tangentMap_apply (u : formalLoopAlgebra k (PointDerivation k H)) (m : M) :
    tangentMap (κ := κ) (hκ := hκ) (hs := hs) u m =
      1 ⊗ₜ m + DualNumber.eps ⊗ₜ (loop k (PointDerivation k H) κ hκ hs u • m) :=
  rfl

include hj in
/-- A tangent vector `1 + ε ξ` of the arc group acts as `1 + ε ξ`. -/
theorem isArcMap_tangent (γ : ArcGroup.tangent k H) :
    IsArcMap κ hκ hs hM P j γ.1 (tangentMap (κ := κ) (hκ := hκ) (hs := hs) (arcLoop γ)) where
  map_loop u m := by
    have h := congrArg (· • m) (loop_mul_loop_sub κ hκ hs (arcLoop γ) u)
    simp only [sub_smul, mul_smul, add_smul, algebraMap_smul] at h
    have he (x : M) : (DualNumber.eps : DualNumber k) • (DualNumber.eps : DualNumber k) ⊗ₜ[k] x =
        0 := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, DualNumber.eps_mul_eps, TensorProduct.zero_tmul]
    have h1 (x : M) : (DualNumber.eps : DualNumber k) • (1 : DualNumber k) ⊗ₜ[k] x =
        DualNumber.eps ⊗ₜ x := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hl (v : formalLoopAlgebra k (PointDerivation k H)) (r : DualNumber k) (x : M) :
        loopAction (DualNumber k) hM (baseLoop (DualNumber k) v) (r ⊗ₜ x) =
          r ⊗ₜ (loop k _ κ hκ hs v • x) := loopAction_map _ hM v r x
    rw [twisted_tangent, tangentMap_apply, tangentMap_apply, eq_add_of_sub_eq h]
    simp only [map_add, hl, smul_add, h1, he, add_zero, smul_comm (DualNumber.eps : DualNumber k),
      smul_zero, TensorProduct.tmul_add, TensorProduct.tmul_smul]
    abel
  map_coe v := by
    have hc : arcLoop γ ∈ FormalLoopAlgebra.congruence k (PointDerivation k H) 0 := by
      rw [← range_arcMap]
      exact ⟨_, rfl⟩
    have h0 : atZero k (DualNumber k) (PowerSeries.C DualNumber.eps) = DualNumber.eps := by
      rw [atZero_apply, PowerSeries.coeff_zero_C]
    rw [tangentMap_apply, hj _ hc, pointsMap_tangent, infinitesimalPoint_congr _
      DualNumber.eps_mul_eps h0, act_infinitesimalPoint, lieAct_constant,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, map_add]
    rfl

end TangentMap

end ComplementaryLemmas.WeylModule
