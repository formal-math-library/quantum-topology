import Canon.DrinfeldCategory.Tensor
import Canon.DrinfeldCategory.Basic.Sanity
import Canon.Lemmas.FormalHom.Intertwiner
import Canon.Lemmas.FormalHom.SeriesCompletedTensor
import Canon.Lemmas.FormalHom.TensorInjective
import Canon.Lemmas.Hadic.TensorSquareBijective
import Canon.Lemmas.Lie.Hopf.Antipode
import Canon.Lemmas.PiTensorProduct.LiftCommute
import Mathlib.Algebra.Lie.TensorProduct

/-!
# Tests for the tensor product of topologically free modules of a Lie algebra

The tests check the action on the tensor product against the Leibniz rule
`x (u ⊗ w) = x u ⊗ w + u ⊗ x w`: on the coefficients of the action, on the tensor product of two
modules of the Lie algebra, where it gives the tensor product of modules of a Lie algebra, and on
the invariant tensor of the tensor square of the standard module of two by two matrices of trace
zero.  They show that the series over `U(g) ⊗ U(g)` act on the tensor product by
`(a ⊗ b) · (v ⊗ w) = (a · v) ⊗ (b · w)` and that every series `a` over the enveloping algebra
acts through its coproduct: by `∑ i, (a₁ i · v) ⊗ (a₂ i · w)` on a tensor of formal vectors when
the coproduct of `a` is `∑ i, a₁ i ⊗ a₂ i`, for instance by four terms for a product `x y` of two
elements of the Lie algebra; and that the tensor product is the tensor product of topologically
free modules over the algebra `U(g)[[h]]` for a coproduct that makes the elements of `g`
primitive, and that there is such a coproduct.  They also show that the tensors of basis vectors
are a topological basis, that the tensor product of two morphisms that are injective on formal
vectors is injective on formal vectors, that a formal vector `z` of a tensor product is invariant
exactly when `(S(a) ⊗ 1) · z = (1 ⊗ a) · z` for every `a` in the enveloping algebra, with `S` the
antipode, that a linear map `F` from the tensor product to `k[[ℏ]]` is a morphism to the trivial
module exactly when `F ((a ⊗ 1) · z) = F ((1 ⊗ S(a)) · z)` for every such `a` and every `z`, that
such a morphism paired with an invariant formal vector of the first factor is a morphism from the
second factor to the trivial module, that the contraction of one factor of an invariant formal
vector by a morphism to the trivial module is invariant, and that the exchange of the factors,
the reassociation and the unit identifications commute with the actions.
-/

namespace TopologicallyFreeLieModule

universe u

open CategoryTheory Finset
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

section Tensor

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The Leibniz rule: on a tensor `u ⊗ w`, every coefficient of the action of `x` on the tensor
product is the sum of the coefficient of the action on `u` and of the action on `w`. -/
theorem coeff_tensorObj_ρ_tmul (X Y : TopologicallyFreeLieModule k g) (x : g) (n : ℕ)
    (u : X.V) (w : Y.V) :
    PowerSeries.coeff n ((tensorObj X Y).ρ x) (u ⊗ₜ[k] w) =
      PowerSeries.coeff n (X.ρ x) u ⊗ₜ[k] w + u ⊗ₜ[k] PowerSeries.coeff n (Y.ρ x) w := by
  have h := congrArg (fun a : PowerSeries (Module.End k (X.V ⊗[k] Y.V)) =>
    PowerSeries.coeff n a (u ⊗ₜ[k] w)) (tensorObj_ρ_apply X Y x)
  refine h.trans ?_
  simp [FormalHom.coeff_mapAlgHom_rTensor, FormalHom.coeff_mapAlgHom_lTensor]

/-- When `x` acts on `V[[ℏ]]` and on `W[[ℏ]]` by the constant series of endomorphisms `a` and
`b`, it acts on the tensor product by the constant series of `a ⊗ 1 + 1 ⊗ b`. -/
theorem tensorObj_ρ_eq_C (X Y : TopologicallyFreeLieModule k g) (x : g) (a : Module.End k X.V)
    (b : Module.End k Y.V) (hX : X.ρ x = PowerSeries.C a) (hY : Y.ρ x = PowerSeries.C b) :
    (tensorObj X Y).ρ x = PowerSeries.C (a.rTensor Y.V + b.lTensor X.V) := by
  refine (tensorObj_ρ_apply X Y x).trans ?_
  rw [hX, hY, PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply, PowerSeries.map_C,
    PowerSeries.map_C, map_add]
  rfl

/-- The tensor product is the only topologically free module with coefficients in `V ⊗ W` on
which the Lie algebra acts by the Leibniz rule: the action of the series over the enveloping
algebra is determined by the action of the Lie algebra. -/
theorem tensorObj_eq_ofFormalAction (X Y : TopologicallyFreeLieModule k g)
    (ρ' : g →ₗ⁅k⁆ PowerSeries (Module.End k (X.V ⊗[k] Y.V)))
    (h : ∀ x, ρ' x = PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V) (X.ρ x) +
      PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V) (Y.ρ x)) :
    tensorObj X Y = ofFormalAction (X.V ⊗[k] Y.V) ρ' := by
  have hρ : (tensorObj X Y).ρ = ρ' :=
    LieHom.ext fun x => (tensorObj_ρ_apply X Y x).trans (h x).symm
  exact (ofFormalAction_ρ (tensorObj X Y)).symm.trans
    (congrArg (fun r : g →ₗ⁅k⁆ PowerSeries (Module.End k (X.V ⊗[k] Y.V)) =>
      ofFormalAction (X.V ⊗[k] Y.V) r) hρ)

/-- On the tensor product, a series `∑ uₙ ℏⁿ` over the enveloping algebra acts by the
endomorphism of the series `∑ ℏⁿ ρ(uₙ)`, where `ρ` is the extension to the enveloping algebra
of the action `x ↦ ρ_V(x) ⊗ 1 + 1 ⊗ ρ_W(x)` of the Lie algebra. -/
theorem actionHom_tensorObj (X Y : TopologicallyFreeLieModule k g)
    (p : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    (tensorObj X Y).actionHom p = FormalHom.Series.endEquiv (PowerSeries.extend
      (UniversalEnvelopingAlgebra.lift k (tensorObj X Y).ρ).toRingHom p) :=
  (tensorObj X Y).actionHom_eq p

/-- The extension to the enveloping algebra of the action of the Lie algebra on the tensor
product is the coproduct followed by the action of `U(g) ⊗ U(g)` in which the first factor acts
on `V` and the second on `W`. -/
theorem lift_tensorObj_ρ (X Y : TopologicallyFreeLieModule k g) :
    UniversalEnvelopingAlgebra.lift k (tensorObj X Y).ρ =
      (act₂ X Y).comp (UniversalEnvelopingAlgebra.comul k g) :=
  ((UniversalEnvelopingAlgebra.lift_unique k (tensorObj X Y).ρ
    ((act₂ X Y).comp (UniversalEnvelopingAlgebra.comul k g))).1 (funext fun x => by
      change act₂ X Y (UniversalEnvelopingAlgebra.comul k g (UniversalEnvelopingAlgebra.ι k x)) = _
      rw [UniversalEnvelopingAlgebra.comul, UniversalEnvelopingAlgebra.lift_ι_apply,
        LieHom.congr_fun (tensorObj_ρ X Y) x]
      rfl)).symm

/-- The action through the comultiplication: a series `a` over the enveloping algebra acts on
the tensor product by the action of `Δ(a)`, the series of the coproducts of the coefficients of
`a`, for the action of `(U(g) ⊗ U(g))[[ℏ]]` on `(V ⊗ W)[[ℏ]]` in which the first factor acts on
`V` and the second on `W`. -/
theorem actionHom_tensorObj_comul (X Y : TopologicallyFreeLieModule k g)
    (a : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    (tensorObj X Y).actionHom a = FormalHom.Series.endEquiv
      (PowerSeries.extend (act₂ X Y).toRingHom
        (PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom a)) := by
  rw [actionHom_eq, PowerSeries.extend_map, lift_tensorObj_ρ]
  rfl

/-- A series over the enveloping algebra placed in the first factor of `(U(g) ⊗ U(g))[[ℏ]]`
acts on `(V ⊗ W)[[ℏ]]` by its action on `V[[ℏ]]`. -/
theorem extend_act₂_map_single_zero (X Y : TopologicallyFreeLieModule k g)
    (p : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    PowerSeries.extend (act₂ X Y).toRingHom
        (PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0).toRingHom p) =
      PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V)
        (FormalHom.Series.endEquiv.symm (X.actionHom p)) := by
  rw [actionHom_eq, RingEquiv.symm_apply_apply, PowerSeries.extend_map]
  change _ = PowerSeries.map (Module.End.rTensorAlgHom k X.V Y.V).toRingHom _
  rw [PowerSeries.map_extend]
  refine congrArg (fun θ : UniversalEnvelopingAlgebra k g →+*
    PowerSeries (Module.End k (X.V ⊗[k] Y.V)) => PowerSeries.extend θ p) ?_
  refine RingHom.ext fun u => ?_
  change act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
    (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 u) = _
  rw [act₂, PiTensorProduct.liftCommute_single]
  rfl

/-- A series over the enveloping algebra placed in the second factor of `(U(g) ⊗ U(g))[[ℏ]]`
acts on `(V ⊗ W)[[ℏ]]` by its action on `W[[ℏ]]`. -/
theorem extend_act₂_map_single_one (X Y : TopologicallyFreeLieModule k g)
    (p : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    PowerSeries.extend (act₂ X Y).toRingHom
        (PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1).toRingHom p) =
      PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V)
        (FormalHom.Series.endEquiv.symm (Y.actionHom p)) := by
  rw [actionHom_eq, RingEquiv.symm_apply_apply, PowerSeries.extend_map]
  change _ = PowerSeries.map (Module.End.lTensorAlgHom k Y.V X.V).toRingHom _
  rw [PowerSeries.map_extend]
  refine congrArg (fun θ : UniversalEnvelopingAlgebra k g →+*
    PowerSeries (Module.End k (X.V ⊗[k] Y.V)) => PowerSeries.extend θ p) ?_
  refine RingHom.ext fun u => ?_
  change act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
    (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 u) = _
  rw [act₂, PiTensorProduct.liftCommute_single]
  rfl

/-- The two structures of the source on the tensor product `(V ⊗ W)[[ℏ]]`.  The series over
`U(g) ⊗ U(g)` act on it, the product `a ⊗ b` of a series `a` placed in the first factor and a
series `b` placed in the second factor by `(a ⊗ b) · (v ⊗ w) = (a · v) ⊗ (b · w)` on the tensor
of two formal vectors; and a series `a` over `U(g)` acts on the tensor product as its coproduct
`Δ(a)` does. -/
theorem act₂_tmul_and_actionHom_tensorObj_eq_comul (X Y : TopologicallyFreeLieModule k g) :
    (∀ (a b : PowerSeries (UniversalEnvelopingAlgebra k g)) (v : FormalHom.Series X.V)
        (w : FormalHom.Series Y.V),
      FormalHom.Series.endEquiv (PowerSeries.extend (act₂ X Y).toRingHom
          (PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
              (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0).toRingHom a *
            PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
              (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1).toRingHom b))
          (FormalHom.Series.tmul k v w) =
        FormalHom.Series.tmul k (X.actionHom a v) (Y.actionHom b w)) ∧
      ∀ a : PowerSeries (UniversalEnvelopingAlgebra k g),
        (tensorObj X Y).actionHom a = FormalHom.Series.endEquiv
          (PowerSeries.extend (act₂ X Y).toRingHom
            (PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom a)) := by
  refine ⟨fun a b v w => ?_, actionHom_tensorObj_comul X Y⟩
  rw [map_mul, extend_act₂_map_single_zero, extend_act₂_map_single_one]
  refine (FormalHom.Series.endEquiv_rTensor_mul_lTensor_tmul _ _ v w).trans ?_
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- The action of the source: when the coproduct of a series `a` over the enveloping algebra
is `∑ i, a₁ i ⊗ a₂ i`, a finite sum of products of a series placed in the first factor and a
series placed in the second factor of `(U(g) ⊗ U(g))[[ℏ]]`, then `a` acts on the tensor
`v ⊗ w` of two formal vectors by `∑ i, (a₁ i · v) ⊗ (a₂ i · w)`. -/
theorem actionHom_tensorObj_tmul_of_comul_eq_sum {ι : Type*} (s : Finset ι)
    (X Y : TopologicallyFreeLieModule k g) (a : PowerSeries (UniversalEnvelopingAlgebra k g))
    (a₁ a₂ : ι → PowerSeries (UniversalEnvelopingAlgebra k g))
    (ha : PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom a =
      ∑ i ∈ s, PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0).toRingHom (a₁ i) *
        PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1).toRingHom (a₂ i))
    (v : FormalHom.Series X.V) (w : FormalHom.Series Y.V) :
    (tensorObj X Y).actionHom a (FormalHom.Series.tmul k v w) =
      ∑ i ∈ s, FormalHom.Series.tmul k (X.actionHom (a₁ i) v) (Y.actionHom (a₂ i) w) := by
  have h := congrArg (fun F : Module.End (PowerSeries k) (FormalHom.Series (X.V ⊗[k] Y.V)) =>
    F (FormalHom.Series.tmul k v w)) (actionHom_tensorObj_comul X Y a)
  refine h.trans ?_
  rw [ha, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, extend_act₂_map_single_zero, extend_act₂_map_single_one]
  refine (FormalHom.Series.endEquiv_rTensor_mul_lTensor_tmul _ _ v w).trans ?_
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- The Leibniz rule on formal vectors: an element `x` of the Lie algebra acts on the tensor
`v ⊗ w` of two formal vectors by `x · v ⊗ w + v ⊗ x · w`. -/
theorem actionHom_tensorObj_C_ι_tmul (X Y : TopologicallyFreeLieModule k g) (x : g)
    (v : FormalHom.Series X.V) (w : FormalHom.Series Y.V) :
    (tensorObj X Y).actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))
        (FormalHom.Series.tmul k v w) =
      FormalHom.Series.tmul k
          (X.actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) v) w +
        FormalHom.Series.tmul k v
          (Y.actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) w) := by
  have h1 : (tensorObj X Y).actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) =
      FormalHom.Series.endEquiv (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V)
          (X.ρ x) + PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V) (Y.ρ x)) :=
    ((tensorObj X Y).actionHom_C_ι_eq_toEnd x).trans
      ((RingEquiv.apply_symm_apply FormalHom.Series.endEquiv _).symm.trans
        (congrArg FormalHom.Series.endEquiv (tensorObj_ρ_apply X Y x)))
  have h := congrArg (fun F : Module.End (PowerSeries k) (FormalHom.Series (X.V ⊗[k] Y.V)) =>
    F (FormalHom.Series.tmul k v w)) h1
  refine h.trans ?_
  rw [map_add, LinearMap.add_apply, FormalHom.Series.endEquiv_rTensor_tmul,
    FormalHom.Series.endEquiv_lTensor_tmul, ρ_apply, ρ_apply, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply, actionHom_C_ι_eq_toEnd, actionHom_C_ι_eq_toEnd]

/-- The action of a product: the product `x y` of two elements of the Lie algebra, whose
coproduct is `x y ⊗ 1 + x ⊗ y + y ⊗ x + 1 ⊗ x y`, acts on the tensor `v ⊗ w` of two formal
vectors by `x y · v ⊗ w + x · v ⊗ y · w + y · v ⊗ x · w + v ⊗ x y · w`. -/
theorem actionHom_tensorObj_C_ι_mul_ι_tmul (X Y : TopologicallyFreeLieModule k g) (x y : g)
    (v : FormalHom.Series X.V) (w : FormalHom.Series Y.V) :
    (tensorObj X Y).actionHom (PowerSeries.C
        (UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y))
        (FormalHom.Series.tmul k v w) =
      FormalHom.Series.tmul k (X.actionHom (PowerSeries.C
          (UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y)) v) w +
        FormalHom.Series.tmul k
          (X.actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) v)
          (Y.actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k y)) w) +
        FormalHom.Series.tmul k
          (X.actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k y)) v)
          (Y.actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) w) +
        FormalHom.Series.tmul k v (Y.actionHom (PowerSeries.C
          (UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y)) w) := by
  have hx := actionHom_tensorObj_C_ι_tmul X Y x
  have hy := actionHom_tensorObj_C_ι_tmul X Y y v w
  have hm : (tensorObj X Y).actionHom (PowerSeries.C
      (UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y)) =
      (tensorObj X Y).actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) *
        (tensorObj X Y).actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k y)) := by
    rw [map_mul, map_mul]
  have h := congrArg (fun F : Module.End (PowerSeries k) (FormalHom.Series (X.V ⊗[k] Y.V)) =>
    F (FormalHom.Series.tmul k v w)) hm
  refine h.trans ?_
  refine (congrArg (fun z : FormalHom.Series (X.V ⊗[k] Y.V) =>
    (tensorObj X Y).actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) z) hy).trans ?_
  refine (map_add ((tensorObj X Y).actionHom
    (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))) _ _).trans ?_
  refine (congrArg₂ (· + ·) (hx _ w) (hx v _)).trans ?_
  rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  abel

/-- The tensors `bᵢ ⊗ b'ⱼ` of the vectors of bases of `V` and of `W` are a topological basis
of the tensor product `(V ⊗ W)[[ℏ]]` over the power series ring: the tensor product of two
topologically free modules is topologically free, on the tensors of the basis elements. -/
theorem isTopologicalBasis_tensorObj {ι κ : Type*} (X Y : TopologicallyFreeLieModule k g)
    (b : Module.Basis ι k X.V) (b' : Module.Basis κ k Y.V) :
    Hadic.IsTopologicalBasis k fun p : ι × κ =>
      (FormalHom.Series.mk (Pi.single 0 (b p.1 ⊗ₜ[k] b' p.2)) :
        FormalHom.Series (tensorObj X Y).V) := by
  have h := isTopologicalBasis_series (tensorObj X Y) (b.tensorProduct b')
  have e : (fun p : ι × κ => (FormalHom.Series.mk (Pi.single 0 ((b.tensorProduct b') p)) :
      FormalHom.Series (tensorObj X Y).V)) =
      fun p => FormalHom.Series.mk (Pi.single 0 (b p.1 ⊗ₜ[k] b' p.2)) :=
    funext fun p => congrArg (fun t : X.V ⊗[k] Y.V =>
      (FormalHom.Series.mk (Pi.single 0 t) : FormalHom.Series (tensorObj X Y).V))
        (Module.Basis.tensorProduct_apply' b b' p)
  exact (congrArg (Hadic.IsTopologicalBasis k) e).mp h

/-- The tensor product is symmetric: the exchange of the two factors commutes with the
actions. -/
theorem isEquivariant_comm_tensorObj (X Y : TopologicallyFreeLieModule k g) :
    IsEquivariant (tensorObj X Y) (tensorObj Y X)
      (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap) := fun x => by
  rw [tensorObj_ρ_apply, tensorObj_ρ_apply]
  exact FormalHom.comm_intertwines (X.ρ x) (Y.ρ x)

/-- The tensor product is associative: the reassociation commutes with the actions. -/
theorem isEquivariant_assoc_tensorObj (X Y Z : TopologicallyFreeLieModule k g) :
    IsEquivariant (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
      (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) := fun x => by
  rw [tensorObj_ρ_apply, tensorObj_ρ_apply, tensorObj_ρ_apply, tensorObj_ρ_apply]
  exact FormalHom.assoc_intertwines (X.ρ x) (Y.ρ x) (Z.ρ x)

/-- The module `k[[ℏ]]` with the zero action is a left unit of the tensor product: the
identification of `k ⊗ V` with `V` commutes with the actions. -/
theorem isEquivariant_lid_tensorObj (X : TopologicallyFreeLieModule k g) :
    IsEquivariant (tensorObj (trivial k g k) X) X
      (FormalHom.const (TensorProduct.lid k X.V).toLinearMap) := fun x => by
  rw [tensorObj_ρ_apply, trivial_ρ]
  exact FormalHom.lid_intertwines (X.ρ x)

/-- The module `k[[ℏ]]` with the zero action is a right unit of the tensor product. -/
theorem isEquivariant_rid_tensorObj (X : TopologicallyFreeLieModule k g) :
    IsEquivariant (tensorObj X (trivial k g k)) X
      (FormalHom.const (TensorProduct.rid k X.V).toLinearMap) := fun x => by
  rw [tensorObj_ρ_apply, trivial_ρ]
  exact FormalHom.rid_intertwines (X.ρ x)

/-- The tensor product of morphisms: for a morphism `f` from `V[[ℏ]]` to `V'[[ℏ]]`, the series
`f ⊗ id` is a morphism of the tensor products with `W[[ℏ]]`. -/
theorem isEquivariant_rTensor_tensorObj {X X' : TopologicallyFreeLieModule k g}
    (Y : TopologicallyFreeLieModule k g) (f : X ⟶ X') :
    IsEquivariant (tensorObj X Y) (tensorObj X' Y) (FormalHom.rTensor Y.V f.1) := fun x => by
  rw [tensorObj_ρ_apply, tensorObj_ρ_apply]
  exact FormalHom.rTensor_intertwines (Y.ρ x) (f.2 x)

/-- For a morphism `f` from `W[[ℏ]]` to `W'[[ℏ]]`, the series `id ⊗ f` is a morphism of the
tensor products with `V[[ℏ]]`. -/
theorem isEquivariant_lTensor_tensorObj (X : TopologicallyFreeLieModule k g)
    {Y Y' : TopologicallyFreeLieModule k g} (f : Y ⟶ Y') :
    IsEquivariant (tensorObj X Y) (tensorObj X Y') (FormalHom.lTensor X.V f.1) := fun x => by
  rw [tensorObj_ρ_apply, tensorObj_ρ_apply]
  exact FormalHom.lTensor_intertwines (X.ρ x) (f.2 x)

end Tensor

section LieModules

variable (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g]
variable (M N : Type u) [AddCommGroup M] [Module k M] [Module.Free k M] [LieRingModule g M]
  [LieModule k g M] [AddCommGroup N] [Module k N] [Module.Free k N] [LieRingModule g N]
  [LieModule k g N]

omit [Module.Free k M] [Module.Free k N] in
theorem toEnd_tensor (x : g) :
    LieModule.toEnd k g (M ⊗[k] N) x =
      (LieModule.toEnd k g M x).rTensor N + (LieModule.toEnd k g N x).lTensor M := by
  apply TensorProduct.ext'
  intro m n
  simp [TensorProduct.LieModule.lie_tmul_right]

omit [Module.Free k M] [Module.Free k N] [LieRingModule g M] [LieModule k g M] [LieRingModule g N]
  [LieModule k g N] in
theorem map_rTensor_C_add_map_lTensor_C (a : Module.End k M) (b : Module.End k N) :
    PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k M N) (PowerSeries.C a) +
        PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k N M) (PowerSeries.C b) =
      PowerSeries.C (a.rTensor N + b.lTensor M) := by
  rw [PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply, PowerSeries.map_C,
    PowerSeries.map_C, map_add]
  rfl

omit [LieRingModule g M] [LieModule k g M] in
/-- Two objects on the same module whose actions agree are equal. -/
theorem ofFormalAction_congr (ρ ρ' : g →ₗ⁅k⁆ PowerSeries (Module.End k M))
    (h : ∀ x, ρ x = ρ' x) : ofFormalAction M ρ = ofFormalAction M ρ' := by
  rw [LieHom.ext h]

/-- On the tensor product of the topologically free modules made from two modules `M`, `N` of
the Lie algebra, an element acts by the constant series of its action on the module `M ⊗ N` of
the Lie algebra. -/
theorem tensorObj_ofLieModule_ρ (x : g) :
    (tensorObj (ofLieModule k g M) (ofLieModule k g N)).ρ x =
      PowerSeries.C (LieModule.toEnd k g (M ⊗[k] N) x) := by
  refine (tensorObj_ρ_apply (ofLieModule k g M) (ofLieModule k g N) x).trans ?_
  rw [ofLieModule_ρ, ofLieModule_ρ]
  refine (map_rTensor_C_add_map_lTensor_C k M N (LieModule.toEnd k g M x)
    (LieModule.toEnd k g N x)).trans ?_
  rw [← toEnd_tensor]

/-- The tensor product of the topologically free modules made from two modules `M`, `N` of the
Lie algebra is the one made from the tensor product `M ⊗ N`, with the module structure of the
tensor product of modules of a Lie algebra. -/
theorem tensorObj_ofLieModule :
    tensorObj (ofLieModule k g M) (ofLieModule k g N) = ofLieModule k g (M ⊗[k] N) :=
  ofFormalAction_congr k g (M ⊗[k] N) _ _ fun x =>
    (LieHom.congr_fun (tensorObj_ρ (ofLieModule k g M) (ofLieModule k g N)) x).symm.trans
      (tensorObj_ofLieModule_ρ k g M N x)

/-- On `(M ⊗ N)[[ℏ]]` an element of the Lie algebra acts coefficient by coefficient, by the
Leibniz rule `x (m ⊗ n) = x m ⊗ n + m ⊗ x n`. -/
theorem tensorObj_ofLieModule_action (x : g) (v : ℕ → M ⊗[k] N) (n : ℕ) :
    (tensorObj (ofLieModule k g M) (ofLieModule k g N)).action x v n = ⁅x, v n⁆ :=
  (congrArg (fun a : PowerSeries (Module.End k (M ⊗[k] N)) =>
    FormalHom.applySeries (FormalHom.ofSeries a) v n)
      ((tensorObj_ofLieModule_ρ k g M N x).trans (ofLieModule_ρ k g (M ⊗[k] N) x).symm)).trans
        (ofLieModule_action k g (M ⊗[k] N) x v n)

/-- On the constant series of a tensor `t` the action of `x` is the constant series of
`x t`. -/
theorem tensorObj_ofLieModule_action_single (x : g) (t : M ⊗[k] N) :
    (tensorObj (ofLieModule k g M) (ofLieModule k g N)).action x (Pi.single 0 t) =
      (Pi.single 0 ⁅x, t⁆ : ℕ → M ⊗[k] N) := by
  funext j
  refine (tensorObj_ofLieModule_action k g M N x (Pi.single 0 t) j).trans ?_
  rcases j with _ | j
  · rfl
  · change ⁅x, (0 : M ⊗[k] N)⁆ = 0
    exact lie_zero x

omit [Module.Free k M] [Module.Free k N] in
theorem lie_tmul_sub_tmul (x : g) (m m' : M) (n n' : N) :
    ⁅x, m ⊗ₜ[k] n - m' ⊗ₜ[k] n'⁆ =
      (⁅x, m⁆ ⊗ₜ[k] n + m ⊗ₜ[k] ⁅x, n⁆) - (⁅x, m'⁆ ⊗ₜ[k] n' + m' ⊗ₜ[k] ⁅x, n'⁆) := by
  rw [lie_sub, TensorProduct.LieModule.lie_tmul_right, TensorProduct.LieModule.lie_tmul_right]

end LieModules

section Standard

/-- In the tensor square of the standard module of the Lie algebra of two by two rational
matrices of trace zero, the tensor `e₀ ⊗ e₁ - e₁ ⊗ e₀` is invariant: every element of the Lie
algebra acts on it by zero. -/
theorem tensorObj_standard_action_wedge (x : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) :
    (tensorObj standard standard).action x
      (Pi.single 0 ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ) -
        (Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ))) = 0 := by
  refine (tensorObj_ofLieModule_action_single ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)
    (Fin 2 → ℚ) (Fin 2 → ℚ) x _).trans ?_
  have htr : (x : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = -(x : Matrix (Fin 2) (Fin 2) ℚ) 0 0 := by
    have h1 : Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℚ) = 0 := x.2
    rw [Matrix.trace, Fin.sum_univ_two] at h1
    simp only [Matrix.diag_apply] at h1
    linarith
  have e0 : ⁅x, (Pi.single 0 1 : Fin 2 → ℚ)⁆ =
      (x : Matrix (Fin 2) (Fin 2) ℚ) 0 0 • (Pi.single 0 1 : Fin 2 → ℚ) +
        (x : Matrix (Fin 2) (Fin 2) ℚ) 1 0 • (Pi.single 1 1 : Fin 2 → ℚ) := by
    change (x : Matrix (Fin 2) (Fin 2) ℚ).mulVec (Pi.single 0 1) = _
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : ⁅x, (Pi.single 1 1 : Fin 2 → ℚ)⁆ =
      (x : Matrix (Fin 2) (Fin 2) ℚ) 0 1 • (Pi.single 0 1 : Fin 2 → ℚ) +
        (x : Matrix (Fin 2) (Fin 2) ℚ) 1 1 • (Pi.single 1 1 : Fin 2 → ℚ) := by
    change (x : Matrix (Fin 2) (Fin 2) ℚ).mulVec (Pi.single 1 1) = _
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h := lie_tmul_sub_tmul ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (Fin 2 → ℚ) (Fin 2 → ℚ) x
    (Pi.single 0 1) (Pi.single 1 1) (Pi.single 1 1) (Pi.single 0 1)
  rw [e0, e1, htr] at h
  have h0 : ((x : Matrix (Fin 2) (Fin 2) ℚ) 0 0 • (Pi.single 0 1 : Fin 2 → ℚ) +
        (x : Matrix (Fin 2) (Fin 2) ℚ) 1 0 • (Pi.single 1 1 : Fin 2 → ℚ)) ⊗ₜ[ℚ]
          (Pi.single 1 1 : Fin 2 → ℚ) +
      (Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] ((x : Matrix (Fin 2) (Fin 2) ℚ) 0 1 •
        (Pi.single 0 1 : Fin 2 → ℚ) + -(x : Matrix (Fin 2) (Fin 2) ℚ) 0 0 •
          (Pi.single 1 1 : Fin 2 → ℚ)) -
      (((x : Matrix (Fin 2) (Fin 2) ℚ) 0 1 • (Pi.single 0 1 : Fin 2 → ℚ) +
        -(x : Matrix (Fin 2) (Fin 2) ℚ) 0 0 • (Pi.single 1 1 : Fin 2 → ℚ)) ⊗ₜ[ℚ]
          (Pi.single 0 1 : Fin 2 → ℚ) +
      (Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] ((x : Matrix (Fin 2) (Fin 2) ℚ) 0 0 •
        (Pi.single 0 1 : Fin 2 → ℚ) + (x : Matrix (Fin 2) (Fin 2) ℚ) 1 0 •
          (Pi.single 1 1 : Fin 2 → ℚ))) = 0 := by
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    module
  exact (congrArg (fun t : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ) =>
    (Pi.single 0 t : ℕ → (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))) (h.trans h0)).trans (Pi.single_zero 0)

end Standard

section Submodules

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- Tensor products of submodules: for two morphisms `f` from `V[[ℏ]]` to `V'[[ℏ]]` and `f'`
from `W[[ℏ]]` to `W'[[ℏ]]` that are injective on formal vectors, the morphism `f ⊗ f'` of the
tensor products, which sends the tensor `v ⊗ w` of two formal vectors to `f v ⊗ f' w`, is
injective on formal vectors. -/
theorem exists_hom_tensorObj_injective {X X' Y Y' : TopologicallyFreeLieModule k g}
    (f : X ⟶ X') (f' : Y ⟶ Y') (hf : Function.Injective (homLinearMap f))
    (hf' : Function.Injective (homLinearMap f')) :
    ∃ F : tensorObj X Y ⟶ tensorObj X' Y',
      (∀ (v : FormalHom.Series X.V) (w : FormalHom.Series Y.V),
        homLinearMap F (FormalHom.Series.tmul k v w) =
          FormalHom.Series.tmul k (homLinearMap f v) (homLinearMap f' w)) ∧
        Function.Injective (homLinearMap F) := by
  let F₁ : tensorObj X Y ⟶ tensorObj X' Y :=
    ⟨FormalHom.rTensor Y.V f.1, isEquivariant_rTensor_tensorObj Y f⟩
  let F₂ : tensorObj X' Y ⟶ tensorObj X' Y' :=
    ⟨FormalHom.lTensor X'.V f'.1, isEquivariant_lTensor_tensorObj X' f'⟩
  refine ⟨F₁ ≫ F₂, fun v w => ?_, ?_⟩
  · have h := LinearMap.congr_fun (homLinearMap_comp F₁ F₂) (FormalHom.Series.tmul k v w)
    refine h.trans ?_
    exact (congrArg (homLinearMap F₂) (FormalHom.Series.ofHom_rTensor_tmul f.1 v w)).trans
      (FormalHom.Series.ofHom_lTensor_tmul f'.1 _ w)
  · rw [homLinearMap_comp]
    exact (FormalHom.Series.ofHom_lTensor_injective X'.V hf').comp
      (FormalHom.Series.ofHom_rTensor_injective Y.V hf)

end Submodules

section Invariants

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- A formal vector on which every element of the Lie algebra acts by zero is invariant: every
series `a` over the enveloping algebra acts on it as the series `ε(a)` of scalars, where `ε` is
the counit. -/
theorem actionHom_apply_eq_counit_smul (X : TopologicallyFreeLieModule k g)
    (z : FormalHom.Series X.V)
    (hz : ∀ x : g, X.actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) z = 0)
    (a : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    X.actionHom a z =
      PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom a • z := by
  have h0 : ∀ x : g, FormalHom.comp (FormalHom.ofSeq z.coeff)
      (FormalHom.ofSeries ((0 : g →ₗ⁅k⁆ PowerSeries (Module.End k k)) x)) =
      FormalHom.comp (FormalHom.ofSeries (X.ρ x)) (FormalHom.ofSeq z.coeff) := by
    intro x
    rw [LieHom.zero_apply, FormalHom.ofSeries_zero, FormalHom.comp_zero, FormalHom.comp_ofSeq]
    have h := congrArg FormalHom.Series.coeff (hz x)
    have h' : FormalHom.applySeries (FormalHom.ofSeries (X.ρ x)) z.coeff = 0 := by
      refine Eq.trans ?_ h
      rw [ρ_apply]
      change (FormalHom.Series.endEquiv (FormalHom.Series.endEquiv.symm (X.toEnd x)) z).coeff = _
      rw [RingEquiv.apply_symm_apply, actionHom_C_ι_eq_toEnd]
    rw [h']
    funext n
    exact (LinearMap.toSpanSingleton_zero k X.V).symm
  have h1 := FormalHom.comp_ofSeries_extend
    (θ₁ := (UniversalEnvelopingAlgebra.lift k
      (0 : g →ₗ⁅k⁆ PowerSeries (Module.End k k))).toRingHom)
    (θ₂ := (UniversalEnvelopingAlgebra.lift k X.ρ).toRingHom)
    (FormalHom.comp_ofSeries_lift (0 : g →ₗ⁅k⁆ PowerSeries (Module.End k k)) X.ρ
      (FormalHom.ofSeq z.coeff) h0) a
  have h2 := congrArg (fun F : ℕ → (k →ₗ[k] X.V) =>
    FormalHom.Series.ofHom F (FormalHom.Series.mk (Pi.single 0 (1 : k)))) h1
  simp only [FormalHom.Series.ofHom_comp, LinearMap.comp_apply] at h2
  have he : FormalHom.Series.ofHom (FormalHom.ofSeq z.coeff)
      (FormalHom.Series.mk (Pi.single 0 (1 : k))) = z := by
    refine FormalHom.Series.ext (funext fun n => ?_)
    change FormalHom.applySeries (FormalHom.ofSeq z.coeff) (Pi.single 0 (1 : k)) n = _
    rw [FormalHom.applySeries_single]
    exact one_smul k _
  have ht : FormalHom.Series.ofHom (FormalHom.ofSeries (PowerSeries.extend
      (UniversalEnvelopingAlgebra.lift k
        (0 : g →ₗ⁅k⁆ PowerSeries (Module.End k k))).toRingHom a))
      (FormalHom.Series.mk (Pi.single 0 (1 : k))) =
      PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom a •
        FormalHom.Series.mk (Pi.single 0 (1 : k)) := by
    rw [← FormalHom.Series.endEquiv_apply]
    exact (LinearMap.congr_fun (actionHom_ofFormalAction k
      (0 : g →ₗ⁅k⁆ PowerSeries (Module.End k k)) a) _).symm.trans
        (trivial_actionHom k a _)
  rw [ht, map_smul, he, ← FormalHom.Series.endEquiv_apply, ← actionHom_eq] at h2
  exact h2.symm

/-- The action of `u ⊗ 1` on `(V ⊗ W)[[ℏ]]` is the action of `u` on the first factor. -/
theorem act₂_single_zero (X Y : TopologicallyFreeLieModule k g)
    (u : UniversalEnvelopingAlgebra k g) :
    act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 u) =
      PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V) (X.act u) := by
  rw [act₂, PiTensorProduct.liftCommute_single]
  rfl

/-- The action of `1 ⊗ u` on `(V ⊗ W)[[ℏ]]` is the action of `u` on the second factor. -/
theorem act₂_single_one (X Y : TopologicallyFreeLieModule k g)
    (u : UniversalEnvelopingAlgebra k g) :
    act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 u) =
      PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V) (Y.act u) := by
  rw [act₂, PiTensorProduct.liftCommute_single]
  rfl

/-- An element `x` of the Lie algebra acts on `(V ⊗ W)[[ℏ]]` as `x ⊗ 1 + 1 ⊗ x`. -/
theorem actionHom_tensorObj_C_ι_apply (X Y : TopologicallyFreeLieModule k g) (x : g)
    (z : FormalHom.Series (X.V ⊗[k] Y.V)) :
    (tensorObj X Y).actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) z =
      FormalHom.Series.endEquiv (act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0
          (UniversalEnvelopingAlgebra.ι k x))) z +
        FormalHom.Series.endEquiv (act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1
          (UniversalEnvelopingAlgebra.ι k x))) z := by
  have h1 : (tensorObj X Y).actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) =
      FormalHom.Series.endEquiv (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V)
          (X.ρ x) + PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V) (Y.ρ x)) :=
    ((tensorObj X Y).actionHom_C_ι_eq_toEnd x).trans
      ((RingEquiv.apply_symm_apply FormalHom.Series.endEquiv _).symm.trans
        (congrArg FormalHom.Series.endEquiv (tensorObj_ρ_apply X Y x)))
  have h := congrArg (fun F : Module.End (PowerSeries k) (FormalHom.Series (X.V ⊗[k] Y.V)) =>
    F z) h1
  refine h.trans ?_
  rw [map_add, LinearMap.add_apply, act₂_single_zero, act₂_single_one, act_ι, act_ι]

/-- If `(x ⊗ 1 + 1 ⊗ x) · z = 0` for every `x` in the Lie algebra, then
`(S(a) ⊗ 1) · z = (1 ⊗ a) · z` for every `a` in the enveloping algebra. -/
theorem endEquiv_act₂_single_antipode (X Y : TopologicallyFreeLieModule k g)
    (z : FormalHom.Series (X.V ⊗[k] Y.V))
    (hz : ∀ x : g,
      FormalHom.Series.endEquiv (act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0
          (UniversalEnvelopingAlgebra.ι k x))) z +
        FormalHom.Series.endEquiv (act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1
          (UniversalEnvelopingAlgebra.ι k x))) z = 0)
    (a : UniversalEnvelopingAlgebra k g) :
    FormalHom.Series.endEquiv (act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0
        (UniversalEnvelopingAlgebra.antipodeMap k g a))) z =
      FormalHom.Series.endEquiv (act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 a)) z := by
  induction a using UniversalEnvelopingAlgebra.induction_on with
  | algebraMap c =>
    simp only [UniversalEnvelopingAlgebra.antipode_algebraMap, AlgHom.commutes]
  | ι x =>
    rw [UniversalEnvelopingAlgebra.antipode_ιB, map_neg, map_neg, map_neg, LinearMap.neg_apply]
    exact neg_eq_of_add_eq_zero_right (hz x)
  | mul a b ha hb =>
    have h0 := (UniversalEnvelopingAlgebra.single_commute k g 2
      (show (0 : Fin 2) ≠ 1 by decide) (UniversalEnvelopingAlgebra.antipodeMap k g b) a).eq
    have h1 := congrArg (fun t => FormalHom.Series.endEquiv (act₂ X Y t)) h0
    simp only [map_mul] at h1
    have hc := LinearMap.congr_fun h1 z
    rw [Module.End.mul_apply, Module.End.mul_apply] at hc
    rw [UniversalEnvelopingAlgebra.antipode_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hc, hb]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, map_add, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, ha, hb]

/-- The criterion for the invariant vectors of a tensor product: a formal vector `z` of
`(V ⊗ W)[[ℏ]]` is invariant, every series `a` over the enveloping algebra acting on it as the
series `ε(a)` of scalars, exactly when `(S(a) ⊗ 1) · z = (1 ⊗ a) · z` for every `a` in the
enveloping algebra, where `S` is the antipode and the first factor of `U(g) ⊗ U(g)` acts on `V`,
the second on `W`. -/
theorem tensorObj_invariant_iff (X Y : TopologicallyFreeLieModule k g)
    (z : FormalHom.Series (X.V ⊗[k] Y.V)) :
    (∀ a : PowerSeries (UniversalEnvelopingAlgebra k g), (tensorObj X Y).actionHom a z =
        PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom a • z) ↔
      ∀ a : UniversalEnvelopingAlgebra k g,
        FormalHom.Series.endEquiv (act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
            (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0
            (UniversalEnvelopingAlgebra.antipodeMap k g a))) z =
          FormalHom.Series.endEquiv (act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
            (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 a)) z := by
  constructor
  · intro hinv
    refine endEquiv_act₂_single_antipode X Y z fun x => ?_
    rw [← actionHom_tensorObj_C_ι_apply X Y x z]
    refine (hinv _).trans ?_
    rw [PowerSeries.map_C]
    change PowerSeries.C (UniversalEnvelopingAlgebra.counit k g
      (UniversalEnvelopingAlgebra.ι k x)) • z = 0
    rw [UniversalEnvelopingAlgebra.counit_apply_ι, map_zero, zero_smul]
  · intro hcrit a
    refine actionHom_apply_eq_counit_smul (tensorObj X Y) z (fun x => ?_) a
    refine (actionHom_tensorObj_C_ι_apply X Y x z).trans ?_
    have h := hcrit (UniversalEnvelopingAlgebra.ι k x)
    rw [UniversalEnvelopingAlgebra.antipode_ιB, map_neg, map_neg, map_neg,
      LinearMap.neg_apply] at h
    rw [← h, add_neg_cancel]
    rfl

/-- If a linear map `F` kills `(x ⊗ 1 + 1 ⊗ x) · z` for every `x` in the Lie algebra and every
formal vector `z` of `(V ⊗ W)[[ℏ]]`, then `F ((a ⊗ 1) · z) = F ((1 ⊗ S(a)) · z)` for every `a` in
the enveloping algebra. -/
theorem apply_endEquiv_act₂_single_antipode (X Y : TopologicallyFreeLieModule k g)
    {P : Type*} [AddCommGroup P] [Module (PowerSeries k) P]
    (F : FormalHom.Series (X.V ⊗[k] Y.V) →ₗ[PowerSeries k] P)
    (hF : ∀ (x : g) (z : FormalHom.Series (X.V ⊗[k] Y.V)),
      F (FormalHom.Series.endEquiv (act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0
          (UniversalEnvelopingAlgebra.ι k x))) z) +
        F (FormalHom.Series.endEquiv (act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1
          (UniversalEnvelopingAlgebra.ι k x))) z) = 0)
    (a : UniversalEnvelopingAlgebra k g) (z : FormalHom.Series (X.V ⊗[k] Y.V)) :
    F (FormalHom.Series.endEquiv (act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 a)) z) =
      F (FormalHom.Series.endEquiv (act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1
        (UniversalEnvelopingAlgebra.antipodeMap k g a))) z) := by
  induction a using UniversalEnvelopingAlgebra.induction_on generalizing z with
  | algebraMap c =>
    simp only [UniversalEnvelopingAlgebra.antipode_algebraMap, AlgHom.commutes]
  | ι x =>
    rw [UniversalEnvelopingAlgebra.antipode_ιB, map_neg, map_neg, map_neg, LinearMap.neg_apply,
      map_neg]
    exact eq_neg_of_add_eq_zero_left (hF x z)
  | mul a b ha hb =>
    have h0 := (UniversalEnvelopingAlgebra.single_commute k g 2
      (show (0 : Fin 2) ≠ 1 by decide) b (UniversalEnvelopingAlgebra.antipodeMap k g a)).eq
    have h1 := congrArg (fun t => FormalHom.Series.endEquiv (act₂ X Y t)) h0
    simp only [map_mul] at h1
    have hc := LinearMap.congr_fun h1 z
    rw [Module.End.mul_apply, Module.End.mul_apply] at hc
    rw [UniversalEnvelopingAlgebra.antipode_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, ← hc, hb]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, map_add, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, map_add, map_add, ha, hb]

/-- The Lie algebra acts by zero on the trivial module. -/
theorem trivial_actionEnd (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V] (x : g) :
    (trivial k g V).actionEnd x = 0 := by
  unfold actionEnd
  rw [trivial_ρ, map_zero]

/-- The criterion for the invariant functionals on a tensor product: a linear map `F` of modules
over the power series ring from `(V ⊗ W)[[ℏ]]` to `k[[ℏ]]` is the map of a morphism from the
tensor product to the trivial module `k[[ℏ]]` exactly when
`F ((a ⊗ 1) · z) = F ((1 ⊗ S(a)) · z)` for every `a` in the enveloping algebra and every formal
vector `z`, where `S` is the antipode and the first factor of `U(g) ⊗ U(g)` acts on `V`, the
second on `W`. -/
theorem exists_homLinearMap_tensorObj_trivial_iff (X Y : TopologicallyFreeLieModule k g)
    (F : FormalHom.Series (X.V ⊗[k] Y.V) →ₗ[PowerSeries k] FormalHom.Series k) :
    (∃ f : tensorObj X Y ⟶ trivial k g k, homLinearMap f = F) ↔
      ∀ (a : UniversalEnvelopingAlgebra k g) (z : FormalHom.Series (X.V ⊗[k] Y.V)),
        F (FormalHom.Series.endEquiv (act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
            (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 a)) z) =
          F (FormalHom.Series.endEquiv (act₂ X Y (PiTensorProduct.singleAlgHom (R := k)
            (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1
            (UniversalEnvelopingAlgebra.antipodeMap k g a))) z) := by
  constructor
  · rintro ⟨f, rfl⟩
    refine apply_endEquiv_act₂_single_antipode X Y (homLinearMap f) fun x z => ?_
    have h : homLinearMap f ((tensorObj X Y).actionEnd x z) =
        (trivial k g k).actionEnd x (homLinearMap f z) :=
      LinearMap.congr_fun (homLinearMap_comp_actionEnd f x) z
    have h0 : (trivial k g k).actionEnd x (homLinearMap f z) = 0 :=
      LinearMap.congr_fun (trivial_actionEnd (k := k) k x) (homLinearMap f z)
    have h1 : (tensorObj X Y).actionEnd x z = _ :=
      (congrArg (fun E : Module.End (PowerSeries k) (FormalHom.Series (tensorObj X Y).V) => E z)
        (actionHom_C_ι (tensorObj X Y) x)).symm.trans (actionHom_tensorObj_C_ι_apply X Y x z)
    exact (map_add (homLinearMap f) _ _).symm.trans
      ((congrArg (homLinearMap f) h1).symm.trans (h.trans h0))
  · intro hcrit
    refine (existsUnique_homLinearMap_eq (X := tensorObj X Y) (Y := trivial k g k) F
      fun x => LinearMap.ext fun (z : FormalHom.Series (X.V ⊗[k] Y.V)) => ?_).exists
    change F ((tensorObj X Y).actionEnd x z) = (trivial k g k).actionEnd x (F z)
    have h0 : (trivial k g k).actionEnd x (F z) = 0 :=
      LinearMap.congr_fun (trivial_actionEnd (k := k) k x) (F z)
    have h1 : (tensorObj X Y).actionEnd x z = _ :=
      (congrArg (fun E : Module.End (PowerSeries k) (FormalHom.Series (tensorObj X Y).V) => E z)
        (actionHom_C_ι (tensorObj X Y) x)).symm.trans (actionHom_tensorObj_C_ι_apply X Y x z)
    have h := hcrit (UniversalEnvelopingAlgebra.ι k x) z
    rw [UniversalEnvelopingAlgebra.antipode_ιB, map_neg, map_neg, map_neg, LinearMap.neg_apply,
      map_neg] at h
    refine ((congrArg F h1).trans ?_).trans h0.symm
    rw [map_add, h, neg_add_cancel]
    rfl

/-- A morphism sends invariant formal vectors to invariant formal vectors. -/
theorem actionHom_homLinearMap_eq_counit_smul {X Y : TopologicallyFreeLieModule k g} (f : X ⟶ Y)
    (z : FormalHom.Series X.V)
    (hz : ∀ a : PowerSeries (UniversalEnvelopingAlgebra k g), X.actionHom a z =
      PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom a • z)
    (a : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    Y.actionHom a (homLinearMap f z) =
      PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom a • homLinearMap f z := by
  refine actionHom_apply_eq_counit_smul Y _ (fun x => ?_) a
  have h : homLinearMap f (X.actionEnd x z) = Y.actionEnd x (homLinearMap f z) :=
    LinearMap.congr_fun (homLinearMap_comp_actionEnd f x) z
  have hx : X.actionEnd x z = 0 := by
    rw [← actionHom_C_ι, hz, PowerSeries.map_C]
    change PowerSeries.C (UniversalEnvelopingAlgebra.counit k g
      (UniversalEnvelopingAlgebra.ι k x)) • z = 0
    rw [UniversalEnvelopingAlgebra.counit_apply_ι, map_zero, zero_smul]
  rw [actionHom_C_ι, ← h, hx, map_zero]

/-- Contraction of an invariant tensor: for a morphism `φ` from `V[[ℏ]]` to the trivial module
`k[[ℏ]]`, the map `φ ⊗ id` from `(V ⊗ W)[[ℏ]]` to `(k ⊗ W)[[ℏ]]`, followed by the
identification of `k ⊗ W` with `W`, sends the invariant formal vectors of the tensor product to
invariant formal vectors of `W[[ℏ]]`; and likewise `id ⊗ ψ` for a morphism `ψ` from `W[[ℏ]]` to
the trivial module, followed by the identification of `V ⊗ k` with `V`. -/
theorem actionHom_contract_eq_counit_smul (X Y : TopologicallyFreeLieModule k g)
    (z : FormalHom.Series (X.V ⊗[k] Y.V))
    (hz : ∀ a : PowerSeries (UniversalEnvelopingAlgebra k g), (tensorObj X Y).actionHom a z =
      PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom a • z)
    (a : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    (∀ φ : X ⟶ trivial k g k,
      Y.actionHom a (FormalHom.Series.ofHom (FormalHom.comp
          (FormalHom.const (TensorProduct.lid k Y.V).toLinearMap) (FormalHom.rTensor Y.V φ.1)) z) =
        PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom a •
          FormalHom.Series.ofHom (FormalHom.comp
            (FormalHom.const (TensorProduct.lid k Y.V).toLinearMap)
            (FormalHom.rTensor Y.V φ.1)) z) ∧
      ∀ ψ : Y ⟶ trivial k g k,
        X.actionHom a (FormalHom.Series.ofHom (FormalHom.comp
            (FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
            (FormalHom.lTensor X.V ψ.1)) z) =
          PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom a •
            FormalHom.Series.ofHom (FormalHom.comp
              (FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
              (FormalHom.lTensor X.V ψ.1)) z := by
  constructor
  · intro φ
    exact actionHom_homLinearMap_eq_counit_smul (X := tensorObj X Y) (Y := Y)
      ⟨_, isEquivariant_comp (isEquivariant_rTensor_tensorObj Y φ)
        (isEquivariant_lid_tensorObj Y)⟩ z hz a
  · intro ψ
    exact actionHom_homLinearMap_eq_counit_smul (X := tensorObj X Y) (Y := X)
      ⟨_, isEquivariant_comp (isEquivariant_lTensor_tensorObj X ψ)
        (isEquivariant_rid_tensorObj X)⟩ z hz a

/-- Pairing with an invariant vector: if `F` is the map of a morphism from the tensor product
`(V ⊗ W)[[ℏ]]` to the trivial module `k[[ℏ]]` and `v` is an invariant formal vector of `V[[ℏ]]`,
then `w ↦ F (v ⊗ w)` is the map of a morphism from `W[[ℏ]]` to the trivial module. -/
theorem exists_homLinearMap_eq_apply_tmul (X Y : TopologicallyFreeLieModule k g)
    (f : tensorObj X Y ⟶ trivial k g k) (v : FormalHom.Series X.V)
    (hv : ∀ a : PowerSeries (UniversalEnvelopingAlgebra k g), X.actionHom a v =
      PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom a • v) :
    ∃ f' : Y ⟶ trivial k g k, ∀ w : FormalHom.Series Y.V,
      homLinearMap f' w = homLinearMap f (FormalHom.Series.tmul k v w) := by
  have hx : ∀ x : g, X.actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) v = 0 := by
    intro x
    rw [hv, PowerSeries.map_C]
    change PowerSeries.C (UniversalEnvelopingAlgebra.counit k g
      (UniversalEnvelopingAlgebra.ι k x)) • v = 0
    rw [UniversalEnvelopingAlgebra.counit_apply_ι, map_zero, zero_smul]
  obtain ⟨f', hf', -⟩ := existsUnique_homLinearMap_eq (X := Y) (Y := trivial k g k)
    ((homLinearMap f).comp (FormalHom.Series.tmulBilin k X.V Y.V v))
    (fun x => LinearMap.ext fun w => by
      change homLinearMap f (FormalHom.Series.tmulBilin k X.V Y.V v (Y.actionEnd x w)) =
        (trivial k g k).actionEnd x
          (homLinearMap f (FormalHom.Series.tmulBilin k X.V Y.V v w))
      have h : homLinearMap f ((tensorObj X Y).actionEnd x (FormalHom.Series.tmul k v w)) =
          (trivial k g k).actionEnd x (homLinearMap f (FormalHom.Series.tmul k v w)) :=
        LinearMap.congr_fun (homLinearMap_comp_actionEnd f x) _
      have h1 : (tensorObj X Y).actionEnd x (FormalHom.Series.tmul k v w) =
          FormalHom.Series.tmul k v (Y.actionEnd x w) := by
        have h2 := actionHom_tensorObj_C_ι_tmul X Y x v w
        rw [hx x, actionHom_C_ι, actionHom_C_ι] at h2
        refine h2.trans ?_
        have h3 : FormalHom.Series.tmul k (0 : FormalHom.Series X.V) w = 0 := by
          rw [← FormalHom.Series.tmulBilin_apply, map_zero, LinearMap.zero_apply]
        rw [h3, zero_add]
      rw [FormalHom.Series.tmulBilin_apply, FormalHom.Series.tmulBilin_apply, ← h1]
      exact h)
  exact ⟨f', fun w => LinearMap.congr_fun hf' w⟩

end Invariants

section HadicLink

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The link with the tensor product of topologically free modules over an algebra with a
coproduct.  Let `Δ` be a homomorphism of algebras over the power series ring from
`H = U(g)[[h]]` to the completed tensor product `H ⊗̂ H` for which the elements of `g` are
primitive: `Δ x = x ⊗̂ 1 + 1 ⊗̂ x`.  Then the module over `H` of the tensor product of two
topologically free modules of `g` is the tensor product, for the coproduct `Δ`, of their
modules over `H`: the module `(V ⊗ W)[[h]]` on which `a` acts through `Δ a`, the first factor
of `H ⊗̂ H` acting on `V` and the second on `W`. -/
theorem toHadic_tensorObj
    (Δ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[PowerSeries k]
      Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
    (hΔ : ∀ x : g,
      Δ (Hadic.FormalSeries.toPowerSeries.symm
          (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))) =
        Hadic.tmul k (Hadic.FormalSeries.toPowerSeries.symm
            (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))) 1 +
          Hadic.tmul k 1 (Hadic.FormalSeries.toPowerSeries.symm
            (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))))
    (X Y : TopologicallyFreeLieModule k g) :
    toHadic (tensorObj X Y) =
      Hadic.TopologicallyFreeModule.tensorObj Δ (toHadic X) (toHadic Y) := by
  have hρ : ∀ x : g,
      (ofHadic (Hadic.TopologicallyFreeModule.tensorObj Δ (toHadic X) (toHadic Y))).ρ x =
        PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V) (X.ρ x) +
          PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V) (Y.ρ x) := by
    intro x
    refine (RingEquiv.symm_apply_apply FormalHom.Series.endEquiv _).trans ?_
    change Hadic.FormalSeries.toPowerSeries
      (Hadic.TopologicallyFreeModule.tensorAction (toHadic X) (toHadic Y)
        (Δ (Hadic.FormalSeries.toPowerSeries.symm
          (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))))) = _
    rw [hΔ x, map_add, Hadic.TopologicallyFreeModule.tensorAction_tmul,
      Hadic.TopologicallyFreeModule.tensorAction_tmul, map_one, map_one, map_one, map_one,
      mul_one, one_mul, map_add]
    exact congrArg₂ (· + ·)
      (congrArg (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V)) (toHadic_ρ_ι X x))
      (congrArg (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V)) (toHadic_ρ_ι Y x))
  have h1 := tensorObj_eq_ofFormalAction X Y _ hρ
  have h2 := ofFormalAction_ρ
    (ofHadic (Hadic.TopologicallyFreeModule.tensorObj Δ (toHadic X) (toHadic Y)))
  exact (congrArg toHadic (h1.trans h2)).trans (toHadic_ofHadic _)

/-- The algebra `H = U(g)[[h]]` has a coproduct for which the tensor product is that of the
topologically free modules over `H`: there is a homomorphism `Δ` of algebras over the power
series ring from `H` to the completed tensor product `H ⊗̂ H`, with `Δ x = x ⊗̂ 1 + 1 ⊗̂ x` for `x`
in `g`, such that the module over `H` of the tensor product of two topologically free modules
of `g` is the tensor product for `Δ` of their modules over `H`, on which `a` acts through
`Δ a`, the first factor of `H ⊗̂ H` acting on `V` and the second on `W`. -/
theorem exists_comul_toHadic_tensorObj :
    ∃ Δ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[PowerSeries k]
        Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
          (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
      (∀ x : g,
        Δ (Hadic.FormalSeries.toPowerSeries.symm
            (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))) =
          Hadic.tmul k (Hadic.FormalSeries.toPowerSeries.symm
              (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))) 1 +
            Hadic.tmul k 1 (Hadic.FormalSeries.toPowerSeries.symm
              (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)))) ∧
        ∀ X Y : TopologicallyFreeLieModule k g, toHadic (tensorObj X Y) =
          Hadic.TopologicallyFreeModule.tensorObj Δ (toHadic X) (toHadic Y) := by
  let e := AlgEquiv.ofBijective
    (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g))
    (Hadic.FormalSeries.tensorSquare_bijective k (UniversalEnvelopingAlgebra k g))
  have hΔ : ∀ x : g,
      (e.symm.toAlgHom.comp (Hadic.FormalSeries.map (UniversalEnvelopingAlgebra.comul k g)))
          (Hadic.FormalSeries.toPowerSeries.symm
            (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))) =
        Hadic.tmul k (Hadic.FormalSeries.toPowerSeries.symm
            (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))) 1 +
          Hadic.tmul k 1 (Hadic.FormalSeries.toPowerSeries.symm
            (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))) := by
    intro x
    change e.symm _ = _
    rw [AlgEquiv.symm_apply_eq, map_add]
    change _ = Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) _ +
      Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) _
    rw [Hadic.FormalSeries.tensorSquare, Hadic.FormalSeries.tensorLift_tmul,
      Hadic.FormalSeries.tensorLift_tmul, map_one, map_one, mul_one, one_mul]
    change PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom
        (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) =
      PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0).toRingHom
          (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) +
        PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1).toRingHom
          (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))
    rw [PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_C, ← map_add]
    congr 1
    change UniversalEnvelopingAlgebra.comul k g (UniversalEnvelopingAlgebra.ι k x) = _
    rw [UniversalEnvelopingAlgebra.comul, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.legSum_apply, Fin.sum_univ_two]
    rfl
  exact ⟨_, hΔ, toHadic_tensorObj _ hΔ⟩

end HadicLink

end TopologicallyFreeLieModule
