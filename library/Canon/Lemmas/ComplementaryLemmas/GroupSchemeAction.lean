/-
The action of an affine group scheme on an affine scheme and its derivative.
-/
import Canon.Lemmas.ComplementaryLemmas.ComoduleDerivative
import Canon.Lemmas.InvariantTheory.Comodule.Infinitesimal
import Canon.Published3.Hopf.InvariantDerivation
import Canon.RingTheory.HopfAlgebra.Comodule.Cotensor

/-!
# The action of an affine group scheme on an affine scheme and its derivative

Let `K = Spec H` be an affine group scheme over a field `k` that acts on an affine scheme
`Z = Spec A`, so that `A` is a comodule algebra over `H`.  The group `K(k)` acts on the functions by
automorphisms, and the Lie algebra of `K` acts by vector fields, the derivative of that action.

## Main definitions

* `ComplementaryLemmas.GroupSchemeAction.automorphisms`: the action of the points on functions.
* `ComplementaryLemmas.GroupSchemeAction.vectorField`: the action of the Lie algebra by vector fields.

## Main results

* `ComplementaryLemmas.GroupSchemeAction.vectorField_adjoint`: the vector fields are equivariant.
* `ComplementaryLemmas.GroupSchemeAction.vectorField_corestrict`: restriction to a subgroup.
* `ComplementaryLemmas.GroupSchemeAction.bijective_liftBaseChange_invariantDerivation`: a group of finite
  type acts on itself, and the vector fields of this action trivialise its tangent bundle.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace ComplementaryLemmas.GroupSchemeAction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {A : Type*} [CommRing A] [Algebra k A] {P : RightComodule k H A} (hP : P.IsAlgebraCoaction)

/-- The endomorphisms of the functions given by the points of the group. -/
def endomorphisms : WithConv (H →ₐ[k] k) →* (A →ₐ[k] A) where
  toFun g := (Algebra.TensorProduct.rid k k A).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id k A) g.ofConv).comp hP.algHom)
  map_one' := AlgHom.ext (LinearMap.congr_fun (map_one (ComoduleDerivative.points P)))
  map_mul' g h := AlgHom.ext (LinearMap.congr_fun (map_mul (ComoduleDerivative.points P) g h))

/-- The points of the group act on the functions by automorphisms. -/
def automorphisms : WithConv (H →ₐ[k] k) →* (A ≃ₐ[k] A) :=
  (AlgEquiv.algHomUnitsEquiv k A).toMonoidHom.comp (endomorphisms hP).toHomUnits

/-- The automorphism of a point is its action on the comodule. -/
theorem automorphisms_apply (g : WithConv (H →ₐ[k] k)) (a : A) :
    automorphisms hP g a = ComoduleDerivative.points P g a :=
  rfl

/-- The Lie algebra of the group acts by vector fields, the derivative of the action. -/
def vectorField : PointDerivation k H →ₗ⁅k⁆ Derivation k A A where
  toFun ξ := Derivation.mk' (P.lieAction ξ) fun a b ↦
    (hP.infinitesimal_mul (PointDerivation.toForm_mul ξ) a b).trans
      (by rw [add_comm, mul_comm _ b]; rfl)
  map_add' ξ η := Derivation.ext fun a ↦ LinearMap.congr_fun (map_add P.lieAction ξ η) a
  map_smul' c ξ := Derivation.ext fun a ↦ LinearMap.congr_fun (map_smul P.lieAction c ξ) a
  map_lie' {ξ η} := Derivation.ext fun a ↦ by
    rw [Derivation.commutator_apply]
    exact LinearMap.congr_fun (P.lieAction.map_lie ξ η) a

/-- The vector field of a tangent vector is its action on the comodule. -/
theorem vectorField_apply (ξ : PointDerivation k H) (a : A) :
    vectorField hP ξ a = P.lieAction ξ a :=
  rfl

/-- **The vector fields are equivariant** under the adjoint action of the points. -/
theorem vectorField_adjoint (g : WithConv (H →ₐ[k] k)) (ξ : PointDerivation k H) (a : A) :
    vectorField hP (lieAdjointRepresentation k H g ξ) a =
      automorphisms hP g (vectorField hP ξ ((automorphisms hP g).symm a)) := by
  have h := ComoduleDerivative.points_lieAction P g ξ ((automorphisms hP g).symm a)
  rw [← automorphisms_apply hP g ((automorphisms hP g).symm a), AlgEquiv.apply_symm_apply] at h
  exact h.symm

section Homomorphism

variable {H' : Type*} [CommRing H'] [HopfAlgebra k H'] (φ : H →ₐc[k] H')

include hP in
/-- An action of a group scheme is one of each group scheme with a homomorphism to it. -/
theorem isAlgebraCoaction_corestrict : (P.corestrict φ.toCoalgHom).IsAlgebraCoaction :=
  let ρ := (Algebra.TensorProduct.map (AlgHom.id k A) (φ : H →ₐ[k] H')).comp hP.algHom
  ⟨map_one ρ, map_mul ρ⟩

/-- The vector fields along a homomorphism are those of the images of the tangent vectors. -/
theorem vectorField_corestrict (ξ : PointDerivation k H') :
    vectorField (isAlgebraCoaction_corestrict hP φ) ξ =
      vectorField hP (PointDerivation.map φ ξ) :=
  Derivation.ext fun a ↦ congrArg (TensorProduct.rid k A) (LinearMap.lTensor_comp_apply A
    (PointDerivation.toForm k H' ξ) φ.toCoalgHom.toLinearMap (P.coact a)).symm

end Homomorphism

section Regular

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- The vector fields of the action of the group on itself are the invariant ones. -/
theorem vectorField_regular (hP : (RightComodule.self k H).IsAlgebraCoaction) :
    vectorField hP = Published3.invariantDerivation k H :=
  rfl

/-- A vector field on the group, moved to the unit by left translations. -/
def atUnit : Derivation k H H →ₗ[H] H →ₗ[k] H where
  toFun D := (toConv (antipode k (A := H)) * toConv (D : H →ₗ[k] H)).ofConv
  map_add' D E := congrArg ofConv (mul_add _ (toConv (D : H →ₗ[k] H)) (toConv (E : H →ₗ[k] H)))
  map_smul' c D := LinearMap.ext fun a ↦ by
    rw [RingHom.id_apply, LinearMap.smul_apply, LinearMap.convMul_apply, LinearMap.convMul_apply]
    induction comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul x y => simp [mul_left_comm]

/-- A vector field is determined by its translates to the unit. -/
theorem atUnit_injective : Function.Injective (atUnit (k := k) (H := H)) := fun D E h ↦ by
  have key : ∀ D : Derivation k H H,
      toConv (D : H →ₗ[k] H) = toConv LinearMap.id * toConv (atUnit D) := fun D ↦ by
    change _ = _ * (toConv (antipode k (A := H)) * toConv (D : H →ₗ[k] H))
    rw [← mul_assoc, LinearMap.id_mul_antipode, one_mul]
  refine Derivation.ext fun a ↦ ?_
  have h1 : toConv (D : H →ₗ[k] H) = toConv (E : H →ₗ[k] H) := by rw [key D, key E, h]
  exact LinearMap.congr_fun (congrArg ofConv h1) a

/-- The translate to the unit obeys the Leibniz rule there. -/
theorem atUnit_mul (D : Derivation k H H) (a b : H) :
    atUnit D (a * b) = counit (R := k) a • atUnit D b + counit (R := k) b • atUnit D a := by
  let E : H ⊗[k] H → H := fun z ↦
    LinearMap.mul' k H (TensorProduct.map (antipode k) (D : H →ₗ[k] H) z)
  let C : H ⊗[k] H → H := fun z ↦ LinearMap.mul' k H (TensorProduct.map (antipode k) .id z)
  have hC : ∀ c : H, C (comul c) = algebraMap k H (counit c) := fun c ↦
    LinearMap.congr_fun (congrArg ofConv (LinearMap.antipode_mul_id (R := k) (C := H))) c
  have hE : ∀ z w, E (z * w) = C z * E w + C w * E z := fun z w ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp [E, C]
    | add x y hx hy => simp only [E, C, add_mul, map_add, mul_add] at hx hy ⊢; rw [hx, hy]; ring
    | tmul x y =>
      induction w using TensorProduct.induction_on with
      | zero => simp [E, C]
      | add u v hu hv => simp only [E, C, mul_add, map_add, add_mul] at hu hv ⊢; rw [hu, hv]; ring
      | tmul u v =>
        simp only [E, C, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, antipode_mul_distrib, Derivation.coeFn_coe, Derivation.leibniz,
          smul_eq_mul, LinearMap.id_apply]
        ring
  change E (comul (a * b)) = _ • E (comul b) + _ • E (comul a)
  rw [Bialgebra.comul_mul, hE, hC, hC, Algebra.smul_def, Algebra.smul_def]

/-- At the unit the invariant vector field of a tangent vector is that tangent vector. -/
theorem atUnit_invariantDerivation (ξ : PointDerivation k H) (a : H) :
    atUnit (Published3.invariantDerivation k H ξ) a =
      algebraMap k H (PointDerivation.toForm k H ξ a) := by
  have h : toConv (Published3.invariantDerivation k H ξ : H →ₗ[k] H) =
      toConv LinearMap.id * toConv (Algebra.linearMap k H ∘ₗ PointDerivation.toForm k H ξ) := by
    refine ofConv_injective (LinearMap.ext fun a ↦ ?_)
    rw [LinearMap.convMul_apply]
    change TensorProduct.rid k H ((PointDerivation.toForm k H ξ).lTensor H (comul a)) = _
    induction comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [Algebra.smul_def, mul_comm]
  change (toConv (antipode k (A := H)) *
    toConv (Published3.invariantDerivation k H ξ : H →ₗ[k] H)).ofConv a = _
  rw [h, ← mul_assoc, LinearMap.antipode_mul_id, one_mul]
  rfl

variable [Algebra.FiniteType k H]

/-- There are functions on the group whose differentials at the unit are the dual basis. -/
theorem exists_dual_functions {ι : Type*} (b : Module.Basis ι k (PointDerivation k H)) :
    ∃ f : ι → H, ∀ i ξ, PointDerivation.toForm k H ξ (f i) = b.repr ξ i := by
  have h : Function.Surjective (PointDerivation.toForm k H).flip := by
    refine LinearMap.dualMap_injective_iff.1 ((injective_iff_map_eq_zero _).2 fun φ hφ ↦ ?_)
    obtain ⟨ξ, rfl⟩ := (Module.evalEquiv k (PointDerivation k H)).surjective φ
    rw [(PointDerivation.ext fun a ↦ LinearMap.congr_fun hφ a : ξ = 0), map_zero]
  choose f hf using fun i ↦ h (b.coord i)
  exact ⟨f, fun i ξ ↦ LinearMap.congr_fun (hf i) ξ⟩

/-- **The vector fields of the Lie algebra trivialise the tangent bundle of the group.** -/
theorem bijective_liftBaseChange_invariantDerivation :
    Function.Bijective ((Published3.invariantDerivation k H :
      PointDerivation k H →ₗ[k] Derivation k H H).liftBaseChange H) := by
  let b := Module.finBasis k (PointDerivation k H)
  obtain ⟨f, hf⟩ := exists_dual_functions b
  have hunit : ∀ (D : Derivation k H H) (a : H),
      atUnit D a = ∑ i, PointDerivation.toForm k H (b i) a • atUnit D (f i) := fun D a ↦ by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun χ ↦ ?_)
    let η : PointDerivation k H := PointDerivation.mk (χ ∘ₗ atUnit D) fun a b ↦ by
      rw [LinearMap.comp_apply, atUnit_mul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        mul_comm (counit b)]
      rfl
    have h := congrArg (fun ξ ↦ PointDerivation.toForm k H ξ a) (b.sum_repr η)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← hf] at h
    rw [map_sub, map_sum, sub_eq_zero]
    refine h.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    rfl
  have hvalue : ∀ z i, atUnit ((Published3.invariantDerivation k H :
      PointDerivation k H →ₗ[k] Derivation k H H).liftBaseChange H z) (f i) =
        (b.baseChange H).repr z i := fun z i ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, Finsupp.add_apply]
    | tmul h ξ => simp [atUnit_invariantDerivation, hf, Algebra.smul_def, mul_comm]
  refine ⟨fun z w h ↦ (b.baseChange H).repr.injective (Finsupp.ext fun i ↦ ?_), fun D ↦ ?_⟩
  · rw [← hvalue, ← hvalue, h]
  · refine ⟨(b.baseChange H).equivFun.symm fun i ↦ atUnit D (f i),
      atUnit_injective (LinearMap.ext fun a ↦ ?_)⟩
    rw [hunit, hunit D]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hvalue, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

end Regular

end ComplementaryLemmas.GroupSchemeAction
