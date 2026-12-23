/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.TwoDim
import Canon.Bordism.TwoDim.CircleAlgebra
import Canon.Bordism.TwoDim.SurfaceOperation
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Bordism.StateSumTQFT
import Canon.Lemmas.FurtherProofs.PushPull.Theory.Pairing
import Canon.Lemmas.TensorCat.Coordinate
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for the operation of a surface on tensor powers

Laws: a cylinder on `p` circles acts as the identity, a gluing as the composite, and a circle put
in front of a surface adds an identity factor at the index `0`.  A disc followed by the unit
isomorphism sends the empty tensor to the one-factor tensor of the value of the theory on the disc.
A pair of pants sends `a ⊗ b` to the product on the circle, which in the state sum theory of a
commutative Frobenius algebra `A` is the product of `A`.  A cylinder with two outgoing ends gives a
tensor that is inverse to the trace pairing.

Values in the colouring theory with two colours over the rationals: the sphere acts on the empty
tensor power as the multiplication by `2`, so neither as zero nor as the identity, the cylinder
on two circles acts as the identity, and a cylinder beside a disc sends `a` to `a ⊗ 1`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

universe u

namespace BordismB.SurfaceOperationSanity

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))

/-! ### Laws -/

/-- A cylinder on `p` circles acts as the identity. -/
theorem surfaceOperation_cylinder (p : ℕ) :
    Z.surfaceOperation (cylinder (BraidRep.tensorPow circle p)) = LinearMap.id := by
  have h : Z.map (Hom.mk (cylinder (BraidRep.tensorPow circle p)) :
      BraidRep.tensorPow circle p ⟶ BraidRep.tensorPow circle p) = 𝟙 _ := Z.map_id _
  refine LinearMap.ext fun x => ?_
  simp only [TQFT.surfaceOperation, LinearMap.comp_apply, h, LinearEquiv.coe_coe, ModuleCat.hom_id,
    LinearMap.id_apply, LinearEquiv.apply_symm_apply]

/-- A gluing acts as the composite. -/
theorem surfaceOperation_gluing {p q r : ℕ}
    {W₁ : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q)}
    {W₂ : BordismB (BraidRep.tensorPow circle q) (BraidRep.tensorPow circle r)}
    {X : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle r)}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    Z.surfaceOperation X = Z.surfaceOperation W₂ ∘ₗ Z.surfaceOperation W₁ := by
  have e : Z.map (Hom.mk X : BraidRep.tensorPow circle p ⟶ BraidRep.tensorPow circle r) =
      Z.map (Hom.mk W₁) ≫ Z.map (Hom.mk W₂) := by
    rw [← Z.map_comp]
    exact congrArg Z.map (Hom.mk_comp_mk_eq_of_isGluing h).symm
  refine LinearMap.ext fun x => ?_
  simp only [TQFT.surfaceOperation, LinearMap.comp_apply, e, LinearEquiv.coe_coe,
    ModuleCat.hom_comp, LinearEquiv.symm_apply_apply]

/-- A surface whose value is a scalar acts as that scalar. -/
theorem surfaceOperation_of_map_eq_smul {p : ℕ}
    (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle p)) (c : k)
    (h : ∀ v, (Z.map (Hom.mk W : BraidRep.tensorPow circle p ⟶ BraidRep.tensorPow circle p)).hom v =
      c • v) :
    Z.surfaceOperation W = c • LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  simp only [TQFT.surfaceOperation, LinearMap.comp_apply, LinearEquiv.coe_coe, h, map_smul,
    LinearEquiv.apply_symm_apply, LinearMap.smul_apply, LinearMap.id_apply]

/-- A circle put in front of a surface `W₀` adds an identity factor at the index `0`: a surface
in the class of the disjoint union of the cylinder on a circle and `W₀` sends
`a ⊗ x` to `a ⊗ W₀ x`. -/
theorem surfaceOperation_whiskerLeft {p q : ℕ}
    (W₀ : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q))
    (W : BordismB (BraidRep.tensorPow circle (p + 1)) (BraidRep.tensorPow circle (q + 1)))
    (h : (Hom.mk W : circle ⊗ BraidRep.tensorPow circle p ⟶ circle ⊗ BraidRep.tensorPow circle q) =
      circle ◁ (Hom.mk W₀ : BraidRep.tensorPow circle p ⟶ BraidRep.tensorPow circle q))
    (a : Z.obj circle) (x : ⨂[k]^p (Z.obj circle)) :
    Z.surfaceOperation W (TensorCat.consEquiv k _ p (a ⊗ₜ[k] x)) =
      TensorCat.consEquiv k _ q (a ⊗ₜ[k] Z.surfaceOperation W₀ x) := by
  have hin : ∀ (b : Z.obj circle) (t : ⨂[k]^p (Z.obj circle)),
      (TensorCat.coordinate Z.toFunctor (Iso.refl (BraidRep.tensorPow circle (p + 1)))).symm
          (TensorCat.consEquiv k (Z.obj circle) p (b ⊗ₜ[k] t)) =
        (μ Z.toFunctor circle (BraidRep.tensorPow circle p)).hom (b ⊗ₜ[k]
          (TensorCat.coordinate Z.toFunctor (Iso.refl (BraidRep.tensorPow circle p))).symm t) := by
    intro b t
    refine (LinearEquiv.symm_apply_eq _).2 (Eq.symm ((TensorCat.coordinate_refl Z.toFunctor _).trans
      ((TensorCat.tensorPowEquiv_succ_μ Z.toFunctor circle p b _).trans ?_)))
    rw [← TensorCat.coordinate_refl, LinearEquiv.apply_symm_apply]
  simp only [TQFT.surfaceOperation, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hin]
  erw [h, TensorCat.map_whiskerLeft_μ_apply, TensorCat.coordinate_refl,
    TensorCat.tensorPowEquiv_succ_μ, ← TensorCat.coordinate_refl]

/-- For every surface, some surface is the disjoint union of a cylinder on a circle and it. -/
theorem exists_whiskerLeft {p q : ℕ}
    (W₀ : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q)) :
    ∃ W : BordismB (BraidRep.tensorPow circle (p + 1)) (BraidRep.tensorPow circle (q + 1)),
      (Hom.mk W : circle ⊗ BraidRep.tensorPow circle p ⟶ circle ⊗ BraidRep.tensorPow circle q) =
        circle ◁ (Hom.mk W₀ : BraidRep.tensorPow circle p ⟶ BraidRep.tensorPow circle q) :=
  Hom.exists_rep _

/-- The coordinate of the image of `v` under the unit isomorphism is the tensor with the one
factor `v`. -/
theorem coordinate_map_rightUnitor_inv (v : Z.obj circle) :
    TensorCat.coordinate Z.toFunctor (Iso.refl (BraidRep.tensorPow circle 1))
        ((Z.map (ρ_ circle).inv).hom v) = PiTensorProduct.tprod k ![v] := by
  have hρ : (Z.map (ρ_ circle).inv).hom v =
      (μ Z.toFunctor circle (𝟙_ _)).hom (v ⊗ₜ[k] (ε Z.toFunctor).hom 1) :=
    (congrArg (fun f => f.hom v) (right_unitality_inv Z.toFunctor circle)).symm
  rw [hρ]
  refine (TensorCat.coordinate_refl Z.toFunctor _).trans
    ((TensorCat.tensorPowEquiv_succ_μ Z.toFunctor circle 0 v _).trans ?_)
  refine (congrArg (fun t => TensorCat.consEquiv k _ 0 (v ⊗ₜ[k] t))
    (TensorCat.tensorPowEquiv_zero_ε Z.toFunctor circle 1)).trans ?_
  rw [one_smul, TensorCat.consEquiv_tmul_tprod]
  congr 1

/-- A surface in the class of a bordism `D` from the empty manifold to the circle, followed by
the unit isomorphism, sends the empty tensor to the tensor with the one factor `Z(D) 1`, which is
the unit of `Z(S¹)` when `D` is the disc. -/
theorem surfaceOperation_vacuum (D : BordismB (ClosedOrientedManifold.empty 1) circle)
    (W : BordismB (BraidRep.tensorPow circle 0) (BraidRep.tensorPow circle 1))
    (h : (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle ⊗ 𝟙_ (ClosedOrientedManifold 1)) =
      (Hom.mk D : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ (ρ_ circle).inv) :
    Z.surfaceOperation W (PiTensorProduct.tprod k isEmptyElim) =
      PiTensorProduct.tprod k ![(Z.map
        (Hom.mk D : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)).hom ((ε Z.toFunctor).hom 1)] := by
  have hin : (TensorCat.coordinate Z.toFunctor (Iso.refl (BraidRep.tensorPow circle 0))).symm
      (PiTensorProduct.tprod k isEmptyElim) = (ε Z.toFunctor).hom 1 := by
    refine (LinearEquiv.symm_apply_eq _).2 (Eq.symm ((TensorCat.coordinate_refl Z.toFunctor _).trans
      ((TensorCat.tensorPowEquiv_zero_ε Z.toFunctor circle 1).trans ?_)))
    rw [one_smul]
  have hW : (Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶
        circle ⊗ 𝟙_ (ClosedOrientedManifold 1))).hom ((ε Z.toFunctor).hom 1) =
      (Z.map (ρ_ circle).inv).hom ((Z.map
        (Hom.mk D : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)).hom ((ε Z.toFunctor).hom 1)) := by
    rw [h, Z.map_comp]
    rfl
  let out := TensorCat.coordinate Z.toFunctor (Iso.refl (BraidRep.tensorPow circle 1))
  exact (congrArg (fun t => out ((Z.map (Hom.mk W : BraidRep.tensorPow circle 0 ⟶
    BraidRep.tensorPow circle 1)).hom t)) hin).trans ((congrArg out hW).trans
      (coordinate_map_rightUnitor_inv Z _))

/-- A pair of pants acts as the product on the circle: a surface with two incoming circles in the
class of the pair of pants, the unit isomorphisms put on both sides, sends `a ⊗ b` to the tensor
with the one factor `a · b`. -/
theorem surfaceOperation_pants
    (W : BordismB (BraidRep.tensorPow circle 2) (BraidRep.tensorPow circle 1))
    (h : (Hom.mk W : circle ⊗ circle ⊗ 𝟙_ (ClosedOrientedManifold 1) ⟶
        circle ⊗ 𝟙_ (ClosedOrientedManifold 1)) =
      circle ◁ (ρ_ circle).hom ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ (ρ_ circle).inv)
    (a b : Z.obj circle) :
    Z.surfaceOperation W (PiTensorProduct.tprod k ![a, b]) =
      PiTensorProduct.tprod k ![Z.circleMul (a ⊗ₜ b)] := by
  have hin : (TensorCat.coordinate Z.toFunctor (Iso.refl (BraidRep.tensorPow circle 2))).symm
      (PiTensorProduct.tprod k ![a, b]) =
      (μ Z.toFunctor circle (circle ⊗ 𝟙_ (ClosedOrientedManifold 1))).hom
        (a ⊗ₜ[k] (Z.map (ρ_ circle).inv).hom b) := by
    refine (LinearEquiv.symm_apply_eq _).2 (Eq.symm ((TensorCat.coordinate_refl Z.toFunctor _).trans
      ((TensorCat.tensorPowEquiv_succ_μ Z.toFunctor circle 1 a _).trans ?_)))
    refine (congrArg (fun t => TensorCat.consEquiv k _ 1 (a ⊗ₜ[k] t))
      ((TensorCat.coordinate_refl Z.toFunctor _).symm.trans
        (coordinate_map_rightUnitor_inv Z b))).trans ?_
    rw [TensorCat.consEquiv_tmul_tprod]
    congr 1
  have hW : (Z.map (Hom.mk W : circle ⊗ circle ⊗ 𝟙_ (ClosedOrientedManifold 1) ⟶
        circle ⊗ 𝟙_ (ClosedOrientedManifold 1))).hom
      ((μ Z.toFunctor circle (circle ⊗ 𝟙_ (ClosedOrientedManifold 1))).hom
        (a ⊗ₜ[k] (Z.map (ρ_ circle).inv).hom b)) =
      (Z.map (ρ_ circle).inv).hom (Z.circleMul (a ⊗ₜ b)) := by
    have h1 : (Z.map (ρ_ circle).hom).hom ((Z.map (ρ_ circle).inv).hom b) = b :=
      congrArg (fun f => f.hom b) (Z.toFunctor.mapIso (ρ_ circle)).inv_hom_id
    rw [h, Z.map_comp, Z.map_comp]
    exact congrArg (fun t => (Z.map (ρ_ circle).inv).hom
        ((Z.map (Hom.mk pants : circle ⊗ circle ⟶ circle)).hom t))
      ((TensorCat.map_whiskerLeft_μ_apply Z.toFunctor circle (ρ_ circle).hom a _).trans
        (congrArg (fun t => (μ Z.toFunctor circle circle).hom (a ⊗ₜ[k] t)) h1))
  let out := TensorCat.coordinate Z.toFunctor (Iso.refl (BraidRep.tensorPow circle 1))
  exact (congrArg (fun t => out ((Z.map (Hom.mk W : BraidRep.tensorPow circle 2 ⟶
    BraidRep.tensorPow circle 1)).hom t)) hin).trans ((congrArg out hW).trans
      (coordinate_map_rightUnitor_inv Z _))

/-- The coordinate of the image of `x ⊗ y` under the monoidal structure of `Z` and the unit
isomorphism is the tensor with the factors `x` and `y`. -/
theorem coordinate_map_whiskerLeft_rightUnitor_inv (x y : Z.obj circle) :
    TensorCat.coordinate Z.toFunctor (Iso.refl (BraidRep.tensorPow circle 2))
        ((Z.map (circle ◁ (ρ_ circle).inv)).hom
          ((μ Z.toFunctor circle circle).hom (x ⊗ₜ[k] y))) = PiTensorProduct.tprod k ![x, y] := by
  refine (congrArg _ (TensorCat.map_whiskerLeft_μ_apply Z.toFunctor circle (ρ_ circle).inv x y)).trans
    ((TensorCat.coordinate_refl Z.toFunctor _).trans
      ((TensorCat.tensorPowEquiv_succ_μ Z.toFunctor circle 1 x _).trans ?_))
  refine (congrArg (fun t => TensorCat.consEquiv k _ 1 (x ⊗ₜ[k] t))
    ((TensorCat.coordinate_refl Z.toFunctor _).symm.trans
      (coordinate_map_rightUnitor_inv Z y))).trans ?_
  rw [TensorCat.consEquiv_tmul_tprod]
  congr 1

/-- A cylinder `C` with two outgoing ends gives a tensor with two factors, the co-form, that is
inverse to the trace pairing: a surface in the class of `C`, followed by the unit isomorphism, sends
the empty tensor to it, and its contraction `c` with `a` in the first factor is `a`. -/
theorem surfaceOperation_coform
    (C : BordismB (𝟙_ (ClosedOrientedManifold 1)) (circle ⊗ circle))
    (hC : Surface.IsOfType C.carrier 0 2 0)
    (W : BordismB (BraidRep.tensorPow circle 0) (BraidRep.tensorPow circle 2))
    (h : (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶
        circle ⊗ circle ⊗ 𝟙_ (ClosedOrientedManifold 1)) = Hom.mk C ≫ circle ◁ (ρ_ circle).inv)
    (a : Z.obj circle) (c : (⨂[k]^2 (Z.obj circle)) →ₗ[k] Z.obj circle)
    (hc : ∀ x y, c (PiTensorProduct.tprod k ![x, y]) =
      Z.circleCounit (Z.circleMul (a ⊗ₜ x)) • y) :
    c (Z.surfaceOperation W (PiTensorProduct.tprod k isEmptyElim)) = a := by
  let out := TensorCat.coordinate Z.toFunctor (Iso.refl (BraidRep.tensorPow circle 2))
  let t₀ : Z.obj circle ⊗[k] Z.obj circle := Z.circleComul (Z.circleUnit 1)
  have hin : (TensorCat.coordinate Z.toFunctor (Iso.refl (BraidRep.tensorPow circle 0))).symm
      (PiTensorProduct.tprod k isEmptyElim) = (ε Z.toFunctor).hom 1 := by
    refine (LinearEquiv.symm_apply_eq _).2 (Eq.symm ((TensorCat.coordinate_refl Z.toFunctor _).trans
      ((TensorCat.tensorPowEquiv_zero_ε Z.toFunctor circle 1).trans ?_)))
    rw [one_smul]
  have hC' : (Z.map (Hom.mk C : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle ⊗ circle)).hom
      ((ε Z.toFunctor).hom 1) = (μ Z.toFunctor circle circle).hom t₀ := by
    have h1 := LinearMap.congr_fun (Z.exists_exactPairing_circle C hC).1 (1 : k)
    exact ((TensorCat.μ_δ_apply Z.toFunctor circle circle _).symm.trans
      (congrArg (μ Z.toFunctor circle circle).hom h1))
  have hW : (Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶
        circle ⊗ circle ⊗ 𝟙_ (ClosedOrientedManifold 1))).hom ((ε Z.toFunctor).hom 1) =
      (Z.map (circle ◁ (ρ_ circle).inv)).hom ((μ Z.toFunctor circle circle).hom t₀) := by
    rw [h, Z.map_comp]
    exact congrArg (Z.map (circle ◁ (ρ_ circle).inv)).hom hC'
  let f : Z.obj circle ⊗[k] Z.obj circle →ₗ[k] Z.obj (BraidRep.tensorPow circle 2) :=
    (Z.map (circle ◁ (ρ_ circle).inv)).hom ∘ₗ (μ Z.toFunctor circle circle).hom
  have key : c ∘ₗ out.toLinearMap ∘ₗ f = (TensorProduct.lid k (Z.obj circle)).toLinearMap ∘ₗ
      (Z.circleCounit ∘ₗ Z.circleMul).rTensor (Z.obj circle) ∘ₗ
        (TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)).symm.toLinearMap ∘ₗ
          TensorProduct.mk k _ _ a :=
    TensorProduct.ext' fun x y =>
      (congrArg c (coordinate_map_whiskerLeft_rightUnitor_inv Z x y)).trans (hc x y)
  refine Eq.trans ?_ ((LinearMap.congr_fun key t₀).trans
    (Z.lid_rTensor_tmul_circleComul_circleUnit a))
  exact congrArg c ((congrArg (fun t => out ((Z.map (Hom.mk W : BraidRep.tensorPow circle 0 ⟶
    BraidRep.tensorPow circle 2)).hom t)) hin).trans (congrArg out hW))

/-- In the state sum theory of a commutative Frobenius algebra `A` a pair of pants multiplies:
some surface with two incoming circles and one outgoing circle sends `a ⊗ b` to `a b`, the value
of the theory on the circle being read as `A`. -/
theorem exists_surfaceOperation_stateSumTQFT (k : Type u) [CommRing k] (A : Type u) [CommRing A]
    [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A] :
    ∃ W : BordismB (BraidRep.tensorPow circle 2) (BraidRep.tensorPow circle 1), ∀ a b : A,
      (stateSumTQFT genusData k A).surfaceOperation W (PiTensorProduct.tprod k
          ![(stateSumCircleEquiv k A).symm a, (stateSumCircleEquiv k A).symm b]) =
        PiTensorProduct.tprod k ![(stateSumCircleEquiv k A).symm (a * b)] := by
  obtain ⟨W, hW⟩ := Hom.exists_rep
    (circle ◁ (ρ_ circle).hom ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ (ρ_ circle).inv)
  refine ⟨W, fun a b => (surfaceOperation_pants _ W hW _ _).trans ?_⟩
  have h : stateSumCircleEquiv k A ((stateSumTQFT genusData k A).circleMul
      ((stateSumCircleEquiv k A).symm a ⊗ₜ (stateSumCircleEquiv k A).symm b)) = a * b := by
    refine (LinearMap.congr_fun (stateSumCircleEquiv_comp_stateSumMap_pants genusData k A)
      ((stateSumCircleEquiv k A).symm a ⊗ₜ (stateSumCircleEquiv k A).symm b)).trans ?_
    simp
  exact congrArg (fun t => PiTensorProduct.tprod k ![t]) ((LinearEquiv.eq_symm_apply _).2 h)

/-! ### Values in the colouring theory with two colours -/

/-- The sphere acts as the multiplication by two. -/
theorem surfaceOperation_sphere :
    (colouringTQFT ℚ (Fin 2) 1).surfaceOperation (p := 0) (q := 0) (BordismB.sphere 1) =
      (2 : ℚ) • LinearMap.id := by
  have : ConnectedSpace (BordismB.sphere 1).carrier := by
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (1 + 1 + 1))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    exact isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  refine surfaceOperation_of_map_eq_smul (p := 0) (colouringTQFT ℚ (Fin 2) 1) _ _ fun f => ?_
  funext ψ
  refine (Colouring.colourMap_apply_of_isEmpty (BordismB.sphere 1) f ψ).trans ?_
  have h : ∀ a : Fin 2,
      f (LocallyConstant.const (ClosedOrientedManifold.empty 1).carrier a) = f ψ :=
    fun a => congrArg f (LocallyConstant.ext fun x => isEmptyElim x)
  simp [h]
  rfl

/-- The sphere does not act as zero. -/
theorem surfaceOperation_sphere_ne_zero :
    (colouringTQFT ℚ (Fin 2) 1).surfaceOperation (p := 0) (q := 0) (BordismB.sphere 1)
      (PiTensorProduct.tprod ℚ isEmptyElim) ≠ 0 := by
  rw [surfaceOperation_sphere]
  intro h
  have h1 := congrArg (PiTensorProduct.isEmptyEquiv (Fin 0)) h
  simp at h1

/-- The sphere does not act as the identity. -/
theorem surfaceOperation_sphere_ne_id :
    (colouringTQFT ℚ (Fin 2) 1).surfaceOperation (p := 0) (q := 0) (BordismB.sphere 1) ≠
      LinearMap.id := by
  rw [surfaceOperation_sphere]
  intro h
  have h1 := congrArg (fun g => PiTensorProduct.isEmptyEquiv (Fin 0)
    (g (PiTensorProduct.tprod ℚ isEmptyElim))) h
  simp at h1

/-- The cylinder on two circles keeps the order of the two tensor factors. -/
theorem surfaceOperation_cylinder_two :
    (colouringTQFT ℚ (Fin 2) 1).surfaceOperation (cylinder (BraidRep.tensorPow circle 2)) =
      LinearMap.id :=
  surfaceOperation_cylinder _ _

/-- A bordism from the empty manifold to the circle does not send `1` to zero, its value at
every colouring being a number of colourings. -/
theorem map_vacuum_ne_zero (D : BordismB (ClosedOrientedManifold.empty 1) circle) :
    ((colouringTQFT ℚ (Fin 2) 1).map (Hom.mk D : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)).hom
        ((ε (colouringTQFT ℚ (Fin 2) 1).toFunctor).hom 1) ≠ 0 := by
  classical
  intro h
  let _ := Fintype.ofFinite (LocallyConstant D.carrier (Fin 2))
  let r : C(circle.carrier, D.carrier) := ⟨fun y => D.outCollar (Manifold.halfLineMk 0, y),
    D.continuous_outCollar.comp (continuous_const.prodMk continuous_id)⟩
  let c₀ : LocallyConstant D.carrier (Fin 2) := LocallyConstant.const _ 0
  have h1 : (0 : ℚ) = ∑ c : LocallyConstant D.carrier (Fin 2),
      if c.comap r = c₀.comap r then (1 : ℚ) else 0 := by
    refine (congrFun h (c₀.comap r)).symm.trans ((LinearMap.spanMap_apply _ _ _ _).trans ?_)
    rfl
  let g : LocallyConstant D.carrier (Fin 2) → ℚ := fun c =>
    if c.comap r = c₀.comap r then 1 else 0
  have h2 : g c₀ ≤ ∑ c, g c :=
    Finset.single_le_sum (f := g) (fun c _ => ite_nonneg zero_le_one le_rfl) (Finset.mem_univ c₀)
  rw [show g c₀ = 1 from if_pos rfl, ← h1] at h2
  norm_num at h2

/-- Some bordism from the empty manifold to the circle followed by the unit isomorphism is the
class of a surface with no incoming and one outgoing circle. -/
theorem exists_vacuum (D : BordismB (ClosedOrientedManifold.empty 1) circle) :
    ∃ W : BordismB (BraidRep.tensorPow circle 0) (BraidRep.tensorPow circle 1),
      (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle ⊗ 𝟙_ (ClosedOrientedManifold 1)) =
        (Hom.mk D : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ (ρ_ circle).inv :=
  Hom.exists_rep _

/-- In the theory of colourings with two colours the empty tensor goes to the value of the theory
on the disc. -/
theorem surfaceOperation_vacuum_colouring (D : BordismB (ClosedOrientedManifold.empty 1) circle)
    (W : BordismB (BraidRep.tensorPow circle 0) (BraidRep.tensorPow circle 1))
    (h : (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle ⊗ 𝟙_ (ClosedOrientedManifold 1)) =
      (Hom.mk D : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ (ρ_ circle).inv) :
    (colouringTQFT ℚ (Fin 2) 1).surfaceOperation W (PiTensorProduct.tprod ℚ isEmptyElim) =
      PiTensorProduct.tprod ℚ ![((colouringTQFT ℚ (Fin 2) 1).map
        (Hom.mk D : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)).hom
          ((ε (colouringTQFT ℚ (Fin 2) 1).toFunctor).hom 1)] :=
  surfaceOperation_vacuum _ D W h

/-! ### The disc and the disc beside a cylinder -/

/-- The disc is connected. -/
theorem connectedSpace_disc : ConnectedSpace disc.carrier := by
  change ConnectedSpace (Classical.choose exists_isStandardDisc).carrier
  obtain ⟨ι, ⟨hinj, hsm, -, -⟩, hrange, -⟩ := Classical.choose_spec exists_isStandardDisc
  have hι := hsm.continuous.isClosedEmbedding hinj
  exact connectedSpace_iff_univ.2
    ⟨⟨disc.outCollar (Manifold.halfLineMk 0, (1 : Circle)), trivial⟩,
      hι.isInducing.isPreconnected_image.1
        ((Set.image_univ.trans hrange).symm ▸ (convex_closedBall (0 : ℂ) 1).isPreconnected)⟩

/-- In the theory of colourings with two colours the disc has the value one at every colouring of
the circle. -/
theorem map_disc (ψ : LocallyConstant circle.carrier (Fin 2)) :
    ((colouringTQFT ℚ (Fin 2) 1).map (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)).hom
        ((ε (colouringTQFT ℚ (Fin 2) 1).toFunctor).hom 1) ψ = 1 := by
  have := connectedSpace_disc
  have : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  obtain ⟨a, rfl⟩ : ∃ a, ψ = LocallyConstant.const circle.carrier a :=
    ⟨ψ (1 : Circle), LocallyConstant.ext fun x =>
      ψ.isLocallyConstant.apply_eq_of_isPreconnected
        (isPreconnected_univ (α := Circle)) trivial trivial⟩
  exact (Colouring.colourMap_apply_const disc _ a).trans rfl

/-- In the theory of colourings with two colours a cylinder beside a disc, the circle of the
cylinder in front, sends `a` to `a ⊗ 1`: two tensor factors, in the order of the circles. -/
theorem surfaceOperation_cylinder_disc :
    ∃ (W₀ : BordismB (BraidRep.tensorPow circle 0) (BraidRep.tensorPow circle 1))
      (W : BordismB (BraidRep.tensorPow circle 1) (BraidRep.tensorPow circle 2)),
      (Hom.mk W₀ : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle ⊗ 𝟙_ (ClosedOrientedManifold 1)) =
        (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ (ρ_ circle).inv ∧
      (Hom.mk W : circle ⊗ BraidRep.tensorPow circle 0 ⟶ circle ⊗ BraidRep.tensorPow circle 1) =
        circle ◁ (Hom.mk W₀ : BraidRep.tensorPow circle 0 ⟶ BraidRep.tensorPow circle 1) ∧
      ∀ a : (colouringTQFT ℚ (Fin 2) 1).obj circle,
        (colouringTQFT ℚ (Fin 2) 1).surfaceOperation W (PiTensorProduct.tprod ℚ ![a]) =
          PiTensorProduct.tprod ℚ
            ![a, ((fun _ => 1 : LocallyConstant circle.carrier (Fin 2) → ℚ) :
              (colouringTQFT ℚ (Fin 2) 1).obj circle)] := by
  obtain ⟨W₀, h₀⟩ := exists_vacuum disc
  obtain ⟨W, hW⟩ := exists_whiskerLeft W₀
  refine ⟨W₀, W, h₀, hW, fun a => ?_⟩
  have h0 := surfaceOperation_vacuum_colouring disc W₀ h₀
  have hone : ((colouringTQFT ℚ (Fin 2) 1).map
        (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)).hom
          ((ε (colouringTQFT ℚ (Fin 2) 1).toFunctor).hom 1) =
      ((fun _ => 1 : LocallyConstant circle.carrier (Fin 2) → ℚ) :
        (colouringTQFT ℚ (Fin 2) 1).obj circle) := funext map_disc
  have hin : PiTensorProduct.tprod ℚ ![a] =
      TensorCat.consEquiv ℚ _ 0 (a ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ isEmptyElim) := by
    rw [TensorCat.consEquiv_tmul_tprod]
    congr 1
  rw [hin, surfaceOperation_whiskerLeft _ W₀ W hW, h0, hone]
  refine (TensorCat.consEquiv_tmul_tprod ℚ _ 1 a _).trans ?_
  congr 1

end BordismB.SurfaceOperationSanity

end
