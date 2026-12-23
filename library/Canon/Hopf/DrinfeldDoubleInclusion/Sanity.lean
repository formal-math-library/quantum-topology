import Canon.Hopf.DrinfeldDoubleInclusion
import Canon.Lemmas.Hopf.DoubleCenter.Free
import Canon.Lemmas.Hopf.DoubleCenter.FreeCentralizer
import Canon.Lemmas.Hopf.DoubleCenter.CentralIso
import Canon.Lemmas.Hopf.DoubleCenter.RMatrixFormula
import Canon.Lemmas.Hopf.DoubleCenter.InductionBraiding
import Canon.Lemmas.Hopf.DoubleCenter.InductionHopf
import Canon.Lemmas.Hopf.DoubleCenter.RightCenter
import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.Sweedler
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the inclusions in the Drinfeld double and the monad `D(H) ⊗_H -`

`H` and the linear forms are subalgebras of the double, `H` with its coproduct and the forms with
the opposite one, and their products `f h` are the pure tensors. The braiding of representations
of the double is `u ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ u`. The space `D(H) ⊗_H X` has the dimension of `H* ⊗ X`,
and the family on it sends `x ⊗ y` to `∑ (eⁱ ⊗ y) ⊗ (eᵢ ⊗ x)`. The monad has the unit and
product of the double, its modules are the representations of the double, the family is an
R-matrix, equal to the universal family of the centralizer followed by the unit, and the
braiding is symmetric only for the trivial Hopf algebra. The two inclusions
satisfy the commutation relation of the double, computed for Sweedler's Hopf algebra, the
products in either order give all of the double, whose dimension is the square of that of `H`,
the inverse of `∑ eᵢ ⊗ eⁱ` is `∑ S eᵢ ⊗ eⁱ`, and the forms cannot be given their usual coproduct.
The modules of the monad are the centre of right half-braidings, over the forgetful functors,
with the braiding and tensor product of the representations of the double.
-/

namespace Hopf.DrinfeldDouble.InclusionSanity

universe u

open CategoryTheory TensorProduct MonoidalCategory

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Value. The inclusion of `H` is `h ↦ 1 ⊗ h`, whose form factor is the counit. -/
theorem inrBialgHom_apply (h : H) :
    inrBialgHom k H h = ((1 : Dual k H) ⊗ₜ[k] h : Dual k H ⊗[k] H) :=
  rfl

/-- Property. The inclusion of `H` respects the coproduct. -/
theorem comul_inrBialgHom (h : H) {ι : Type*} (s : Finset ι) (l r : ι → H)
    (hs : ∑ i ∈ s, l i ⊗ₜ[k] r i = Coalgebra.comul (R := k) h) :
    comul k H (inrBialgHom k H h) = ∑ i ∈ s, inrBialgHom k H (l i) ⊗ₜ[k] inrBialgHom k H (r i) := by
  change comul k H (inr k H h) = _
  rw [comul_inr, ← hs, map_sum]
  rfl

/-- Value. The inclusion of the forms is `f ↦ f ⊗ 1`. -/
theorem dualInclusion_apply (f : Module.Dual k H) :
    dualInclusion k H f =
      ((Dual.linearEquiv k H).symm f ⊗ₜ[k] (1 : H) : Dual k H ⊗[k] H) :=
  rfl

/-- Value. The counit of `H`, as a form, goes to the unit of the double. -/
theorem dualInclusion_counit : dualInclusion k H (Coalgebra.counit (R := k) (A := H)) = 1 := by
  change inl k H ((Dual.linearEquiv k H).symm (Coalgebra.counit (R := k) (A := H))) = 1
  rw [← inl_one]
  congr 1

/-- Property. The product of two included forms is their convolution. -/
theorem dualInclusion_mul (f g : Module.Dual k H) :
    dualInclusion k H f * dualInclusion k H g =
      dualInclusion k H (LinearMap.mul' k k ∘ₗ TensorProduct.map f g ∘ₗ Coalgebra.comul) := by
  change inl k H _ * inl k H _ = inl k H _
  rw [inl_mul_inl]
  congr 1

/-- Value. The product of an included form and an included element is their pure tensor. -/
theorem dualInclusion_mul_inrBialgHom (f : Module.Dual k H) (h : H) :
    dualInclusion k H f * inrBialgHom k H h =
      ((Dual.linearEquiv k H).symm f ⊗ₜ[k] h : Dual k H ⊗[k] H) :=
  inl_mul_inr k H _ h

/-- Property. The forms have the opposite coproduct: if `f (x * y) = ∑ gᵢ x * g'ᵢ y`, then the
coproduct of the included `f` is `∑ g'ᵢ ⊗ gᵢ`. -/
theorem comul_dualInclusion (f : Module.Dual k H) {ι : Type*} (s : Finset ι)
    (g g' : ι → Module.Dual k H) (hf : ∀ x y, f (x * y) = ∑ i ∈ s, g i x * g' i y) :
    comul k H (dualInclusion k H f) =
      ∑ i ∈ s, dualInclusion k H (g' i) ⊗ₜ[k] dualInclusion k H (g i) := by
  have h : Dual.comul k H ((Dual.linearEquiv k H).symm f) =
      ∑ i ∈ s, (Dual.linearEquiv k H).symm (g i) ⊗ₜ[k] (Dual.linearEquiv k H).symm (g' i) := by
    rw [Dual.comul_eq_iff]
    intro x y
    simp [map_sum, LinearMap.sum_apply, Dual.dualDistrib_tmul, Dual.linearEquiv_symm_apply, hf]
  change comul k H (inl k H ((Dual.linearEquiv k H).symm f)) = _
  rw [comul_inl, h, map_sum, map_sum]
  rfl

/-- Property. The double is spanned by the products of the two inclusions. -/
theorem induction_dualInclusion_inrBialgHom {p : DrinfeldDouble k H → Prop} (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y))
    (hmul : ∀ f h, p (dualInclusion k H f * inrBialgHom k H h)) (w : DrinfeldDouble k H) : p w :=
  induction_inl_mul_inr k H h0 hadd (fun f a => hmul (Dual.linearEquiv k H f) a) w

/-- Value. The braiding is `u ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ u` for every basis of `H`. -/
theorem braiding_tmul {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    (U V : FDRep k (DrinfeldDouble k H)) (u : U.V) (v : V.V) :
    FDRep.underlyingMap ((fdRepBraidedCategory k H).braiding U V).hom (u ⊗ₜ[k] v) =
      ∑ i, V.ρ (dualInclusion k H (b.coord i)) v ⊗ₜ[k] U.ρ (inrBialgHom k H (b i)) u := by
  change (TensorProduct.comm k U.V V.V).toLinearMap
    (FDRep.tensorAction U V (rMatrix k H) (u ⊗ₜ[k] v)) = _
  rw [rMatrix_eq_sum k H b, map_sum, LinearMap.sum_apply, map_sum]
  rfl

/-- Example. The space `D(H) ⊗_H X` has dimension `dim H · dim X`: the classes of `f ⊗ x`, for
`f` a form, give it, and no relation is left among them. -/
theorem finrank_doubleMonad_obj (X : FDRep k H) :
    Module.finrank k ((doubleMonad k H).obj X).V =
      Module.finrank k H * Module.finrank k X.V := by
  let φ : H →ₐ[k] DrinfeldDouble k H := inrBialgHom k H
  let g : FDRep.InducedSpace φ X →ₗ[k] Dual k H ⊗[k] X.V :=
    (FDRep.inducedRelations φ X).liftQ (TensorProduct.lift (DoubleCenter.inducedProj X.ρ)) (by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul, sub_eq_zero]
      exact DoubleCenter.inducedProj_mul_inr X.ρ p.1 p.2.1 p.2.2)
  let u : Dual k H ⊗[k] X.V →ₗ[k] FDRep.InducedSpace φ X :=
    TensorProduct.lift (FDRep.inducedMk φ X ∘ₗ inl k H)
  have hgu : g ∘ₗ u = LinearMap.id := TensorProduct.ext' fun f x =>
    DoubleCenter.inducedProj_inl X.ρ f x
  have hug : u ∘ₗ g = LinearMap.id := FDRep.inducedSpace_ext φ fun w x => by
    change u (DoubleCenter.inducedProj X.ρ w x) = FDRep.inducedMk φ X w x
    refine induction_inl_mul_inr k H (p := fun w =>
      u (DoubleCenter.inducedProj X.ρ w x) = FDRep.inducedMk φ X w x) (by simp)
      (fun v w hv hw => by simp only [map_add, LinearMap.add_apply, hv, hw]) (fun f a => ?_) w
    rw [DoubleCenter.inducedProj_inl_mul_inr]
    exact (FDRep.inducedMk_mul φ X (inl k H f) a x).symm
  change Module.finrank k (FDRep.InducedSpace φ X) = _
  rw [(LinearEquiv.ofLinearMap g u hgu hug).finrank_eq, Module.finrank_tensorProduct,
    (Dual.linearEquiv k H).finrank_eq, Subspace.dual_finrank_eq]

/-- Value. The monad acts through left multiplication by the inclusion of `H`. -/
theorem doubleMonad_obj_ρ (X : FDRep k H) (h : H) (w : DrinfeldDouble k H) (x : X.V) :
    ((doubleMonad k H).obj X).ρ h (FDRep.inducedMk _ X w x) =
      FDRep.inducedMk _ X (inrBialgHom k H h * w) x :=
  rfl

/-- Value. The family is `x ⊗ y ↦ ∑ (eⁱ ⊗ y) ⊗ (eᵢ ⊗ x)` for every basis of `H`. -/
theorem doubleMonadRMatrix_tmul {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)
    (X Y : FDRep k H) (x : X.V) (y : Y.V) :
    FDRep.underlyingMap (doubleMonadRMatrix k H X Y) (x ⊗ₜ[k] y) =
      ∑ i, FDRep.inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) Y
          (dualInclusion k H (b.coord i)) y ⊗ₜ[k]
        FDRep.inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X
          (inrBialgHom k H (b i)) x := by
  let φ : H →ₐ[k] DrinfeldDouble k H := inrBialgHom k H
  change (TensorProduct.comm k _ _).toLinearMap
      (FDRep.tensorAction (FDRep.inducedObj φ X) (FDRep.inducedObj φ Y) (rMatrix k H)
        (FDRep.inducedMk φ X 1 x ⊗ₜ[k] FDRep.inducedMk φ Y 1 y)) = _
  rw [rMatrix_eq_sum k H b, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (FDRep.inducedObj φ Y).ρ (inl k H ((Dual.linearEquiv k H).symm (b.coord i)))
      (FDRep.inducedMk φ Y 1 y) ⊗ₜ[k]
    (FDRep.inducedObj φ X).ρ (inr k H (b i)) (FDRep.inducedMk φ X 1 x) = _
  rw [FDRep.inducedObj_ρ_inducedMk, FDRep.inducedObj_ρ_inducedMk, mul_one, mul_one]
  rfl

/-- Property. The commutation relation: `∑ h₁ f(h₂ ·) = ∑ f(· h₁) h₂` in the double. -/
theorem commutation_relation (f : Module.Dual k H) (h : H) {ι : Type*} (s : Finset ι)
    (l r : ι → H) (hs : ∑ i ∈ s, l i ⊗ₜ[k] r i = Coalgebra.comul (R := k) h) :
    ∑ i ∈ s, inrBialgHom k H (l i) * dualInclusion k H (f ∘ₗ LinearMap.mulLeft k (r i)) =
      ∑ i ∈ s, dualInclusion k H (f ∘ₗ LinearMap.mulRight k (l i)) * inrBialgHom k H (r i) := by
  refine (Eq.trans ?_ (sum_inr_mul_inl_translate k H ((Dual.linearEquiv k H).symm f) s l r
    hs)).trans ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine congrArg (fun g => inr k H (l i) * inl k H g) ((Dual.linearEquiv k H).injective ?_)
    ext y
    simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine congrArg (fun g => inl k H g * inr k H (r i)) ((Dual.linearEquiv k H).injective ?_)
    ext y
    simp

/-- Example. In the double of a group algebra `g f(g ·) = f(· g) g`: conjugation by a group
element moves the forms. -/
theorem commutation_relation_group {G : Type u} [Group G] [Finite G]
    (f : Module.Dual k (MonoidAlgebra k G)) (g : G) :
    inrBialgHom k _ (MonoidAlgebra.single g 1) *
        dualInclusion k _ (f ∘ₗ LinearMap.mulLeft k (MonoidAlgebra.single g 1)) =
      dualInclusion k _ (f ∘ₗ LinearMap.mulRight k (MonoidAlgebra.single g 1)) *
        inrBialgHom k _ (MonoidAlgebra.single g 1) := by
  simpa using commutation_relation k (MonoidAlgebra k G) f (MonoidAlgebra.single g 1)
    (Finset.univ : Finset Unit) (fun _ => MonoidAlgebra.single g 1)
    (fun _ => MonoidAlgebra.single g 1) (by simp)

/-- Value, Sweedler's Hopf algebra on the trivial representation: `x` takes the class of the
form `x*` in `D(H) ⊗_H k` to twice the class of `g*`. -/
theorem sweedler_doubleMonad_x :
    let φ : Sweedler k →ₐ[k] DrinfeldDouble k (Sweedler k) := inrBialgHom k (Sweedler k)
    let X := FDRep.trivial k (Sweedler k)
    ((doubleMonad k (Sweedler k)).obj X).ρ Sweedler.x
        (FDRep.inducedMk φ X (dualInclusion k (Sweedler k) Sweedler.coeffXLin) (1 : k)) =
      (2 : k) • FDRep.inducedMk φ X (dualInclusion k (Sweedler k) Sweedler.coeffGLin) (1 : k) := by
  intro φ X
  let D := dualInclusion k (Sweedler k)
  let ι' := inrBialgHom k (Sweedler k)
  have h := commutation_relation k (Sweedler k) (Sweedler.coeffGXLin (R := k)) Sweedler.x
    (Finset.univ : Finset (Fin 2)) ![Sweedler.x, 1] ![Sweedler.g, Sweedler.x]
    (by simp [Fin.sum_univ_two])
  have h1 : Sweedler.coeffGXLin ∘ₗ LinearMap.mulLeft k (Sweedler.g : Sweedler k) =
      Sweedler.coeffXLin := LinearMap.ext fun y => by simp
  have h2 : Sweedler.coeffGXLin ∘ₗ LinearMap.mulLeft k (Sweedler.x : Sweedler k) =
      -Sweedler.coeffGLin := LinearMap.ext fun y => by simp
  have h3 : Sweedler.coeffGXLin ∘ₗ LinearMap.mulRight k (Sweedler.x : Sweedler k) =
      Sweedler.coeffGLin := LinearMap.ext fun y => by simp
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2, h3, map_neg,
    map_one, one_mul, LinearMap.mulRight_one, LinearMap.comp_id] at h
  have key : ι' Sweedler.x * D Sweedler.coeffXLin =
      D Sweedler.coeffGLin * ι' Sweedler.g + D Sweedler.coeffGXLin * ι' Sweedler.x +
        D Sweedler.coeffGLin := by
    rw [← h]
    abel
  have hmul : ∀ (w : DrinfeldDouble k (Sweedler k)) (a : Sweedler k),
      FDRep.inducedMk φ X (w * ι' a) (1 : k) =
        Coalgebra.counit (R := k) a • FDRep.inducedMk φ X w (1 : k) := fun w a => by
    rw [← map_smul]
    exact (FDRep.inducedMk_mul φ X w a (1 : k)).trans (congrArg (FDRep.inducedMk φ X w) rfl)
  refine (doubleMonad_obj_ρ k (Sweedler k) X Sweedler.x (D Sweedler.coeffXLin) (1 : k)).trans ?_
  change FDRep.inducedMk φ X (ι' Sweedler.x * D Sweedler.coeffXLin) (1 : k) = _
  rw [key, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hmul, hmul,
    show Coalgebra.counit (R := k) (Sweedler.g : Sweedler k) = 1 by simp,
    show Coalgebra.counit (R := k) (Sweedler.x : Sweedler k) = 0 by simp,
    one_smul, zero_smul, add_zero, ← two_smul k]

/-- Property. The inclusion of `H` respects the antipodes. -/
theorem antipode_inrBialgHom (h : H) :
    antipode k H (inrBialgHom k H h) = inrBialgHom k H (HopfAlgebra.antipode k h) :=
  antipode_inr k H h

/-- Value. The dimension of the double is the square of that of `H`. -/
theorem finrank_double :
    Module.finrank k (DrinfeldDouble k H) = Module.finrank k H ^ 2 := by
  change Module.finrank k (Dual k H ⊗[k] H) = _
  rw [Module.finrank_tensorProduct, (Dual.linearEquiv k H).finrank_eq, Subspace.dual_finrank_eq,
    pow_two]

/-- Property. The multiplication `h ⊗ f ↦ h f` of an element and a form is an isomorphism of
vector spaces onto the double. -/
theorem bijective_inrBialgHom_mul_dualInclusion :
    Function.Bijective (TensorProduct.lift ((LinearMap.mul k (DrinfeldDouble k H)).compl₁₂
      (inrBialgHom k H : H →ₗ[k] DrinfeldDouble k H) (dualInclusion k H))) := by
  have h : TensorProduct.lift ((LinearMap.mul k (DrinfeldDouble k H)).compl₁₂
      (inrBialgHom k H : H →ₗ[k] DrinfeldDouble k H) (dualInclusion k H)) =
      mulInrInl k H ∘ₗ
        (LinearEquiv.lTensor H (Dual.linearEquiv k H).symm).toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  rw [h]
  exact (mulInrInl_bijective k H).comp (LinearEquiv.bijective _)

/-- Property. The antipode of the double takes the included `f ∘ S` to the included `f`: on the
forms it is the inverse of the antipode of the dual. -/
theorem antipode_dualInclusion (f : Module.Dual k H) :
    antipode k H (dualInclusion k H (f ∘ₗ HopfAlgebra.antipode k)) = dualInclusion k H f := by
  change antipode k H (inl k H ((Dual.linearEquiv k H).symm (f ∘ₗ HopfAlgebra.antipode k))) = _
  rw [antipode_inl]
  refine congrArg (inl k H) ((Dual.linearEquiv k H).injective (LinearMap.ext fun y => ?_))
  change f (HopfAlgebra.antipode k (antipodeInv k H y)) = f y
  rw [antipode_antipodeInv]

/-- Value, Proposition 7.14.3 of the source. The canonical element `∑ eᵢ ⊗ eⁱ` is invertible in
the two included algebras, with inverse `∑ S eᵢ ⊗ eⁱ`, which is `∑ eᵢ ⊗ eⁱ ∘ S`. -/
theorem canonical_inverse {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) :
    (∑ i, inrBialgHom k H (b i) ⊗ₜ[k] dualInclusion k H (b.coord i)) *
        (∑ i, inrBialgHom k H (HopfAlgebra.antipode k (b i)) ⊗ₜ[k]
          dualInclusion k H (b.coord i)) = 1 ∧
      (∑ i, inrBialgHom k H (HopfAlgebra.antipode k (b i)) ⊗ₜ[k]
          dualInclusion k H (b.coord i)) *
        (∑ i, inrBialgHom k H (b i) ⊗ₜ[k] dualInclusion k H (b.coord i)) = 1 ∧
      ∑ i, inrBialgHom k H (HopfAlgebra.antipode k (b i)) ⊗ₜ[k] dualInclusion k H (b.coord i) =
        ∑ i, inrBialgHom k H (b i) ⊗ₜ[k]
          dualInclusion k H (b.coord i ∘ₗ HopfAlgebra.antipode k) := by
  have hR : rMatrix k H = ∑ i, inrBialgHom k H (b i) ⊗ₜ[k] dualInclusion k H (b.coord i) :=
    rMatrix_eq_sum k H b
  have hS : (HopfAlgebra.antipode k).rTensor (DrinfeldDouble k H) (rMatrix k H) =
      ∑ i, inrBialgHom k H (HopfAlgebra.antipode k (b i)) ⊗ₜ[k]
        dualInclusion k H (b.coord i) := by
    rw [hR, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change antipode k H (inrBialgHom k H (b i)) ⊗ₜ[k] _ = _
    rw [antipode_inrBialgHom]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← hR, ← hS]
    exact (isUniversalRMatrix_rMatrix k H).mul_antipode_rTensor
  · rw [← hR, ← hS]
    exact (isUniversalRMatrix_rMatrix k H).antipode_rTensor_mul
  · have h1 : ∀ i, inrBialgHom k H (HopfAlgebra.antipode k (b i)) =
        ∑ j, b.coord j (HopfAlgebra.antipode k (b i)) • inrBialgHom k H (b j) := fun i => by
      conv_lhs => rw [← b.sum_repr (HopfAlgebra.antipode k (b i))]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    simp only [h1, TensorProduct.sum_tmul, TensorProduct.smul_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← map_smul, ← TensorProduct.tmul_sum, ← map_sum]
    exact congrArg (fun f => inrBialgHom k H (b j) ⊗ₜ[k] dualInclusion k H f)
      (b.sum_dual_apply_smul_coord (b.coord j ∘ₗ HopfAlgebra.antipode k))

/-- Property, Exercise 7.14.7 of the source, first form: for `Δ h = ∑ aᵢ ⊗ cᵢ`,
`∑ f (S⁻¹ cᵢ ·) aᵢ = ∑ cᵢ f (· S⁻¹ aᵢ)`, forms on the left before elements and on the right
after them. -/
theorem commutation_relation_inverse (f : Module.Dual k H) (h : H) {ι : Type*} (s : Finset ι)
    (a c : ι → H) (hs : ∑ i ∈ s, a i ⊗ₜ[k] c i = Coalgebra.comul (R := k) h) :
    ∑ i ∈ s, dualInclusion k H (f ∘ₗ LinearMap.mulLeft k (antipodeInv k H (c i))) *
        inrBialgHom k H (a i) =
      ∑ i ∈ s, inrBialgHom k H (c i) *
        dualInclusion k H (f ∘ₗ LinearMap.mulRight k (antipodeInv k H (a i))) := by
  have h1 := sum_translate_tmul_eq_sum_doubleMul_translate (antipodeInv_antipode k H)
    (antipode_antipodeInv k H) ((Dual.linearEquiv k H).symm f) s a c hs
  rw [← mul_eq_doubleMul] at h1
  refine (Eq.trans ?_ h1).trans ?_
  · refine Finset.sum_congr rfl fun i _ => (inl_mul_inr k H _ _).trans ?_
    refine congrArg (· ⊗ₜ[k] a i) ((Dual.linearEquiv k H).injective (LinearMap.ext fun y => ?_))
    simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine congrArg (fun g => inr k H (c i) * inl k H g)
      ((Dual.linearEquiv k H).injective (LinearMap.ext fun y => ?_))
    simp

/-- Property, Exercise 7.14.7 of the source, second form: for the iterated coproduct
`∑ aᵢ ⊗ bᵢ ⊗ cᵢ` of `h`, `h f = ∑ f (S⁻¹ cᵢ · aᵢ) bᵢ`. -/
theorem inrBialgHom_mul_dualInclusion (f : Module.Dual k H) (h : H) {ι : Type*} (s : Finset ι)
    (a b c : ι → H) (hs : ∑ i ∈ s, a i ⊗ₜ[k] (b i ⊗ₜ[k] c i) =
      (Coalgebra.comul (R := k) (A := H)).lTensor H (Coalgebra.comul h)) :
    inrBialgHom k H h * dualInclusion k H f =
      ∑ i ∈ s, dualInclusion k H (f ∘ₗ LinearMap.mulLeft k (antipodeInv k H (c i)) ∘ₗ
        LinearMap.mulRight k (a i)) * inrBialgHom k H (b i) := by
  have h1 : inrBialgHom k H h * dualInclusion k H f =
      ∑ i ∈ s, translate k H (a i) (c i) ((Dual.linearEquiv k H).symm f) ⊗ₜ[k] b i := by
    change mul k H (inr k H h) (inl k H ((Dual.linearEquiv k H).symm f)) = _
    rw [mul_eq_doubleMul]
    exact doubleMul_one_tmul_tmul_one (antipodeInv_antipode k H) (antipode_antipodeInv k H) _ h s
      a b c hs
  rw [h1]
  exact Finset.sum_congr rfl fun i _ => (inl_mul_inr k H _ _).symm

/-- Example. In the double of Sweedler's Hopf algebra, the smallest Taft algebra, where
`Δ x = x ⊗ g + 1 ⊗ x`, passing `x` through the form `1*` turns that form into `g*`. -/
theorem sweedler_x_mul_coeffOne :
    inrBialgHom k (Sweedler k) Sweedler.x * dualInclusion k (Sweedler k) Sweedler.coeffOneLin =
      dualInclusion k (Sweedler k) Sweedler.coeffGLin * inrBialgHom k (Sweedler k) Sweedler.x := by
  have h := commutation_relation k (Sweedler k) (Sweedler.coeffGLin (R := k)) Sweedler.x
    (Finset.univ : Finset (Fin 2)) ![Sweedler.x, 1] ![Sweedler.g, Sweedler.x]
    (by simp [Fin.sum_univ_two])
  have h1 : Sweedler.coeffGLin ∘ₗ LinearMap.mulLeft k (Sweedler.g : Sweedler k) =
      Sweedler.coeffOneLin := LinearMap.ext fun y => by simp
  have h2 : Sweedler.coeffGLin ∘ₗ LinearMap.mulLeft k (Sweedler.x : Sweedler k) = 0 :=
    LinearMap.ext fun y => by simp
  have h3 : Sweedler.coeffGLin ∘ₗ LinearMap.mulRight k (Sweedler.x : Sweedler k) = 0 :=
    LinearMap.ext fun y => by simp
  simpa [Fin.sum_univ_two, h1, h2, h3] using h

/-- Example, the Taft algebra of dimension four. Its double has dimension sixteen and contains
`K = g` and `E = x` with `K² = 1`, `E² = 0`, `K E = -E K`, `Δ K = K ⊗ K` and
`Δ E = E ⊗ K + 1 ⊗ E`. -/
theorem sweedler_inrBialgHom :
    let K := inrBialgHom k (Sweedler k) Sweedler.g
    let E := inrBialgHom k (Sweedler k) Sweedler.x
    Module.finrank k (DrinfeldDouble k (Sweedler k)) = 16 ∧ K * K = 1 ∧ E * E = 0 ∧
      K * E = -(E * K) ∧ comul k (Sweedler k) K = K ⊗ₜ[k] K ∧
      comul k (Sweedler k) E = E ⊗ₜ[k] K + 1 ⊗ₜ[k] E := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finrank_double, Module.finrank_eq_card_basis (Sweedler.basis (R := k))]
    simp
  · rw [← map_mul, Sweedler.g_mul_g, map_one]
  · rw [← map_mul, Sweedler.x_mul_x, map_zero]
  · rw [← map_mul, ← map_mul, ← map_neg, Sweedler.g_mul_x, Sweedler.x_mul_g, neg_neg]
  · simpa using comul_inrBialgHom k (Sweedler k) Sweedler.g (Finset.univ : Finset Unit)
      (fun _ => Sweedler.g) (fun _ => Sweedler.g) (by simp)
  · simpa [Fin.sum_univ_two] using comul_inrBialgHom k (Sweedler k) Sweedler.x
      (Finset.univ : Finset (Fin 2)) ![Sweedler.x, 1] ![Sweedler.g, Sweedler.x]
      (by simp [Fin.sum_univ_two])

section RemarkOppositeCoproduct

variable {g x : H} (ψ : H →ₗ[k] k)

/-- The linear form `f ⊗ a ↦ f g · ψ a` on the double. -/
noncomputable def pairingAt (g : H) : DrinfeldDouble k H →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map
    (LinearMap.applyₗ g ∘ₗ (Dual.linearEquiv k H).toLinearMap) ψ

/-- On a form before an element the form `pairingAt` is the product of the two values. -/
theorem pairingAt_mul (f : Module.Dual k H) (a : H) :
    pairingAt k H ψ g (dualInclusion k H f * inrBialgHom k H a) = f g * ψ a := by
  rw [dualInclusion_mul_inrBialgHom]
  rfl

/-- Non-example, Remark 7.14.10 of the source, in a Hopf algebra with `g² = 1`, `g x g = -x`,
`Δ g = g ⊗ g` and `Δ x = x ⊗ g + 1 ⊗ x`: if forms `ψ` and `φ` take the values `1, 0, 0` at
`1, g, x` and `1` at `x`, and `2 ≠ 0`, then no morphism of algebras `D(H) → D(H) ⊗ D(H)` is the
coproduct of `H` on `H` and the usual coproduct of the dual on the forms. -/
theorem dualInclusion_not_cop (hgg : g * g = 1) (hgxg : g * x * g = -x)
    (hg : g ⊗ₜ[k] g = Coalgebra.comul (R := k) g)
    (hx : x ⊗ₜ[k] g + 1 ⊗ₜ[k] x = Coalgebra.comul (R := k) x)
    (hψ₁ : ψ 1 = 1) (hψg : ψ g = 0) (hψx : ψ x = 0) (φ : H →ₗ[k] k) (hφ : φ x = 1)
    (h2 : (2 : k) ≠ 0) :
    ¬ ∃ Δ : DrinfeldDouble k H →ₐ[k] DrinfeldDouble k H ⊗[k] DrinfeldDouble k H,
      (∀ h, Δ (inrBialgHom k H h) = comul k H (inrBialgHom k H h)) ∧
      ∀ f, Δ (dualInclusion k H f) =
        TensorProduct.comm k _ _ (comul k H (dualInclusion k H f)) := by
  rintro ⟨Δ, hH, hF⟩
  let e := Dual.linearEquiv k H
  let ev := pairingAt k H ψ g
  let p := LinearMap.mul' k k ∘ₗ TensorProduct.map ev ev
  have ev₁ : ∀ c, ev (1 * dualInclusion k H c) = c g := fun c => by
    rw [one_mul, ← mul_one (dualInclusion k H c), ← map_one (inrBialgHom k H),
      pairingAt_mul, hψ₁, mul_one]
  have hL : ∀ f : H →ₗ[k] k, (f ∘ₗ LinearMap.mulLeft k g) ∘ₗ LinearMap.mulLeft k g = f :=
    fun f => LinearMap.ext fun y => congrArg f (by
      rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc, hgg, one_mul])
  have hcx : ∀ f : H →ₗ[k] k, inrBialgHom k H x * dualInclusion k H (f ∘ₗ LinearMap.mulLeft k g) +
      dualInclusion k H (f ∘ₗ LinearMap.mulLeft k x) =
        dualInclusion k H (f ∘ₗ LinearMap.mulRight k x) * inrBialgHom k H g +
          dualInclusion k H (f ∘ₗ LinearMap.mulRight k 1) * inrBialgHom k H x := fun f => by
    simpa [Fin.sum_univ_two] using commutation_relation k H f x (Finset.univ : Finset (Fin 2))
      ![x, 1] ![g, x] (by simpa [Fin.sum_univ_two] using hx)
  have evg : ∀ f, ev (inrBialgHom k H g * dualInclusion k H f) = 0 := fun f => by
    have h := commutation_relation k H (f ∘ₗ LinearMap.mulLeft k g) g (Finset.univ : Finset Unit)
      (fun _ => g) (fun _ => g) (by simpa using hg)
    simp only [Finset.univ_unique, Finset.sum_singleton, hL] at h
    rw [h, pairingAt_mul, hψg, mul_zero]
  have evx : ∀ f, ev (inrBialgHom k H x * dualInclusion k H f) = f x := fun f => by
    have h := congrArg ev (hcx (f ∘ₗ LinearMap.mulLeft k g))
    rw [hL, map_add, map_add, pairingAt_mul, pairingAt_mul, hψg, hψx, mul_zero, mul_zero,
      add_zero, ← one_mul (dualInclusion k H ((f ∘ₗ LinearMap.mulLeft k g) ∘ₗ
        LinearMap.mulLeft k x)), ev₁] at h
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, hgxg, map_neg] at h
    exact add_neg_eq_zero.mp h
  have hswap : ∀ f : Module.Dual k H, Δ (dualInclusion k H f) =
      TensorProduct.map (inl k H) (inl k H) (Dual.comul k H (e.symm f)) := fun f => by
    rw [hF]
    change TensorProduct.comm k _ _ (comul k H (inl k H (e.symm f))) = _
    rw [comul_inl]
    induction Dual.comul k H (e.symm f) using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => rfl
    | add c d hc hd => simp only [map_add, hc, hd]
  have hdi : ∀ c, dualInclusion k H (e c) = inl k H c := fun c =>
    congrArg (inl k H) (e.symm_apply_apply c)
  have hpair : ∀ (f : Module.Dual k H) (a b : H), f (a * b) =
      Dual.dualDistrib k H (Dual.comul k H (e.symm f)) (a ⊗ₜ[k] b) := fun f a b => by
    rw [Dual.dualDistrib_comul_tmul]
    rfl
  have key : ∀ u v u' v' f a b (r : k),
      (∀ c d, ev (u * dualInclusion k H c * u') * ev (v * dualInclusion k H d * v') =
          r * (c a * d b)) →
        p ((u ⊗ₜ[k] v) * Δ (dualInclusion k H f) * (u' ⊗ₜ[k] v')) = r * f (a * b) := by
    intro u v u' v' f a b r huv
    rw [hswap, hpair]
    induction Dual.comul k H (e.symm f) using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      rw [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Dual.dualDistrib_tmul, ← hdi c, ← hdi d]
      exact huv (e c) (e d)
    | add c d hc hd => simp only [map_add, LinearMap.add_apply, mul_add, add_mul, hc, hd]
  have h1D : ((1 : DrinfeldDouble k H) ⊗ₜ[k] (1 : DrinfeldDouble k H)) = 1 := rfl
  have hΔg : Δ (inrBialgHom k H g) = inrBialgHom k H g ⊗ₜ[k] inrBialgHom k H g := by
    rw [hH, comul_inrBialgHom k H g (Finset.univ : Finset Unit) (fun _ => g) (fun _ => g)
      (by simpa using hg)]
    simp
  have hΔx : Δ (inrBialgHom k H x) = inrBialgHom k H x ⊗ₜ[k] inrBialgHom k H g +
      1 ⊗ₜ[k] inrBialgHom k H x := by
    rw [hH, comul_inrBialgHom k H x (Finset.univ : Finset (Fin 2)) ![x, 1] ![g, x]
      (by simpa [Fin.sum_univ_two] using hx)]
    simp [Fin.sum_univ_two]
  have l1 : ∀ f, p (Δ (inrBialgHom k H x * dualInclusion k H f)) = f (g * x) := fun f => by
    rw [map_mul, ← mul_one (Δ _ * Δ _), hΔx, add_mul, add_mul, map_add, ← h1D,
      key _ _ 1 1 f g g 0 (fun c d => by
        rw [mul_one, mul_one, evg, mul_zero, zero_mul]),
      key _ _ 1 1 f g x 1 (fun c d => by rw [mul_one, mul_one, ev₁, evx, one_mul]),
      zero_mul, zero_add, one_mul]
  have l2 : ∀ f, p (Δ (dualInclusion k H f)) = f 1 := fun f => by
    rw [← mul_one (Δ _), ← one_mul (Δ _), ← h1D,
      key 1 1 1 1 f g g 1 (fun c d => by rw [mul_one, mul_one, ev₁, ev₁, one_mul]), one_mul, hgg]
  have r0 : ∀ f a b, ψ a * ψ b = 0 → p (Δ (dualInclusion k H f) *
      (inrBialgHom k H a ⊗ₜ[k] inrBialgHom k H b)) = 0 := fun f a b hab => by
    rw [← one_mul (Δ _), ← h1D, key 1 1 _ _ f g g 0 (fun c d => by
      rw [one_mul, one_mul, pairingAt_mul, pairingAt_mul, zero_mul, mul_mul_mul_comm, hab,
        mul_zero]), zero_mul]
  have r1 : ∀ f, p (Δ (dualInclusion k H f * inrBialgHom k H g)) = 0 := fun f => by
    rw [map_mul, hΔg, r0 _ _ _ (by rw [hψg, zero_mul])]
  have r2 : ∀ f, p (Δ (dualInclusion k H f * inrBialgHom k H x)) = 0 := fun f => by
    rw [map_mul, hΔx, mul_add, map_add, r0 _ _ _ (by rw [hψx, zero_mul]),
      ← map_one (inrBialgHom k H), r0 _ _ _ (by rw [hψx, mul_zero]), add_zero]
  have h := congrArg (fun w => p (Δ w)) (hcx φ)
  rw [map_add, map_add, map_add, map_add, l1, l2, r1, r2] at h
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, hgg, one_mul, mul_one,
    hφ] at h
  refine h2 ?_
  linear_combination h

/-- Non-example. In the double of Sweedler's Hopf algebra in characteristic other than two the
forms cannot keep their usual coproduct. -/
theorem sweedler_dualInclusion_not_cop (h2 : (2 : k) ≠ 0) :
    ¬ ∃ Δ : DrinfeldDouble k (Sweedler k) →ₐ[k]
        DrinfeldDouble k (Sweedler k) ⊗[k] DrinfeldDouble k (Sweedler k),
      (∀ h, Δ (inrBialgHom k _ h) = comul k _ (inrBialgHom k _ h)) ∧
      ∀ f, Δ (dualInclusion k _ f) =
        TensorProduct.comm k _ _ (comul k _ (dualInclusion k _ f)) :=
  dualInclusion_not_cop k (Sweedler k) Sweedler.coeffOneLin (g := Sweedler.g) (x := Sweedler.x)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) Sweedler.coeffXLin
    (by simp) h2

end RemarkOppositeCoproduct

/-- Value. The unit of the monad is `x ↦ 1 ⊗ x`. -/
theorem doubleMonad_η (X : FDRep k H) (x : X.V) :
    FDRep.underlyingMap ((doubleMonad k H).η.app X) x =
      FDRep.inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X 1 x :=
  rfl

/-- Value. The multiplication of the monad is `v ⊗ (w ⊗ x) ↦ v w ⊗ x`. -/
theorem doubleMonad_μ (X : FDRep k H) (v w : DrinfeldDouble k H) (x : X.V) :
    FDRep.underlyingMap ((doubleMonad k H).μ.app X)
        (FDRep.inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ((doubleMonad k H).obj X)
          v (FDRep.inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X w x)) =
      FDRep.inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X (v * w) x :=
  rfl

/-- Property. The modules over the monad are the representations of the double. -/
theorem doubleMonad_algebra_eq_rep :
    let K := Monad.comparison
      (FDRep.induceAdjunction (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H))
    ∃ G : (doubleMonad k H).Algebra ⥤ FDRep k (DrinfeldDouble k H),
      K ⋙ G = 𝟭 _ ∧ G ⋙ K = 𝟭 _ :=
  ⟨FDRep.algebraToRep (inrBialgHom k H), FDRep.comparison_algebraToRep (inrBialgHom k H),
    FDRep.algebraToRep_comparison (inrBialgHom k H)⟩

/-- Property. The family is an R-matrix of the Hopf monad. -/
theorem doubleMonadRMatrix_isRMatrix :
    ∃ _ : (doubleMonad k H).IsHopfMonad,
      (doubleMonad k H).IsRMatrix (doubleMonadRMatrix k H) :=
  ⟨FDRep.inductionMonad_isHopfMonad (inrBialgHom k H),
    FDRep.isRMatrix_inducedRMatrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H)⟩

/-- Property. The monad is the centralizer of `H`-mod and the family is the formula
`(u ⊗ id) ∂` for its double: there is a natural family `∂_{X,Y} : X ⊗ Y ⟶ T Y ⊗ X`,
`x ⊗ y ↦ ∑ (eⁱ ⊗ y) ⊗ eᵢ x`, through which every morphism out of `T Y` is determined, and the
R-matrix is `∂` followed by the unit `η_X` on the second factor. -/
theorem doubleMonadRMatrix_eq_universal_unit :
    ∃ d : ∀ X Y : FDRep k H, X ⊗ Y ⟶ (doubleMonad k H).obj Y ⊗ X,
      (∀ (n : ℕ) (b : Module.Basis (Fin n) k H) (X Y : FDRep k H) (x : X.V) (y : Y.V),
        FDRep.underlyingMap (d X Y) (x ⊗ₜ[k] y) =
          ∑ i, FDRep.inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) Y
            (dualInclusion k H (b.coord i)) y ⊗ₜ[k] X.ρ (b i) x) ∧
      (∀ (X X' Y : FDRep k H) (f : X ⟶ X'),
        f ▷ Y ≫ d X' Y = d X Y ≫ (doubleMonad k H).obj Y ◁ f) ∧
      (∀ (Y A W : FDRep k H) (g g' : A ⊗ (doubleMonad k H).obj Y ⟶ W),
        (∀ X, A ◁ d X Y ≫ (α_ A ((doubleMonad k H).obj Y) X).inv ≫ g ▷ X =
          A ◁ d X Y ≫ (α_ A ((doubleMonad k H).obj Y) X).inv ≫ g' ▷ X) → g = g') ∧
      ∀ X Y, doubleMonadRMatrix k H X Y =
        d X Y ≫ (doubleMonad k H).obj Y ◁ (doubleMonad k H).η.app X := by
  let j := fun Y => DoubleCenter.restrictFreeInduced (k := k) (H := H) Y
  let d : ∀ X Y : FDRep k H, X ⊗ Y ⟶ (doubleMonad k H).obj Y ⊗ X := fun X Y =>
    DoubleCenter.freeU Y X ≫ (j Y).hom ▷ X
  have hd : ∀ (n : ℕ) (b : Module.Basis (Fin n) k H) (X Y : FDRep k H) (x : X.V) (y : Y.V),
      FDRep.underlyingMap (d X Y) (x ⊗ₜ[k] y) =
        ∑ i, FDRep.inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) Y
          (dualInclusion k H (b.coord i)) y ⊗ₜ[k] X.ρ (b i) x := fun n b X Y x y => by
    refine Eq.trans (congrArg ((FDRep.underlyingMap (j Y).hom).rTensor X.V)
      (DoubleCenter.freeU_tmul Y X x y)) ?_
    rw [map_sum]
    refine Eq.trans ?_ (DoubleCenter.sum_basisForm_eq_sum_coord b
      ((FDRep.inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) Y).flip y ∘ₗ inl k H)
      (X.ρ.toLinearMap.flip x))
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (· ⊗ₜ[k] _) (DoubleCenter.freeInduced_tmul Y _ y)
  refine ⟨d, hd, fun X X' Y f => ?_, fun Y A W g g' h => ?_, fun X Y => ?_⟩
  · change f ▷ Y ≫ DoubleCenter.freeU Y X' ≫ (j Y).hom ▷ X' = _
    rw [reassoc_of% DoubleCenter.freeU_natural Y f, whisker_exchange, Category.assoc]
  · have e : A ◁ (j Y).hom ≫ g = A ◁ (j Y).hom ≫ g' := DoubleCenter.freeU_hom_ext fun X => by
      simpa [DoubleCenter.freeUThen, d] using h X
    exact (cancel_epi _).1 e
  · refine FDRep.hom_ext (TensorProduct.ext' fun x y => ?_)
    refine (doubleMonadRMatrix_tmul k H (Module.finBasis k H) X Y x y).trans ?_
    refine Eq.trans ?_ (congrArg
      ((FDRep.underlyingMap ((doubleMonad k H).η.app X)).lTensor ((doubleMonad k H).obj Y).V)
      (hd _ (Module.finBasis k H) X Y x y)).symm
    refine Eq.trans ?_ (map_sum _ _ _).symm
    refine Finset.sum_congr rfl fun i _ => congrArg (_ ⊗ₜ[k] ·) ?_
    refine Eq.trans ?_ (FDRep.inducedMk_mul _ X 1 (Module.finBasis k H i) x)
    rw [one_mul]
    rfl

/-- Property. The family descends from the R-matrix of `D(H) ⊗ -` on vector spaces, the monad of
the double over the base category: the quotient maps `D(H) ⊗_k X → D(H) ⊗_H X` carry
`x ⊗ y ↦ ∑ (eⁱ ⊗ y) ⊗ (eᵢ ⊗ x)` to it. -/
theorem doubleMonadRMatrix_of_base (X Y : FDRep k H) :
    let D := DrinfeldDouble k H
    let ψ := Bialgebra.unitBialgHom k D
    let F := FDRep.restrict (Algebra.ofId k H)
    ∃ (p : FDRep.InducedSpace (ψ : k →ₐ[k] D) (F.obj X) →ₗ[k]
          FDRep.InducedSpace (inrBialgHom k H : H →ₐ[k] D) X)
      (q : FDRep.InducedSpace (ψ : k →ₐ[k] D) (F.obj Y) →ₗ[k]
          FDRep.InducedSpace (inrBialgHom k H : H →ₐ[k] D) Y),
      Function.Surjective p ∧ Function.Surjective q ∧
      (∀ b x, p (FDRep.inducedMk (ψ : k →ₐ[k] D) (F.obj X) b x) =
        FDRep.inducedMk (inrBialgHom k H : H →ₐ[k] D) X b x) ∧
      (∀ b y, q (FDRep.inducedMk (ψ : k →ₐ[k] D) (F.obj Y) b y) =
        FDRep.inducedMk (inrBialgHom k H : H →ₐ[k] D) Y b y) ∧
      ∀ (x : X.V) (y : Y.V),
        TensorProduct.map q p (FDRep.underlyingMap
          (FDRep.inducedRMatrix ψ (isUniversalRMatrix_rMatrix k H) (F.obj X) (F.obj Y))
          (x ⊗ₜ[k] y)) =
        FDRep.underlyingMap (doubleMonadRMatrix k H X Y) (x ⊗ₜ[k] y) := by
  intro D ψ F
  let φ : H →ₐ[k] D := inrBialgHom k H
  have hle : ∀ Z : FDRep k H, FDRep.inducedRelations (ψ : k →ₐ[k] D) (F.obj Z) ≤
      FDRep.inducedRelations φ Z := fun Z => by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨b, c, z⟩, rfl⟩
    refine Submodule.subset_span ⟨(b, algebraMap k H c, z), ?_⟩
    simp [F, ψ, FDRep.restrict]
    rfl
  refine ⟨Submodule.factor (hle X), Submodule.factor (hle Y), Submodule.factor_surjective _,
    Submodule.factor_surjective _, fun _ _ => rfl, fun _ _ => rfl, fun x y => ?_⟩
  change TensorProduct.map (Submodule.factor (hle Y)) (Submodule.factor (hle X))
      ((TensorProduct.comm k _ _).toLinearMap
        (FDRep.tensorAction (FDRep.inducedObj (ψ : k →ₐ[k] D) (F.obj X))
          (FDRep.inducedObj (ψ : k →ₐ[k] D) (F.obj Y)) (rMatrix k H)
          (FDRep.inducedMk _ (F.obj X) 1 x ⊗ₜ[k] FDRep.inducedMk _ (F.obj Y) 1 y))) =
    (TensorProduct.comm k _ _).toLinearMap
      (FDRep.tensorAction (FDRep.inducedObj φ X) (FDRep.inducedObj φ Y) (rMatrix k H)
        (FDRep.inducedMk φ X 1 x ⊗ₜ[k] FDRep.inducedMk φ Y 1 y))
  generalize rMatrix k H = R
  induction R using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]

/-- Property. Bruguières and Virelizier's formula `(η ⊗ ι)(coev ⊗ id)` for the double of the
identity monad, the central monad `Z`, goes to the family under an isomorphism of bimonads. -/
theorem doubleMonadRMatrix_eq_formula [RigidCategory (FDRep k H)ᴹᵒᵖ]
    {Z : Centralizer (FDRep k H)ᴹᵒᵖ} (s : Z.Structure) :
    ∃ e : s.toMonad ≅ (doubleMonad k H).mop, Monad.IsBimonadHom e.hom ∧
      ∀ X Y : (FDRep k H)ᴹᵒᵖ,
        (𝟙 (X ⊗ Y) ⊗≫ η_ Y Yᘁ ▷ (X ⊗ Y) ⊗≫
            MonoidalCategoryStruct.tensorHom (X₁ := Y) (s.η.app Y) (Z.ι X Y)) ≫
          (e.hom.app Y ⊗ₘ e.hom.app X) = (doubleMonadRMatrix k H Y.unmop X.unmop).mop :=
  DoubleCenter.exists_iso_rMatrix_formula s

/-- Property. The centralizer of the identity monad exists on the monoidal opposite of `H`-mod,
so the double of the identity monad is defined there. -/
theorem nonempty_centralizer_mop :
    letI : LeftRigidCategory (FDRep k H) := FDRep.rigidCategory.toLeftRigidCategory
    letI := MonoidalOpposite.rightRigidCategory (FDRep k H)
    Nonempty (Centralizer (FDRep k H)ᴹᵒᵖ) :=
  DoubleCenter.nonempty_centralizer k H

/-- Property. The family is the R-matrix of the double of the identity monad, the canonical
R-matrix of the central Hopf monad `Z`: an isomorphism of bimonads of `Z` with the monad carries
the one to the other. -/
theorem doubleMonadRMatrix_eq_double [RigidCategory (FDRep k H)ᴹᵒᵖ]
    {Z : Centralizer (FDRep k H)ᴹᵒᵖ} (s : Z.Structure) :
    ∃ e : s.toMonad ≅ (doubleMonad k H).mop, Monad.IsBimonadHom e.hom ∧
      ∀ X Y : (FDRep k H)ᴹᵒᵖ, s.rMatrix X Y ≫ (e.hom.app Y ⊗ₘ e.hom.app X) =
        (doubleMonadRMatrix k H Y.unmop X.unmop).mop := by
  obtain ⟨e, he, hR, -⟩ := DoubleCenter.exists_iso_inductionMonad s
  exact ⟨e, he, hR⟩

/-- Property. The modules over the monad are isomorphic to the centre of `H`-mod formed by right
half-braidings: a module `(M, r)` goes to `M` with `x ⊗ v ↦ ∑ r(eⁱ ⊗ v) ⊗ eᵢ x`. -/
theorem doubleMonad_algebra_center :
    ∃ G : (doubleMonad k H).Algebra ⥤ (Center (FDRep k H)ᴹᵒᵖ)ᴹᵒᵖ,
      (∃ G', G ⋙ G' = 𝟭 _ ∧ G' ⋙ G = 𝟭 _) ∧
        ∀ (n : ℕ) (b : Module.Basis (Fin n) k H) (M : (doubleMonad k H).Algebra),
          ∃ e : (G.obj M).unmop.1.unmop.V ≃ₗ[k] M.A.V,
            ∀ (X : (FDRep k H)ᴹᵒᵖ) (x : X.unmop.V) (v : (G.obj M).unmop.1.unmop.V),
              TensorProduct.map e.toLinearMap LinearMap.id
                  (FDRep.underlyingMap ((G.obj M).unmop.2.β X).hom.unmop (x ⊗ₜ[k] v)) =
                ∑ i, FDRep.underlyingMap M.a (FDRep.inducedMk
                    (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) M.A
                    (dualInclusion k H (b.coord i)) (e v)) ⊗ₜ[k] X.unmop.ρ (b i) x := by
  let φ := inrBialgHom k H
  let K : FDRep k (DrinfeldDouble k H) ⥤ (doubleMonad k H).Algebra :=
    Monad.comparison (FDRep.induceAdjunction (φ : H →ₐ[k] DrinfeldDouble k H))
  refine ⟨FDRep.algebraToRep φ ⋙ DoubleCenter.toRightCenter k H,
    ⟨DoubleCenter.ofRightCenter k H ⋙ K, ?_, ?_⟩, fun n b M => ?_⟩
  · rw [Functor.assoc, ← Functor.assoc (DoubleCenter.toRightCenter k H),
      DoubleCenter.toRightCenter_ofRightCenter, Functor.id_comp]
    exact FDRep.algebraToRep_comparison φ
  · have h : K ⋙ FDRep.algebraToRep φ = 𝟭 _ := FDRep.comparison_algebraToRep φ
    rw [Functor.assoc, ← Functor.assoc K, h, Functor.id_comp]
    exact DoubleCenter.ofRightCenter_toRightCenter
  · refine ⟨LinearEquiv.refl k M.A.V, fun X x v => ?_⟩
    refine (LinearMap.congr_fun TensorProduct.map_id _).trans ?_
    exact DoubleCenter.rightHalfBraiding_val b ((FDRep.algebraToRep φ).obj M) X x v

/-- Property. The R-matrix that the central-monad statement uses, that of the general construction
for a universal R-matrix, is the family of the double. -/
theorem inducedRMatrix_eq_doubleMonadRMatrix :
    FDRep.inducedRMatrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H) =
      doubleMonadRMatrix k H :=
  rfl

/-- Property. The representations of the double are the modules over the monad also as braided
monoidal categories, with identities for coherence maps. -/
theorem doubleMonad_algebra_braided [(doubleMonad k H).IsBimonad] :
    letI := fdRepBraidedCategory k H
    letI := Monad.Algebra.monoidalCategory (T := doubleMonad k H)
    letI := FDRep.algebraBraided (φ := inrBialgHom k H) (isUniversalRMatrix_rMatrix k H)
    ∃ _ : (FDRep.comparisonFunctor (inrBialgHom k H)).Braided,
      FDRep.underlyingMap (Functor.LaxMonoidal.ε (FDRep.comparisonFunctor (inrBialgHom k H))).f =
          LinearMap.id ∧
        ∀ U V, FDRep.underlyingMap
          (Functor.LaxMonoidal.μ (FDRep.comparisonFunctor (inrBialgHom k H)) U V).f =
            LinearMap.id :=
  FDRep.exists_comparison_braided (isUniversalRMatrix_rMatrix k H)

/-- Property. For modules the family followed by the two actions is the braiding of the
representations of the double. -/
theorem doubleMonadRMatrix_comparison (U V : FDRep k (DrinfeldDouble k H)) :
    let K := Monad.comparison
      (FDRep.induceAdjunction (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H))
    FDRep.underlyingMap (doubleMonadRMatrix k H (K.obj U).A (K.obj V).A ≫
        ((K.obj V).a ⊗ₘ (K.obj U).a)) =
      FDRep.underlyingMap ((fdRepBraidedCategory k H).braiding U V).hom :=
  FDRep.inducedRMatrix_action (isUniversalRMatrix_rMatrix k H) _ _

/-- Property. The left-handed centralizer and the mirror formula. There is a natural family
`∂_{X,Y} : X ⊗ Y ⟶ Y ⊗ T X`, `x ⊗ y ↦ ∑ S eᵢ y ⊗ (eⁱ ⊗ x)`, through which every morphism out of
`T X` is determined, and `∂` followed by the unit on the first factor is the *-inverse of the
family, on both sides. -/
theorem doubleMonadRMatrix_leftHanded_inverse :
    ∃ d : ∀ X Y : FDRep k H, X ⊗ Y ⟶ Y ⊗ (doubleMonad k H).obj X,
      (∀ (n : ℕ) (b : Module.Basis (Fin n) k H) (X Y : FDRep k H) (x : X.V) (y : Y.V),
        FDRep.underlyingMap (d X Y) (x ⊗ₜ[k] y) =
          ∑ i, Y.ρ (HopfAlgebra.antipode k (b i)) y ⊗ₜ[k]
            FDRep.inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X
              (dualInclusion k H (b.coord i)) x) ∧
      (∀ (X Y Y' : FDRep k H) (f : Y ⟶ Y'),
        X ◁ f ≫ d X Y' = d X Y ≫ f ▷ (doubleMonad k H).obj X) ∧
      (∀ (X W : FDRep k H) (g g' : (doubleMonad k H).obj X ⟶ W),
        (∀ Y, d X Y ≫ Y ◁ g = d X Y ≫ Y ◁ g') → g = g') ∧
      ∀ X Y,
        doubleMonadRMatrix k H X Y ≫
            (d ((doubleMonad k H).obj Y) ((doubleMonad k H).obj X) ≫
              (doubleMonad k H).η.app ((doubleMonad k H).obj X) ▷ _) ≫
            ((doubleMonad k H).μ.app X ⊗ₘ (doubleMonad k H).μ.app Y) =
          ((doubleMonad k H).η.app X ⊗ₘ (doubleMonad k H).η.app Y) ∧
        (d X Y ≫ (doubleMonad k H).η.app Y ▷ _) ≫
            doubleMonadRMatrix k H ((doubleMonad k H).obj Y) ((doubleMonad k H).obj X) ≫
            ((doubleMonad k H).μ.app X ⊗ₘ (doubleMonad k H).μ.app Y) =
          ((doubleMonad k H).η.app X ⊗ₘ (doubleMonad k H).η.app Y) := by
  let φ : H →ₐ[k] DrinfeldDouble k H := inrBialgHom k H
  let d : ∀ X Y : FDRep k H, X ⊗ Y ⟶ Y ⊗ (doubleMonad k H).obj X := fun X Y =>
    (doubleMonad k H).η.app X ▷ Y ≫
      (DoubleCenter.halfIso ((FDRep.induce φ).obj X) Y).inv
  have hd : ∀ (n : ℕ) (b : Module.Basis (Fin n) k H) (X Y : FDRep k H) (x : X.V) (y : Y.V),
      FDRep.underlyingMap (d X Y) (x ⊗ₜ[k] y) =
        ∑ i, Y.ρ (HopfAlgebra.antipode k (b i)) y ⊗ₜ[k]
          FDRep.inducedMk φ X (dualInclusion k H (b.coord i)) x := fun n b X Y x y => by
    refine (halfMapInv_tmul (DoubleCenter.formRep ((FDRep.induce φ).obj X)) Y.ρ
      (FDRep.inducedMk φ X 1 x) y).trans ?_
    have e : ∀ f : Dual k H, DoubleCenter.formRep ((FDRep.induce φ).obj X) f
        (FDRep.inducedMk φ X 1 x) = FDRep.inducedMk φ X (inl k H f) x := fun f =>
      (FDRep.inducedObj_ρ_inducedMk φ X (inl k H f) 1 x).trans (by rw [mul_one])
    have h := congrArg (TensorProduct.comm k _ _)
      (DoubleCenter.sum_basisForm_eq_sum_coord b
        ((FDRep.inducedMk φ X).flip x ∘ₗ inl k H)
        (Y.ρ.toLinearMap.flip y ∘ₗ HopfAlgebra.antipode k))
    simp only [map_sum, TensorProduct.comm_tmul, LinearMap.comp_apply, LinearMap.flip_apply,
      AlgHom.toLinearMap_apply] at h
    exact (Finset.sum_congr rfl fun i _ => congrArg (_ ⊗ₜ[k] ·) (e _)).trans h
  refine ⟨d, hd, fun X Y Y' f => ?_, fun X W g g' h => ?_, fun X Y => ⟨?_, ?_⟩⟩
  · refine FDRep.hom_ext (TensorProduct.ext' fun x y => ?_)
    let b := Module.finBasis k H
    refine (hd _ b X Y' x (f.1 y)).trans ?_
    refine Eq.trans ?_ (congrArg (f.1.rTensor _) (hd _ b X Y x y)).symm
    refine Eq.trans ?_ (map_sum _ _ _).symm
    exact Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ[k] _) (IsRepHom.apply f.2 _ y).symm
  · let b := Module.finBasis k H
    let M : FDRep k H := ⟨H, Algebra.lmul k H⟩
    have hj : ∀ j x, g.1 (FDRep.inducedMk φ X (dualInclusion k H (b.coord j)) x) =
        g'.1 (FDRep.inducedMk φ X (dualInclusion k H (b.coord j)) x) := fun j x => by
      have h1 : ∀ g : (doubleMonad k H).obj X ⟶ W, (TensorProduct.lid k W.V).toLinearMap
          (((b.coord j ∘ₗ antipodeInv k H).rTensor W.V)
            (FDRep.underlyingMap (d X M ≫ M ◁ g) (x ⊗ₜ[k] (1 : H)))) =
          g.1 (FDRep.inducedMk φ X (dualInclusion k H (b.coord j)) x) := fun g => by
        let L : H ⊗[k] ((doubleMonad k H).obj X).V →ₗ[k] W.V :=
          (TensorProduct.lid k W.V).toLinearMap ∘ₗ
            (b.coord j ∘ₗ antipodeInv k H).rTensor W.V ∘ₗ g.1.lTensor H
        refine Eq.trans (congrArg L (hd _ b X M x (1 : H))) ?_
        refine (map_sum L _ _).trans ?_
        refine (Finset.sum_eq_single j (fun i _ hi => ?_)
          (fun hj => absurd (Finset.mem_univ j) hj)).trans ?_
        · change b.coord j (antipodeInv k H (HopfAlgebra.antipode k (b i) * 1)) •
            g.1 (FDRep.inducedMk φ X (dualInclusion k H (b.coord i)) x) = 0
          rw [mul_one, antipodeInv_antipode, Module.Basis.coord_apply, b.repr_self,
            Finsupp.single_eq_of_ne hi.symm, zero_smul]
        · change b.coord j (antipodeInv k H (HopfAlgebra.antipode k (b j) * 1)) •
            g.1 (FDRep.inducedMk φ X (dualInclusion k H (b.coord j)) x) = _
          rw [mul_one, antipodeInv_antipode, Module.Basis.coord_apply, b.repr_self,
            Finsupp.single_eq_same, one_smul]
      rw [← h1 g, ← h1 g', h M]
    refine FDRep.hom_ext (FDRep.inducedSpace_ext φ fun w x => ?_)
    refine induction_dualInclusion_inrBialgHom k H (p := fun w =>
      g.1 (FDRep.inducedMk φ X w x) = g'.1 (FDRep.inducedMk φ X w x)) ?_ (fun v w hv hw => ?_)
      (fun f a => ?_) w
    · rw [map_zero, LinearMap.zero_apply]
      exact (map_zero g.1).trans (map_zero g'.1).symm
    · rw [map_add, LinearMap.add_apply]
      exact (map_add g.1 _ _).trans ((congrArg₂ (· + ·) hv hw).trans (map_add g'.1 _ _).symm)
    have ha : FDRep.inducedMk φ X (dualInclusion k H f * inrBialgHom k H a) x =
        FDRep.inducedMk φ X (dualInclusion k H f) (X.ρ a x) := FDRep.inducedMk_mul φ X _ a x
    rw [ha, ← b.sum_dual_apply_smul_coord f]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine (map_sum g.1 _ _).trans (Eq.trans ?_ (map_sum g'.1 _ _).symm)
    exact Finset.sum_congr rfl fun j _ =>
      (map_smul g.1 _ _).trans ((congrArg _ (hj j _)).trans (map_smul g'.1 _ _).symm)
  · refine FDRep.hom_ext (TensorProduct.ext' fun x y => ?_)
    let b := Module.finBasis k H
    let P := TensorProduct.map ((FDRep.inducedMk φ X).flip x) ((FDRep.inducedMk φ Y).flip y)
    let L := (TensorProduct.map ((doubleMonad k H).μ.app X).1 ((doubleMonad k H).μ.app Y).1) ∘ₗ
      ((doubleMonad k H).η.app ((doubleMonad k H).obj X)).1.rTensor
        ((doubleMonad k H).obj ((doubleMonad k H).obj Y)).V
    refine Eq.trans (congrArg (L ∘ₗ FDRep.underlyingMap
      (d ((doubleMonad k H).obj Y) ((doubleMonad k H).obj X)))
      (doubleMonadRMatrix_tmul k H b X Y x y)) ?_
    refine (map_sum (L ∘ₗ FDRep.underlyingMap
      (d ((doubleMonad k H).obj Y) ((doubleMonad k H).obj X))) _ _).trans ?_
    refine Eq.trans ?_ (congrArg P (canonical_inverse k H b).2.1)
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans (congrArg L (hd _ b _ _ _ _)) ?_
    refine (map_sum L _ _).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    change FDRep.inducedMk φ X (1 * (inrBialgHom k H (HopfAlgebra.antipode k (b j)) *
        inrBialgHom k H (b i))) x ⊗ₜ[k]
      FDRep.inducedMk φ Y (dualInclusion k H (b.coord j) * dualInclusion k H (b.coord i)) y = _
    rw [one_mul]
    exact (congrArg P (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _)).symm
  · refine FDRep.hom_ext (TensorProduct.ext' fun x y => ?_)
    let b := Module.finBasis k H
    let P := (TensorProduct.comm k _ _).toLinearMap ∘ₗ
      TensorProduct.map ((FDRep.inducedMk φ Y).flip y) ((FDRep.inducedMk φ X).flip x)
    let L := (TensorProduct.map ((doubleMonad k H).μ.app X).1 ((doubleMonad k H).μ.app Y).1) ∘ₗ
      FDRep.underlyingMap
        (doubleMonadRMatrix k H ((doubleMonad k H).obj Y) ((doubleMonad k H).obj X))
    refine Eq.trans (congrArg (L ∘ₗ ((doubleMonad k H).η.app Y).1.rTensor
      ((doubleMonad k H).obj X).V) (hd _ b X Y x y)) ?_
    refine (map_sum (L ∘ₗ ((doubleMonad k H).η.app Y).1.rTensor
      ((doubleMonad k H).obj X).V) _ _).trans ?_
    refine Eq.trans ?_ (congrArg P (canonical_inverse k H b).1)
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans (congrArg (TensorProduct.map ((doubleMonad k H).μ.app X).1
      ((doubleMonad k H).μ.app Y).1) (doubleMonadRMatrix_tmul k H b _ _ _ _)) ?_
    refine (map_sum (TensorProduct.map ((doubleMonad k H).μ.app X).1
      ((doubleMonad k H).μ.app Y).1) _ _).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    change FDRep.inducedMk φ X (dualInclusion k H (b.coord j) * dualInclusion k H (b.coord i)) x
        ⊗ₜ[k] FDRep.inducedMk φ Y (inrBialgHom k H (b j) * 1)
          (Y.ρ (HopfAlgebra.antipode k (b i)) y) = _
    rw [mul_one, ← FDRep.inducedMk_mul]
    exact (congrArg P (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _)).symm

/-- Non-example. The braiding is not symmetric once `H` has dimension above one: on the regular
representation its square would make the R-matrix triangular. -/
theorem fdRepBraidedCategory_not_symmetric (hH : 1 < Module.finrank k H) :
    ∃ U V : FDRep k (DrinfeldDouble k H),
      ((fdRepBraidedCategory k H).braiding U V).hom ≫
        ((fdRepBraidedCategory k H).braiding V U).hom ≠ 𝟙 _ := by
  let D := DrinfeldDouble k H
  let M : FDRep k D := ⟨D, Algebra.lmul k D⟩
  refine ⟨M, M, fun h => not_isTriangular_rMatrix k H hH
    ⟨isUniversalRMatrix_rMatrix k H, ?_⟩⟩
  have hact : ∀ X t : D ⊗[k] D, FDRep.tensorAction M M X t = X * t := by
    intro X t
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        change (a * x) ⊗ₜ[k] (c * y) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => rw [map_add, hx, hy, mul_add]
    | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_mul]
  have h1 : TensorProduct.comm k D D (FDRep.tensorAction M M (rMatrix k H)
      (TensorProduct.comm k D D (FDRep.tensorAction M M (rMatrix k H)
        ((1 : D) ⊗ₜ[k] (1 : D))))) = (1 : D) ⊗ₜ[k] (1 : D) :=
    LinearMap.congr_fun (congrArg FDRep.underlyingMap h) ((1 : D) ⊗ₜ[k] (1 : D))
  rw [hact, hact, ← Algebra.TensorProduct.one_def, mul_one] at h1
  have hc : ∀ u v : D ⊗[k] D,
      TensorProduct.comm k D D (u * v) = TensorProduct.comm k D D u * TensorProduct.comm k D D v :=
    map_mul (Algebra.TensorProduct.comm k D D)
  have h2 : ∀ u : D ⊗[k] D, TensorProduct.comm k D D (TensorProduct.comm k D D u) = u := fun u => by
    induction u using TensorProduct.induction_on <;> simp_all
  rw [hc, h2] at h1
  exact h1

end Hopf.DrinfeldDouble.InclusionSanity
