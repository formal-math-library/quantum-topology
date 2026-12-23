/-
Tests for the structure maps of the Drinfeld double of a finite-dimensional Hopf algebra.
-/
import Canon.Hopf.DrinfeldDouble
import Canon.Hopf.DrinfeldDoubleHopfAlgebra
import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.DoubleGroupLike
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Lemmas.Hopf.Dual
import Canon.Lemmas.Hopf.Sweedler
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the structure maps of the Drinfeld double

`H` is a finite-dimensional Hopf algebra over a field `k`, with antipode `S`. The maps live on
the module `Hopf.DrinfeldDouble.Carrier k H`, which is `H* ⊗ H`; the dual and `H` embed by
`f ↦ f ⊗ 1` and `h ↦ 1 ⊗ h`.

* The product `Hopf.DrinfeldDouble.mul`: the dual and `H` are subalgebras and `f ⊗ h` is the
  product of `f` and `h`; the commutation relation `h f = ∑ f (S⁻¹ h₃ · h₁) h₂` and the forms of
  it stated in the source; the general formula; the multiplication map is bijective;
  associativity and the unit; in the double of a group algebra the group acts on functions by
  conjugation; in the double of Sweedler's Hopf algebra the relation is computed for the
  skew-primitive element, which separates `S⁻¹` from `S`, and the double is not the tensor
  product algebra.
* The coproduct `Hopf.DrinfeldDouble.comul`: it restricts to the coproduct of `H` and to the
  opposite of the coproduct of the dual; it is coassociative and multiplicative.
* The counit `Hopf.DrinfeldDouble.counit`: values, the counit laws, multiplicativity.
* The antipode `Hopf.DrinfeldDouble.antipode`: it restricts to the antipode of `H` and, on the
  dual, to the inverse of the antipode of the dual; the antipode identities; it reverses products
  and is bijective.
-/

namespace Hopf.DrinfeldDoubleSanity

open TensorProduct DrinfeldDouble

section General

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-! ### The product -/

/-- The map `antipodeInv` is a left inverse of the antipode of `H`. -/
theorem antipodeInv_antipode (x : H) : antipodeInv k H (HopfAlgebra.antipode k x) = x :=
  DrinfeldDouble.antipodeInv_antipode k H x

/-- The map `antipodeInv` is a right inverse of the antipode of `H`. -/
theorem antipode_antipodeInv (x : H) : HopfAlgebra.antipode k (antipodeInv k H x) = x :=
  DrinfeldDouble.antipode_antipodeInv k H x

/-- The two-sided translate of a form: `translate a c f` is `y ↦ f (S⁻¹ c * y * a)`. -/
theorem translate_apply (a c : H) (f : Dual k H) (y : H) :
    DrinfeldDouble.translate k H a c f y = f (antipodeInv k H c * y * a) := by
  rw [mul_assoc]
  rfl

/-- The product of a form and an element, in this order, is the pure tensor:
`(f ⊗ 1) (1 ⊗ h) = f ⊗ h`. So the multiplication map `H* ⊗ H → D(H)` is the identity, an
isomorphism of vector spaces. -/
theorem mul_inl_inr (f : Dual k H) (h : H) :
    mul k H (inl k H f) (inr k H h) = f ⊗ₜ[k] h := by
  rw [mul_eq_doubleMul]
  exact (doubleMul_tmul_one_tmul (antipodeInv_antipode k H) (antipode_antipodeInv k H) f 1
    h).trans (by rw [mul_one])

/-- The forms are a subalgebra of the double, with the product of the dual:
`(f ⊗ 1) (g ⊗ 1) = (f * g) ⊗ 1`. -/
theorem mul_inl_inl (f g : Dual k H) :
    mul k H (inl k H f) (inl k H g) = inl k H (f * g) := by
  rw [mul_eq_doubleMul]
  exact doubleMul_tmul_one_tmul (antipodeInv_antipode k H) (antipode_antipodeInv k H) f g 1

/-- `H` is a subalgebra of the double: `(1 ⊗ h) (1 ⊗ x) = 1 ⊗ (h * x)`. -/
theorem mul_inr_inr (h x : H) :
    mul k H (inr k H h) (inr k H x) = inr k H (h * x) := by
  rw [mul_eq_doubleMul]
  exact doubleMul_tmul_one_tmul' (antipodeInv_antipode k H) (antipode_antipodeInv k H) 1 h x

/-- The product on pure tensors, for a decomposition `∑ aᵢ ⊗ bᵢ ⊗ cᵢ` of the iterated coproduct
`∑ h₁ ⊗ h₂ ⊗ h₃` of `h`: `(f ⊗ h) (g ⊗ x) = ∑ (f * g (S⁻¹ cᵢ * · * aᵢ)) ⊗ (bᵢ * x)`. -/
theorem mul_tmul_tmul (f g : Dual k H) (h x : H) {ι : Type*} (s : Finset ι) (a b c : ι → H)
    (hs : ∑ i ∈ s, a i ⊗ₜ[k] (b i ⊗ₜ[k] c i) =
      (Coalgebra.comul (R := k) (A := H)).lTensor H (Coalgebra.comul h)) :
    mul k H (f ⊗ₜ[k] h) (g ⊗ₜ[k] x) =
      ∑ i ∈ s, (f * DrinfeldDouble.translate k H (a i) (c i) g) ⊗ₜ[k] (b i * x) := by
  rw [mul_eq_doubleMul]
  exact doubleMul_tmul_tmul (antipodeInv_antipode k H) (antipode_antipodeInv k H) f g h x s a b
    c hs

/-- The commutation relation of the double, `h f = ∑ ⟨f₁, h₁⟩ ⟨f₃, S⁻¹ h₃⟩ f₂ h₂`: for a
decomposition `∑ aᵢ ⊗ bᵢ ⊗ cᵢ` of the iterated coproduct of `h`,
`(1 ⊗ h) (f ⊗ 1) = ∑ f (S⁻¹ cᵢ * · * aᵢ) ⊗ bᵢ`. -/
theorem mul_inr_inl (f : Dual k H) (h : H) {ι : Type*} (s : Finset ι) (a b c : ι → H)
    (hs : ∑ i ∈ s, a i ⊗ₜ[k] (b i ⊗ₜ[k] c i) =
      (Coalgebra.comul (R := k) (A := H)).lTensor H (Coalgebra.comul h)) :
    mul k H (inr k H h) (inl k H f) =
      ∑ i ∈ s, DrinfeldDouble.translate k H (a i) (c i) f ⊗ₜ[k] b i := by
  rw [mul_eq_doubleMul]
  exact doubleMul_one_tmul_tmul_one (antipodeInv_antipode k H) (antipode_antipodeInv k H) f h s
    a b c hs

/-- The defining relation of the double in the source, (7.46) of Etingof, Gelaki, Nikshych and
Ostrik, `f h = ∑ ⟨f₁, S⁻¹ h₁⟩ ⟨f₃, h₃⟩ h₂ f₂`: for a decomposition `∑ aᵢ ⊗ bᵢ ⊗ cᵢ` of the
iterated coproduct of `h`, `f ⊗ h = ∑ (1 ⊗ bᵢ) (f (cᵢ * · * S⁻¹ aᵢ) ⊗ 1)`. -/
theorem tmul_eq_sum_mul_inr_inl (f : Dual k H) (h : H) {ι : Type*} (s : Finset ι)
    (a b c : ι → H)
    (hs : ∑ i ∈ s, a i ⊗ₜ[k] (b i ⊗ₜ[k] c i) =
      (Coalgebra.comul (R := k) (A := H)).lTensor H (Coalgebra.comul h)) :
    f ⊗ₜ[k] h =
      ∑ i ∈ s, mul k H (inr k H (b i))
        (inl k H (Hopf.translate k (c i) (antipodeInv k H (a i)) f)) := by
  rw [mul_eq_doubleMul]
  exact tmul_eq_sum_doubleMul_translate (antipodeInv_antipode k H) (antipode_antipodeInv k H) f
    s a b c hs

/-- The relation of the double in the first form of Exercise 7.14.7 of the source,
`∑ ⟨f₂, S⁻¹ h₂⟩ f₁ h₁ = ∑ ⟨f₁, S⁻¹ h₁⟩ h₂ f₂`: for a decomposition `∑ aᵢ ⊗ bᵢ` of the
coproduct of `h`, `∑ f (S⁻¹ bᵢ * ·) ⊗ aᵢ = ∑ (1 ⊗ bᵢ) (f (· * S⁻¹ aᵢ) ⊗ 1)`. -/
theorem sum_translate_tmul_eq_sum_mul_inr_inl (f : Dual k H) (h : H) {ι : Type*}
    (s : Finset ι) (a b : ι → H) (hs : ∑ i ∈ s, a i ⊗ₜ[k] b i = Coalgebra.comul h) :
    ∑ i ∈ s, Hopf.translate k (antipodeInv k H (b i)) 1 f ⊗ₜ[k] a i =
      ∑ i ∈ s, mul k H (inr k H (b i))
        (inl k H (Hopf.translate k 1 (antipodeInv k H (a i)) f)) := by
  rw [mul_eq_doubleMul]
  exact sum_translate_tmul_eq_sum_doubleMul_translate (antipodeInv_antipode k H)
    (antipode_antipodeInv k H) f s a b hs

/-- The relation of the double without the antipode, `∑ h₁ f (h₂ ·) = ∑ f (· h₁) h₂`: for a
decomposition `∑ aᵢ ⊗ cᵢ` of the coproduct of `h`,
`∑ (1 ⊗ aᵢ) (f (cᵢ * ·) ⊗ 1) = ∑ f (· * aᵢ) ⊗ cᵢ`. -/
theorem sum_mul_inr_inl_translate (f : Dual k H) (h : H) {ι : Type*} (s : Finset ι)
    (a c : ι → H) (hs : ∑ i ∈ s, a i ⊗ₜ[k] c i = Coalgebra.comul h) :
    ∑ i ∈ s, mul k H (inr k H (a i)) (inl k H (Hopf.translate k (c i) 1 f)) =
      ∑ i ∈ s, Hopf.translate k 1 (a i) f ⊗ₜ[k] c i := by
  have h1 := sum_inr_mul_inl_translate k H f s a c hs
  simp only [DrinfeldDouble.inl_mul_inr] at h1
  exact h1

/-- The multiplication map `H ⊗ H* → D(H)`, `h ⊗ f ↦ (1 ⊗ h) (f ⊗ 1)`, is bijective: the
products of an element and a form, in this order too, give an isomorphism of vector spaces. -/
theorem bijective_lift_mul_inr_inl :
    Function.Bijective (TensorProduct.lift ((mul k H).compl₁₂ (inr k H) (inl k H))) :=
  mulInrInl_bijective k H

/-- The product of the double is associative. -/
theorem mul_assoc (s t u : Carrier k H) :
    mul k H (mul k H s t) u = mul k H s (mul k H t u) :=
  mul_mul k H s t u

/-- `1 ⊗ 1` is a left unit. -/
theorem mul_one_tmul_one_left (s : Carrier k H) :
    mul k H ((1 : Dual k H) ⊗ₜ[k] (1 : H)) s = s :=
  mul_inl_one_left k H s

/-- `1 ⊗ 1` is a right unit. -/
theorem mul_one_tmul_one_right (s : Carrier k H) :
    mul k H s ((1 : Dual k H) ⊗ₜ[k] (1 : H)) = s :=
  mul_inl_one_right k H s

/-! ### The inclusions -/

omit [FiniteDimensional k H] in
/-- The inclusion of the dual is injective. -/
theorem inl_injective : Function.Injective (inl k H) :=
  Function.LeftInverse.injective
    (g := fun d => TensorProduct.rid k (Dual k H)
      ((Coalgebra.counit (R := k) (A := H)).lTensor (Dual k H) d))
    fun f => by
      change TensorProduct.rid k (Dual k H)
        ((Coalgebra.counit (R := k) (A := H)).lTensor (Dual k H) (f ⊗ₜ[k] (1 : H))) = f
      simp

omit [FiniteDimensional k H] in
/-- The inclusion of `H` is injective. -/
theorem inr_injective : Function.Injective (inr k H) :=
  Function.LeftInverse.injective
    (g := fun d => TensorProduct.lid k H ((Dual.counit k H).rTensor H d))
    fun h => by
      change TensorProduct.lid k H ((Dual.counit k H).rTensor H ((1 : Dual k H) ⊗ₜ[k] h)) = h
      simp [Dual.counit_apply, Dual.one_apply]

/-! ### The coproduct -/

/-- The coproduct on pure tensors: if `Δ f = ∑ f₁ᵢ ⊗ f₂ᵢ` in the dual and `Δ h = ∑ h₁ⱼ ⊗ h₂ⱼ`,
then `Δ (f ⊗ h) = ∑ (f₂ᵢ ⊗ h₁ⱼ) ⊗ (f₁ᵢ ⊗ h₂ⱼ)`. -/
theorem comul_tmul (f : Dual k H) (h : H) {ι κ : Type*} (s : Finset ι) (f₁ f₂ : ι → Dual k H)
    (hf : ∑ i ∈ s, f₁ i ⊗ₜ[k] f₂ i = Dual.comul k H f) (t : Finset κ) (h₁ h₂ : κ → H)
    (hh : ∑ j ∈ t, h₁ j ⊗ₜ[k] h₂ j = Coalgebra.comul h) :
    comul k H (f ⊗ₜ[k] h) =
      ∑ i ∈ s, ∑ j ∈ t, (f₂ i ⊗ₜ[k] h₁ j) ⊗ₜ[k] (f₁ i ⊗ₜ[k] h₂ j) := by
  have h1 : comul k H (f ⊗ₜ[k] h) =
      TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H
        ((TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H f)) ⊗ₜ[k]
          (Coalgebra.comul (R := k) h)) := rfl
  rw [h1, ← hf, ← hh]
  simp only [map_sum, TensorProduct.comm_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    TensorProduct.tensorTensorTensorComm_tmul]
  rw [Finset.sum_comm]

/-- On the forms the coproduct of the double is the opposite of the coproduct of the dual: the
dual sits in the double with the opposite coproduct. -/
theorem comul_inl (f : Dual k H) :
    comul k H (inl k H f) =
      TensorProduct.map (inl k H) (inl k H)
        (TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H f)) := by
  have h1 : comul k H (inl k H f) =
      TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H
        ((TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H f)) ⊗ₜ[k]
          ((1 : H) ⊗ₜ[k] (1 : H))) := by
    change TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H
        ((TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H f)) ⊗ₜ[k]
          (Coalgebra.comul (R := k) (1 : H))) = _
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  have h2 : (TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H).toLinearMap ∘ₗ
      (TensorProduct.mk k (Dual k H ⊗[k] Dual k H) (H ⊗[k] H)).flip ((1 : H) ⊗ₜ[k] (1 : H)) =
      TensorProduct.map (inl k H) (inl k H) :=
    TensorProduct.ext' fun a b => rfl
  rw [h1]
  exact LinearMap.congr_fun h2 _

/-- On `H` the coproduct of the double is the coproduct of `H`. -/
theorem comul_inr (h : H) :
    comul k H (inr k H h) = TensorProduct.map (inr k H) (inr k H) (Coalgebra.comul h) := by
  have h1 : comul k H (inr k H h) =
      TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H
        (((1 : Dual k H) ⊗ₜ[k] (1 : Dual k H)) ⊗ₜ[k] (Coalgebra.comul (R := k) h)) := by
    change TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H
        ((TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H 1)) ⊗ₜ[k]
          (Coalgebra.comul (R := k) h)) = _
    rw [Dual.comul_one, Algebra.TensorProduct.one_def, TensorProduct.comm_tmul]
  have h2 : (TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H).toLinearMap ∘ₗ
      TensorProduct.mk k (Dual k H ⊗[k] Dual k H) (H ⊗[k] H)
        ((1 : Dual k H) ⊗ₜ[k] (1 : Dual k H)) =
      TensorProduct.map (inr k H) (inr k H) :=
    TensorProduct.ext' fun a b => rfl
  rw [h1]
  exact LinearMap.congr_fun h2 _

/-- The coproduct of the double is coassociative. -/
theorem comul_coassoc :
    (TensorProduct.assoc k (Carrier k H) (Carrier k H)
        (Carrier k H)).toLinearMap ∘ₗ (comul k H).rTensor (Carrier k H) ∘ₗ
        comul k H =
      (comul k H).lTensor (Carrier k H) ∘ₗ comul k H :=
  DrinfeldDouble.comul_coassoc k H

/-- The coproduct of the double is multiplicative: `Δ (s t) = Δ s · Δ t`, the product of
`D(H) ⊗ D(H)` being taken factor by factor. -/
theorem comul_mul (s t : Carrier k H) :
    comul k H (mul k H s t) =
      TensorProduct.map₂ (mul k H) (mul k H) (comul k H s) (comul k H t) := by
  have h := DrinfeldDouble.comul_mul k H s t
  rw [tmul_mul_eq_map₂] at h
  exact h

/-- The coproduct of the unit is `1 ⊗ 1`. -/
theorem comul_one_tmul_one :
    comul k H ((1 : Dual k H) ⊗ₜ[k] (1 : H)) =
      ((1 : Dual k H) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] ((1 : Dual k H) ⊗ₜ[k] (1 : H)) :=
  DrinfeldDouble.comul_one k H

/-! ### The counit -/

omit [FiniteDimensional k H] in
/-- The counit on pure tensors: `ε (f ⊗ h) = f 1 * ε h`. -/
theorem counit_tmul (f : Dual k H) (h : H) :
    counit k H (f ⊗ₜ[k] h) = f 1 * Coalgebra.counit (R := k) h := rfl

omit [FiniteDimensional k H] in
/-- On the forms the counit of the double is evaluation at `1`, the counit of the dual. -/
theorem counit_inl (f : Dual k H) : counit k H (inl k H f) = f 1 := by
  change f 1 * Coalgebra.counit (R := k) (1 : H) = f 1
  simp

omit [FiniteDimensional k H] in
/-- On `H` the counit of the double is the counit of `H`. -/
theorem counit_inr (h : H) : counit k H (inr k H h) = Coalgebra.counit (R := k) h := by
  change (1 : Dual k H) 1 * Coalgebra.counit (R := k) h = _
  simp [Dual.one_apply]

/-- The counit of the double is a left counit for the coproduct. -/
theorem rTensor_counit_comp_comul :
    (counit k H).rTensor (Carrier k H) ∘ₗ comul k H =
      TensorProduct.mk k k (Carrier k H) 1 :=
  DrinfeldDouble.rTensor_counit_comp_comul k H

/-- The counit of the double is a right counit for the coproduct. -/
theorem lTensor_counit_comp_comul :
    (counit k H).lTensor (Carrier k H) ∘ₗ comul k H =
      (TensorProduct.mk k (Carrier k H) k).flip 1 :=
  DrinfeldDouble.lTensor_counit_comp_comul k H

/-- The counit of the double is multiplicative. -/
theorem counit_mul (s t : Carrier k H) :
    counit k H (mul k H s t) = counit k H s * counit k H t :=
  DrinfeldDouble.counit_mul k H s t

/-- The counit of a product `h f` of an element and a form is `ε h * f 1`. This fails if the
antipode replaces its inverse in the commutation relation. -/
theorem counit_mul_inr_inl (h : H) (f : Dual k H) :
    counit k H (mul k H (inr k H h) (inl k H f)) = Coalgebra.counit (R := k) h * f 1 := by
  rw [counit_mul, counit_inr, counit_inl]

/-- The counit of a product `f h` of a form and an element is `f 1 * ε h`; it is not the value
`f h` of the form on the element. -/
theorem counit_mul_inl_inr (f : Dual k H) (h : H) :
    counit k H (mul k H (inl k H f) (inr k H h)) = f 1 * Coalgebra.counit (R := k) h := by
  rw [counit_mul, counit_inr, counit_inl]

/-! ### The antipode -/

/-- The antipode on pure tensors: `S (f ⊗ h) = (1 ⊗ S h) (f ∘ S⁻¹ ⊗ 1)`. -/
theorem antipode_tmul (f : Dual k H) (h : H) :
    antipode k H (f ⊗ₜ[k] h) =
      mul k H (inr k H (HopfAlgebra.antipode k h))
        (inl k H ((Dual.linearEquiv k H).symm
          ((Dual.linearEquiv k H f) ∘ₗ antipodeInv k H))) := rfl

/-- On `H` the antipode of the double is the antipode of `H`. -/
theorem antipode_inr (h : H) :
    antipode k H (inr k H h) = inr k H (HopfAlgebra.antipode k h) := by
  have h1 : (Dual.linearEquiv k H).symm
      ((Dual.linearEquiv k H (1 : Dual k H)) ∘ₗ antipodeInv k H) = 1 := by
    refine Dual.ext fun y => ?_
    change Coalgebra.counit (R := k) (antipodeInv k H y) = Coalgebra.counit (R := k) y
    exact counit_antipodeInv (antipode_antipodeInv k H) y
  have h2 : antipode k H (inr k H h) =
      mul k H (inr k H (HopfAlgebra.antipode k h))
        (inl k H ((Dual.linearEquiv k H).symm
          ((Dual.linearEquiv k H (1 : Dual k H)) ∘ₗ antipodeInv k H))) := rfl
  rw [h2, h1]
  exact mul_inl_one_right k H _

/-- On the forms the antipode of the double is `f ↦ f ∘ S⁻¹`. -/
theorem antipode_inl (f : Dual k H) :
    antipode k H (inl k H f) =
      inl k H ((Dual.linearEquiv k H).symm ((Dual.linearEquiv k H f) ∘ₗ antipodeInv k H)) := by
  have h2 : antipode k H (inl k H f) =
      mul k H (inr k H (HopfAlgebra.antipode k (1 : H)))
        (inl k H ((Dual.linearEquiv k H).symm
          ((Dual.linearEquiv k H f) ∘ₗ antipodeInv k H))) := rfl
  rw [h2, HopfAlgebra.antipode_one]
  exact mul_inl_one_left k H _

/-- On the forms the antipode of the double is the inverse of the antipode `f ↦ f ∘ S` of the
dual: it is the antipode of the dual with the opposite coproduct. -/
theorem antipode_inl_antipode (f : Dual k H) :
    antipode k H (inl k H (Dual.antipode k H f)) = inl k H f := by
  rw [antipode_inl]
  congr 1
  refine Dual.ext fun y => ?_
  change f (HopfAlgebra.antipode k (antipodeInv k H y)) = f y
  rw [antipode_antipodeInv]

/-- The antipode identity `∑ S (s₁) s₂ = ε (s) 1` in the double. -/
theorem lift_mul_rTensor_antipode_comul :
    TensorProduct.lift (mul k H) ∘ₗ (antipode k H).rTensor (Carrier k H) ∘ₗ comul k H =
      LinearMap.toSpanSingleton k (Carrier k H) (inl k H 1) ∘ₗ counit k H := by
  rw [← mul'_eq_lift_mul, ← linearMap_eq_toSpanSingleton]
  exact DrinfeldDouble.mul_antipode_rTensor_comul k H

/-- The antipode identity `∑ s₁ S (s₂) = ε (s) 1` in the double. -/
theorem lift_mul_lTensor_antipode_comul :
    TensorProduct.lift (mul k H) ∘ₗ (antipode k H).lTensor (Carrier k H) ∘ₗ comul k H =
      LinearMap.toSpanSingleton k (Carrier k H) (inl k H 1) ∘ₗ counit k H := by
  rw [← mul'_eq_lift_mul, ← linearMap_eq_toSpanSingleton]
  exact DrinfeldDouble.mul_antipode_lTensor_comul k H

/-- The antipode of the double reverses products. -/
theorem antipode_mul (s t : Carrier k H) :
    antipode k H (mul k H s t) = mul k H (antipode k H t) (antipode k H s) :=
  HopfAlgebra.antipode_mul_antidistrib (R := k) s t

/-- The antipode of the double is bijective. -/
theorem antipode_bijective : Function.Bijective (antipode k H) :=
  Hopf.antipode_bijective k (Carrier k H)

end General

/-! ### Group algebras -/

section MonoidAlgebra

variable (k : Type*) [Field k] {G : Type*} [Group G] [Finite G]

/-- In a group algebra the inverse of the antipode sends `g` to `g⁻¹`. -/
theorem antipodeInv_single (g : G) :
    antipodeInv k (MonoidAlgebra k G) (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single g⁻¹ 1 := by
  have h : HopfAlgebra.antipode k (MonoidAlgebra.single g⁻¹ (1 : k)) =
      MonoidAlgebra.single g 1 := by
    rw [MonoidAlgebra.antipode_single, inv_inv, HopfAlgebra.antipode_one]
  rw [← h, DrinfeldDouble.antipodeInv_antipode]

/-- In the double of a group algebra, `g f = f (g⁻¹ · g) g` for a group element `g` and a
function `f`: the group acts on the functions by conjugation. -/
theorem mul_inr_single_inl (g : G) (f : Dual k (MonoidAlgebra k G)) :
    mul k (MonoidAlgebra k G) (inr k _ (MonoidAlgebra.single g 1)) (inl k _ f) =
      Hopf.translate k (MonoidAlgebra.single g⁻¹ 1) (MonoidAlgebra.single g 1) f ⊗ₜ[k]
        MonoidAlgebra.single g 1 := by
  rw [mul_inr_inl k (MonoidAlgebra k G) f (MonoidAlgebra.single g 1) {()}
    (fun _ => MonoidAlgebra.single g 1) (fun _ => MonoidAlgebra.single g 1)
    (fun _ => MonoidAlgebra.single g 1) (by simp), Finset.sum_singleton, translate_eq,
    antipodeInv_single]

omit [Finite G] in
/-- The value of the conjugated function `f (g⁻¹ · g)` at a group element `y` is
`f (g⁻¹ y g)`. -/
theorem translate_single_apply (g y : G) (f : Dual k (MonoidAlgebra k G)) :
    Hopf.translate k (MonoidAlgebra.single g⁻¹ 1) (MonoidAlgebra.single g 1) f
        (MonoidAlgebra.single y 1) = f (MonoidAlgebra.single (g⁻¹ * y * g) 1) := by
  rw [Hopf.translate_apply, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    mul_one, mul_one]

end MonoidAlgebra

/-! ### Sweedler's Hopf algebra -/

section Sweedler

variable (k : Type*) [Field k]

/-- In Sweedler's Hopf algebra `S⁻¹ g = g`. -/
theorem antipodeInv_g : antipodeInv k (Sweedler k) Sweedler.g = Sweedler.g := by
  have h : HopfAlgebra.antipode k (Sweedler.g : Sweedler k) = Sweedler.g := Sweedler.antipode_g
  conv_lhs => rw [← h]
  exact DrinfeldDouble.antipodeInv_antipode k _ _

/-- In Sweedler's Hopf algebra `S⁻¹ x = -(g x)`, while `S x = g x`. -/
theorem antipodeInv_x : antipodeInv k (Sweedler k) Sweedler.x = -Sweedler.gx := by
  have h : HopfAlgebra.antipode k (-(Sweedler.gx : Sweedler k)) = Sweedler.x := by
    rw [map_neg, Sweedler.antipode_gx, neg_neg]
  conv_lhs => rw [← h]
  exact DrinfeldDouble.antipodeInv_antipode k _ _

/-- In the double of Sweedler's Hopf algebra, where `Δ x = x ⊗ g + 1 ⊗ x`,
`x f = f (g · x) g + f (g ·) x - f (g x ·) 1`. The sign of the last term comes from
`S⁻¹ x = -(g x)`; with `S x = g x` it would be `+`. -/
theorem mul_inr_x_inl (f : Dual k (Sweedler k)) :
    mul k (Sweedler k) (inr k _ Sweedler.x) (inl k _ f) =
      Hopf.translate k Sweedler.g Sweedler.x f ⊗ₜ[k] Sweedler.g +
        Hopf.translate k Sweedler.g 1 f ⊗ₜ[k] Sweedler.x -
        Hopf.translate k Sweedler.gx 1 f ⊗ₜ[k] 1 := by
  have hneg : Hopf.translate k (-(Sweedler.gx : Sweedler k)) 1 f =
      -Hopf.translate k Sweedler.gx 1 f := by
    refine Dual.ext fun y => ?_
    rw [Dual.neg_apply, Hopf.translate_apply, Hopf.translate_apply, neg_mul, neg_mul, map_neg]
  rw [mul_inr_inl k (Sweedler k) f Sweedler.x (Finset.univ : Finset (Fin 3))
    ![Sweedler.x, 1, 1] ![Sweedler.g, Sweedler.x, 1] ![Sweedler.g, Sweedler.g, Sweedler.x]
    (by simp [Fin.sum_univ_three, TensorProduct.tmul_add, add_assoc])]
  simp only [Fin.sum_univ_three, translate_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, antipodeInv_g, antipodeInv_x, hneg,
    TensorProduct.neg_tmul]
  exact (sub_eq_add_neg _ _).symm

/-- In the double of Sweedler's Hopf algebra, `x 1* = g* x` for the coordinate forms `1*` and
`g*` along `1` and `g`. -/
theorem mul_inr_x_inl_coeffOne :
    mul k (Sweedler k) (inr k _ Sweedler.x)
        (inl k _ ((Dual.linearEquiv k _).symm Sweedler.coeffOneLin)) =
      (Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffGLin ⊗ₜ[k] Sweedler.x := by
  have h1 : Hopf.translate k Sweedler.g Sweedler.x
      ((Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffOneLin) = 0 := by
    refine Dual.ext fun y => ?_
    rw [Hopf.translate_apply, Dual.linearEquiv_symm_apply]
    simp
  have h2 : Hopf.translate k Sweedler.g 1
      ((Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffOneLin) =
      (Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffGLin := by
    refine Dual.ext fun y => ?_
    rw [Hopf.translate_apply, Dual.linearEquiv_symm_apply, Dual.linearEquiv_symm_apply]
    simp
  have h3 : Hopf.translate k Sweedler.gx 1
      ((Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffOneLin) = 0 := by
    refine Dual.ext fun y => ?_
    rw [Hopf.translate_apply, Dual.linearEquiv_symm_apply]
    simp
  rw [mul_inr_x_inl, h1, h2, h3, TensorProduct.zero_tmul, TensorProduct.zero_tmul, zero_add]
  exact sub_zero _

/-- The double of Sweedler's Hopf algebra is not the tensor product of the algebras `H*` and
`H`: the element `x` and the coordinate form `1*` do not commute. -/
theorem mul_inr_x_inl_ne :
    mul k (Sweedler k) (inr k _ Sweedler.x)
        (inl k _ ((Dual.linearEquiv k _).symm Sweedler.coeffOneLin)) ≠
      mul k (Sweedler k) (inl k _ ((Dual.linearEquiv k _).symm Sweedler.coeffOneLin))
        (inr k _ Sweedler.x) := by
  rw [mul_inr_x_inl_coeffOne, mul_inl_inr]
  intro h
  have h' := congrArg ((TensorProduct.lid k k).toLinearMap ∘ₗ
    TensorProduct.map (Dual.counit k (Sweedler k)) Sweedler.coeffXLin) h
  simp [Dual.counit_apply, Dual.linearEquiv_symm_apply] at h'

end Sweedler

end Hopf.DrinfeldDoubleSanity
