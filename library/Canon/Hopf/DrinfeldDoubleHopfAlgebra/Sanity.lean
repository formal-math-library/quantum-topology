/-
Tests for the Drinfeld double of a finite-dimensional Hopf algebra and for its R-matrix.
-/
import Canon.Hopf.DrinfeldDoubleHopfAlgebra
import Canon.Hopf.DrinfeldDouble.Sanity
import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Lemmas.Hopf.GroupDouble
import Canon.Lemmas.Hopf.Dual
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.Hopf.Sweedler
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Tests for the Drinfeld double and its R-matrix

`H` is a finite-dimensional Hopf algebra over a field `k`, with antipode `S`; `inl` and `inr`
are the inclusions `f ↦ f ⊗ 1` of the dual and `h ↦ 1 ⊗ h` of `H` into `H* ⊗ H`.

* The Hopf algebra `Hopf.DrinfeldDouble k H`: its dimension is `(dim H)²`; the dual and `H` are
  subalgebras and `f ⊗ h` is the product of `f` and `h`; the defining relation (7.46) of the
  source, the two forms of it in Exercise 7.14.7 and the product (7.47) of two general elements;
  the multiplication map `H ⊗ H* → D(H)` is bijective; the coproduct, the counit and the antipode
  restrict to those of `H` and to those of the dual with the opposite coproduct, and the forms
  keep their own coproduct only when `H` is commutative; in the double of a group algebra the
  group acts on the functions by conjugation, with the antipode and counit of the literature; the
  double of Sweedler's Hopf algebra is not the tensor product algebra, and the identity of
  `H* ⊗ H` is no morphism of Hopf algebras from it to the tensor product of the Hopf algebras `H*`
  and `H`, while `h ↦ 1 ⊗ h` is a morphism of Hopf algebras from `H` to the double; every
  morphism of Hopf algebras out of the double carries the forms with the opposite of their
  coproduct, and out of the double of Sweedler's Hopf algebra the relation `x 1* = g* x`.
* The R-matrix `Hopf.DrinfeldDouble.rMatrix`: the formula `∑ (1 ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` in every
  basis; for a group algebra it is `∑ g ⊗ δ_g`; it is a universal R-matrix with inverse
  `(S ⊗ id) R`, the double is factorizable, and it is not triangular when `dim H > 1`.
-/

namespace Hopf.DrinfeldDoubleHopfAlgebraSanity

open TensorProduct DrinfeldDouble CategoryTheory

section General

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-! ### The algebra -/

/-- The dimension of the Drinfeld double is `(dim H)²`. -/
theorem finrank_drinfeldDouble :
    Module.finrank k (DrinfeldDouble k H) = Module.finrank k H ^ 2 := by
  have h1 : Module.finrank k (DrinfeldDouble k H) =
      Module.finrank k (Dual k H) * Module.finrank k H :=
    Module.finrank_tensorProduct
  rw [h1, (Dual.linearEquiv k H).finrank_eq, Subspace.dual_finrank_eq, sq]

/-- The dual is a subalgebra of the double: `f ↦ f ⊗ 1` is an injective homomorphism of
algebras. -/
theorem exists_algHom_eq_tmul_one :
    ∃ φ : Dual k H →ₐ[k] DrinfeldDouble k H,
      Function.Injective φ ∧ ∀ f, φ f = f ⊗ₜ[k] (1 : H) :=
  ⟨AlgHom.ofLinearMap (inl k H) (inl_one k H) fun f g => (inl_mul_inl k H f g).symm,
    DrinfeldDoubleSanity.inl_injective k H, fun _ => rfl⟩

/-- `H` is a subalgebra of the double: `h ↦ 1 ⊗ h` is an injective homomorphism of algebras. -/
theorem exists_algHom_eq_one_tmul :
    ∃ ψ : H →ₐ[k] DrinfeldDouble k H,
      Function.Injective ψ ∧ ∀ h, ψ h = (1 : Dual k H) ⊗ₜ[k] h :=
  ⟨AlgHom.ofLinearMap (inr k H) (inr_one k H) fun h x => (inr_mul_inr k H h x).symm,
    DrinfeldDoubleSanity.inr_injective k H, fun _ => rfl⟩

/-- The pure tensor `f ⊗ h` is the product of the form `f` and the element `h`, in this
order. -/
theorem mul_inl_inr (f : Dual k H) (h : H) :
    LinearMap.mul k (DrinfeldDouble k H) (inl k H f) (inr k H h) = f ⊗ₜ[k] h :=
  DrinfeldDouble.inl_mul_inr k H f h

/-- The defining relation of the double in the source, (7.46) of Etingof, Gelaki, Nikshych and
Ostrik, `f h = ∑ ⟨f₁, S⁻¹ h₁⟩ ⟨f₃, h₃⟩ h₂ f₂`: for a decomposition `∑ aᵢ ⊗ bᵢ ⊗ cᵢ` of the
iterated coproduct of `h`, `f h = ∑ bᵢ f (cᵢ * · * S⁻¹ aᵢ)`. -/
theorem mul_inl_inr_eq_sum (f : Dual k H) (h : H) {ι : Type*} (s : Finset ι) (a b c : ι → H)
    (hs : ∑ i ∈ s, a i ⊗ₜ[k] (b i ⊗ₜ[k] c i) =
      (Coalgebra.comul (R := k) (A := H)).lTensor H (Coalgebra.comul h)) :
    LinearMap.mul k (DrinfeldDouble k H) (inl k H f) (inr k H h) =
      ∑ i ∈ s, LinearMap.mul k (DrinfeldDouble k H) (inr k H (b i))
        (inl k H (Hopf.translate k (c i) (antipodeInv k H (a i)) f)) :=
  (DrinfeldDouble.inl_mul_inr k H f h).trans
    (DrinfeldDoubleSanity.tmul_eq_sum_mul_inr_inl k H f h s a b c hs)

/-- The relation of the double in the second form of Exercise 7.14.7 of the source,
`h f = ∑ ⟨f₁, h₁⟩ ⟨f₃, S⁻¹ h₃⟩ f₂ h₂`: for a decomposition `∑ aᵢ ⊗ bᵢ ⊗ cᵢ` of the iterated
coproduct of `h`, `h f = ∑ f (S⁻¹ cᵢ * · * aᵢ) bᵢ`. -/
theorem mul_inr_inl_eq_sum (f : Dual k H) (h : H) {ι : Type*} (s : Finset ι) (a b c : ι → H)
    (hs : ∑ i ∈ s, a i ⊗ₜ[k] (b i ⊗ₜ[k] c i) =
      (Coalgebra.comul (R := k) (A := H)).lTensor H (Coalgebra.comul h)) :
    LinearMap.mul k (DrinfeldDouble k H) (inr k H h) (inl k H f) =
      ∑ i ∈ s, LinearMap.mul k (DrinfeldDouble k H)
        (inl k H (Hopf.translate k (antipodeInv k H (c i)) (a i) f)) (inr k H (b i)) :=
  (DrinfeldDoubleSanity.mul_inr_inl k H f h s a b c hs).trans
    (Finset.sum_congr rfl fun i _ => (DrinfeldDouble.inl_mul_inr k H _ (b i)).symm)

/-- The relation of the double in the first form of Exercise 7.14.7 of the source,
`∑ ⟨f₂, S⁻¹ h₂⟩ f₁ h₁ = ∑ ⟨f₁, S⁻¹ h₁⟩ h₂ f₂`: for a decomposition `∑ aᵢ ⊗ bᵢ` of the
coproduct of `h`, `∑ f (S⁻¹ bᵢ * ·) aᵢ = ∑ bᵢ f (· * S⁻¹ aᵢ)`. -/
theorem sum_mul_inl_inr_eq_sum_mul_inr_inl (f : Dual k H) (h : H) {ι : Type*} (s : Finset ι)
    (a b : ι → H) (hs : ∑ i ∈ s, a i ⊗ₜ[k] b i = Coalgebra.comul h) :
    ∑ i ∈ s, LinearMap.mul k (DrinfeldDouble k H)
        (inl k H (Hopf.translate k (antipodeInv k H (b i)) 1 f)) (inr k H (a i)) =
      ∑ i ∈ s, LinearMap.mul k (DrinfeldDouble k H) (inr k H (b i))
        (inl k H (Hopf.translate k 1 (antipodeInv k H (a i)) f)) :=
  (Finset.sum_congr rfl fun i _ => DrinfeldDouble.inl_mul_inr k H _ (a i)).trans
    (DrinfeldDoubleSanity.sum_translate_tmul_eq_sum_mul_inr_inl k H f h s a b hs)

/-- The product of two general elements, (7.47) of the source: for a decomposition
`∑ aᵢ ⊗ bᵢ ⊗ cᵢ` of the iterated coproduct of `h`,
`(f ⊗ h) (g ⊗ x) = ∑ (f * g (S⁻¹ cᵢ * · * aᵢ)) ⊗ (bᵢ * x)`. -/
theorem mul_tmul_tmul (f g : Dual k H) (h x : H) {ι : Type*} (s : Finset ι) (a b c : ι → H)
    (hs : ∑ i ∈ s, a i ⊗ₜ[k] (b i ⊗ₜ[k] c i) =
      (Coalgebra.comul (R := k) (A := H)).lTensor H (Coalgebra.comul h)) :
    LinearMap.mul k (DrinfeldDouble k H) (f ⊗ₜ[k] h) (g ⊗ₜ[k] x) =
      ∑ i ∈ s, (f * Hopf.translate k (antipodeInv k H (c i)) (a i) g) ⊗ₜ[k] (b i * x) :=
  DrinfeldDoubleSanity.mul_tmul_tmul k H f g h x s a b c hs

/-- The multiplication map `H ⊗ H* → D(H)`, `h ⊗ f ↦ h f`, is an isomorphism of vector
spaces. -/
theorem bijective_lift_mul_inr_inl :
    Function.Bijective
      (TensorProduct.lift ((LinearMap.mul k (DrinfeldDouble k H)).compl₁₂ (inr k H) (inl k H))) :=
  mulInrInl_bijective k H

/-! ### The coproduct, the counit and the antipode -/

/-- `H` is a subcoalgebra of the double: `Δ (1 ⊗ h) = ∑ (1 ⊗ h₁) ⊗ (1 ⊗ h₂)`. -/
theorem comul_inr (h : H) :
    Coalgebra.comul (R := k) (A := DrinfeldDouble k H) (inr k H h) =
      TensorProduct.map (inr k H) (inr k H) (Coalgebra.comul (R := k) h) :=
  DrinfeldDouble.comul_inr k H h

/-- The dual sits in the double with the opposite of its coproduct:
`Δ (f ⊗ 1) = ∑ (f₂ ⊗ 1) ⊗ (f₁ ⊗ 1)`. -/
theorem comul_inl (f : Dual k H) :
    Coalgebra.comul (R := k) (A := DrinfeldDouble k H) (inl k H f) =
      TensorProduct.map (inl k H) (inl k H)
        (TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H f)) :=
  DrinfeldDouble.comul_inl k H f

/-- The opposite coproduct of the dual is essential: if the coproduct of the double restricts
to the coproduct of the dual itself on every form, then `H` is commutative. -/
theorem mul_comm_of_comul_inl
    (hc : ∀ f : Dual k H, Coalgebra.comul (R := k) (A := DrinfeldDouble k H) (inl k H f) =
      TensorProduct.map (inl k H) (inl k H) (Dual.comul k H f)) (a b : H) :
    a * b = b * a := by
  have retract : ∀ u : Dual k H ⊗[k] Dual k H,
      TensorProduct.map
          ((TensorProduct.rid k (Dual k H)).toLinearMap ∘ₗ
            (Coalgebra.counit (R := k) (A := H)).lTensor (Dual k H))
          ((TensorProduct.rid k (Dual k H)).toLinearMap ∘ₗ
            (Coalgebra.counit (R := k) (A := H)).lTensor (Dual k H))
          (TensorProduct.map (inl k H) (inl k H) u) = u := by
    have h1 : TensorProduct.map
          ((TensorProduct.rid k (Dual k H)).toLinearMap ∘ₗ
            (Coalgebra.counit (R := k) (A := H)).lTensor (Dual k H))
          ((TensorProduct.rid k (Dual k H)).toLinearMap ∘ₗ
            (Coalgebra.counit (R := k) (A := H)).lTensor (Dual k H)) ∘ₗ
        TensorProduct.map (inl k H) (inl k H) = LinearMap.id := by
      refine TensorProduct.ext' fun a b => ?_
      change (TensorProduct.rid k (Dual k H)
          ((Coalgebra.counit (R := k) (A := H)).lTensor (Dual k H) (a ⊗ₜ[k] (1 : H)))) ⊗ₜ[k]
        (TensorProduct.rid k (Dual k H)
          ((Coalgebra.counit (R := k) (A := H)).lTensor (Dual k H) (b ⊗ₜ[k] (1 : H)))) = _
      simp
    exact fun u => LinearMap.congr_fun h1 u
  have key : ∀ f : Dual k H, f (a * b) = f (b * a) := fun f => by
    have h2 := (hc f).symm.trans (DrinfeldDouble.comul_inl k H f)
    have h3 : Dual.comul k H f =
        TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H f) :=
      (retract _).symm.trans ((congrArg _ h2).trans (retract _))
    have h4 := congrArg (fun t => Dual.dualDistrib k H t (a ⊗ₜ[k] b)) h3
    simp only [Dual.dualDistrib_comm_tmul, Dual.dualDistrib_comul_tmul] at h4
    exact h4
  have h0 : a * b - b * a = 0 := (Module.forall_dual_apply_eq_zero_iff k _).mp fun φ => by
    have h5 := key ((Dual.linearEquiv k H).symm φ)
    rw [Dual.linearEquiv_symm_apply, Dual.linearEquiv_symm_apply] at h5
    rw [map_sub, h5, sub_self]
  exact sub_eq_zero.mp h0

/-- The counit of the double on the forms is evaluation at `1`, the counit of the dual. -/
theorem counit_inl (f : Dual k H) :
    Coalgebra.counit (R := k) (A := DrinfeldDouble k H) (inl k H f) = f 1 :=
  DrinfeldDoubleSanity.counit_inl k H f

/-- The counit of the double on `H` is the counit of `H`. -/
theorem counit_inr (h : H) :
    Coalgebra.counit (R := k) (A := DrinfeldDouble k H) (inr k H h) =
      Coalgebra.counit (R := k) h :=
  DrinfeldDoubleSanity.counit_inr k H h

/-- The antipode of the double restricts to the antipode of `H`. -/
theorem antipode_inr (h : H) :
    HopfAlgebra.antipode k (A := DrinfeldDouble k H) (inr k H h) =
      inr k H (HopfAlgebra.antipode k h) :=
  DrinfeldDoubleSanity.antipode_inr k H h

/-- On the forms the antipode of the double is the inverse of the antipode `f ↦ f ∘ S` of the
dual: it is the antipode of the dual with the opposite coproduct. -/
theorem antipode_inl_antipode (f : Dual k H) :
    HopfAlgebra.antipode k (A := DrinfeldDouble k H) (inl k H (Dual.antipode k H f)) =
      inl k H f :=
  DrinfeldDoubleSanity.antipode_inl_antipode k H f

/-! ### Morphisms of Hopf algebras -/

/-- If the identity of `H* ⊗ H` is a morphism of Hopf algebras from the double to the tensor
product of the Hopf algebras `H*` and `H`, then every element commutes with every form:
`(1 ⊗ h) (f ⊗ 1) = f ⊗ h`. -/
theorem mul_inr_inl_of_hom_tensorProduct
    (φ : DrinfeldDouble k H ⟶ HopfAlgCat.of k (Dual k H ⊗[k] H))
    (hφ : ∀ x : DrinfeldDouble k H, φ.toBialgHom x = x) (f : Dual k H) (h : H) :
    LinearMap.mul k (DrinfeldDouble k H) (inr k H h) (inl k H f) = f ⊗ₜ[k] h := by
  have h1 := map_mul φ.toBialgHom (inr k H h) (inl k H f)
  rw [hφ, hφ, hφ] at h1
  rw [LinearMap.mul_apply']
  refine h1.trans ?_
  change ((1 : Dual k H) ⊗ₜ[k] h) * (f ⊗ₜ[k] (1 : H)) = f ⊗ₜ[k] h
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- Every morphism of Hopf algebras `φ` out of the double carries the forms with the opposite
of their coproduct: `Δ (φ f) = ∑ φ f₂ ⊗ φ f₁`. -/
theorem comul_hom_inl {D : HopfAlgCat k} (φ : DrinfeldDouble k H ⟶ D) (f : Dual k H) :
    Coalgebra.comul (R := k) (φ.toBialgHom (inl k H f)) =
      TensorProduct.map φ.toBialgHom.toLinearMap φ.toBialgHom.toLinearMap
        (TensorProduct.map (inl k H) (inl k H)
          (TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H f))) := by
  rw [← comul_inl k H f]
  exact (CoalgHomClass.map_comp_comul_apply φ.toBialgHom (inl k H f)).symm

/-! ### The R-matrix -/

/-- The R-matrix is `∑ (1 ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` for every basis `eᵢ` of `H`, with dual basis `eⁱ`:
its first leg lies in `H` and its second leg in the dual. -/
theorem rMatrix_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) :
    rMatrix k H =
      ∑ i, inr k H (b i) ⊗ₜ[k] inl k H ((Dual.linearEquiv k H).symm (b.coord i)) :=
  DrinfeldDouble.rMatrix_eq_sum k H b

/-- The Drinfeld double is quasitriangular: the R-matrix is invertible, `R Δ(x) = Δᵒᵖ(x) R`,
`(Δ ⊗ id) R = R₁₃ R₂₃` and `(id ⊗ Δ) R = R₁₃ R₁₂`. -/
theorem isUniversalRMatrix_rMatrix : IsUniversalRMatrix k (rMatrix k H) :=
  DrinfeldDouble.isUniversalRMatrix_rMatrix k H

/-- The inverse of the R-matrix is `(S ⊗ id) R`. -/
theorem antipode_rTensor_rMatrix_mul_rMatrix :
    (HopfAlgebra.antipode k).rTensor (DrinfeldDouble k H) (rMatrix k H) * rMatrix k H = 1 :=
  (DrinfeldDouble.isUniversalRMatrix_rMatrix k H).antipode_rTensor_mul

/-- The Drinfeld double of a Hopf algebra of dimension greater than `1` is not triangular. -/
theorem not_isTriangular_rMatrix (hH : 1 < Module.finrank k H) :
    ¬ IsTriangular k (rMatrix k H) :=
  DrinfeldDouble.not_isTriangular_rMatrix k H hH

/-- The Drinfeld double is factorizable: the map `f ↦ (id ⊗ f) (R₂₁ R)` from its linear forms to
the double is bijective. -/
theorem isFactorizable_rMatrix : IsFactorizable k (rMatrix k H) :=
  DrinfeldDouble.isFactorizable_rMatrix k H

/-- The R-matrix of the double satisfies the quantum Yang–Baxter equation
`R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`. -/
theorem yangBaxter_rMatrix :
    leg12 k (rMatrix k H) * leg13 k (rMatrix k H) * leg23 k (rMatrix k H) =
      leg23 k (rMatrix k H) * leg13 k (rMatrix k H) * leg12 k (rMatrix k H) :=
  (DrinfeldDouble.isUniversalRMatrix_rMatrix k H).yangBaxter

/-- The counit kills either leg of the R-matrix: `(ε ⊗ id) R = 1` and `(id ⊗ ε) R = 1`. -/
theorem counit_rMatrix :
    TensorProduct.lid k (DrinfeldDouble k H)
        ((Coalgebra.counit (R := k) (A := DrinfeldDouble k H)).rTensor (DrinfeldDouble k H)
          (rMatrix k H)) = 1 ∧
      TensorProduct.rid k (DrinfeldDouble k H)
        ((Coalgebra.counit (R := k) (A := DrinfeldDouble k H)).lTensor (DrinfeldDouble k H)
          (rMatrix k H)) = 1 :=
  ⟨(DrinfeldDouble.isUniversalRMatrix_rMatrix k H).lid_counit_rTensor,
    (DrinfeldDouble.isUniversalRMatrix_rMatrix k H).rid_counit_lTensor⟩

/-- The antipode, applied to both legs, fixes the R-matrix: `(S ⊗ S) R = R`. -/
theorem map_antipode_rMatrix :
    TensorProduct.map (HopfAlgebra.antipode k (A := DrinfeldDouble k H))
        (HopfAlgebra.antipode k (A := DrinfeldDouble k H)) (rMatrix k H) = rMatrix k H :=
  (DrinfeldDouble.isUniversalRMatrix_rMatrix k H).map_antipode

/-- The R-matrix of the double of a Hopf algebra of dimension greater than `1` is not the
trivial two-tensor `1 ⊗ 1`. -/
theorem rMatrix_ne_one (hH : 1 < Module.finrank k H) : rMatrix k H ≠ 1 := fun h =>
  DrinfeldDouble.not_isTriangular_rMatrix k H hH
    ⟨DrinfeldDouble.isUniversalRMatrix_rMatrix k H, by rw [h, comm_one, one_mul]⟩

end General

section Subalgebra

universe u

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- `H` is a Hopf subalgebra of the double: `h ↦ 1 ⊗ h` is a morphism of Hopf algebras. -/
theorem exists_hom_eq_one_tmul :
    ∃ ψ : HopfAlgCat.of k H ⟶ DrinfeldDouble k H,
      ∀ h : H, ψ.toBialgHom h = (1 : Dual k H) ⊗ₜ[k] h := by
  refine ⟨HopfAlgCat.ofHom (BialgHom.ofAlgHom
    (AlgHom.ofLinearMap (inr k H) (inr_one k H) fun h x => (inr_mul_inr k H h x).symm) ?_ ?_),
    fun _ => rfl⟩
  · ext h
    exact counit_inr k H h
  · ext h
    exact (comul_inr k H h).symm

end Subalgebra

/-! ### Group algebras -/

section Group

variable (k G : Type*) [Field k] [Group G] [Fintype G] [DecidableEq G]

/-- The commutation relation of the double of a group algebra: `x δ_y = δ_{x y x⁻¹} x` for group
elements `x`, `y`, where `δ_y` reads the coefficient of `y`. The group acts on the functions by
conjugation. -/
theorem mul_inr_single_inl_groupForm (x y : G) :
    LinearMap.mul k (DrinfeldDouble k (MonoidAlgebra k G))
        (inr k (MonoidAlgebra k G) (MonoidAlgebra.single x 1))
        (inl k (MonoidAlgebra k G) (groupForm k G y)) =
      LinearMap.mul k (DrinfeldDouble k (MonoidAlgebra k G))
        (inl k (MonoidAlgebra k G) (groupForm k G (x * y * x⁻¹)))
        (inr k (MonoidAlgebra k G) (MonoidAlgebra.single x 1)) :=
  DrinfeldDouble.inr_single_mul_inl_groupForm k G x y

/-- The antipode of the double of a group algebra: `S (δ_g x) = δ_{x⁻¹ g⁻¹ x} x⁻¹`. -/
theorem antipode_mul_groupForm_single (g x : G) :
    HopfAlgebra.antipode k (A := DrinfeldDouble k (MonoidAlgebra k G))
        (LinearMap.mul k (DrinfeldDouble k (MonoidAlgebra k G))
          (inl k (MonoidAlgebra k G) (groupForm k G g))
          (inr k (MonoidAlgebra k G) (MonoidAlgebra.single x 1))) =
      LinearMap.mul k (DrinfeldDouble k (MonoidAlgebra k G))
        (inl k (MonoidAlgebra k G) (groupForm k G (x⁻¹ * g⁻¹ * x)))
        (inr k (MonoidAlgebra k G) (MonoidAlgebra.single x⁻¹ 1)) := by
  rw [LinearMap.mul_apply', LinearMap.mul_apply', HopfAlgebra.antipode_mul_antidistrib,
    antipode_def, DrinfeldDouble.antipode_inr, DrinfeldDouble.antipode_inl,
    dualPrecomp_antipodeInv_groupForm, MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one,
    DrinfeldDouble.inr_single_mul_inl_groupForm, inv_inv]

/-- The counit of the double of a group algebra: `ε (δ_g x)` is `1` for `g = 1` and `0`
otherwise. -/
theorem counit_mul_groupForm_single (g x : G) :
    Coalgebra.counit (R := k) (A := DrinfeldDouble k (MonoidAlgebra k G))
        (LinearMap.mul k (DrinfeldDouble k (MonoidAlgebra k G))
          (inl k (MonoidAlgebra k G) (groupForm k G g))
          (inr k (MonoidAlgebra k G) (MonoidAlgebra.single x 1))) = if g = 1 then 1 else 0 := by
  rw [LinearMap.mul_apply', Bialgebra.counit_mul, counit_inl, counit_inr, MonoidAlgebra.one_def,
    groupForm_single]
  simp [eq_comm]

omit [DecidableEq G] in
/-- The R-matrix of the double of a group algebra is `∑ g ⊗ δ_g`. -/
theorem rMatrix_group :
    rMatrix k (MonoidAlgebra k G) =
      ∑ g : G, inr k (MonoidAlgebra k G) (MonoidAlgebra.single g 1) ⊗ₜ[k]
        inl k (MonoidAlgebra k G) (groupForm k G g) :=
  DrinfeldDouble.rMatrix_group k G

end Group

/-! ### Sweedler's Hopf algebra -/

section Sweedler

variable (k : Type*) [Field k]

/-- In the double of Sweedler's Hopf algebra, `x 1* = g* x` for the skew-primitive element `x`
and the coordinate forms `1*` and `g*` along `1` and `g`. -/
theorem mul_inr_x_inl_coeffOne :
    LinearMap.mul k (DrinfeldDouble k (Sweedler k)) (inr k (Sweedler k) Sweedler.x)
        (inl k (Sweedler k) ((Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffOneLin)) =
      LinearMap.mul k (DrinfeldDouble k (Sweedler k))
        (inl k (Sweedler k) ((Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffGLin))
        (inr k (Sweedler k) Sweedler.x) := by
  rw [LinearMap.mul_apply', LinearMap.mul_apply', DrinfeldDouble.mul_def,
    DrinfeldDoubleSanity.mul_inr_x_inl_coeffOne, DrinfeldDouble.inl_mul_inr]

/-- The double of Sweedler's Hopf algebra is not the tensor product of the algebras `H*` and
`H`: the element `x` and the coordinate form `1*` do not commute. -/
theorem mul_inr_x_inl_coeffOne_ne :
    LinearMap.mul k (DrinfeldDouble k (Sweedler k)) (inr k (Sweedler k) Sweedler.x)
        (inl k (Sweedler k) ((Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffOneLin)) ≠
      LinearMap.mul k (DrinfeldDouble k (Sweedler k))
        (inl k (Sweedler k) ((Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffOneLin))
        (inr k (Sweedler k) Sweedler.x) := by
  rw [mul_inr_x_inl_coeffOne, LinearMap.mul_apply', LinearMap.mul_apply',
    DrinfeldDouble.inl_mul_inr, DrinfeldDouble.inl_mul_inr]
  intro h
  have h' := congrArg ((TensorProduct.lid k k).toLinearMap ∘ₗ
    TensorProduct.map (Dual.counit k (Sweedler k)) Sweedler.coeffXLin) h
  simp [Dual.counit_apply, Dual.linearEquiv_symm_apply] at h'

/-- Every morphism of Hopf algebras `φ` out of the double of Sweedler's Hopf algebra carries
the relation `x 1* = g* x`: `φ x * φ 1* = φ g* * φ x`. -/
theorem hom_inr_x_mul_hom_inl_coeffOne {D : HopfAlgCat k}
    (φ : DrinfeldDouble k (Sweedler k) ⟶ D) :
    φ.toBialgHom (inr k (Sweedler k) Sweedler.x) *
        φ.toBialgHom
          (inl k (Sweedler k) ((Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffOneLin)) =
      φ.toBialgHom
          (inl k (Sweedler k) ((Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffGLin)) *
        φ.toBialgHom (inr k (Sweedler k) Sweedler.x) := by
  have h := mul_inr_x_inl_coeffOne k
  rw [LinearMap.mul_apply', LinearMap.mul_apply'] at h
  rw [← map_mul, ← map_mul]
  exact congrArg φ.toBialgHom h

/-- In the double of Sweedler's Hopf algebra over the rationals the coproduct of some form is
not its coproduct in the dual: the opposite coproduct cannot be replaced by the coproduct. -/
theorem exists_comul_inl_ne :
    ∃ f : Dual ℚ (Sweedler ℚ),
      Coalgebra.comul (R := ℚ) (A := DrinfeldDouble ℚ (Sweedler ℚ)) (inl ℚ (Sweedler ℚ) f) ≠
        TensorProduct.map (inl ℚ (Sweedler ℚ)) (inl ℚ (Sweedler ℚ))
          (Dual.comul ℚ (Sweedler ℚ) f) := by
  by_contra h
  push Not at h
  have h1 := congrArg Sweedler.coeffGXLin
    (mul_comm_of_comul_inl ℚ (Sweedler ℚ) h Sweedler.g Sweedler.x)
  simp at h1
  norm_num at h1

/-- The double of Sweedler's Hopf algebra is not the tensor product of the Hopf algebras `H*`
and `H`: the identity of `H* ⊗ H` is no morphism of Hopf algebras between them. -/
theorem not_exists_hom_tensorProduct :
    ¬ ∃ φ : DrinfeldDouble k (Sweedler k) ⟶
        HopfAlgCat.of k (Dual k (Sweedler k) ⊗[k] Sweedler k),
      ∀ x : DrinfeldDouble k (Sweedler k), φ.toBialgHom x = x := by
  rintro ⟨φ, hφ⟩
  refine mul_inr_x_inl_coeffOne_ne k ?_
  rw [mul_inr_inl_of_hom_tensorProduct k (Sweedler k) φ hφ, LinearMap.mul_apply',
    DrinfeldDouble.inl_mul_inr]

end Sweedler

end Hopf.DrinfeldDoubleHopfAlgebraSanity
