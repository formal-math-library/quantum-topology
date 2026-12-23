/-
Tests for the quantum double of a finite-dimensional Hopf algebra with its R-matrix.
-/
import Canon.Hopf.QuantumDouble
import Canon.Hopf.DrinfeldDoubleHopfAlgebra.Sanity
import Canon.Lemmas.Hopf.DoubleRMatrix

/-!
# Tests for the quantum double with its R-matrix

`H` is a finite-dimensional Hopf algebra over a field `k` with antipode `S`, and
`(D, R) = Hopf.quantumDouble k H`.

* The two components are `Hopf.DrinfeldDouble k H` and `Hopf.DrinfeldDouble.rMatrix k H`, the
  canonical element of `H ⊗ H*` read in the double.
* `D`: its dimension is `(dim H)²`, its unit is `ε ⊗ 1`, and the product, the coproduct, the
  counit and the antipode of pure tensors are given by the four formulas of the definition;
  `a ↦ ε ⊗ a` is an injective morphism of Hopf algebras from `H`, and `f ↦ f ⊗ 1` an injective
  morphism of algebras from the dual under which the coproduct of the dual is reversed.
* `R`: it is `∑ (ε ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` in every basis; it is a universal R-matrix, with inverse
  `(S ⊗ id) R`; it is not `1 ⊗ 1` when `dim H > 1`.
* Examples: in the double of a group algebra the group acts on the coordinate forms by
  conjugation and `R = ∑ g ⊗ δ_g`; in the double of Sweedler's Hopf algebra `x 1* = g* x`, which
  is not `1* x`, so this double is not the tensor product of the two algebras.
-/

namespace Hopf.QuantumDoubleSanity

open TensorProduct DrinfeldDouble CategoryTheory

section General

universe u v

variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-! ### The two components -/

/-- The Hopf algebra of the pair is the Drinfeld double `Hopf.DrinfeldDouble k H`. -/
theorem quantumDouble_fst : (quantumDouble k H).1 = DrinfeldDouble k H :=
  rfl

/-- The two-tensor of the pair is the R-matrix `Hopf.DrinfeldDouble.rMatrix k H`, the image of
the canonical element of `H ⊗ H*`, which is defined without a basis. -/
theorem quantumDouble_snd : (quantumDouble k H).2 = rMatrix k H :=
  (DrinfeldDouble.rMatrix_eq_sum k H (Module.finBasis k H)).symm

/-! ### The Hopf algebra -/

/-- The dimension of the double is `(dim H)²`. -/
theorem finrank_quantumDouble_fst :
    Module.finrank k (quantumDouble k H).1 = Module.finrank k H ^ 2 :=
  DrinfeldDoubleHopfAlgebraSanity.finrank_drinfeldDouble k H

/-- The unit of the double is `ε ⊗ 1`, where the unit `1` of the dual is the counit `ε`
of `H`. -/
theorem one_eq_tmul :
    (1 : (quantumDouble k H).1) = (1 : Dual k H) ⊗ₜ[k] (1 : H) ∧
      ∀ a : H, (1 : Dual k H) a = Coalgebra.counit (R := k) a :=
  ⟨rfl, fun a => Dual.one_apply a⟩

/-- The product: `(f ⊗ a) (g ⊗ b) = ∑ f g(S⁻¹ a₃ · a₁) ⊗ a₂ b`. Here `∑ a₁ᵢ ⊗ a₂ᵢ ⊗ a₃ᵢ` is any
decomposition of the iterated coproduct of `a`, and `g'ᵢ` is the form `y ↦ g (S⁻¹ a₃ᵢ y a₁ᵢ)`. -/
theorem mul_tmul_tmul (f g : Dual k H) (a b : H) {ι : Type*} (s : Finset ι) (a₁ a₂ a₃ : ι → H)
    (ha : ∑ i ∈ s, a₁ i ⊗ₜ[k] (a₂ i ⊗ₜ[k] a₃ i) =
      (Coalgebra.comul (R := k) (A := H)).lTensor H (Coalgebra.comul a))
    (g' : ι → Dual k H) (hg : ∀ i y, g' i y = g (antipodeInv k H (a₃ i) * y * a₁ i)) :
    LinearMap.mul k (quantumDouble k H).1 (f ⊗ₜ[k] a) (g ⊗ₜ[k] b) =
      ∑ i ∈ s, (f * g' i) ⊗ₜ[k] (a₂ i * b) := by
  have h := DrinfeldDoubleSanity.mul_tmul_tmul k H f g a b s a₁ a₂ a₃ ha
  have hg' : ∀ i, g' i = DrinfeldDouble.translate k H (a₁ i) (a₃ i) g := fun i =>
    DFunLike.ext _ _ fun y =>
      (hg i y).trans (DrinfeldDoubleSanity.translate_apply k H (a₁ i) (a₃ i) g y).symm
  simp only [hg']
  exact h

/-- The map `S⁻¹` of the product formula is the inverse of the antipode of `H`. -/
theorem antipode_antipodeInv (a : H) :
    HopfAlgebra.antipode k (antipodeInv k H a) = a ∧
      antipodeInv k H (HopfAlgebra.antipode k a) = a :=
  ⟨DrinfeldDoubleSanity.antipode_antipodeInv k H a, DrinfeldDoubleSanity.antipodeInv_antipode k H a⟩

/-- The coproduct: `Δ (f ⊗ a) = ∑ (f₂ ⊗ a₁) ⊗ (f₁ ⊗ a₂)`, for decompositions `∑ f₁ᵢ ⊗ f₂ᵢ` of
the coproduct of `f` in the dual and `∑ a₁ⱼ ⊗ a₂ⱼ` of the coproduct of `a`. -/
theorem comul_tmul (f : Dual k H) (a : H) {ι κ : Type*} (s : Finset ι) (f₁ f₂ : ι → Dual k H)
    (hf : ∑ i ∈ s, f₁ i ⊗ₜ[k] f₂ i = Dual.comul k H f) (t : Finset κ) (a₁ a₂ : κ → H)
    (ha : ∑ j ∈ t, a₁ j ⊗ₜ[k] a₂ j = Coalgebra.comul a) :
    Coalgebra.comul (R := k) (A := (quantumDouble k H).1) (f ⊗ₜ[k] a) =
      ∑ i ∈ s, ∑ j ∈ t, (f₂ i ⊗ₜ[k] a₁ j) ⊗ₜ[k] (f₁ i ⊗ₜ[k] a₂ j) :=
  DrinfeldDoubleSanity.comul_tmul k H f a s f₁ f₂ hf t a₁ a₂ ha

/-- The coproduct of the dual that enters the coproduct of the double is the one with
`f (x y) = ∑ f₁(x) f₂(y)`. -/
theorem dualDistrib_comul_tmul (f : Dual k H) (x y : H) :
    Dual.dualDistrib k H (Dual.comul k H f) (x ⊗ₜ[k] y) = f (x * y) :=
  Dual.dualDistrib_comul_tmul k H f x y

/-- The counit: `ε (f ⊗ a) = f(1) ε(a)`. -/
theorem counit_tmul (f : Dual k H) (a : H) :
    Coalgebra.counit (R := k) (A := (quantumDouble k H).1) (f ⊗ₜ[k] a) =
      f 1 * Coalgebra.counit (R := k) a :=
  DrinfeldDoubleSanity.counit_tmul k H f a

/-- The antipode: `S (f ⊗ a) = (ε ⊗ S a) (f ∘ S⁻¹ ⊗ 1)`, where `f'` is the form `f ∘ S⁻¹`, the
one with `f' ∘ S = f`. -/
theorem antipode_tmul (f f' : Dual k H) (hf : ∀ y, f' (HopfAlgebra.antipode k y) = f y)
    (a : H) :
    HopfAlgebra.antipode k (A := (quantumDouble k H).1) (f ⊗ₜ[k] a) =
      LinearMap.mul k (quantumDouble k H).1 ((1 : Dual k H) ⊗ₜ[k] HopfAlgebra.antipode k a)
        (f' ⊗ₜ[k] (1 : H)) := by
  have hf' : f' = (Dual.linearEquiv k H).symm ((Dual.linearEquiv k H f) ∘ₗ antipodeInv k H) :=
    DFunLike.ext _ _ fun y => by
      have h1 := hf (antipodeInv k H y)
      rw [DrinfeldDoubleSanity.antipode_antipodeInv] at h1
      exact h1
  rw [hf']
  exact DrinfeldDoubleSanity.antipode_tmul k H f a

/-- The dual is a subalgebra of the double: `f ↦ f ⊗ 1` is an injective morphism of algebras. -/
theorem exists_algHom_eq_tmul_one :
    ∃ φ : Dual k H →ₐ[k] (quantumDouble k H).1,
      Function.Injective φ ∧ ∀ f, φ f = f ⊗ₜ[k] (1 : H) :=
  DrinfeldDoubleHopfAlgebraSanity.exists_algHom_eq_tmul_one k H

/-- The dual sits in the double with the opposite of its coproduct:
`Δ (f ⊗ 1) = ∑ (f₂ ⊗ 1) ⊗ (f₁ ⊗ 1)`. -/
theorem comul_tmul_one (f : Dual k H) {ι : Type*} (s : Finset ι) (f₁ f₂ : ι → Dual k H)
    (hf : ∑ i ∈ s, f₁ i ⊗ₜ[k] f₂ i = Dual.comul k H f) :
    Coalgebra.comul (R := k) (A := (quantumDouble k H).1) (f ⊗ₜ[k] (1 : H)) =
      ∑ i ∈ s, (f₂ i ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (f₁ i ⊗ₜ[k] (1 : H)) := by
  have h := comul_tmul k H f 1 s f₁ f₂ hf {()} (fun _ => (1 : H)) (fun _ => (1 : H))
    (by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def])
  simpa using h

/-! ### The R-matrix -/

/-- `R = ∑ (ε ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` for every basis `eᵢ` of `H`, with dual basis `eⁱ`. -/
theorem quantumDouble_snd_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k H) (b' : ι → Dual k H)
    (hb : ∀ i j, b' i (b j) = if j = i then 1 else 0) :
    (quantumDouble k H).2 =
      ∑ i, ((1 : Dual k H) ⊗ₜ[k] b i) ⊗ₜ[k] (b' i ⊗ₜ[k] (1 : H)) := by
  have hb' : ∀ i, b' i = (Dual.linearEquiv k H).symm (b.coord i) := fun i => by
    apply (Dual.linearEquiv k H).injective
    rw [LinearEquiv.apply_symm_apply]
    refine b.ext fun j => ?_
    have h1 := hb i j
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact h1
  simp only [hb']
  rw [quantumDouble_snd]
  exact DrinfeldDouble.rMatrix_eq_sum k H b

/-- `R` is a universal R-matrix for the double: `(D, R)` is a quasitriangular Hopf algebra. -/
theorem isUniversalRMatrix_quantumDouble_snd : IsUniversalRMatrix k (quantumDouble k H).2 := by
  rw [quantumDouble_snd]
  exact DrinfeldDouble.isUniversalRMatrix_rMatrix k H

/-- The inverse of `R` is `(S ⊗ id) R`. -/
theorem antipode_rTensor_mul :
    (HopfAlgebra.antipode k).rTensor (quantumDouble k H).1 (quantumDouble k H).2 *
      (quantumDouble k H).2 = 1 := by
  rw [quantumDouble_snd]
  exact DrinfeldDoubleHopfAlgebraSanity.antipode_rTensor_rMatrix_mul_rMatrix k H

/-- `R` is not the trivial two-tensor `1 ⊗ 1` when the dimension of `H` is greater than `1`. -/
theorem quantumDouble_snd_ne_one (hH : 1 < Module.finrank k H) : (quantumDouble k H).2 ≠ 1 := by
  rw [quantumDouble_snd]
  exact DrinfeldDoubleHopfAlgebraSanity.rMatrix_ne_one k H hH

end General

section Subalgebra

universe u

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- `H` is a Hopf subalgebra of the double: `a ↦ ε ⊗ a` is an injective morphism of Hopf
algebras. -/
theorem exists_hom_eq_one_tmul :
    ∃ ψ : HopfAlgCat.of k H ⟶ (quantumDouble k H).1,
      Function.Injective ψ.toBialgHom ∧ ∀ a : H, ψ.toBialgHom a = (1 : Dual k H) ⊗ₜ[k] a := by
  obtain ⟨ψ, hψ⟩ := DrinfeldDoubleHopfAlgebraSanity.exists_hom_eq_one_tmul k H
  exact ⟨ψ, fun a b hab => DrinfeldDoubleSanity.inr_injective k H
    ((hψ a).symm.trans (hab.trans (hψ b))), hψ⟩

end Subalgebra

/-! ### Group algebras -/

section Group

variable (k G : Type*) [Field k] [Group G] [Fintype G] [DecidableEq G]

/-- In the double of a group algebra the group acts on the coordinate forms by conjugation:
`x δ_y = δ_{x y x⁻¹} x`, where `δ_y` reads the coefficient of `y`. -/
theorem mul_single_groupForm (x y : G) :
    LinearMap.mul k (quantumDouble k (MonoidAlgebra k G)).1
        ((1 : Dual k (MonoidAlgebra k G)) ⊗ₜ[k] MonoidAlgebra.single x 1)
        (groupForm k G y ⊗ₜ[k] (1 : MonoidAlgebra k G)) =
      groupForm k G (x * y * x⁻¹) ⊗ₜ[k] MonoidAlgebra.single x 1 := by
  exact (DrinfeldDoubleHopfAlgebraSanity.mul_inr_single_inl_groupForm k G x y).trans
    (DrinfeldDoubleHopfAlgebraSanity.mul_inl_inr k (MonoidAlgebra k G)
      (groupForm k G (x * y * x⁻¹)) (MonoidAlgebra.single x 1))

omit [DecidableEq G] in
/-- The R-matrix of the double of a group algebra is `∑ g ⊗ δ_g`. -/
theorem quantumDouble_snd_group :
    (quantumDouble k (MonoidAlgebra k G)).2 =
      ∑ g : G, ((1 : Dual k (MonoidAlgebra k G)) ⊗ₜ[k] MonoidAlgebra.single g 1) ⊗ₜ[k]
        (groupForm k G g ⊗ₜ[k] (1 : MonoidAlgebra k G)) := by
  rw [quantumDouble_snd]
  exact DrinfeldDouble.rMatrix_group k G

end Group

/-! ### Sweedler's Hopf algebra -/

section Sweedler

variable (k : Type*) [Field k]

/-- In the double of Sweedler's Hopf algebra, `x 1* = g* x` for the skew-primitive element `x`
and the coordinate forms `1*` and `g*` along `1` and `g`; elements `a` of `H` and forms `f`
are read in the double as `ε ⊗ a` and `f ⊗ 1`. -/
theorem mul_inr_x_inl_coeffOne :
    LinearMap.mul k (quantumDouble k (Sweedler k)).1 (inr k (Sweedler k) Sweedler.x)
        (inl k (Sweedler k) ((Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffOneLin)) =
      LinearMap.mul k (quantumDouble k (Sweedler k)).1
        (inl k (Sweedler k) ((Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffGLin))
        (inr k (Sweedler k) Sweedler.x) :=
  DrinfeldDoubleHopfAlgebraSanity.mul_inr_x_inl_coeffOne k

/-- The double of Sweedler's Hopf algebra is not the tensor product of the algebras `H*` and
`H`: the element `x` and the coordinate form `1*` do not commute. -/
theorem mul_inr_x_inl_coeffOne_ne :
    LinearMap.mul k (quantumDouble k (Sweedler k)).1 (inr k (Sweedler k) Sweedler.x)
        (inl k (Sweedler k) ((Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffOneLin)) ≠
      LinearMap.mul k (quantumDouble k (Sweedler k)).1
        (inl k (Sweedler k) ((Dual.linearEquiv k (Sweedler k)).symm Sweedler.coeffOneLin))
        (inr k (Sweedler k) Sweedler.x) :=
  DrinfeldDoubleHopfAlgebraSanity.mul_inr_x_inl_coeffOne_ne k

end Sweedler

end Hopf.QuantumDoubleSanity
