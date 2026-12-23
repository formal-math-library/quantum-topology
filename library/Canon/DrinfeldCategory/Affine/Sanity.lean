import Canon.DrinfeldCategory.Affine
import Canon.AffineGroup.LieAlgebra.Sanity
import Canon.Associator.DrinfeldSeries.Sanity
import Canon.Lemmas.DrinfeldCategory.AssociatorBridge
import Canon.Lemmas.AffineGroup.GeneralLinearTwo
import Canon.Lemmas.AffineGroup.Multiplicative

/-!
# Tests for the Drinfeld category of an affine algebraic group

* The category: composition multiplies series, tensor products of morphisms are taken linearly
  in `ħ`, and the terms of degree `0` form the symmetric monoidal category of representations.
* The constraints in low degree: the associativity isomorphism is the reassociation, then `0`,
  then `[t₁₂, t₂₃] / 24`; the braiding is the flip, then the flip after `t / 2`, and its square
  is `1 + ħ t` modulo `ħ²`.
* The data: a tensor is fixed by the group exactly when every point of the group fixes it, such a
  tensor is killed by the Lie algebra, and then `Φ(ħ t₁₂, ħ t₂₃)` is a Drinfeld associator of
  the Lie algebra and the tensor.
* Examples: for the multiplicative group over `ℂ` and `t = D ⊗ D` there are data and the
  category is not symmetric; a tensor of the Lie algebra of the matrices that is not invariant
  is not fixed; the series `1` is not allowed.
* `GL₂` with its exchange tensor: on the standard representation the associativity isomorphism
  is not the reassociation, already modulo `ħ³`.
-/

namespace AffineGroup

universe u

open CategoryTheory MonoidalCategory WithConv
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace DeformedRep

variable {k O : Type u} [Field k] [CharZero k] [CommRing O] [HopfAlgebra k O]
  {d : DeformationData k O}

/-- The value of a Drinfeld series on two elements has no term of degree `1`, and its term of
degree `2` is a twenty-fourth of their commutator. -/
theorem coeff_eval_of_isDrinfeldSeries {Φ : KV.Ass k (Fin 2)} (h : Associator.IsDrinfeldSeries Φ)
    {S : Type*} [Ring S] [Algebra k S] (a b : S) :
    PowerSeries.coeff 1 (Associator.eval Φ a b) = 0 ∧
      PowerSeries.coeff 2 (Associator.eval Φ a b) =
        algebraMap ℚ k (1 / 24) • (a * b - b * a) := by
  constructor
  · rw [Associator.coeff_eval,
      Associator.DrinfeldSanity.component_one_of_isDrinfeldAssociator h, map_zero]
  · rw [Associator.coeff_eval,
      Associator.DrinfeldSanity.component_two_of_isDrinfeldAssociator h, map_smul, map_sub,
      map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    simp

/-- **Composition, degree zero.** The constant term of a composite is the composite of the
constant terms. -/
theorem comp_apply_zero {M N P : DeformedRep d} (f : M ⟶ N) (g : N ⟶ P) :
    linearSeries (f ≫ g) 0 = linearSeries g 0 ∘ₗ linearSeries f 0 := by
  rw [linearSeries_comp, FormalHom.comp_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

/-- **Composition, degree one.** The term in `ħ` of a composite has the two mixed summands. -/
theorem comp_apply_one {M N P : DeformedRep d} (f : M ⟶ N) (g : N ⟶ P) :
    linearSeries (f ≫ g) 1 =
      linearSeries g 0 ∘ₗ linearSeries f 1 + linearSeries g 1 ∘ₗ linearSeries f 0 := by
  rw [linearSeries_comp, FormalHom.comp_apply, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

/-- **Every series of morphisms of representations is a morphism.** -/
theorem exists_hom_of_series {M N : DeformedRep d} (F : ℕ → (M.rep →ₗ[k] N.rep))
    (hF : ∀ n, N.rep.coact ∘ₗ F n = (F n).rTensor O ∘ₗ M.rep.coact) :
    ∃! f : M ⟶ N, linearSeries f = F :=
  ⟨fun n => FDComod.ofHom (F n) (hF n), rfl, fun _ h => linearSeries_injective h⟩

/-- **The terms of a morphism commute with the group.** -/
theorem coact_comp_linearSeries {M N : DeformedRep d} (f : M ⟶ N) (n : ℕ) :
    N.rep.coact ∘ₗ linearSeries f n = (linearSeries f n).rTensor O ∘ₗ M.rep.coact :=
  FDComod.Hom.comm (f n)

/-- **Scalars, degree zero and one.** The first two terms of `a • f`. -/
theorem smul_apply_zero_one {M N : DeformedRep d} (a : PowerSeries k) (f : M ⟶ N) :
    linearSeries (a • f) 0 = PowerSeries.coeff 0 a • linearSeries f 0 ∧
      linearSeries (a • f) 1 =
        PowerSeries.coeff 0 a • linearSeries f 1 + PowerSeries.coeff 1 a • linearSeries f 0 := by
  rw [linearSeries_smul, FormalHom.comp_apply, FormalHom.comp_apply]
  constructor
  · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, FormalHom.ofSeries_apply,
      PowerSeries.coeff_map]
    rfl
  · rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      FormalHom.ofSeries_apply, FormalHom.ofSeries_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_map]
    rfl

/-- **The tensor product is bilinear over `k⟦ħ⟧`.** -/
theorem smul_tensorHom {M M' N N' : DeformedRep d} (a : PowerSeries k) (f : M ⟶ M')
    (g : N ⟶ N') :
    (a • f) ⊗ₘ g = a • (f ⊗ₘ g) ∧ f ⊗ₘ (a • g) = a • (f ⊗ₘ g) := by
  obtain ⟨_, _⟩ := (drinfeldCategory d).2
  exact ⟨by simp [MonoidalCategory.tensorHom_def], by simp [MonoidalCategory.tensorHom_def]⟩

/-- **The unit is the trivial representation.** -/
theorem tensorUnit_coact (c : k) :
    (𝟙_ (DeformedRep d)).rep.coact c = (c : k) ⊗ₜ[k] (1 : O) :=
  rfl

/-- **The tensor product is that of representations.** -/
theorem tensorObj_rep (M N : DeformedRep d) : (M ⊗ N).rep = M.rep ⊗ N.rep :=
  rfl

/-- **Tensor products of morphisms are linear in `ħ`.** -/
theorem tensorHom_apply_tmul {M M' N N' : DeformedRep d} (f : M ⟶ M') (g : N ⟶ N') (n : ℕ)
    (x : M.rep.carrier) (y : N.rep.carrier) :
    linearSeries (f ⊗ₘ g) n (x ⊗ₜ y) =
      ∑ p ∈ Finset.antidiagonal n, linearSeries f p.2 x ⊗ₜ[k] linearSeries g p.1 y := by
  change linearSeries (whiskerRightHom f N ≫ whiskerLeftHom M' g) n (x ⊗ₜ y) = _
  rw [linearSeries_comp, FormalHom.comp_apply, LinearMap.sum_apply]
  rfl

/-- **The constraints reduce to those of representations, I.** -/
theorem associator_zero_tmul (M N P : DeformedRep d) (x : M.rep.carrier) (y : N.rep.carrier)
    (z : P.rep.carrier) :
    linearSeries (α_ M N P).hom 0 ((x ⊗ₜ y) ⊗ₜ z) = x ⊗ₜ[k] (y ⊗ₜ[k] z) := by
  change linearSeries (constHom _ ≫ seriesHom _ _) 0 _ = _
  rw [comp_apply_zero, linearSeries_seriesHom, linearSeries_constHom, Associator.map_eval]
  rw [FormalHom.ofSeries_apply, d.isAssociator.coeff_zero_eval]
  rfl

/-- **The associator has no term in `ħ`.** -/
theorem associator_one (M N P : DeformedRep d) : linearSeries (α_ M N P).hom 1 = 0 := by
  change linearSeries (constHom _ ≫ seriesHom _ _) 1 = _
  rw [linearSeries_comp, linearSeries_constHom, linearSeries_seriesHom, Associator.map_eval,
    FormalHom.comp_const]
  dsimp only
  rw [FormalHom.ofSeries_apply, Associator.coeff_eval,
    Associator.DrinfeldSanity.component_one_of_isDrinfeldAssociator d.isAssociator, map_zero]
  exact LinearMap.zero_comp _

/-- **The term in `ħ²` of the associator is `[t₁₂, t₂₃] / 24`.** -/
theorem associator_two_tmul (M N P : DeformedRep d) (x : M.rep.carrier) (y : N.rep.carrier)
    (z : P.rep.carrier) :
    linearSeries (α_ M N P).hom 2 ((x ⊗ₜ y) ⊗ₜ z) =
      (24 : k)⁻¹ •
        (TensorProduct.assoc k M.rep.carrier N.rep.carrier P.rep.carrier
            ((pairAction O M.rep N.rep d.tensor).rTensor P.rep.carrier
              ((TensorProduct.assoc k M.rep.carrier N.rep.carrier P.rep.carrier).symm
                (x ⊗ₜ pairAction O N.rep P.rep d.tensor (y ⊗ₜ z)))) -
          (pairAction O N.rep P.rep d.tensor).lTensor M.rep.carrier
            (TensorProduct.assoc k M.rep.carrier N.rep.carrier P.rep.carrier
              (pairAction O M.rep N.rep d.tensor (x ⊗ₜ y) ⊗ₜ z))) := by
  change linearSeries (constHom _ ≫ seriesHom _ _) 2 _ = _
  rw [linearSeries_comp, linearSeries_constHom, linearSeries_seriesHom, Associator.map_eval,
    FormalHom.comp_const]
  dsimp only
  rw [FormalHom.ofSeries_apply, Associator.coeff_eval,
    Associator.DrinfeldSanity.component_two_of_isDrinfeldAssociator d.isAssociator, map_smul,
    map_sub, map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
  have h24 : ((24⁻¹ : ℚ) • (1 : k) ^ 2) = (24⁻¹ : k) := by
    rw [one_pow, Rat.smul_one_eq_cast]
    simp
  rw [h24]
  rfl

/-- **The constraints reduce to those of representations, II.** -/
theorem braiding_zero_tmul (M N : DeformedRep d) (x : M.rep.carrier) (y : N.rep.carrier) :
    linearSeries (β_ M N).hom 0 (x ⊗ₜ y) = y ⊗ₜ[k] x := by
  change linearSeries (seriesHom _ _ ≫ constHom _) 0 _ = _
  rw [comp_apply_zero, linearSeries_seriesHom, linearSeries_constHom, PowerSeries.map_halfExp,
    FormalHom.ofSeries_apply, PowerSeries.coeff_halfExp, pow_zero]
  simp
  rfl

/-- **The terms of the braiding.** Multiplied by `2 ^ n * n !` the term in `ħ ^ n` is the flip
after the `n`-th power of the action of `t`. -/
theorem smul_braiding_tmul (M N : DeformedRep d) (n : ℕ) (x : M.rep.carrier)
    (y : N.rep.carrier) :
    ((2 : k) ^ n * (n.factorial : k)) • linearSeries (β_ M N).hom n (x ⊗ₜ y) =
      TensorProduct.comm k M.rep.carrier N.rep.carrier
        ((pairAction O M.rep N.rep d.tensor ^ n) (x ⊗ₜ y)) := by
  change _ • linearSeries (seriesHom _ _ ≫ constHom _) n _ = _
  rw [linearSeries_comp, linearSeries_seriesHom, linearSeries_constHom, PowerSeries.map_halfExp,
    FormalHom.const_comp]
  dsimp only
  rw [FormalHom.ofSeries_apply, PowerSeries.coeff_halfExp, LinearMap.comp_apply,
    LinearMap.smul_apply, map_smul, smul_smul]
  have h : (2 : k) ^ n * (n.factorial : k) * algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) = 1 := by
    have : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    simp only [map_inv₀, map_mul, map_pow, map_ofNat, map_natCast]
    exact mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ two_ne_zero) this)
  rw [h, one_smul]
  rfl

/-- **The term in `ħ` of the braiding is the flip after `t / 2`.** -/
theorem two_smul_braiding_one_tmul (M N : DeformedRep d) (x : M.rep.carrier)
    (y : N.rep.carrier) :
    (2 : k) • linearSeries (β_ M N).hom 1 (x ⊗ₜ y) =
      TensorProduct.comm k M.rep.carrier N.rep.carrier
        (pairAction O M.rep N.rep d.tensor (x ⊗ₜ y)) := by
  have h := smul_braiding_tmul M N 1 x y
  rwa [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, pow_one] at h

/-- **The braiding is deformed by the tensor of the data.** For data `(t, Φ)`, twice the term in
`ħ` of the braiding is the flip after the action of `t`, the first component of the pair. -/
theorem two_smul_braiding_one_of_val (d : DeformationData k O) (M N : FDComod k O)
    (x : M.carrier) (y : N.carrier) :
    (2 : k) • linearSeries (β_ (of d M) (of d N)).hom 1 (x ⊗ₜ y) =
      TensorProduct.comm k M.carrier N.carrier (pairAction O M N d.1.1 (x ⊗ₜ y)) :=
  two_smul_braiding_one_tmul (of d M) (of d N) x y

/-- **The action of a symmetric tensor commutes with the flip.** -/
theorem comm_pairAction (M N : DeformedRep d) (z : M.rep.carrier ⊗[k] N.rep.carrier) :
    TensorProduct.comm k M.rep.carrier N.rep.carrier (pairAction O M.rep N.rep d.tensor z) =
      pairAction O N.rep M.rep d.tensor (TensorProduct.comm k M.rep.carrier N.rep.carrier z) := by
  have key : ∀ t : lieAlgebra k O ⊗[k] lieAlgebra k O,
      TensorProduct.comm k M.rep.carrier N.rep.carrier (pairAction O M.rep N.rep t z) =
        pairAction O N.rep M.rep (TensorProduct.comm k _ _ t)
          (TensorProduct.comm k M.rep.carrier N.rep.carrier z) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul D E =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' h h' => simp only [map_add, h, h']
      | tmul x y => rfl
  rw [key, d.comm_tensor]

/-- **The double braiding is the flip of the flip in degree `0`.** -/
theorem braiding_braiding_zero (M N : DeformedRep d) :
    linearSeries ((β_ M N).hom ≫ (β_ N M).hom) 0 = LinearMap.id := by
  refine TensorProduct.ext' fun x y => ?_
  rw [comp_apply_zero, LinearMap.comp_apply, braiding_zero_tmul]
  exact braiding_zero_tmul N M y x

/-- **The double braiding is `1 + ħ t` modulo `ħ²`.** -/
theorem braiding_braiding_one (M N : DeformedRep d) :
    linearSeries ((β_ M N).hom ≫ (β_ N M).hom) 1 = pairAction O M.rep N.rep d.tensor := by
  refine TensorProduct.ext' fun x y => ?_
  have hτ : ∀ (A B : DeformedRep d) (z : A.rep.carrier ⊗[k] B.rep.carrier),
      linearSeries (β_ A B).hom 0 z = TensorProduct.comm k A.rep.carrier B.rep.carrier z :=
    fun A B => LinearMap.congr_fun (TensorProduct.ext' fun a b => braiding_zero_tmul A B a b :
      linearSeries (β_ A B).hom 0 = (TensorProduct.comm k A.rep.carrier B.rep.carrier).toLinearMap)
  refine smul_right_injective _ (two_ne_zero (α := k)) ?_
  rw [comp_apply_one, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hτ N M,
    hτ M N]
  change (2 : k) • (TensorProduct.comm k N.rep.carrier M.rep.carrier _ +
    linearSeries (β_ N M).hom 1 (y ⊗ₜ x)) = (2 : k) • _
  rw [smul_add, ← map_smul, two_smul_braiding_one_tmul, two_smul_braiding_one_tmul,
    comm_pairAction N M, TensorProduct.comm_tmul, two_smul]
  congr 1
  exact (TensorProduct.comm k M.rep.carrier N.rep.carrier).symm_apply_apply _

/-- **The series of the data gives an associator of the Lie algebra.** For the data of a
deformation, `Φ(ħ t₁₂, ħ t₂₃)` is a Drinfeld associator of `(g, t)` on the topologically free
modules of `g`. -/
theorem isDrinfeldAssociator_algSeries (d : DeformationData k O) :
    LieAlgebra.IsDrinfeldAssociator k (lieAlgebra k O) d.tensor (algSeries d) := by
  refine (isAlgAssociator_algSeries d).isDrinfeldAssociator d.isSymmInvariantTensor ?_ ?_
  · exact (coeff_eval_of_isDrinfeldSeries d.isAssociator _ _).1
  · exact (coeff_eval_of_isDrinfeldSeries d.isAssociator _ _).2

/-- **The series `1` is not allowed.** -/
theorem series_ne_one (d : DeformationData k O) : d.series ≠ 1 :=
  fun h => Associator.IsDrinfeldSeriesSanity.not_isDrinfeldSeries_one (h ▸ d.isAssociator)

/-- **The tensor of the data is killed by the Lie algebra.** -/
theorem lie_tensor_eq_zero (d : DeformationData k O) (x : lieAlgebra k O) : ⁅x, d.tensor⁆ = 0 :=
  d.fixed_tensor.lie_eq_zero x

/-- **Modulo `ħ` it is `Rep G`.** The constant terms of composition, of the tensor product of
morphisms, of the associativity isomorphism and of the braiding are those of representations
with the flip. -/
theorem drinfeldCategory_mod_h {M M' N N' P : DeformedRep d} (f : M ⟶ M') (f' : M' ⟶ N)
    (g : N ⟶ N') (x : M.rep.carrier) (y : N.rep.carrier) (z : P.rep.carrier) :
    linearSeries (f ≫ f') 0 x = linearSeries f' 0 (linearSeries f 0 x) ∧
      linearSeries (f ⊗ₘ g) 0 (x ⊗ₜ y) = linearSeries f 0 x ⊗ₜ[k] linearSeries g 0 y ∧
      linearSeries (α_ M N P).hom 0 ((x ⊗ₜ y) ⊗ₜ z) = x ⊗ₜ[k] (y ⊗ₜ[k] z) ∧
      linearSeries ((drinfeldCategory d).1.braiding M N).hom 0 (x ⊗ₜ y) = y ⊗ₜ[k] x := by
  refine ⟨LinearMap.congr_fun (comp_apply_zero f f') x, ?_, associator_zero_tmul M N P x y z,
    braiding_zero_tmul M N x y⟩
  rw [tensorHom_apply_tmul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

/-- **How `t` and `Φ` deform it.** Multiplied by `2 ^ n * n !` the term in `ħ ^ n` of the braiding
is the flip after `t ^ n`; the associativity isomorphism has no term in `ħ` and its term in `ħ²`
is `[t₁₂, t₂₃] / 24` after the reassociation. -/
theorem drinfeldCategory_terms (M N P : DeformedRep d) (n : ℕ) (x : M.rep.carrier)
    (y : N.rep.carrier) (z : P.rep.carrier) :
    ((2 : k) ^ n * (n.factorial : k)) •
        linearSeries ((drinfeldCategory d).1.braiding M N).hom n (x ⊗ₜ y) =
      TensorProduct.comm k M.rep.carrier N.rep.carrier
        ((pairAction O M.rep N.rep d.tensor ^ n) (x ⊗ₜ y)) ∧
    linearSeries (α_ M N P).hom 1 = 0 ∧
    linearSeries (α_ M N P).hom 2 ((x ⊗ₜ y) ⊗ₜ z) =
      (24 : k)⁻¹ •
        (TensorProduct.assoc k M.rep.carrier N.rep.carrier P.rep.carrier
            ((pairAction O M.rep N.rep d.tensor).rTensor P.rep.carrier
              ((TensorProduct.assoc k M.rep.carrier N.rep.carrier P.rep.carrier).symm
                (x ⊗ₜ pairAction O N.rep P.rep d.tensor (y ⊗ₜ z)))) -
          (pairAction O N.rep P.rep d.tensor).lTensor M.rep.carrier
            (TensorProduct.assoc k M.rep.carrier N.rep.carrier P.rep.carrier
              (pairAction O M.rep N.rep d.tensor (x ⊗ₜ y) ⊗ₜ z))) :=
  ⟨smul_braiding_tmul M N n x y, associator_one M N P, associator_two_tmul M N P x y z⟩

/-- **`k⟦ħ⟧`-linearity.** A scalar moves through the tensor product and the braiding. -/
theorem drinfeldCategory_smul {M M' N N' : DeformedRep d} (a : PowerSeries k) (f : M ⟶ M')
    (g : N ⟶ N') :
    ((a • f) ⊗ₘ g) ≫ ((drinfeldCategory d).1.braiding M' N').hom =
      a • ((f ⊗ₘ g) ≫ ((drinfeldCategory d).1.braiding M' N').hom) := by
  rw [(smul_tensorHom a f g).1, Linear.smul_comp]

end DeformedRep

section FixedTensor

variable {k : Type u} [Field k] {O : Type u} [CommRing O] [Bialgebra k O]

/-- **Fixed by the group.** A tensor is fixed exactly when, for every point `γ` of the group with
values in a commutative algebra `R`, its form commutes with the point `(γ, γ)` of `G × G`, that
is when conjugation by `(γ, γ)` fixes it. -/
theorem isFixedTensor_iff (t : lieAlgebra k O ⊗[k] lieAlgebra k O) :
    IsFixedTensor t ↔ ∀ (R : Type u) [CommRing R] [Algebra k R] (γ : O →ₐ[k] R),
      Commute (toConv (Algebra.linearMap k R ∘ₗ (pairForm t).ofConv))
        (toConv (γ.toLinearMap ∘ₗ LinearMap.mul' k O)) := by
  constructor
  · intro h R _ _ γ
    have hγ : γ.toLinearMap ∘ₗ Algebra.linearMap k O = Algebra.linearMap k R :=
      LinearMap.ext_ring (by simp)
    have h' := congrArg (fun F => γ.toLinearMap ∘ₗ WithConv.ofConv F) h.eq
    simp only [LinearMap.algHom_comp_convMul_distrib, ← LinearMap.comp_assoc,
      hγ] at h'
    exact WithConv.ofConv_injective h'
  · intro h
    simpa [IsFixedTensor] using h O (AlgHom.id k O)

end FixedTensor

section Examples

open LaurentPolynomial

/-- The data of the tensor `D ⊗ D`, `D T = 1`, of the multiplicative group and a Drinfeld
associator. -/
noncomputable def multiplicativeData (Φ : KV.Ass ℂ (Fin 2))
    (hΦ : Associator.IsDrinfeldSeries Φ) : DeformationData ℂ ℂ[T;T⁻¹] :=
  ⟨(weightDerivation ℂ ⊗ₜ weightDerivation ℂ, Φ),
    ⟨TensorProduct.comm_tmul .., isFixedTensor_of_commutative _⟩, hΦ⟩

/-- **Data exist.** For the multiplicative group over `ℂ` and `t = D ⊗ D`, with `D` the element of
the Lie algebra with `D T = 1`, there are data of a deformation. -/
theorem exists_deformationData_multiplicative :
    ∃ d : DeformationData ℂ ℂ[T;T⁻¹], ∀ a b : ℂ[T;T⁻¹],
      pairForm d.tensor (a ⊗ₜ b) = (weightDerivation ℂ).1 a * (weightDerivation ℂ).1 b := by
  obtain ⟨Φ, hΦ⟩ := Associator.exists_isDrinfeldAssociator_one
  exact ⟨multiplicativeData Φ hΦ, fun _ _ => rfl⟩

/-- **The category is not symmetric.** For the multiplicative group, the tensor `D ⊗ D` with
`D T = 1` and every Drinfeld associator, the double braiding of the standard character with
itself has the term `1` in `ħ`, so it is not the identity. -/
theorem double_braiding_standardCharacter (Φ : KV.Ass ℂ (Fin 2))
    (hΦ : Associator.IsDrinfeldSeries Φ) :
    DeformedRep.linearSeries
        ((β_ (DeformedRep.of (multiplicativeData Φ hΦ) (weightCharacter ℂ))
            (DeformedRep.of (multiplicativeData Φ hΦ) (weightCharacter ℂ))).hom ≫
          (β_ (DeformedRep.of (multiplicativeData Φ hΦ) (weightCharacter ℂ))
            (DeformedRep.of (multiplicativeData Φ hΦ) (weightCharacter ℂ))).hom) 1 =
        LinearMap.id ∧
      (β_ (DeformedRep.of (multiplicativeData Φ hΦ) (weightCharacter ℂ))
            (DeformedRep.of (multiplicativeData Φ hΦ) (weightCharacter ℂ))).hom ≫
          (β_ (DeformedRep.of (multiplicativeData Φ hΦ) (weightCharacter ℂ))
            (DeformedRep.of (multiplicativeData Φ hΦ) (weightCharacter ℂ))).hom ≠ 𝟙 _ := by
  have h1 : DeformedRep.linearSeries
      ((β_ (DeformedRep.of (multiplicativeData Φ hΦ) (weightCharacter ℂ))
          (DeformedRep.of (multiplicativeData Φ hΦ) (weightCharacter ℂ))).hom ≫
        (β_ (DeformedRep.of (multiplicativeData Φ hΦ) (weightCharacter ℂ))
          (DeformedRep.of (multiplicativeData Φ hΦ) (weightCharacter ℂ))).hom) 1 =
        LinearMap.id := by
    rw [DeformedRep.braiding_braiding_one]
    exact pairAction_weightCharacter ℂ
  refine ⟨h1, fun h => ?_⟩
  rw [h, DeformedRep.linearSeries_id] at h1
  have h2 := congrArg (TensorProduct.lid ℂ ℂ) (LinearMap.congr_fun h1 ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)))
  exact zero_ne_one ((map_zero (TensorProduct.lid ℂ ℂ)).symm.trans
    (h2.trans ((TensorProduct.lid_tmul (R := ℂ) (1 : ℂ) (1 : ℂ)).trans (one_smul ℂ 1))))

/-- **The braiding of the multiplicative group.** For every data of the multiplicative group
over `ℂ`, twice the term in `ħ` of the braiding is the flip after the action of their tensor. -/
theorem two_smul_braiding_one_multiplicative (d : DeformationData ℂ ℂ[T;T⁻¹])
    (M N : FDComod ℂ ℂ[T;T⁻¹]) (x : M.carrier) (y : N.carrier) :
    (2 : ℂ) • DeformedRep.linearSeries
        ((DeformedRep.drinfeldCategory d).1.braiding (DeformedRep.of d M) (DeformedRep.of d N)).hom 1
        (x ⊗ₜ y) =
      TensorProduct.comm ℂ M.carrier N.carrier (pairAction ℂ[T;T⁻¹] M N d.1.1 (x ⊗ₜ y)) :=
  DeformedRep.two_smul_braiding_one_of_val d M N x y

attribute [local instance] matrixCommRing matrixBialgebra

/-- **A tensor that is not fixed.** For `2 × 2` matrices, `E₁₁ ⊗ E₁₁` is not killed by `E₁₂`, so
it is not fixed. -/
theorem exists_not_isFixedTensor_matrix :
    ∃ t : lieAlgebra ℂ (MatrixCoordinateRing (Fin 2) ℂ) ⊗[ℂ]
        lieAlgebra ℂ (MatrixCoordinateRing (Fin 2) ℂ),
      TensorProduct.comm ℂ _ _ t = t ∧ ¬ IsFixedTensor t := by
  obtain ⟨A, ⟨hA, hA'⟩, -⟩ := existsUnique_mem_lieAlgebra_matrix
    (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))
  obtain ⟨B, ⟨hB, hB'⟩, -⟩ := existsUnique_mem_lieAlgebra_matrix
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))
  refine ⟨⟨A, hA⟩ ⊗ₜ ⟨A, hA⟩, TensorProduct.comm_tmul .., fun h => ?_⟩
  have h1 := congrArg pairForm (h.lie_eq_zero ⟨B, hB⟩)
  rw [TensorProduct.LieModule.lie_tmul_right, map_add, map_zero] at h1
  have h2 := congrArg (fun F : WithConv (_ →ₗ[ℂ] ℂ) => F (coord 0 1 ⊗ₜ coord 0 0)) h1
  simp only [WithConv.ofConv_add, LinearMap.add_apply] at h2
  change (⁅(⟨B, hB⟩ : lieAlgebra ℂ (MatrixCoordinateRing (Fin 2) ℂ)),
      (⟨A, hA⟩ : lieAlgebra ℂ (MatrixCoordinateRing (Fin 2) ℂ))⁆).1 (coord 0 1) * A (coord 0 0) +
    A (coord 0 1) * (⁅(⟨B, hB⟩ : lieAlgebra ℂ (MatrixCoordinateRing (Fin 2) ℂ)),
      (⟨A, hA⟩ : lieAlgebra ℂ (MatrixCoordinateRing (Fin 2) ℂ))⁆).1 (coord 0 0) = 0 at h2
  rw [lie_apply_coord, lie_apply_coord] at h2
  simp [hA', hB', Matrix.single] at h2

open GLTwo in
/-- **`GL₂` and the exchange tensor.** There are data over `ℂ` with the tensor `∑ Eᵢₗ ⊗ Eₗᵢ`;
on the standard representation `V` the term in `ħ` of the double braiding is the flip of
`V ⊗ V` and the term in `ħ²` of the associativity isomorphism is not zero. -/
theorem drinfeldCategory_generalLinearTwo :
    ∃ d : DeformationData ℂ (HopfPoint.GLTwo ℂ), d.tensor = exchange ℂ ∧
      let V := DeformedRep.of d (standardRep ℂ)
      DeformedRep.linearSeries (((DeformedRep.drinfeldCategory d).1.braiding V V).hom ≫
            ((DeformedRep.drinfeldCategory d).1.braiding V V).hom) 1 =
          (TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).toLinearMap ∧
        DeformedRep.linearSeries (α_ V V V).hom 2 ≠ 0 := by
  obtain ⟨Φ, hΦ⟩ := Associator.exists_isDrinfeldAssociator_one
  let d : DeformationData ℂ (HopfPoint.GLTwo ℂ) :=
    ⟨(exchange ℂ, Φ), ⟨comm_exchange ℂ, isFixedTensor_exchange ℂ⟩, hΦ⟩
  let V := DeformedRep.of d (standardRep ℂ)
  let e := Pi.basisFun ℂ (Fin 2)
  refine ⟨d, rfl, ?_, ?_⟩
  · refine (DeformedRep.braiding_braiding_one V V).trans ((e.tensorProduct e).ext ?_)
    rintro ⟨a, b⟩
    rw [Module.Basis.tensorProduct_apply]
    exact pairAction_exchange ℂ a b
  · have key : ∀ (W : DeformedRep d)
        (hW : ∀ u v : W.rep.carrier, pairAction (HopfPoint.GLTwo ℂ) W.rep W.rep d.tensor
          (u ⊗ₜ v) = v ⊗ₜ u) (f : Module.Dual ℂ W.rep.carrier) (u v : W.rep.carrier),
        DeformedRep.linearSeries (α_ W W W).hom 2 = 0 →
          ∀ g : Module.Dual ℂ W.rep.carrier, g v * (f u * f u) = g u * (f v * f u) := by
      intro W hW f u v h
      have h2 := (DeformedRep.associator_two_tmul W W W u u v).symm.trans
        (LinearMap.congr_fun h ((u ⊗ₜ u) ⊗ₜ v))
      rw [hW, hW, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, TensorProduct.assoc_tmul,
        LinearMap.lTensor_tmul, hW, TensorProduct.assoc_tmul, LinearMap.zero_apply,
        smul_eq_zero, or_iff_right (inv_ne_zero (by norm_num : (24 : ℂ) ≠ 0)), sub_eq_zero] at h2
      intro g
      have h3 := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map g
        (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map f f)) h2
      simpa using h3
    intro h
    have hV : ∀ u v : Fin 2 → ℂ, pairAction (HopfPoint.GLTwo ℂ) (standardRep ℂ) (standardRep ℂ)
        d.tensor (u ⊗ₜ v) = v ⊗ₜ u := fun u v =>
      LinearMap.congr_fun ((e.tensorProduct e).ext (f₁ := pairAction (HopfPoint.GLTwo ℂ)
          (standardRep ℂ) (standardRep ℂ) d.tensor)
        (f₂ := (TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).toLinearMap) (by
          rintro ⟨a, b⟩
          rw [Module.Basis.tensorProduct_apply]
          exact pairAction_exchange ℂ a b)) (u ⊗ₜ v)
    have h3 := key V hV (LinearMap.proj 0) (e 0) (e 1) h (LinearMap.proj 1)
    change e 1 1 * (e 0 0 * e 0 0) = e 0 1 * (e 1 0 * e 0 0) at h3
    simp [e] at h3

end Examples

end AffineGroup
