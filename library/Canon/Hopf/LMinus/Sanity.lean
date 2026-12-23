/-
Tests for the operators `l_V⁻(v ⊗ w)` and for the braided Hopf subalgebra `u` that their
elements span.
-/
import Canon.Hopf.LMinus
import Canon.Hopf.FDRep.Braided
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.BraidedAntipode
import Canon.Lemmas.Hopf.BraidedAntipodeDrinfeld
import Canon.Lemmas.Hopf.DoubleOfGroup.Braided
import Canon.Lemmas.Hopf.LMinus.Antipode
import Canon.Lemmas.Hopf.LMinus.Comul
import Canon.Lemmas.Hopf.LMinus.Mul
import Canon.Lemmas.Hopf.LeftDualCoeff
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.SweedlerRibbon

/-!
# Tests for `Hopf.lMinus` and `Hopf.lMinusSpan`

## The operator

* `lMinus_apply_eq_evaluation_braiding_braiding`: the evaluation `V ⊗ V∨ → k` is a homomorphism
  for the dual module used here, and `l_V⁻(v ⊗ w)` is the double braiding on `V∨ ⊗ X` followed
  by the evaluation of `v` against the first factor.
* `lMinus_apply_of_eq_sum`: the formula `∑ ⟨v, R''ⱼ R'ᵢ w⟩ R'ⱼ R''ᵢ x`.
* `comp_lMinus`, `lMinus_add_smul_left`, `lMinus_add_smul_right`: the operators commute with
  homomorphisms and are bilinear in `v` and `w`.
* `lMinus_trivial`, `lMinus_of_comm_mul_eq_one`, `lMinus_of_isTriangular`: scalar values for the
  trivial module and for a trivial double braiding.
* `lMinus_charRep`: for the group of order three with its factorizable R-matrix and the
  character `g ↦ ζ`, the operator is the action of the generator, not a scalar.

## The subspace

* `lMinusElement_mem_lMinusSpan`, `lMinus_mem_map_lMinusSpan`, `one_mem_lMinusSpan`.
* `lMinusSpan_le_span_mul_span_of_eq_sum`: the inclusion `u ⊂ h₊ h₋`.
* `finiteDimensional_lMinusSpan`: `u` is finite-dimensional.
* `lMinusSpan_eq_range_contractSnd`, `lMinusSpan_eq_top_of_isFactorizable`,
  `lMinusSpan_rMatrix_gen`: for a finite-dimensional Hopf algebra `u` is the image of all
  linear forms, and it is everything in the factorizable case, as for the group of order three.
* `lMinusSpan_of_comm_mul_eq_one`, `lMinusSpan_one_ne_top`, `lMinusSpan_rMatrix_cyclicTwo`,
  `gen_notMem_lMinusSpan_cyclicTwo`: `u` is the line of scalars when the double braiding is
  trivial, as for the group of order two with its triangular R-matrix.

## The operations

Here `(lMinusSpan hR).1` is the subspace `u`, and `(lMinusSpan hR).2.1`, `.2.2.1`, `.2.2.2.1`,
`.2.2.2.2.1` and `.2.2.2.2.2` are the action of `A`, the product, the comultiplication, the
counit and the antipode of `u`.

* `lMinusSpan_act_of_comul_eq_sum`, `lMinusSpan_act_of_isGroupLikeElem`, `lMinusSpan_act_one`:
  the action of `A` on `u` is the adjoint action.
* `adjoint_lMinusElement`, `lMinusSpan_act_mem`: the elements `l_V⁻(v ⊗ w)` depend on `v ⊗ w`
  equivariantly, and `u` is stable under the action.
* `lMinusSpan_comul_of_eq_sum`, `counitLeft_lMinusSpan_comul`, `counitRight_lMinusSpan_comul`,
  `lMinusSpan_comul_one`: the formula for the comultiplication, for which the counit is a counit
  on both sides.
* `lMinusSpan_antipode_of_eq_sum`, `lMinusSpan_antipode_one`,
  `lMinusSpan_antipode_of_isRibbonElement`: the formula for the antipode, and its form
  `ν κ⁻¹ ∑ S(R'') S(x) R'` for a ribbon Hopf algebra.
* `dualBraidedAntipode_eq_braidedAntipode`, `lMinusSpan_antipode_of_central`: the antipode is the
  antipode `x ↦ ∑ R'' S(R' ▷ x)` of the transmutation of `A`, and it is the antipode of `A` on
  central elements.
* `lTensor_dualBraidedAntipode_comm_mul`, `lMinusSpan_antipode_lMinusElement`: the antipode
  inverts the monodromy, `(id ⊗ γ_U)(R₂₁ R) = R⁻¹ (R₂₁)⁻¹`.
* `lMinusSpan_mul_mem`, `lMinusSpan_comul_mem`, `lMinusSpan_antipode_mem`: `u` is stable under
  the product, the comultiplication and the antipode.
* `dualBraidedAntipode_sweedler_x`: a value of the antipode where the Drinfeld element is not
  central.
* `lMinusSpan_mul_mem_of_comm_mul_eq_one`, `lMinusSpan_comul_mem_of_comm_mul_eq_one`,
  `lMinusSpan_antipode_mem_of_comm_mul_eq_one`: when the double braiding is trivial the line of
  scalars `u` is stable under the product, the comultiplication and the antipode.

## The Drinfeld double of a finite group

* `lMinusElement_double`, `single_mem_lMinusSpan_double`, `lMinusSpan_double_eq_top`: every basis
  vector `δ_a b` is an element `l_V⁻(v ⊗ w)`, and `u` is the whole double.
* `lMinusSpan_act_double`, `lMinusSpan_mul_double`, `lMinusSpan_counit_double`,
  `lMinusSpan_comul_double`, `lMinusSpan_antipode_double`: the five operations on the basis.
* `dualBraidedComul_double_coassoc`, `mul'_rTensor_dualBraidedAntipode_lMinusSpan_comul_double`,
  `mul'_lTensor_dualBraidedAntipode_lMinusSpan_comul_double`: the comultiplication is
  coassociative and the antipode inverts the identity for the convolution.
* `lMinusSpan_comul_double_ne_comul`, `lMinusSpan_antipode_double_ne_antipode`: for a group that
  is not commutative these are not the comultiplication and the antipode of the double.
-/

namespace Hopf.LMinusSanity

open TensorProduct CategoryTheory

universe u v

section General

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-! ### The inverse of the antipode and the dual module -/

/-- `hR.antipodeSymm` is a right inverse of the antipode. -/
theorem antipode_antipodeSymm (hR : IsUniversalRMatrix k R) (a : A) :
    HopfAlgebra.antipode k (hR.antipodeSymm a) = a :=
  (LinearEquiv.ofBijective (HopfAlgebra.antipode k) hR.antipode_bijective).apply_symm_apply a

/-- `hR.antipodeSymm` is a left inverse of the antipode. -/
theorem antipodeSymm_antipode (hR : IsUniversalRMatrix k R) (a : A) :
    hR.antipodeSymm (HopfAlgebra.antipode k a) = a :=
  (LinearEquiv.ofBijective (HopfAlgebra.antipode k) hR.antipode_bijective).symm_apply_apply a

/-- The dual module `V∨` of a finite-dimensional module `V` of a Hopf algebra with a universal
R-matrix: the dual space, on which `a` acts by the transpose of `S⁻¹ a`. -/
noncomputable abbrev leftDual (hR : IsUniversalRMatrix k R) (V : FDRep k A) : FDRep k A where
  V := Module.Dual k V.V
  ρ := leftDualRep (T := hR.antipodeSymm.toLinearMap) (antipodeSymm_antipode hR)
    (antipode_antipodeSymm hR) V.ρ

/-- The coefficient `⟨v, a w⟩` is the value at `v` of the translate of `w` by `a` in the dual
module `V∨`. -/
theorem dualCoeff_apply (hR : IsUniversalRMatrix k R) (V : FDRep k A) (v : V.V)
    (w : Module.Dual k V.V) (a : A) :
    FDRep.dualCoeff hR V v w a = (leftDual hR V).ρ a w v := rfl

/-- `⟨v, a w⟩ = w (S⁻¹ a • v)`. -/
theorem dualCoeff_apply' (hR : IsUniversalRMatrix k R) (V : FDRep k A) (v : V.V)
    (w : Module.Dual k V.V) (a : A) :
    FDRep.dualCoeff hR V v w a = w (V.ρ (hR.antipodeSymm a) v) := rfl

/-! ### The operator as a double braiding followed by an evaluation -/

/-- The evaluation `V ⊗ V∨ → k`, `v ⊗ w ↦ w v`, is a homomorphism of modules, and the operator
`l_V⁻(v ⊗ w)` on `X` sends `x` to the value of `(ev ⊗ id_X) ∘ (id_V ⊗ c_{X,V∨} ∘ c_{V∨,X})` at
`v ⊗ w ⊗ x`, where `c` is the braiding of the category of finite-dimensional modules given by
`R`. -/
theorem lMinus_apply_eq_evaluation_braiding_braiding (hR : IsUniversalRMatrix k R)
    (V X : FDRep k A) (v : V.V) (w : Module.Dual k V.V) (x : X.V) :
    IsRepHom (tensorRep V.ρ (leftDual hR V).ρ) (trivialRep k A) (contractFlip k V.V) ∧
      lMinus hR V v w X x =
        TensorProduct.lid k X.V ((contractFlip k V.V).rTensor X.V
          ((TensorProduct.assoc k V.V (Module.Dual k V.V) X.V).symm
            (v ⊗ₜ[k] FDRep.braidingEquiv hR X (leftDual hR V)
              (FDRep.braidingEquiv hR (leftDual hR V) X (w ⊗ₜ[k] x))))) := by
  refine ⟨isRepHom_contractFlip (antipodeSymm_antipode hR) (antipode_antipodeSymm hR) V.ρ, ?_⟩
  rw [lid_contractFlip_rTensor_assoc_symm]
  have h : FDRep.braidingEquiv hR X (leftDual hR V)
        (FDRep.braidingEquiv hR (leftDual hR V) X (w ⊗ₜ[k] x)) =
      extTensorRep (leftDual hR V).ρ X.ρ (TensorProduct.comm k A A R * R) (w ⊗ₜ[k] x) :=
    LinearMap.congr_fun (braidMap_comp_braidMap R R (leftDual hR V).ρ X.ρ) (w ⊗ₜ[k] x)
  rw [h]
  exact (lid_eval_rTensor_extTensorRep (antipodeSymm_antipode hR) (antipode_antipodeSymm hR)
    V.ρ X.ρ _ v w x).symm

/-! ### The formula with the R-matrix -/

/-- For `R = ∑ aᵢ ⊗ bᵢ` the operator `l_V⁻(v ⊗ w)` sends `x` to
`∑ ⟨v, bⱼ aᵢ w⟩ aⱼ bᵢ x`, the sum over `i` and `j`, where `⟨v, a w⟩ = w (S⁻¹ a • v)`. -/
theorem lMinus_apply_of_eq_sum {ι : Type*} (hR : IsUniversalRMatrix k R) (s : Finset ι)
    (a b : ι → A) (h : R = ∑ i ∈ s, a i ⊗ₜ[k] b i) (V X : FDRep k A) (v : V.V)
    (w : Module.Dual k V.V) (x : X.V) :
    lMinus hR V v w X x =
      ∑ i ∈ s, ∑ j ∈ s, w (V.ρ (hR.antipodeSymm (b j * a i)) v) • X.ρ (a j * b i) x := by
  have hQ : TensorProduct.comm k A A R * R =
      ∑ p ∈ s ×ˢ s, (b p.2 * a p.1) ⊗ₜ[k] (a p.2 * b p.1) := by
    rw [Finset.sum_product]
    subst h
    simp only [map_sum, TensorProduct.comm_tmul, Finset.sum_mul, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul]
  rw [lMinus, lMinusElement, hQ, lid_rTensor_sum_tmul, Finset.sum_product, map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply]
  rfl

/-! ### The operators form an endomorphism of the forgetful functor -/

/-- The operators `l_V⁻(v ⊗ w)` commute with every homomorphism of modules: together they are
an endomorphism of the forgetful functor to vector spaces. -/
theorem comp_lMinus (hR : IsUniversalRMatrix k R) (V : FDRep k A) (v : V.V)
    (w : Module.Dual k V.V) {X Y : FDRep k A} (f : X ⟶ Y) :
    f.1 ∘ₗ lMinus hR V v w X = lMinus hR V v w Y ∘ₗ f.1 :=
  f.2 _

/-- The operator `l_V⁻(v ⊗ w)` is linear in `v`. -/
theorem lMinus_add_smul_left (hR : IsUniversalRMatrix k R) (V : FDRep k A) (v v' : V.V) (c : k)
    (w : Module.Dual k V.V) (X : FDRep k A) :
    lMinus hR V (v + c • v') w X = lMinus hR V v w X + c • lMinus hR V v' w X := by
  have h : FDRep.dualCoeff hR V (v + c • v') w =
      FDRep.dualCoeff hR V v w + c • FDRep.dualCoeff hR V v' w := by
    ext a
    simp [FDRep.dualCoeff]
  simp only [lMinus, lMinusElement, h, LinearMap.rTensor_add, LinearMap.rTensor_smul,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]

/-- The operator `l_V⁻(v ⊗ w)` is linear in `w`. -/
theorem lMinus_add_smul_right (hR : IsUniversalRMatrix k R) (V : FDRep k A) (v : V.V) (c : k)
    (w w' : Module.Dual k V.V) (X : FDRep k A) :
    lMinus hR V v (w + c • w') X = lMinus hR V v w X + c • lMinus hR V v w' X := by
  have h : FDRep.dualCoeff hR V v (w + c • w') =
      FDRep.dualCoeff hR V v w + c • FDRep.dualCoeff hR V v w' := by
    ext a
    simp [FDRep.dualCoeff]
  simp only [lMinus, lMinusElement, h, LinearMap.rTensor_add, LinearMap.rTensor_smul,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]

/-! ### Values -/

/-- `(ε ⊗ id)(R₂₁ R) = 1` for a universal R-matrix `R`. -/
theorem lid_counit_rTensor_comm_mul (hR : IsUniversalRMatrix k R) :
    TensorProduct.lid k A ((Coalgebra.counit (R := k) (A := A)).rTensor A
      (TensorProduct.comm k A A R * R)) = 1 := by
  have h : ∀ Q : A ⊗[k] A, counitLeft k A (TensorProduct.comm k A A Q) = counitRight k A Q := by
    intro Q
    rw [counitLeft_apply, counitRight_apply]
    induction Q using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← counitLeft_apply, map_mul, h, hR.counitRight_eq_one, hR.counitLeft_eq_one, one_mul]

/-- For the trivial module `V = k` the element `l_V⁻(c ⊗ w)` is the scalar `w c`. -/
theorem lMinusElement_trivial (hR : IsUniversalRMatrix k R) (c : k) (w : Module.Dual k k) :
    lMinusElement hR (FDRep.trivial k A) c w = w c • (1 : A) := by
  have h : FDRep.dualCoeff hR (FDRep.trivial k A) c w =
      w c • Coalgebra.counit (R := k) (A := A) := by
    ext a
    have h1 : FDRep.dualCoeff hR (FDRep.trivial k A) c w a =
        w (Coalgebra.counit (R := k) (hR.antipodeSymm a) • c) := rfl
    have hc : Coalgebra.counit (R := k) (hR.antipodeSymm a) = Coalgebra.counit (R := k) a :=
      counit_antipodeInv (T := hR.antipodeSymm.toLinearMap) (antipode_antipodeSymm hR) a
    rw [h1, map_smul, hc, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [lMinusElement, h, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul,
    lid_counit_rTensor_comm_mul hR]

/-- For the trivial module `V = k` the operator `l_V⁻(c ⊗ w)` is the scalar `w c` on every
module: braiding with the unit object is trivial. -/
theorem lMinus_trivial (hR : IsUniversalRMatrix k R) (c : k) (w : Module.Dual k k)
    (X : FDRep k A) : lMinus hR (FDRep.trivial k A) c w X = w c • LinearMap.id := by
  rw [lMinus, lMinusElement_trivial, map_smul, map_one]
  rfl

/-- When the monodromy `R₂₁ R` is `1` the element `l_V⁻(v ⊗ w)` is the scalar `w v`. -/
theorem lMinusElement_of_comm_mul_eq_one (hR : IsUniversalRMatrix k R)
    (h : TensorProduct.comm k A A R * R = 1) (V : FDRep k A) (v : V.V)
    (w : Module.Dual k V.V) : lMinusElement hR V v w = w v • (1 : A) := by
  have h1 : FDRep.dualCoeff hR V v w 1 = w v := by
    rw [dualCoeff_apply', show hR.antipodeSymm 1 = 1 from
      antipodeInv_one (T := hR.antipodeSymm.toLinearMap) (antipodeSymm_antipode hR), map_one]
    rfl
  rw [lMinusElement, h, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, h1]

/-- When the monodromy `R₂₁ R` is `1` the operator `l_V⁻(v ⊗ w)` is the scalar `⟨v, w⟩ = w v`
on every module. -/
theorem lMinus_of_comm_mul_eq_one (hR : IsUniversalRMatrix k R)
    (h : TensorProduct.comm k A A R * R = 1) (V X : FDRep k A) (v : V.V)
    (w : Module.Dual k V.V) : lMinus hR V v w X = w v • LinearMap.id := by
  rw [lMinus, lMinusElement_of_comm_mul_eq_one hR h, map_smul, map_one]
  rfl

/-- For a triangular Hopf algebra every `l_V⁻(v ⊗ w)` is the scalar `w v`: the double braiding
is trivial. -/
theorem lMinus_of_isTriangular (hR : IsTriangular k R) (V X : FDRep k A) (v : V.V)
    (w : Module.Dual k V.V) :
    lMinus hR.toIsUniversalRMatrix V v w X = w v • LinearMap.id :=
  lMinus_of_comm_mul_eq_one _ hR.flip_mul V X v w

end General

/-! ### The group of order three -/

section CyclicThree

open CyclicThree

variable {K : Type u} [Field K] [Invertible (3 : K)] {ζ : K}

/-- The group algebra of `ℤ/3` with the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of a primitive cube
root of unity `ζ`, and `V` the character `g ↦ ζ`: the operator `l_V⁻(1 ⊗ 1)` is the action of the
generator `g` on every module, which is not a scalar. -/
theorem lMinus_charRep (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ3 : ζ ^ 3 = 1)
    (X : FDRep K (MonoidAlgebra K (Multiplicative (ZMod 3)))) :
    lMinus (isUniversalRMatrix_rMatrix hζ (isGroupLikeElem_gen K) (gen_pow_three K))
      (charRep K hζ3) (1 : K) (LinearMap.id : K →ₗ[K] K) X = X.ρ (gen K) := by
  set hR := isUniversalRMatrix_rMatrix hζ (isGroupLikeElem_gen K) (gen_pow_three K)
  have hS1 : hR.antipodeSymm 1 = 1 :=
    antipodeInv_one (T := hR.antipodeSymm.toLinearMap) (antipodeSymm_antipode hR)
  have hSg : hR.antipodeSymm (gen K) = gen K ^ 2 := by
    have h := antipodeSymm_antipode hR (gen K ^ 2)
    rwa [antipode_gen_sq] at h
  have hSg2 : hR.antipodeSymm (gen K ^ 2) = gen K := by
    have h := antipodeSymm_antipode hR (gen K)
    rwa [antipode_gen] at h
  have h := lid_rTensor_rMatrix_sq_of_inv hζ (gen K)
    (FDRep.dualCoeff hR (charRep K hζ3) (1 : K) (LinearMap.id : K →ₗ[K] K)) (c := 1)
    (by rw [dualCoeff_apply', hS1, _root_.map_one (charRep K hζ3).ρ]; rfl)
    (by rw [dualCoeff_apply', hSg, charRep_ρ_gen_sq]; rfl)
    (by rw [dualCoeff_apply', hSg2, charRep_ρ_gen]; rfl)
  rw [lMinus, lMinusElement, comm_rMatrix_mul_rMatrix hζ (gen_pow_three K), h, one_smul]

end CyclicThree

/-! ### The subspace `u` -/

section Span

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- Every element `l_V⁻(v ⊗ w)` lies in `u`. -/
theorem lMinusElement_mem_lMinusSpan (hR : IsUniversalRMatrix k R) (V : FDRep k A) (v : V.V)
    (w : Module.Dual k V.V) : lMinusElement hR V v w ∈ (lMinusSpan hR).1 :=
  Submodule.subset_span ⟨V, v, w, rfl⟩

/-- Every operator `l_V⁻(v ⊗ w)` on a module `X` is the action of an element of `u`. -/
theorem lMinus_mem_map_lMinusSpan (hR : IsUniversalRMatrix k R) (V X : FDRep k A) (v : V.V)
    (w : Module.Dual k V.V) : lMinus hR V v w X ∈ (lMinusSpan hR).1.map X.ρ.toLinearMap :=
  Submodule.mem_map_of_mem (lMinusElement_mem_lMinusSpan hR V v w)

/-- The unit of `A` lies in `u`: it is `l_V⁻(1 ⊗ 1)` for the trivial module `V = k`. -/
theorem one_mem_lMinusSpan (hR : IsUniversalRMatrix k R) :
    (1 : A) ∈ (lMinusSpan hR).1 := by
  have h := lMinusElement_mem_lMinusSpan hR (FDRep.trivial k A) (1 : k) LinearMap.id
  rwa [lMinusElement_trivial, LinearMap.id_apply, one_smul] at h

/-- If the monodromy is written as `R₂₁ R = ∑ aᵢ ⊗ bᵢ`, then `u` lies in the span of the
`bᵢ`. -/
theorem lMinusSpan_le_span_of_eq_sum {ι : Type*} (hR : IsUniversalRMatrix k R) (s : Finset ι)
    (a b : ι → A) (h : TensorProduct.comm k A A R * R = ∑ i ∈ s, a i ⊗ₜ[k] b i) :
    (lMinusSpan hR).1 ≤ Submodule.span k (b '' (s : Set ι)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨V, v, w, rfl⟩
  rw [lMinusElement, h]
  exact lid_rTensor_mem_span _ s a b

/-- For `R = ∑ aᵢ ⊗ bᵢ` the subspace `u` lies in the span of the products `a b`, where `a` is
in the span of the first legs `aᵢ` and `b` in the span of the second legs `bᵢ`: for a shortest
such expression of `R` this is the inclusion `u ⊂ h = h₊ h₋`. -/
theorem lMinusSpan_le_span_mul_span_of_eq_sum {ι : Type*} (hR : IsUniversalRMatrix k R)
    (s : Finset ι) (a b : ι → A) (h : R = ∑ i ∈ s, a i ⊗ₜ[k] b i) :
    (lMinusSpan hR).1 ≤
      Submodule.span k (a '' (s : Set ι)) * Submodule.span k (b '' (s : Set ι)) := by
  have hQ : TensorProduct.comm k A A R * R =
      ∑ p ∈ s ×ˢ s, (b p.2 * a p.1) ⊗ₜ[k] (a p.2 * b p.1) := by
    rw [Finset.sum_product]
    subst h
    simp only [map_sum, TensorProduct.comm_tmul, Finset.sum_mul, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul]
  refine (lMinusSpan_le_span_of_eq_sum hR (s ×ˢ s) _ _ hQ).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨p, hp, rfl⟩
  rw [Finset.mem_coe, Finset.mem_product] at hp
  exact Submodule.mul_mem_mul (Submodule.subset_span ⟨p.2, hp.2, rfl⟩)
    (Submodule.subset_span ⟨p.1, hp.1, rfl⟩)

/-- The subspace `u` is finite-dimensional, whatever the dimension of `A`. -/
theorem finiteDimensional_lMinusSpan (hR : IsUniversalRMatrix k R) :
    FiniteDimensional k (lMinusSpan hR).1 := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (TensorProduct.comm k A A R * R)
  have hle := lMinusSpan_le_span_of_eq_sum hR S Prod.fst Prod.snd hS
  have : FiniteDimensional k (Submodule.span k (Prod.snd '' (S : Set (A × A)))) :=
    FiniteDimensional.span_of_finite k (S.finite_toSet.image _)
  exact Submodule.finiteDimensional_of_le hle

/-- Every element of `u` is obtained from the monodromy `R₂₁ R` by contracting its first leg
against a linear form: `u` lies in the range of `f ↦ (f ⊗ id)(R₂₁ R)`, written as the
contraction of the second leg of `R R₂₁`. -/
theorem lMinusSpan_le_range_contractSnd (hR : IsUniversalRMatrix k R) :
    (lMinusSpan hR).1 ≤
      LinearMap.range (contractSnd k (R * TensorProduct.comm k A A R)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨V, v, w, rfl⟩
  refine ⟨FDRep.dualCoeff hR V v w, ?_⟩
  rw [← lid_rTensor_comm, comm_mul]
  congr 3
  exact (TensorProduct.comm k A A).symm_apply_apply R

/-- When the monodromy `R₂₁ R` is `1`, in particular for a triangular Hopf algebra, `u` is the
line of scalars. -/
theorem lMinusSpan_of_comm_mul_eq_one (hR : IsUniversalRMatrix k R)
    (h : TensorProduct.comm k A A R * R = 1) :
    (lMinusSpan hR).1 = Submodule.span k {(1 : A)} := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (one_mem_lMinusSpan hR)))
  rintro _ ⟨V, v, w, rfl⟩
  rw [lMinusElement_of_comm_mul_eq_one hR h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end Span

section SpanFinite

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- For a finite-dimensional Hopf algebra, `u` is the range of `f ↦ (f ⊗ id)(R₂₁ R)` on all
linear forms `f`, written as the contraction of the second leg of `R R₂₁`: every linear form is
a coefficient `a ↦ ⟨1, a w⟩` of the regular module. -/
theorem lMinusSpan_eq_range_contractSnd [FiniteDimensional k A] (hR : IsUniversalRMatrix k R) :
    (lMinusSpan hR).1 =
      LinearMap.range (contractSnd k (R * TensorProduct.comm k A A R)) := by
  refine le_antisymm (lMinusSpan_le_range_contractSnd hR) ?_
  rintro _ ⟨f, rfl⟩
  have hf : FDRep.dualCoeff hR ⟨A, Algebra.lmul k A⟩ (1 : A)
      (f ∘ₗ HopfAlgebra.antipode k) = f := by
    ext a
    change f (HopfAlgebra.antipode k (hR.antipodeSymm a * 1)) = f a
    rw [mul_one, antipode_antipodeSymm]
  have h := lMinusElement_mem_lMinusSpan hR ⟨A, Algebra.lmul k A⟩ (1 : A)
    (f ∘ₗ HopfAlgebra.antipode k)
  rw [lMinusElement, hf] at h
  rw [← lid_rTensor_comm, comm_mul]
  convert h using 4
  exact (TensorProduct.comm k A A).symm_apply_apply R

/-- For a finite-dimensional factorizable Hopf algebra, `u` is all of `A`. -/
theorem lMinusSpan_eq_top_of_isFactorizable [FiniteDimensional k A] (hR : IsFactorizable k R) :
    (lMinusSpan hR.toIsUniversalRMatrix).1 = ⊤ := by
  rw [lMinusSpan_eq_range_contractSnd, LinearMap.range_eq_top]
  have hbij : Function.Bijective (contractSnd k (TensorProduct.comm k A A R * R)) :=
    hR.bijective
  have hinj : Function.Injective (contractSnd k (R * TensorProduct.comm k A A R)) := by
    refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
    ext a
    obtain ⟨g, rfl⟩ := hbij.2 a
    have h := apply_lid_rTensor f g (TensorProduct.comm k A A R * R)
    rw [← h, ← lid_rTensor_comm] at *
    have h2 : TensorProduct.comm k A A (R * TensorProduct.comm k A A R) =
        TensorProduct.comm k A A R * R := by
      rw [comm_mul]
      congr 1
      exact (TensorProduct.comm k A A).symm_apply_apply R
    rw [h2] at hf
    rw [hf, map_zero, LinearMap.zero_apply]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := k) (V := A))).mp hinj

end SpanFinite

section SpanCyclicThree

open CyclicThree

variable {K : Type u} [Field K] [Invertible (3 : K)] {ζ : K}

/-- For the group algebra of `ℤ/3` with the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of a primitive
cube root of unity, which is factorizable, `u` is the whole group algebra. -/
theorem lMinusSpan_rMatrix_gen (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (lMinusSpan
      (isUniversalRMatrix_rMatrix hζ (isGroupLikeElem_gen K) (gen_pow_three K))).1 = ⊤ :=
  lMinusSpan_eq_top_of_isFactorizable (isFactorizable_rMatrix_gen hζ)

omit [Invertible (3 : K)] in
/-- For the group algebra of `ℤ/3` with the trivial R-matrix `1 ⊗ 1`, `u` is the line of
scalars, not the whole group algebra. -/
theorem lMinusSpan_one_ne_top :
    (lMinusSpan (isUniversalRMatrix_one_iff.mpr fun x => Coalgebra.comm_comul K x :
      IsUniversalRMatrix K (1 : MonoidAlgebra K (Multiplicative (ZMod 3)) ⊗[K]
        MonoidAlgebra K (Multiplicative (ZMod 3))))).1 ≠ ⊤ := by
  rw [lMinusSpan_of_comm_mul_eq_one _ (by rw [comm_one, one_mul])]
  intro h
  have hg : gen K ∈ Submodule.span K {(1 : MonoidAlgebra K (Multiplicative (ZMod 3)))} := by
    rw [h]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hg
  have h2 : c • (1 : MonoidAlgebra K (Multiplicative (ZMod 3))) + (0 : K) • gen K +
      (0 : K) • gen K ^ 2 = (0 : K) • (1 : MonoidAlgebra K (Multiplicative (ZMod 3))) +
        (1 : K) • gen K + (0 : K) • gen K ^ 2 := by
    rw [hc, zero_smul, zero_smul, zero_smul, one_smul, add_zero, add_zero, zero_add, add_zero]
  exact zero_ne_one (coeff_eq_of_smul_add_eq K h2).2.1

end SpanCyclicThree

section SpanCyclicTwo

variable (K : Type u) [Field K] [Invertible (2 : K)]

/-- For the group algebra of `ℤ/2` with the R-matrix `½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)`, which
is triangular and is not `1 ⊗ 1`, `u` is the line of scalars: the monodromy `R₂₁ R` is `1`. -/
theorem lMinusSpan_rMatrix_cyclicTwo :
    (lMinusSpan (Bicharacter.isUniversalRMatrix_rMatrix (CyclicTwo.isGroupLikeElem_gen K)
      (CyclicTwo.isGroupLikeElem_gen K) (CyclicTwo.gen_mul_gen K)
      (CyclicTwo.gen_mul_gen K))).1 =
      Submodule.span K {(1 : MonoidAlgebra K (Multiplicative (ZMod 2)))} :=
  lMinusSpan_of_comm_mul_eq_one _ (Bicharacter.isTriangular_rMatrix_self
    (CyclicTwo.isGroupLikeElem_gen K) (CyclicTwo.gen_mul_gen K)).flip_mul

/-- For the group algebra of `ℤ/2` with the R-matrix `½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` the
generator `g`, a coefficient of the first leg of `R` itself, does not lie in `u`. -/
theorem gen_notMem_lMinusSpan_cyclicTwo :
    CyclicTwo.gen K ∉ (lMinusSpan (Bicharacter.isUniversalRMatrix_rMatrix
      (CyclicTwo.isGroupLikeElem_gen K) (CyclicTwo.isGroupLikeElem_gen K)
      (CyclicTwo.gen_mul_gen K) (CyclicTwo.gen_mul_gen K))).1 := by
  rw [lMinusSpan_rMatrix_cyclicTwo]
  exact CyclicTwo.gen_notMem_span_one K

end SpanCyclicTwo

/-! ### The operations of `U` on `u` -/

section Operations

open Coalgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- The action of `A` on `u` is the adjoint action: for `Δ a = ∑ lᵢ ⊗ rᵢ` the element `a` sends
`x` to `∑ lᵢ x S(rᵢ)`. -/
theorem lMinusSpan_act_of_comul_eq_sum {ι : Type*} (hR : IsUniversalRMatrix k R) (s : Finset ι)
    (l r : ι → A) (a : A) (ha : comul (R := k) a = ∑ i ∈ s, l i ⊗ₜ[k] r i)
    (x : (lMinusSpan hR).1) :
    (lMinusSpan hR).2.1 a x = ∑ i ∈ s, l i * x * HopfAlgebra.antipode k (r i) := by
  change adjoint k a x = _
  rw [adjoint_apply, ha, map_sum]
  simp

/-- A group-like element `g` acts on `u` by conjugation: it sends `x` to `g x S(g)`. -/
theorem lMinusSpan_act_of_isGroupLikeElem (hR : IsUniversalRMatrix k R) {g : A}
    (hg : IsGroupLikeElem k g) (x : (lMinusSpan hR).1) :
    (lMinusSpan hR).2.1 g x = g * x * HopfAlgebra.antipode k g :=
  adjoint_of_isGroupLikeElem hg x

/-- The unit of `A` acts on `u` as the identity. -/
theorem lMinusSpan_act_one (hR : IsUniversalRMatrix k R) (x : (lMinusSpan hR).1) :
    (lMinusSpan hR).2.1 1 x = x :=
  adjoint_one_left (x : A)

/-- `hR.antipodeSymm` reverses products. -/
theorem antipodeSymm_mul (hR : IsUniversalRMatrix k R) (x y : A) :
    hR.antipodeSymm (x * y) = hR.antipodeSymm y * hR.antipodeSymm x :=
  antipodeInv_mul (T := hR.antipodeSymm.toLinearMap) (antipodeSymm_antipode hR)
    (antipode_antipodeSymm hR) x y

/-- A linear map applied to the contraction of the first leg of a two-tensor is the contraction
of the first leg after the map is applied to the second leg. -/
theorem apply_lid_rTensor_eq (φ : Module.Dual k A) (f : A →ₗ[k] A) (Q : A ⊗[k] A) :
    f (TensorProduct.lid k A (φ.rTensor A Q)) =
      TensorProduct.lid k A (φ.rTensor A (f.lTensor A Q)) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Contraction of the first leg of `(p ⊗ 1) Q (q ⊗ 1)` against `φ` is contraction of the first
leg of `Q` against `a ↦ φ (p a q)`. -/
theorem lid_rTensor_mul_mul (φ : Module.Dual k A) (p q : A) (Q : A ⊗[k] A) :
    TensorProduct.lid k A (φ.rTensor A ((p ⊗ₜ[k] (1 : A)) * Q * (q ⊗ₜ[k] (1 : A)))) =
      TensorProduct.lid k A
        ((φ ∘ₗ LinearMap.mulLeft k p ∘ₗ LinearMap.mulRight k q).rTensor A Q) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]

/-- The adjoint action of `a`, with `Δ a = ∑ a₁ ⊗ a₂`, sends the element `l_V⁻(v ⊗ w)` to
`∑ l_V⁻(a₁ v ⊗ a₂ w)`, where `a₂ w = w ∘ S⁻¹ a₂` in the dual module: the element `l_V⁻(v ⊗ w)`
depends on `v ⊗ w` equivariantly. -/
theorem adjoint_lMinusElement (hR : IsUniversalRMatrix k R) (a : A) (V : FDRep k A) (v : V.V)
    (w : Module.Dual k V.V) :
    adjoint k a (lMinusElement hR V v w) =
      ∑ i ∈ (ℛ k a).index, lMinusElement hR V (V.ρ ((ℛ k a).left i) v)
        (w ∘ₗ V.ρ (hR.antipodeSymm ((ℛ k a).right i))) := by
  have hφ : ∀ l r : A, FDRep.dualCoeff hR V v w ∘ₗ
      LinearMap.mulLeft k (HopfAlgebra.antipode k l) ∘ₗ LinearMap.mulRight k r =
        FDRep.dualCoeff hR V (V.ρ l v) (w ∘ₗ V.ρ (hR.antipodeSymm r)) := by
    intro l r
    ext m
    change w (V.ρ (hR.antipodeSymm (HopfAlgebra.antipode k l * (m * r))) v) =
      w (V.ρ (hR.antipodeSymm r) (V.ρ (hR.antipodeSymm m) (V.ρ l v)))
    rw [antipodeSymm_mul, antipodeSymm_mul, antipodeSymm_antipode, map_mul, map_mul]
    rfl
  rw [lMinusElement, apply_lid_rTensor_eq,
    lTensor_adjoint_eq_conjFst _ (fun y => hR.comm_mul_mul_comul y)]
  conv_lhs => rw [← (ℛ k a).eq]
  simp only [map_sum, conjFst_tmul, lid_rTensor_mul_mul, hφ]
  rfl

/-- The subspace `u` is stable under the action of `A`: it is a submodule of `U`. -/
theorem lMinusSpan_act_mem (hR : IsUniversalRMatrix k R) (a : A)
    (x : (lMinusSpan hR).1) : (lMinusSpan hR).2.1 a x ∈ (lMinusSpan hR).1 := by
  obtain ⟨x, hx⟩ := x
  change adjoint k a x ∈ (lMinusSpan hR).1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨V, v, w, rfl⟩ := hy
    rw [adjoint_lMinusElement]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨V, _, _, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

/-- The comultiplication `∇` as a sum: for `R = ∑ aᵢ ⊗ bᵢ` and `Δ x = ∑ lⱼ ⊗ rⱼ` it sends `x` to
`∑ (bᵢ ▷ rⱼ) ⊗ aᵢ lⱼ`, the sum over `i` and `j`. -/
theorem dualBraidedComul_of_eq_sum {ι κ : Type*} (s : Finset ι) (a b : ι → A) (t : Finset κ)
    (l r : κ → A) (x : A) (hx : comul (R := k) x = ∑ j ∈ t, l j ⊗ₜ[k] r j) :
    dualBraidedComul (∑ i ∈ s, a i ⊗ₜ[k] b i) x =
      ∑ i ∈ s, ∑ j ∈ t, adjoint k (b i) (r j) ⊗ₜ[k] (a i * l j) := by
  simp only [dualBraidedComul, LinearMap.comp_apply, hx, map_sum, LinearMap.sum_apply,
    TensorProduct.mk_apply, LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul,
    TensorProduct.map_tmul, LinearMap.mul'_apply, TensorProduct.lift.tmul,
    TensorProduct.comm_tmul]
  exact Finset.sum_comm

/-- The comultiplication of `u`: for `R = ∑ aᵢ ⊗ bᵢ` and `Δ x = ∑ lⱼ ⊗ rⱼ` it sends `x` to
`∑ (bᵢ ▷ rⱼ) ⊗ aᵢ lⱼ`, where `▷` is the adjoint action. -/
theorem lMinusSpan_comul_of_eq_sum {ι κ : Type*} (hR : IsUniversalRMatrix k R) (s : Finset ι)
    (a b : ι → A) (h : R = ∑ i ∈ s, a i ⊗ₜ[k] b i) (t : Finset κ) (l r : κ → A)
    (x : (lMinusSpan hR).1) (hx : comul (R := k) (x : A) = ∑ j ∈ t, l j ⊗ₜ[k] r j) :
    (lMinusSpan hR).2.2.2.1 x =
      ∑ i ∈ s, ∑ j ∈ t, adjoint k (b i) (r j) ⊗ₜ[k] (a i * l j) := by
  subst h
  exact dualBraidedComul_of_eq_sum s a b t l r x hx

/-- `(ε ⊗ id)(∇x) = ((id ⊗ ε)(R)) x` for every two-tensor `R`. -/
theorem counitLeft_dualBraidedComul (R : A ⊗[k] A) (x : A) :
    counitLeft k A (dualBraidedComul R x) = counitRight k A R * x := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset R
  have hx := (ℛ k x).eq
  rw [hS, dualBraidedComul_of_eq_sum S Prod.fst Prod.snd _ _ _ x hx.symm]
  simp only [map_sum, counitLeft_tmul, counitRight_tmul, isAdInvariant_counit _ _,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ∑ j ∈ (ℛ k x).index, counit (R := k) ((ℛ k x).right j) • (ℛ k x).left j = x := by
    have := counitRight_comul (k := k) x
    rw [← hx, map_sum] at this
    simpa using this
  conv_rhs => rw [← h2]
  simp only [Finset.mul_sum, mul_smul_comm, smul_mul_assoc, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

/-- `(id ⊗ ε)(∇x) = ((ε ⊗ id)(R)) ▷ x` for every two-tensor `R`. -/
theorem counitRight_dualBraidedComul (R : A ⊗[k] A) (x : A) :
    counitRight k A (dualBraidedComul R x) = adjoint k (counitLeft k A R) x := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset R
  have hx := (ℛ k x).eq
  rw [hS, dualBraidedComul_of_eq_sum S Prod.fst Prod.snd _ _ _ x hx.symm]
  simp only [map_sum, counitLeft_tmul, counitRight_tmul, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ∑ j ∈ (ℛ k x).index, counit (R := k) ((ℛ k x).left j) • (ℛ k x).right j = x := by
    have := counitLeft_comul (k := k) x
    rw [← hx, map_sum] at this
    simpa using this
  conv_rhs => rw [← h2]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, Bialgebra.counit_mul]

/-- The counit of `u` is a left counit for its comultiplication: `(ε ⊗ id)(∇x) = x`. -/
theorem counitLeft_lMinusSpan_comul (hR : IsUniversalRMatrix k R)
    (x : (lMinusSpan hR).1) : counitLeft k A ((lMinusSpan hR).2.2.2.1 x) = x := by
  change counitLeft k A (dualBraidedComul R x) = x
  rw [counitLeft_dualBraidedComul, hR.counitRight_eq_one, one_mul]

/-- The counit of `u` is a right counit for its comultiplication: `(id ⊗ ε)(∇x) = x`. -/
theorem counitRight_lMinusSpan_comul (hR : IsUniversalRMatrix k R)
    (x : (lMinusSpan hR).1) : counitRight k A ((lMinusSpan hR).2.2.2.1 x) = x := by
  change counitRight k A (dualBraidedComul R x) = x
  rw [counitRight_dualBraidedComul, hR.counitLeft_eq_one, adjoint_one_left]

/-- The comultiplication of `u` sends the unit to `1 ⊗ 1`. -/
theorem lMinusSpan_comul_one (hR : IsUniversalRMatrix k R)
    (h1 : (1 : A) ∈ (lMinusSpan hR).1) :
    (lMinusSpan hR).2.2.2.1 ⟨1, h1⟩ = (1 : A) ⊗ₜ[k] (1 : A) := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset R
  have hx : comul (R := k) (1 : A) = ∑ j ∈ ({0} : Finset ℕ), (1 : A) ⊗ₜ[k] (1 : A) := by
    rw [Finset.sum_singleton, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  rw [lMinusSpan_comul_of_eq_sum hR S Prod.fst Prod.snd hS _ _ _ ⟨1, h1⟩ hx]
  simp only [Finset.sum_singleton, mul_one, adjoint_one_right, Algebra.algebraMap_eq_smul_one,
    smul_tmul, ← tmul_sum]
  have h := hR.counitRight_eq_one
  rw [hS, map_sum] at h
  simp only [counitRight_tmul] at h
  rw [h]

/-- The antipode `γ_U` as a sum: for `R = ∑ aᵢ ⊗ bᵢ` with Drinfeld element `u` it sends `x` to
`u⁻¹ ∑ S(bᵢ) S(x) aᵢ`. -/
theorem dualBraidedAntipode_of_eq_sum {ι : Type*} (s : Finset ι) (a b : ι → A) (x : A) :
    dualBraidedAntipode (∑ i ∈ s, a i ⊗ₜ[k] b i) x =
      Ring.inverse (drinfeldElement k (∑ i ∈ s, a i ⊗ₜ[k] b i)) *
        ∑ i ∈ s, HopfAlgebra.antipode k (b i) * HopfAlgebra.antipode k x * a i := by
  simp only [dualBraidedAntipode, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.includeLeft_apply, LinearMap.mulRight_apply, map_sum,
    TensorProduct.comm_tmul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    LinearMap.rTensor_tmul, LinearMap.mul'_apply, LinearMap.mulLeft_apply,
    HopfAlgebra.antipode_mul_antidistrib]

/-- The antipode of `u`: for `R = ∑ aᵢ ⊗ bᵢ` it sends `x` to `u⁻¹ ∑ S(bᵢ) S(x) aᵢ`, where `u` is
the Drinfeld element. -/
theorem lMinusSpan_antipode_of_eq_sum {ι : Type*} (hR : IsUniversalRMatrix k R) (s : Finset ι)
    (a b : ι → A) (h : R = ∑ i ∈ s, a i ⊗ₜ[k] b i) (x : (lMinusSpan hR).1) :
    (lMinusSpan hR).2.2.2.2.2 x = Ring.inverse (drinfeldElement k R) *
      ∑ i ∈ s, HopfAlgebra.antipode k (b i) * HopfAlgebra.antipode k (x : A) * a i := by
  subst h
  exact dualBraidedAntipode_of_eq_sum s a b x

/-- The antipode of `u` fixes the unit. -/
theorem lMinusSpan_antipode_one (hR : IsUniversalRMatrix k R)
    (h1 : (1 : A) ∈ (lMinusSpan hR).1) : (lMinusSpan hR).2.2.2.2.2 ⟨1, h1⟩ = 1 := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset R
  rw [lMinusSpan_antipode_of_eq_sum hR S Prod.fst Prod.snd hS]
  have hu : drinfeldElement k R =
      ∑ i ∈ S, HopfAlgebra.antipode k i.2 * HopfAlgebra.antipode k (1 : A) * i.1 := by
    rw [drinfeldElement_eq, hS, map_sum]
    simp
  rw [← hu, Ring.inverse_mul_cancel _ hR.isUnit_drinfeldElement]

/-- For a ribbon Hopf algebra, with ribbon element `v`, twist `ν = v⁻¹` and balancing element
`κ = u v⁻¹`, the antipode of `u` is `γ_U(x) = ν κ⁻¹ ∑ S(bᵢ) S(x) aᵢ`, where
`R = ∑ aᵢ ⊗ bᵢ`. -/
theorem lMinusSpan_antipode_of_isRibbonElement {ι : Type*} {v : A}
    (hv : IsRibbonElement k R v) (s : Finset ι) (a b : ι → A)
    (h : R = ∑ i ∈ s, a i ⊗ₜ[k] b i) (x : (lMinusSpan hv.toIsUniversalRMatrix).1) :
    (lMinusSpan hv.toIsUniversalRMatrix).2.2.2.2.2 x =
      Ring.inverse v * Ring.inverse (balancingElement k R v) *
        ∑ i ∈ s, HopfAlgebra.antipode k (b i) * HopfAlgebra.antipode k (x : A) * a i := by
  rw [lMinusSpan_antipode_of_eq_sum hv.toIsUniversalRMatrix s a b h]
  congr 1
  obtain ⟨V, hV⟩ := hv.isUnit_ribbon
  obtain ⟨U, hU⟩ := hv.toIsUniversalRMatrix.isUnit_drinfeldElement
  rw [balancingElement, ← hV, ← hU, Ring.inverse_unit, Ring.inverse_unit, ← Units.val_mul,
    Ring.inverse_unit, ← Units.val_mul]
  congr 1
  group

/-- The antipode `γ_U` attached to a two-tensor `R = ∑ aᵢ ⊗ bᵢ` with Drinfeld element `u` sends
`x` to `u⁻¹ ∑ S(bᵢ) S(x) aᵢ`, the sum written with `Hopf.antipodeSandwich`. -/
theorem dualBraidedAntipode_apply (R : A ⊗[k] A) (x : A) :
    dualBraidedAntipode R x = Ring.inverse (drinfeldElement k R) *
      antipodeSandwich k R (HopfAlgebra.antipode k x) := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset R
  rw [hS, dualBraidedAntipode_of_eq_sum]
  simp only [map_sum, LinearMap.sum_apply, antipodeSandwich_tmul]

/-- Link. For a universal R-matrix `R = ∑ R'ᵢ ⊗ R''ᵢ` the antipode `γ_U` is the antipode
`x ↦ ∑ R''ᵢ S(R'ᵢ ▷ x)` of the transmutation of `A`, the braided Hopf algebra that `A` becomes
with its adjoint action: `Hopf.braidedAntipode`. -/
theorem dualBraidedAntipode_eq_braidedAntipode (hR : IsUniversalRMatrix k R) :
    dualBraidedAntipode R = braidedAntipode k R := by
  ext x
  rw [dualBraidedAntipode_apply, hR.braidedAntipode_apply]

/-- The antipode of `u` is the antipode of `A` on the central elements of `A` that lie in
`u`. -/
theorem lMinusSpan_antipode_of_central (hR : IsUniversalRMatrix k R) (x : (lMinusSpan hR).1)
    (hx : ∀ y : A, y * (x : A) = x * y) :
    (lMinusSpan hR).2.2.2.2.2 x = HopfAlgebra.antipode k (x : A) := by
  change dualBraidedAntipode R x = _
  rw [dualBraidedAntipode_eq_braidedAntipode hR, hR.braidedAntipode_of_central hx]

/-- The antipode `γ_U` inverts the monodromy in its second factor:
`(id ⊗ γ_U)(R₂₁ R) = R⁻¹ (R₂₁)⁻¹`, where `R⁻¹ = (S ⊗ id)(R)`. -/
theorem lTensor_dualBraidedAntipode_comm_mul (hR : IsUniversalRMatrix k R) :
    (dualBraidedAntipode R).lTensor A (TensorProduct.comm k A A R * R) =
      (HopfAlgebra.antipode k).rTensor A R *
        TensorProduct.comm k A A ((HopfAlgebra.antipode k).rTensor A R) := by
  rw [dualBraidedAntipode_eq_braidedAntipode hR]
  exact hR.lTensor_braidedAntipode_comm_mul

/-- The antipode of `u` sends the element `l_V⁻(v ⊗ w)`, the contraction of the first factor
of the monodromy `R₂₁ R` against `a ↦ ⟨v, a w⟩`, to the contraction of the first factor of the
inverse `R⁻¹ (R₂₁)⁻¹` of the monodromy against the same linear form. -/
theorem lMinusSpan_antipode_lMinusElement (hR : IsUniversalRMatrix k R) (V : FDRep k A)
    (v : V.V) (w : Module.Dual k V.V) (h : lMinusElement hR V v w ∈ (lMinusSpan hR).1) :
    (lMinusSpan hR).2.2.2.2.2 ⟨lMinusElement hR V v w, h⟩ =
      TensorProduct.lid k A ((FDRep.dualCoeff hR V v w).rTensor A
        ((HopfAlgebra.antipode k).rTensor A R *
          TensorProduct.comm k A A ((HopfAlgebra.antipode k).rTensor A R))) := by
  change dualBraidedAntipode R (lMinusElement hR V v w) = _
  rw [lMinusElement, apply_lid_rTensor_eq, lTensor_dualBraidedAntipode_comm_mul hR]

/-- When the monodromy `R₂₁ R` is `1`, the line of scalars `u` is stable under the product. -/
theorem lMinusSpan_mul_mem_of_comm_mul_eq_one (hR : IsUniversalRMatrix k R)
    (h : TensorProduct.comm k A A R * R = 1) (x y : (lMinusSpan hR).1) :
    (lMinusSpan hR).2.2.1 x y ∈ (lMinusSpan hR).1 := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
    ((lMinusSpan_of_comm_mul_eq_one hR h).le hx)
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp
    ((lMinusSpan_of_comm_mul_eq_one hR h).le hy)
  change c • (1 : A) * d • (1 : A) ∈ _
  rw [smul_mul_smul_comm, mul_one]
  exact Submodule.smul_mem _ _ (one_mem_lMinusSpan hR)

/-- When the monodromy `R₂₁ R` is `1`, the comultiplication of `u` takes its values in
`u ⊗ u`: it sends `c • 1` to `c • (1 ⊗ 1)`. -/
theorem lMinusSpan_comul_mem_of_comm_mul_eq_one (hR : IsUniversalRMatrix k R)
    (h : TensorProduct.comm k A A R * R = 1) (x : (lMinusSpan hR).1) :
    (lMinusSpan hR).2.2.2.1 x ∈ LinearMap.range
      (TensorProduct.map (lMinusSpan hR).1.subtype (lMinusSpan hR).1.subtype) := by
  have h1 := one_mem_lMinusSpan hR
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((lMinusSpan_of_comm_mul_eq_one hR h).le x.2)
  have hx : x = c • (⟨1, h1⟩ : (lMinusSpan hR).1) := Subtype.ext hc.symm
  rw [hx, map_smul, lMinusSpan_comul_one hR h1]
  exact Submodule.smul_mem _ _ ⟨(⟨1, h1⟩ : (lMinusSpan hR).1) ⊗ₜ[k] ⟨1, h1⟩, rfl⟩

/-- When the monodromy `R₂₁ R` is `1`, the line of scalars `u` is stable under the antipode. -/
theorem lMinusSpan_antipode_mem_of_comm_mul_eq_one (hR : IsUniversalRMatrix k R)
    (h : TensorProduct.comm k A A R * R = 1) (x : (lMinusSpan hR).1) :
    (lMinusSpan hR).2.2.2.2.2 x ∈ (lMinusSpan hR).1 := by
  have h1 := one_mem_lMinusSpan hR
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((lMinusSpan_of_comm_mul_eq_one hR h).le x.2)
  have hx : x = c • (⟨1, h1⟩ : (lMinusSpan hR).1) := Subtype.ext hc.symm
  rw [hx, map_smul, lMinusSpan_antipode_one hR h1]
  exact Submodule.smul_mem _ _ h1

/-- The subspace `u` is stable under the product of `U`. -/
theorem lMinusSpan_mul_mem (hR : IsUniversalRMatrix k R) (x y : (lMinusSpan hR).1) :
    (lMinusSpan hR).2.2.1 x y ∈ (lMinusSpan hR).1 :=
  mul_mem_span_lid_rTensor_comm_mul hR (T := hR.antipodeSymm.toLinearMap)
    (antipodeSymm_antipode hR) (antipode_antipodeSymm hR) x.2 y.2

/-- The subspace `u` is stable under the comultiplication `∇` of `U`. -/
theorem lMinusSpan_comul_mem (hR : IsUniversalRMatrix k R) (x : (lMinusSpan hR).1) :
    (lMinusSpan hR).2.2.2.1 x ∈ LinearMap.range
      (TensorProduct.map (lMinusSpan hR).1.subtype (lMinusSpan hR).1.subtype) :=
  hR.braidedComul_mem_range_map_subtype_span (T := hR.antipodeSymm.toLinearMap)
    (antipodeSymm_mul hR) x.2

/-- The subspace `u` is stable under the antipode `γ_U` of `U`: with the adjoint action, the
product, the comultiplication and the counit it is a sub-object with all the operations. -/
theorem lMinusSpan_antipode_mem (hR : IsUniversalRMatrix k R) (x : (lMinusSpan hR).1) :
    (lMinusSpan hR).2.2.2.2.2 x ∈ (lMinusSpan hR).1 := by
  change dualBraidedAntipode R x ∈ _
  rw [dualBraidedAntipode_eq_braidedAntipode hR]
  exact hR.braidedAntipode_mem_span_lid_rTensor_comm_mul (T := hR.antipodeSymm.toLinearMap)
    (antipodeSymm_antipode hR) (antipode_antipodeSymm hR) x.2

end Operations

section SweedlerAntipode

/-- In Sweedler's Hopf algebra with `R = ½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` the Drinfeld
element is not central, and `γ_U` fixes `x`; the antipode of the algebra sends it to `g x`. -/
theorem dualBraidedAntipode_sweedler_x :
    dualBraidedAntipode (Sweedler.rMatrix (1 / 2 : ℚ) 0) Sweedler.x = Sweedler.x := by
  rw [dualBraidedAntipode_eq_braidedAntipode
    (Sweedler.isTriangular_rMatrix (by norm_num) 0).toIsUniversalRMatrix]
  simp only [Sweedler.rMatrix, Sweedler.rTensor, zero_smul, add_zero, map_smul, map_add, map_sub,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, braidedAntipode_tmul,
    LinearMap.comp_apply, LinearMap.mulLeft_apply,
    adjoint_one_left]
  rw [adjoint_of_isGroupLikeElem Sweedler.isGroupLikeElem_g]
  ext <;> simp <;> norm_num

end SweedlerAntipode

/-! ### The Drinfeld double of a finite group -/

section Double

open HopfAlgebra HopfAlgebra.GroupDouble

variable {k : Type u} [Field k] {G : Type u} [Group G] [Fintype G] [DecidableEq G]

/-- In the Drinfeld double `D(G)` of a finite group, with `R = ∑_g δ_g 1 ⊗ g`, every basis
vector `δ_a b` is an element `l_V⁻(v ⊗ w)`: for the regular module `V`, the vector `v = 1` and
the linear form `w` that reads the coefficient of `δ_{a b a⁻¹} a` of `S x`. -/
theorem lMinusElement_double (a b : G) :
    lMinusElement (isUniversalRMatrix_rMatrix (k := k) (G := G))
        ⟨GroupDouble k G, Algebra.lmul k (GroupDouble k G)⟩ (1 : GroupDouble k G)
        ((basis k G).coord (a * b * a⁻¹, a) ∘ₗ HopfAlgebra.antipode k) = single k a b := by
  have hf : FDRep.dualCoeff (isUniversalRMatrix_rMatrix (k := k) (G := G))
      ⟨GroupDouble k G, Algebra.lmul k (GroupDouble k G)⟩ (1 : GroupDouble k G)
      ((basis k G).coord (a * b * a⁻¹, a) ∘ₗ HopfAlgebra.antipode k) =
        (basis k G).coord (a * b * a⁻¹, a) := by
    ext y
    change (basis k G).coord (a * b * a⁻¹, a) (HopfAlgebra.antipode k
      ((isUniversalRMatrix_rMatrix (k := k) (G := G)).antipodeSymm y * 1)) = _
    rw [mul_one, antipode_antipodeSymm]
  rw [lMinusElement, hf, lid_rTensor_coord_comm_rMatrix_mul_rMatrix]

/-- Every basis vector `δ_a b` of the double `D(G)` lies in `u`. -/
theorem single_mem_lMinusSpan_double (a b : G) :
    single k a b ∈ (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).1 := by
  rw [← lMinusElement_double a b]
  exact Submodule.subset_span ⟨_, _, _, rfl⟩

/-- For the Drinfeld double of a finite group, which is factorizable, `u` is the whole double,
which is not commutative when the group has more than one element. -/
theorem lMinusSpan_double_eq_top :
    (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).1 = ⊤ := by
  rw [eq_top_iff, ← (basis k G).span_eq, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  exact single_mem_lMinusSpan_double p.1 p.2

/-- In the double `D(G)` a group element `g` acts on `δ_a b` by conjugating both indices:
`g ▷ δ_a b = δ_{g a g⁻¹} (g b g⁻¹)`. -/
theorem lMinusSpan_act_double (g a b : G)
    (h : single k a b ∈ (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).1) :
    (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).2.1 (ofGroup k g)
      ⟨single k a b, h⟩ = single k (g * a * g⁻¹) (g * b * g⁻¹) :=
  adjoint_ofGroup_single g a b

/-- In the double `D(G)` the product of `u` is the product of the double:
`δ_a b * δ_c d = δ_a (b d)` if `a = b c b⁻¹`, and `0` if not. -/
theorem lMinusSpan_mul_double (a b c d : G)
    (h : single k a b ∈ (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).1)
    (h' : single k c d ∈ (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).1) :
    (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).2.2.1 ⟨single k a b, h⟩
      ⟨single k c d, h'⟩ = if a = b * c * b⁻¹ then single k a (b * d) else 0 :=
  single_mul_single a b c d

/-- In the double `D(G)` the counit of `u` sends `δ_a b` to `1` if `a = 1` and to `0` if
not. -/
theorem lMinusSpan_counit_double (a b : G)
    (h : single k a b ∈ (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).1) :
    (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).2.2.2.2.1 ⟨single k a b, h⟩ =
      if a = 1 then 1 else 0 :=
  counit_single a b

/-- On the double `D(G)` the comultiplication `∇` attached to `R = ∑_g δ_g 1 ⊗ g` is the braided
comultiplication `δ_a b ↦ ∑_c δ_{a c⁻¹} (c b c⁻¹) ⊗ δ_c b`. -/
theorem dualBraidedComul_double :
    dualBraidedComul (rMatrix k G) = GroupDouble.braidedComul k G := by
  refine linearMap_ext fun a b => ?_
  have h := dualBraidedComul_of_eq_sum Finset.univ (fun g : G => single k g 1) (ofGroup k)
    Finset.univ (fun c => single k c b) (fun c => single k (c⁻¹ * a) b) (single k a b)
    (comul_single a b)
  rw [← rMatrix, sum_adjoint_tmul_mul_single] at h
  exact h

/-- In the double `D(G)` the comultiplication of `u` sends `δ_a b` to
`∑_c δ_{a c⁻¹} (c b c⁻¹) ⊗ δ_c b`. -/
theorem lMinusSpan_comul_double (a b : G)
    (h : single k a b ∈ (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).1) :
    (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).2.2.2.1 ⟨single k a b, h⟩ =
      ∑ c : G, single k (a * c⁻¹) (c * b * c⁻¹) ⊗ₜ[k] single k c b := by
  rw [← braidedComul_single, ← dualBraidedComul_double]
  rfl

/-- On the double `D(G)` the antipode `γ_U` attached to `R = ∑_g δ_g 1 ⊗ g` is the braided
antipode `δ_a b ↦ δ_{a b⁻¹ a⁻¹ b a⁻¹} (a b⁻¹ a⁻¹)`. -/
theorem dualBraidedAntipode_double :
    dualBraidedAntipode (rMatrix k G) = GroupDouble.braidedAntipode k G := by
  refine linearMap_ext fun a b => ?_
  have h := dualBraidedAntipode_of_eq_sum (k := k) Finset.univ (fun g : G => single k g 1)
    (ofGroup k) (single k a b)
  rw [← rMatrix, drinfeldElement_rMatrix, inverse_ribbonElement,
    ribbonElementInv_mul_sum_antipode] at h
  exact h

/-- In the double `D(G)` the antipode of `u` sends `δ_a b` to
`δ_{a b⁻¹ a⁻¹ b a⁻¹} (a b⁻¹ a⁻¹)`. -/
theorem lMinusSpan_antipode_double (a b : G)
    (h : single k a b ∈ (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).1) :
    (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).2.2.2.2.2 ⟨single k a b, h⟩ =
      single k (a * b⁻¹ * a⁻¹ * b * a⁻¹) (a * b⁻¹ * a⁻¹) := by
  rw [← braidedAntipode_single, ← dualBraidedAntipode_double]
  rfl

/-- On the double `D(G)` the comultiplication `∇` is coassociative. -/
theorem dualBraidedComul_double_coassoc :
    (TensorProduct.assoc k (GroupDouble k G) (GroupDouble k G) (GroupDouble k G)).toLinearMap ∘ₗ
      (dualBraidedComul (rMatrix k G)).rTensor (GroupDouble k G) ∘ₗ
        dualBraidedComul (rMatrix k G) =
      (dualBraidedComul (rMatrix k G)).lTensor (GroupDouble k G) ∘ₗ
        dualBraidedComul (rMatrix k G) := by
  rw [dualBraidedComul_double]
  exact braidedComul_coassoc

/-- In the double `D(G)` the antipode of `U` is a left inverse of the identity for the
convolution of the product with the comultiplication of `u`: `∑ γ_U(x₁) x₂ = ε(x) 1`. -/
theorem mul'_rTensor_dualBraidedAntipode_lMinusSpan_comul_double
    (x : (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).1) :
    LinearMap.mul' k (GroupDouble k G)
        ((dualBraidedAntipode (rMatrix k G)).rTensor (GroupDouble k G)
          ((lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).2.2.2.1 x)) =
      algebraMap k (GroupDouble k G)
        ((lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).2.2.2.2.1 x) := by
  change LinearMap.mul' k (GroupDouble k G)
    ((dualBraidedAntipode (rMatrix k G)).rTensor (GroupDouble k G)
      (dualBraidedComul (rMatrix k G) x)) = algebraMap k (GroupDouble k G) (Coalgebra.counit x.1)
  rw [dualBraidedAntipode_double, dualBraidedComul_double]
  exact mul'_rTensor_braidedAntipode_braidedComul x.1

/-- In the double `D(G)` the antipode of `U` is a right inverse of the identity for the
convolution of the product with the comultiplication of `u`: `∑ x₁ γ_U(x₂) = ε(x) 1`. -/
theorem mul'_lTensor_dualBraidedAntipode_lMinusSpan_comul_double
    (x : (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).1) :
    LinearMap.mul' k (GroupDouble k G)
        ((dualBraidedAntipode (rMatrix k G)).lTensor (GroupDouble k G)
          ((lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).2.2.2.1 x)) =
      algebraMap k (GroupDouble k G)
        ((lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).2.2.2.2.1 x) := by
  change LinearMap.mul' k (GroupDouble k G)
    ((dualBraidedAntipode (rMatrix k G)).lTensor (GroupDouble k G)
      (dualBraidedComul (rMatrix k G) x)) = algebraMap k (GroupDouble k G) (Coalgebra.counit x.1)
  rw [dualBraidedAntipode_double, dualBraidedComul_double]
  exact mul'_lTensor_braidedAntipode_braidedComul x.1

/-- In the double of a group with two elements `s`, `t` that do not commute, the
comultiplication of `u` is not the comultiplication of the double: they differ at `δ_1 t`. -/
theorem lMinusSpan_comul_double_ne_comul {s t : G} (hst : s * t ≠ t * s)
    (h : single k 1 t ∈ (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).1) :
    (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).2.2.2.1 ⟨single k 1 t, h⟩ ≠
      Coalgebra.comul (R := k) (single k 1 t) := by
  rw [lMinusSpan_comul_double, ← braidedComul_single]
  exact braidedComul_single_ne_comul_single hst

/-- In the double of a group with two elements `s`, `t` that do not commute, the antipode of
`u` is not the antipode of the double: they differ at `δ_s t`. -/
theorem lMinusSpan_antipode_double_ne_antipode {s t : G} (hst : s * t ≠ t * s)
    (h : single k s t ∈ (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).1) :
    (lMinusSpan (isUniversalRMatrix_rMatrix (k := k) (G := G))).2.2.2.2.2 ⟨single k s t, h⟩ ≠
      HopfAlgebra.antipode k (single k s t) := by
  rw [lMinusSpan_antipode_double, ← braidedAntipode_single]
  exact braidedAntipode_single_ne_antipode_single hst

end Double

end Hopf.LMinusSanity
