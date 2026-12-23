/-
The Grothendieck group of a tensor product algebra as an integral form, for any set of colours.
-/
import Canon.Bridge.Proofs.QuantumGroup.HighestWeightLattice
import Canon.Bridge.Proofs.Stendhal.K0
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.GrothendieckGroup
import Canon.Other.Proofs.DiagramAlgebra.Stendhal.Decategorification.Proofs

/-!
# The Grothendieck group of a tensor product algebra as an integral form

Webster's Theorem 4.38 for any set of colours, from the theorem of the other part of the library along the
isomorphisms of the Grothendieck groups, of the tensor products and of the forms. Here `q` acts on
`K₀` by the shift of the grading down by one, and the `F_i` act on the tensor product through
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`.

## Main statements

* `KLR.TensorProductAlgebra.exists_addEquiv_k0_piTensorIntegralForm_anyColours`
-/

noncomputable section

universe u v w

open scoped TensorProduct DirectSum

namespace KLR

namespace TensorProductAlgebra

open QuantumGroup QuantumGroup.IntegrableModule

/-- There is a bijection of `K₀(T^λ)` with the integral form of the tensor product, for any set of
colours, that takes `T⁻¹` to `q`, the classes of triples to standard vectors and the Euler form to
the form that is invariant for the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`; the first two properties
determine it. -/
theorem exists_addEquiv_k0_piTensorIntegralForm_anyColours {I : Type u} [DecidableEq I]
    {X : Type w} [AddCommGroup X] (C : CartanDatum I) (W : WeightLattice C X)
    {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials C Q)]
    {l : ℕ} (lam : Fin l → X) (hlam : ∀ m, W.IsDominant (lam m)) :
    let n := fun (m : Fin l) (i : I) => (W.coroot i (lam m)).toNat
    let 𝒜 := fun ν : Multiset I => grading C.pairing (fun i => (C.d i : ℤ)) Q n ν
    let V := ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)
    ∃ (B : (⨁ ν, KTheory.GradedK0 (𝒜 ν)) →+ (⨁ ν, KTheory.GradedK0 (𝒜 ν)) →+
        LaurentSeries ℤ)
      (η : (⨁ ν, KTheory.GradedK0 (𝒜 ν)) ≃+ piTensorIntegralForm W lam hlam),
      K0.IsEulerForm C.pairing (fun i => (C.d i : ℤ)) Q n B ∧
      (∀ x, (η ((LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • x) : V) =
        (RatFunc.X : RatFunc ℚ) • (η x : V)) ∧
      (∀ (ν : Multiset I) (s : StendhalTriple n ν),
        (η (DirectSum.of (fun ν => KTheory.GradedK0 (𝒜 ν)) ν
            (KTheory.SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q n s))) : V) =
          standardVector W lam hlam s) ∧
      (∀ η' : (⨁ ν, KTheory.GradedK0 (𝒜 ν)) →+ piTensorIntegralForm W lam hlam,
        (∀ x, (η' ((LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • x) : V) =
          (RatFunc.X : RatFunc ℚ) • (η' x : V)) →
        (∀ (ν : Multiset I) (s : StendhalTriple n ν),
          (η' (DirectSum.of (fun ν => KTheory.GradedK0 (𝒜 ν)) ν
              (KTheory.SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q n s))) : V) =
            standardVector W lam hlam s) →
        ∀ x, η' x = η x) ∧
      ∀ x y : ⨁ ν, KTheory.GradedK0 (𝒜 ν),
        (B x y).map (Int.castRingHom ℚ) =
          ((Carrier.twistedShapovalov C (fun m => labels W (lam m)) (η x).1 (η y).1 : RatFunc ℚ) :
            LaurentSeries ℚ) := by
  intro n 𝒜 V
  obtain ⟨η₀, hstd, huniq, hinj, hrange, hform⟩ :=
    Canon.exists_tensorProductDecategorification_proved
      (Fact.out : IsParameterPolynomials C Q).toOther n
  let e₀ : Canon.TensorProductAlgebra.K0 (Fact.out : IsParameterPolynomials C Q).toOther n ≃+
      Canon.QuantumGroup.HighestWeightTensor.integralForm C.toOther n :=
    ((LinearEquiv.ofInjective η₀ hinj).trans (LinearEquiv.ofEq _ _ hrange)).toAddEquiv
  let Φ := k0OtherEquiv (C := C) Q n
  let η : (⨁ ν, KTheory.GradedK0 (𝒜 ν)) ≃+ piTensorIntegralForm W lam hlam :=
    Φ.trans (e₀.trans (ofOtherIntegralForm W lam hlam))
  have hη : ∀ x, (η x : V) = ofOtherTensor W lam hlam (η₀ (Φ x)) := fun x => rfl
  have hΦT : ∀ x, Φ ((LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • x) =
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • Φ x := fun x => by
    rw [show Φ ((LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • x) = _ from
      k0OtherEquiv_T_smul Q n (-1) x, neg_neg]
  have hq : Canon.integralLaurentHom (LaurentPolynomial.T 1) = RatFunc.X := by simp
  refine ⟨otherEulerForm (C := C) Q n, η, isEulerForm_otherEulerForm Q n, fun x => ?_,
    fun ν s => ?_, fun η' hT hS x => ?_, fun x y => ?_⟩
  · rw [hη, hη, hΦT, map_smul, ofOtherTensor_laurent_smul, hq]
  · obtain ⟨μ, rfl⟩ : ∃ μ, Finsupp.toMultiset μ = ν :=
      ⟨Multiset.toFinsupp ν, Multiset.toFinsupp_toMultiset ν⟩
    rw [hη, show Φ _ = _ from k0OtherEquiv_projModule Q n s, hstd, StendhalTriple.toTriple_val]
    exact ofOtherTensor_standardVector W lam hlam s
  · let f : Canon.TensorProductAlgebra.K0 (Fact.out : IsParameterPolynomials C Q).toOther n →+
        Canon.QuantumGroup.HighestWeightTensor C.toOther n :=
      (ofOtherTensor W lam hlam).symm.toLinearMap.toAddMonoidHom.comp
        (((piTensorIntegralForm W lam hlam).subtype.toAddMonoidHom.comp η').comp
          Φ.symm.toAddMonoidHom)
    have hf : ∀ y, f y = (ofOtherTensor W lam hlam).symm (η' (Φ.symm y) : V) := fun y => rfl
    have hfT : ∀ y, f ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • y) =
        (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • f y := fun y => by
      obtain ⟨z, rfl⟩ := Φ.surjective y
      rw [← hΦT, hf, hf, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, hT,
        Canon.QuantumGroup.HighestWeightTensor.laurent_smul_def, hq, map_smul]
    let F : Canon.TensorProductAlgebra.K0 (Fact.out : IsParameterPolynomials C Q).toOther n
        →ₗ[LaurentPolynomial ℤ] Canon.QuantumGroup.HighestWeightTensor C.toOther n :=
      { f with map_smul' := fun p y => Canon.TwoPresentation.K0.map_smul_of_map_T_one f hfT p y }
    have hF : F = η₀ := huniq F fun μ w => by
      obtain ⟨s, rfl⟩ := (StendhalTriple.tripleEquiv (lam := n)
        (rfl : Finsupp.toMultiset μ = _)).surjective w
      show f _ = _
      rw [StendhalTriple.tripleEquiv_apply, StendhalTriple.toTriple_val,
        ← k0OtherEquiv_projModule Q n s, hf, AddEquiv.symm_apply_apply, hS,
        LinearEquiv.symm_apply_eq, ofOtherTensor_standardVector]
    refine Subtype.ext ?_
    rw [hη, ← hF]
    show (η' x : V) = ofOtherTensor W lam hlam (f (Φ x))
    rw [hf, AddEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  · rw [show Carrier.twistedShapovalov C (fun m => labels W (lam m)) (η x).1 (η y).1 = _ from
      twistedShapovalov_ofOtherIntegralForm W lam hlam (e₀ (Φ x)) (e₀ (Φ y))]
    show _ = ((Canon.QuantumGroup.HighestWeightTensor.twistedShapovalovForm C.toOther n
      (η₀ (Φ y)) (η₀ (Φ x)) : RatFunc ℚ) : LaurentSeries ℚ)
    rw [hform]
    refine HahnSeries.ext (funext fun m => ?_)
    rw [HahnSeries.map_coeff]
    exact (Canon.TensorProductAlgebra.coeff_laurentExpansion _ m).symm

end TensorProductAlgebra

end KLR

end
