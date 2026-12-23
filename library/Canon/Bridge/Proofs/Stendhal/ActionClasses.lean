/-
The Grothendieck groups of the tensor product algebras with the actions of `E_i` and `F_i`.
-/
import Canon.Bridge.Proofs.QuantumGroup.HighestWeightLattice
import Canon.Bridge.Proofs.Stendhal.InductionClasses
import Canon.Bridge.Proofs.Stendhal.RestrictionClasses
import Canon.Bridge.Proofs.Stendhal.RestrictionProjective
import Canon.KLR.TensorProductAction
import Canon.KLR.TensorProductK0
import Canon.Other.Proofs.DiagramAlgebra.Stendhal.Decategorification.Proofs
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.HighestClass
import Canon.QuantumGroup.IntegrableTensor

/-!
# `K₀(T^λ)` with induction and restriction as the tensor product with `F_i` and `E_i`

For any set of colours the Grothendieck groups of the blocks of `T^λ` make up the integral form
of the tensor product of the simple modules, induction along an added black strand going to `F_i`
and shifted restriction to `E_i`.

## Main statements

* `KLR.TensorProductAlgebra.exists_bijective_k0_induction_restriction`: the statement.
-/

noncomputable section

universe u v w

open CategoryTheory
open scoped TensorProduct DirectSum

namespace KLR

namespace TensorProductAlgebra

open QuantumGroup QuantumGroup.IntegrableModule

/-- The classes of projective modules over the blocks of `T^λ` make up the integral form of the
tensor product, `q` being the shift `T⁻¹`; induction and shifted restriction act as `F_i` and
`E_i`, `E_i` kills the blocks without the colour `i`, and the block without black strands gives
the tensor product of the highest weight vectors. -/
theorem exists_bijective_k0_induction_restriction {I : Type u} [DecidableEq I] {X : Type w}
    [AddCommGroup X] (C : CartanDatum I) (W : WeightLattice C X)
    {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    [hQ : Fact (IsParameterPolynomials C Q)] {l : ℕ} (lam : Fin l → X)
    (hlam : ∀ m, W.IsDominant (lam m)) :
    let n := fun (m : Fin l) (i : I) => (W.coroot i (lam m)).toNat
    let 𝒜 := fun ν : Multiset I => grading C.pairing (fun i => (C.d i : ℤ)) Q n ν
    let F := fun (ν : Multiset I) (i : I) => induction C.pairing (fun i => (C.d i : ℤ)) Q n ν i
    let E := fun (ν : Multiset I) (i : I) => restriction C.pairing (fun i => (C.d i : ℤ)) Q n ν i
    ∃ η : ∀ ν, KTheory.GradedK0 (𝒜 ν) →+ piTensorIntegralForm W lam hlam,
      Function.Bijective (DirectSum.toAddMonoid η) ∧
      (∀ ν x, (η ν ((LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • x) :
          ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
        (RatFunc.X : RatFunc ℚ) • (η ν x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m))) ∧
      (∀ (ν : Multiset I) (i : I) (P : GradedModuleCatB (𝒜 ν))
          (hP : GradedModuleCatB.isFGProjective (𝒜 ν) P),
        ∃ hP' : GradedModuleCatB.isFGProjective (𝒜 (ν + ({i} : Multiset I))) ((F ν i).obj P),
          (η (ν + ({i} : Multiset I)) (KTheory.GradedK0.of _ hP') :
            ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
          piTensorF W lam hlam i (η ν (KTheory.GradedK0.of P hP))) ∧
      (∀ (ν : Multiset I) (i : I) (P : GradedModuleCatB (𝒜 (ν + ({i} : Multiset I))))
          (hP : GradedModuleCatB.isFGProjective (𝒜 (ν + ({i} : Multiset I))) P),
        ∃ hP' : GradedModuleCatB.isFGProjective (𝒜 ν) ((E ν i).obj P),
          (η ν (KTheory.GradedK0.of _ hP') : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
          piTensorE W lam hlam i (η (ν + ({i} : Multiset I)) (KTheory.GradedK0.of P hP))) ∧
      (∀ (ν : Multiset I) (i : I) (x : KTheory.GradedK0 (𝒜 ν)), i ∉ ν →
        piTensorE W lam hlam i (η ν x) = 0) ∧
      ∀ s : StendhalTriple n (0 : Multiset I),
        (η 0 (KTheory.SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q n s)) :
          ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector W (lam m) (hlam m) := by
  intro n 𝒜 F E
  obtain ⟨η₀, hstd, -, hinj, hrange, -⟩ :=
    Canon.exists_tensorProductDecategorification_proved hQ.out.toOther n
  let e₀ : Canon.TensorProductAlgebra.K0 hQ.out.toOther n ≃+
      Canon.QuantumGroup.HighestWeightTensor.integralForm C.toOther n :=
    ((LinearEquiv.ofInjective η₀ hinj).trans (LinearEquiv.ofEq _ _ hrange)).toAddEquiv
  let ε : (⨁ ν, KTheory.GradedK0 (𝒜 ν)) ≃+ piTensorIntegralForm W lam hlam :=
    (k0OtherEquiv (C := C) Q n).trans (e₀.trans (ofOtherIntegralForm W lam hlam))
  let η : ∀ ν, KTheory.GradedK0 (𝒜 ν) →+ piTensorIntegralForm W lam hlam :=
    fun ν => AddMonoidHom.mk' (fun x => ε (DirectSum.of (fun ν => KTheory.GradedK0 (𝒜 ν)) ν x))
      fun x y => by rw [map_add, map_add]
  have hη : ∀ ν (x : KTheory.GradedK0 (𝒜 ν)),
      (η ν x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
        ofOtherTensor W lam hlam (η₀ (k0OtherEquiv Q n
          (DirectSum.of (fun ν => KTheory.GradedK0 (𝒜 ν)) ν x))) := fun _ _ => rfl
  refine ⟨η, ?_, fun ν x => ?_, fun ν i P hP => ⟨isFGProjective_induction_obj Q n ν i hP, ?_⟩,
    fun ν i P hP => ⟨isFGProjective_restriction_obj Q n ν i hP, ?_⟩, fun ν i x hi => ?_,
    fun s => ?_⟩
  · have h : DirectSum.toAddMonoid η = ε.toAddMonoidHom :=
      DirectSum.addHom_ext fun ν x => DirectSum.toAddMonoid_of η ν x
    rw [h]
    exact ε.bijective
  · rw [hη, hη, DirectSum.of_smul (LaurentPolynomial ℤ), k0OtherEquiv_T_smul, map_smul,
      ofOtherTensor_laurent_smul, neg_neg]
    simp
  · rw [hη, hη, map_k0OtherEquiv_induction Q n η₀ hstd ν i P hP, ofOtherTensor_lowering]
  · rw [hη, hη, map_k0OtherEquiv_restriction Q n η₀ hstd ν i P hP
      (GradedModuleCatB.isFGProjective_restrict_obj _ _
        (isFGProjective_restrict_regular Q n ν i) hP), ofOtherTensor_raising]
  · obtain ⟨μ, rfl⟩ : ∃ μ, Finsupp.toMultiset μ = ν :=
      ⟨Multiset.toFinsupp ν, Multiset.toFinsupp_toMultiset ν⟩
    have hμ : μ i = 0 := by
      rw [← Finsupp.count_toMultiset, Multiset.count_eq_zero]
      exact hi
    suffices h : ∀ y, y = k0OtherEquiv Q n
        (DirectSum.of (fun ν => KTheory.GradedK0 (𝒜 ν)) (Finsupp.toMultiset μ) x) →
        Canon.QuantumGroup.HighestWeightTensor.raising C.toOther n i (η₀ y) = 0 by
      rw [hη, ← ofOtherTensor_raising, h _ rfl, map_zero]
    rintro y rfl
    let f : KTheory.GradedK0 (𝒜 (Finsupp.toMultiset μ)) →+
        Canon.QuantumGroup.HighestWeightTensor C.toOther n :=
      AddMonoidHom.mk' (fun x => Canon.QuantumGroup.HighestWeightTensor.raising C.toOther n i
        (η₀ (k0OtherEquiv Q n (DirectSum.of (fun ν => KTheory.GradedK0 (𝒜 ν)) _ x))))
        fun x y => by simp only [map_add]
    refine DFunLike.congr_fun (f := f) (g := 0) (KTheory.GradedK0.hom_ext_ofIdem fun m P => ?_) x
    show Canon.QuantumGroup.HighestWeightTensor.raising C.toOther n i
      (η₀ (k0OtherEquiv Q n (DirectSum.of _ _ (KTheory.GradedK0.ofIdem P)))) = 0
    rw [k0OtherEquiv_ofIdem]
    exact Canon.TensorProductAlgebra.raising_map_of_eq_zero hQ.out.toOther hstd hμ _
  · rw [hη]
    have h := k0OtherEquiv_projModule (C := C) Q n (μ := 0) s
    exact ((congrArg _ ((congrArg η₀ h).trans
      (Canon.TensorProductAlgebra.map_of_no_black hQ.out.toOther hstd _))).trans
        (ofOtherTensor_highest W lam hlam))

end TensorProductAlgebra

end KLR

end
