/-
The Grothendieck group of Webster's tensor product algebra: proof.
-/
import Canon.Bridge.Proofs.Stendhal.Decategorification
import Canon.Lemmas.FurtherNotions.TensorBar.ShapovalovForm
import Canon.KLR.TensorProductK0.Statements

/-!
# The Grothendieck group of Webster's tensor product algebra: proof

The theorem for this library follows from the one for the algebras of the other part of the library along the
isomorphisms of the Grothendieck groups, of the tensor products and of the forms, and along the bar
involution of the tensor product.
-/

noncomputable section

universe u v w

open scoped TensorProduct DirectSum

namespace KLR

namespace TensorProductAlgebra

open QuantumGroup QuantumGroup.IntegrableModule FurtherNotions.TensorBar

/-- Webster, Theorem 4.38: the Grothendieck group of the tensor product algebra is the integral
form of the tensor product, the Euler form going to the Shapovalov form.

Route: Webster's proof, run for the presentation of the algebra by words of Stendhal strands and
transported along the isomorphism of the two presentations composed with the reflection of diagrams
(`KLR.TensorProductAlgebra.k0OtherEquiv`) and that of the tensor products
(`QuantumGroup.IntegrableModule.ofOtherTensor`), with `q` acting by the shift down and `F_i` by
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`; the bar involutions of the factors (`FurtherNotions.TensorBar.integralBar`)
take it to the theorem here. Proposition 4.33 is
`Canon.QuantumGroup.HighestWeightTensor.existsUnique_isTensorShapovalovSystem`, and Lemma 4.36 is
`Canon.TensorProductAlgebra.eval₂_gdim`; the non-degeneracy of the form on the standard vectors is
`Canon.QuantumGroup.HighestWeightTensor.eq_zero_of_forall_standardVector`; Proposition 4.19 is
`Canon.TensorProductAlgebra.splitsModulo_appendRed`. Two lemmas take the place of Lemma 4.37: up to
nonzero factors the classes of triples span
(`Canon.TensorProductAlgebra.exists_smul_mem_span_classOfList`), and divided powers lead from the
classes with a last red strand to the whole group
(`Canon.TensorProductAlgebra.eq_top_of_appendRed_appendBlack`). Departures: Lemma 4.36 takes the
exact sequence of the last strand (`Canon.TensorProductAlgebra.eval₂_gdim_black`) in place of Lemma
4.35 and adjunction (Theorem 4.31); the spanning is proved by induction on tails of one colour in
place of the case of one red strand from Lauda–Vazirani and Proposition 4.16; injectivity is not a
count of indecomposables by Proposition 3.21 and the crystals of Lauda–Vazirani but comes from the
inverse over `ℚ(q)`, `Canon.TensorProductAlgebra.exists_standardVectorLift`, which exists since the
classes satisfy the Serre relations and those across a red strand
(`Canon.TensorProductAlgebra.sum_classOfList_red_eq_zero`). -/
theorem exists_addEquiv_k0_piTensorIntegralForm_proved {I : Type u} [Finite I] [DecidableEq I]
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
      (∀ x, (η ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • x) : V) =
        (RatFunc.X : RatFunc ℚ) • (η x : V)) ∧
      (∀ (ν : Multiset I) (s : StendhalTriple n ν),
        (η (DirectSum.of (fun ν => KTheory.GradedK0 (𝒜 ν)) ν
            (KTheory.SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q n s))) : V) =
          standardVector W lam hlam s (bar := true)) ∧
      (∀ η' : (⨁ ν, KTheory.GradedK0 (𝒜 ν)) →+ piTensorIntegralForm W lam hlam,
        (∀ x, (η' ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • x) : V) =
          (RatFunc.X : RatFunc ℚ) • (η' x : V)) →
        (∀ (ν : Multiset I) (s : StendhalTriple n ν),
          (η' (DirectSum.of (fun ν => KTheory.GradedK0 (𝒜 ν)) ν
              (KTheory.SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q n s))) : V) =
            standardVector W lam hlam s (bar := true)) →
        ∀ x, η' x = η x) ∧
      ∀ x y : ⨁ ν, KTheory.GradedK0 (𝒜 ν),
        (B x y).map (Int.castRingHom ℚ) =
          ((latticeTwistedShapovalov W lam hlam (η x) (η y) : RatFunc ℚ) : LaurentSeries ℚ) := by
  intro n 𝒜 V
  obtain ⟨B, η, hB, hT, hS, huniq, hform⟩ :=
    exists_addEquiv_k0_piTensorIntegralForm_anyColours C W Q lam hlam
  refine ⟨B, η.trans (integralBar W lam hlam), hB, fun x => ?_, fun ν s => ?_,
    fun η' hT' hS' x => ?_, fun x y => ?_⟩
  · exact tensorBar_T_smul W lam hlam (fun x => (η x : V)) (neg_add_cancel 1) hT x
  · exact (congrArg (tensorBar W lam hlam) (hS ν s)).trans (tensorBar_standardVector W lam hlam s)
  · have h := huniq ((integralBar W lam hlam).toAddMonoidHom.comp η')
      (fun x => tensorBar_T_smul W lam hlam (fun x => (η' x : V)) (add_neg_cancel 1) hT' x)
      (fun ν s => ?_) x
    · rw [AddEquiv.trans_apply, ← h]
      exact ((integralBar W lam hlam).left_inv (η' x)).symm
    · refine (congrArg (tensorBar W lam hlam) (hS' ν s)).trans ?_
      rw [← tensorBar_standardVector, tensorBar_tensorBar]
  · rw [hform, ← twistedShapovalov_tensorBar W lam hlam]
    rfl

end TensorProductAlgebra

end KLR

end
