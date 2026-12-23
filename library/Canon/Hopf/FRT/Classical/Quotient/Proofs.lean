/-
Proofs of the statements on the classical FRT quotients and their duality with Uq.
-/
import Canon.Hopf.FRT.Classical.Quotient.Statements
import Canon.Lemmas.Hopf.FRT.ClassicalDuality
import Canon.Lemmas.Hopf.FRT.DualityClassicalA

/-!
# The classical FRT quotients and their duality with quantised enveloping algebras: proofs

Type `A` is the duality of the quantised coordinate ring of the special linear group; in the other
types the quotient is presented by the intertwiners of the vector representation, whose tensor
powers are semisimple at a parameter that is no root of unity.
-/

open scoped TensorProduct

open QuantumGroup Coalgebra

namespace ClassicalSeries

/-- The scale is positive. -/
private theorem scale_pos (S : ClassicalSeries) : 0 < S.scale := by
  rcases S with _ | (_ | _) | _ <;> simp [scale]

/-- The classical quotient embeds into the finite dual of the quantum group.

Route: the page gives no proof; the standard one (Reshetikhin, Takhtajan and Faddeev; Hayashi) uses
the Hopf algebra structure of the quotient, the quantum determinant, the intertwining of the
R-matrix, complete reducibility, the double centraliser theorem and Brauer–Schur–Weyl duality.
Outside type `A` these are `ClassicalSeries.exists_hopfAlgCat`,
`ClassicalSeries.existsUnique_quantumDeterminant`, `ClassicalSeries.intertwine_rMatrix`,
`QuantumGroup.Uq.isSemisimpleModule_of_two_ne_zero`,
`Bialgebra.FRT.mem_span_wordRep_of_forall_intertwiner` and `BMW.Datum.intertwines_of_natural`. The
pairing and its image are `ClassicalSeries.exists_hopfPairing`, its injectivity is
`ClassicalSeries.hopfPairing_separates`; all are put together in
`ClassicalSeries.exists_separating_pairing`.

Departure: type `A` (`ClassicalSeries.coordinateAlgebra_A_pairing`) needs neither complete
reducibility nor duality; there the quotient is the coordinate ring of the quantum special linear
group (`ClassicalSeries.exists_equiv_oqSL_A`), which embeds by
`Bialgebra.FRT.exists_injective_coordHom_of_slHom`. -/
theorem coordinateAlgebra_embeds_restrictedDual_proved (S : ClassicalSeries) (n : ℕ)
    (hn : S.minParam ≤ n) (t : ℂˣ) (ht : ∀ m : ℕ, 0 < m → (t ^ S.scale) ^ m ≠ 1) :
    (S ≠ C → ∃! D, S.IsQuantumDeterminant n t D) ∧
    ∃ (O : HopfAlgCat.{0} ℂ) (e : S.CoordinateAlgebra n t ≃ₐ[ℂ] O),
      (∀ i j, comul (R := ℂ) (e (CoordinateAlgebra.gen S n t i j)) =
          ∑ l, e (CoordinateAlgebra.gen S n t i l) ⊗ₜ[ℂ] e (CoordinateAlgebra.gen S n t l j) ∧
        counit (R := ℂ) (e (CoordinateAlgebra.gen S n t i j)) = if i = j then 1 else 0) ∧
      ∃ (π : Uq ℂ t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[ℂ]
          Matrix (Fin (S.dim n)) (Fin (S.dim n)) ℂ)
        (P : Uq ℂ t (RootDatum.rootLattice (S.cartanDatum n)) →ₗ[ℂ] O →ₗ[ℂ] ℂ),
        S.IsVectorRepresentation n t π ∧
        (let pair := fun a b : Fin (S.dim n) × Fin (S.dim n) =>
            LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map
              (Matrix.entryLinearMap ℂ ℂ a.1 b.1 ∘ₗ π.toLinearMap)
              (Matrix.entryLinearMap ℂ ℂ a.2 b.2 ∘ₗ π.toLinearMap)
         ∀ x, S.rMatrix n t * Matrix.of (fun a b => pair a b (comul x)) =
           Matrix.of (fun a b => pair a b (TensorProduct.comm ℂ _ _ (comul x))) *
             S.rMatrix n t) ∧
        HopfAlgebra.IsHopfPairing P ∧
        (∀ x i j, P x (e (CoordinateAlgebra.gen S n t i j)) = π x i j) ∧
        Function.Injective P.flip ∧
        (∀ a, P.flip a ∈ Algebra.restrictedDual ℂ
          (Uq ℂ t (RootDatum.rootLattice (S.cartanDatum n)))) ∧
        LinearMap.range P.flip = Bialgebra.tensorPowerCoefficientSpan π := by
  rcases eq_or_ne S A with rfl | hS
  · obtain ⟨hD, h⟩ := coordinateAlgebra_A_pairing (t := t) (n := n) (Nat.lt_of_lt_of_le two_pos hn)
      fun m hm => by simpa [scale] using ht m hm
    exact ⟨fun _ => hD, h⟩
  · obtain ⟨hD, O, e, he, π, P, hπ, hR, hP, hv, -, hsep, hres, hrange⟩ :=
      exists_separating_pairing hS hn two_ne_zero ht
    refine ⟨hD, O, e, he, π, P, hπ, hR, hP, hv, fun a b h => sub_eq_zero.1 (hsep _ fun x => ?_),
      hres, hrange⟩
    have hx : P x a = P x b := LinearMap.congr_fun h x
    rw [map_sub, hx, sub_self]

/-- Over `ℂ(t)` the classical quotient is in exactly one separating Hopf pairing with the quantum
group that has the coefficients of the vector representation as values on the generators.

Route: the Yang–Baxter equation is `isQuantumYangBaxter_rMatrix_of_ne_A`, in type `A`
`Bialgebra.FRT.isQYBE_typeA`; the pairing is that of `ClassicalSeries.exists_hopfPairing`, which
exists because the `R`-matrix, the invariant form and the quantum determinant are intertwiners
(`IsVectorRepresentation.intertwines_classicalRel`). It separates points by complete reducibility
(`QuantumGroup.Uq.isSemisimpleModule_of_two_ne_zero`), the double centraliser theorem
(`Bialgebra.FRT.mem_span_wordRep_of_forall_intertwiner`) and Brauer–Schur–Weyl duality
(`BMW.Datum.intertwines_of_natural`). Departure: the Peter–Weyl decomposition is not used, and type
`A` (`existsUnique_hopfPairing_A`) needs none of these three; there the coordinate ring embeds by
`Bialgebra.FRT.exists_injective_coordHom_of_slHom`. -/
theorem existsUnique_hopfPairing_proved (S : ClassicalSeries) (n : ℕ) (hn : S.minParam ≤ n) :
    let t : (RatFunc ℂ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    ∃ π : Uq (RatFunc ℂ) t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[RatFunc ℂ]
        Matrix (Fin (S.dim n)) (Fin (S.dim n)) (RatFunc ℂ),
      S.IsVectorRepresentation n t π ∧
      (let b := (Pi.basisFun (RatFunc ℂ) (Fin (S.dim n))).tensorProduct
          (Pi.basisFun (RatFunc ℂ) (Fin (S.dim n)))
       IsQuantumYangBaxter (Matrix.toLin b b (S.rMatrix n t))) ∧
      (let pair := fun a b : Fin (S.dim n) × Fin (S.dim n) =>
          LinearMap.mul' (RatFunc ℂ) (RatFunc ℂ) ∘ₗ TensorProduct.map
            (Matrix.entryLinearMap (RatFunc ℂ) (RatFunc ℂ) a.1 b.1 ∘ₗ π.toLinearMap)
            (Matrix.entryLinearMap (RatFunc ℂ) (RatFunc ℂ) a.2 b.2 ∘ₗ π.toLinearMap)
       ∀ x, S.rMatrix n t * Matrix.of (fun a b => pair a b (comul x)) =
         Matrix.of (fun a b => pair a b (TensorProduct.comm (RatFunc ℂ) _ _ (comul x))) *
           S.rMatrix n t) ∧
      (S ≠ C → ∃! D, S.IsQuantumDeterminant n t D) ∧
      ∃ (O : HopfAlgCat.{0} (RatFunc ℂ)) (e : S.CoordinateAlgebra n t ≃ₐ[RatFunc ℂ] O),
        (∀ i j, comul (R := RatFunc ℂ) (e (CoordinateAlgebra.gen S n t i j)) =
            ∑ l, e (CoordinateAlgebra.gen S n t i l) ⊗ₜ[RatFunc ℂ]
              e (CoordinateAlgebra.gen S n t l j) ∧
          counit (R := RatFunc ℂ) (e (CoordinateAlgebra.gen S n t i j)) =
            if i = j then 1 else 0) ∧
        ∃ P : Uq (RatFunc ℂ) t (RootDatum.rootLattice (S.cartanDatum n)) →ₗ[RatFunc ℂ]
            O →ₗ[RatFunc ℂ] RatFunc ℂ,
          HopfAlgebra.IsHopfPairing P ∧
          (∀ x i j, P x (e (CoordinateAlgebra.gen S n t i j)) = π x i j) ∧
          (∀ P' : Uq (RatFunc ℂ) t (RootDatum.rootLattice (S.cartanDatum n)) →ₗ[RatFunc ℂ]
              O →ₗ[RatFunc ℂ] RatFunc ℂ,
            HopfAlgebra.IsHopfPairing P' →
              (∀ x i j, P' x (e (CoordinateAlgebra.gen S n t i j)) = π x i j) → P' = P) ∧
          (∀ a, (∀ x, P x a = 0) → a = 0) ∧
          ∀ a, P.flip a ∈ Algebra.restrictedDual (RatFunc ℂ)
            (Uq (RatFunc ℂ) t (RootDatum.rootLattice (S.cartanDatum n))) := by
  intro t
  rcases eq_or_ne S A with rfl | hS
  · obtain ⟨π, hπ, hY, hR, hD, h⟩ := existsUnique_hopfPairing_A n (Nat.lt_of_lt_of_le two_pos hn)
    exact ⟨π, hπ, hY, hR, fun _ => hD, h⟩
  · have ht : ∀ m : ℕ, 0 < m → (t ^ S.scale) ^ m ≠ 1 := fun m hm => by
      rw [← pow_mul]
      exact indeterminate_pow_ne_one _ (Nat.mul_pos (scale_pos S) hm)
    obtain ⟨hD, O, e, he, π, P, hπ, hR, hP, hv, huniq, hsep, hres, -⟩ :=
      exists_separating_pairing hS hn two_ne_zero ht
    exact ⟨π, hπ, isQuantumYangBaxter_rMatrix_of_ne_A hS (ht 2 two_pos), hR, hD, O, e, he, P, hP,
      hv, huniq, hsep, hres⟩

end ClassicalSeries
