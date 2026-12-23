/-
The theta functions of a triangulation are the frozen products of the bracelets.
-/
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Assembly
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.BraceletIsTheta
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Surjectivity
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftMap

/-!
# Theta functions as frozen products of bracelets

In the seed of a triangulation the product, with opposite powers of `v` in the two orders, of the
bracelet of a lamination and a monomial with frozen exponent is a theta function, and every theta
function is such a product.

## Main results

* `Canon.IdealTriangulation.IsTriangulationSeed.IsFrozenProduct`;
* `Canon.IdealTriangulation.IsTriangulationSeed.setOf_isThetaFunction_eq`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.IdealTriangulation.IsTriangulationSeed

open MarkedSurface

variable {S : MarkedSurface} {T : IdealTriangulation S} {D : Type} [DivisionRing D]
  [Algebra ℤ[T;T⁻¹] D]

/-- The element `θ` is the bracelet of some lamination times a monomial with frozen exponent,
with opposite powers of `v` in the two orders. -/
def IsFrozenProduct (ι : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D)
    (Q : QuantumSeed halfVariable D T.gluing.interiorEdges) (θ : D) : Prop :=
  ∃ (X : IntegerLamination S) (n : Fin T.numEdges → ℤ) (j : ℤ),
    (∀ i ∈ T.gluing.interiorEdges, n i = 0) ∧
    θ = ((halfVariable ^ j : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
      (ι (X.quantumBracelet _ halfVariable) * Q.M n) ∧
    θ = ((halfVariable ^ (-j) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
      (Q.M n * ι (X.quantumBracelet _ halfVariable))

variable {ι : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D}
  {Q : QuantumSeed halfVariable D T.gluing.interiorEdges}

/-- A frozen product of a bracelet is a theta function. -/
theorem exists_isThetaFunction_of_isFrozenProduct (hb : S.BoundaryMarked)
    (hι : IsFractionDivisionRing ι) (hQ : T.IsTriangulationSeed ι Q) {θ : D}
    (h : IsFrozenProduct ι Q θ) : ∃ m, Q.IsThetaFunction m θ := by
  obtain ⟨X, n, j, hn, h₁, h₂⟩ := h
  obtain ⟨B⟩ := exists_shiftBoxes hb
  have hex : ∀ i, ∃ c, B.HasNormalColour T (X.single i) c := fun i =>
    ShiftBoxes.exists_hasNormalColour
      ⟨fun a b s hs t ht e => ⟨Subsingleton.elim (α := Fin 1) a b,
        (X.isIrreducible.1 i i s hs t ht e).2⟩, fun _ => X.isIrreducible.2 i⟩
  choose c hc using hex
  have hm := X.isThetaFunction_quantumBracelet hb hι hQ hc
  set θ₀ := ι (X.quantumBracelet _ halfVariable)
  set m := X.colouredExponent T c
  obtain ⟨P, hP, -⟩ := hm.isPointedExpansion
  have hcomm := hP.mul_M_frozen hn
  have hne : Q.M n * θ₀ ≠ 0 := mul_ne_zero (Q.toricFrame.M_ne_zero n) hP.ne_zero
  have hj : j = -Q.pairing m n := by
    have e := h₁.symm.trans h₂
    rw [hcomm, QuantumSeed.units_zpow_smul_smul] at e
    have := Q.zpow_smul_cancel halfVariable_zpow_injective hne e
    omega
  refine ⟨m + n, ?_⟩
  have e : θ = ((halfVariable ^ (-Q.pairing n m) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (Q.M n * θ₀) := by
    rw [h₂, hj, neg_neg, Q.pairing_comm n m, neg_neg]
  rw [e]
  exact hm.frozenShift hn

/-- Every exponent has a theta function that is a frozen product of a bracelet. -/
theorem exists_isFrozenProduct_isThetaFunction (hb : S.BoundaryMarked)
    (hι : IsFractionDivisionRing ι) (hQ : T.IsTriangulationSeed ι Q)
    (r : Fin T.numEdges → ℤ) : ∃ θ, IsFrozenProduct ι Q θ ∧ Q.IsThetaFunction r θ := by
  obtain ⟨B⟩ := exists_shiftBoxes hb
  obtain ⟨X, A, c, hA, hc, rfl⟩ := exists_lamination_sum_colourExponent_eq hb B T r
  have hA' : ∀ i, ((X.restrict A).single i).IsBoundaryCurve := fun i =>
    hA _ (A.orderEmbOfFin_mem rfl i)
  obtain ⟨f₀, hf, hf₀⟩ := hQ.exists_frozen_bangle halfVariable_zpow_injective (X.restrict A) hA'
  have hM : ι ((X.restrict A).quantumBangle _ halfVariable) =
      Q.M ((X.restrict A).colouredExponent T fun i => c (A.orderEmbOfFin rfl i)) :=
    hQ.map_quantumBangle_eq_edgeCoordinate halfVariable_zpow_injective (X.restrict A) hA'
      fun i => hc _
  obtain rfl := Q.linearIndependent_M.injective (hf₀.symm.trans hM)
  have hm : Q.IsThetaFunction
      ((X.restrict Aᶜ).colouredExponent T fun i => c (Aᶜ.orderEmbOfFin rfl i))
      (ι ((X.restrict Aᶜ).quantumBracelet _ halfVariable)) :=
    (X.restrict Aᶜ).isThetaFunction_quantumBracelet hb hι hQ fun i => hc _
  set f₀ := (X.restrict A).colouredExponent T fun i => c (A.orderEmbOfFin rfl i) with hf₀'
  set m := (X.restrict Aᶜ).colouredExponent T fun i => c (Aᶜ.orderEmbOfFin rfl i) with hm'
  set θ₀ := ι ((X.restrict Aᶜ).quantumBracelet _ halfVariable)
  have hn : ∀ i ∈ T.gluing.interiorEdges, (-f₀) i = 0 := fun i hi => by simp [hf i hi]
  obtain ⟨P, hP, -⟩ := hm.isPointedExpansion
  have hcomm := hP.mul_M_frozen hn
  refine ⟨((halfVariable ^ (-Q.pairing (-f₀) m) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (Q.M (-f₀) * θ₀),
    ⟨X.restrict Aᶜ, -f₀, -Q.pairing m (-f₀), hn, ?_, ?_⟩, ?_⟩
  · rw [hcomm, QuantumSeed.units_zpow_smul_smul]
    congr 3
    rw [Q.pairing_comm (-f₀) m]
    omega
  · congr 3
    rw [Q.pairing_comm (-f₀) m]
  · convert hm.frozenShift hn using 1
    rw [hm', hf₀', X.colouredExponent_restrict, X.colouredExponent_restrict,
      ← Finset.sum_add_sum_compl A, ← Finset.sum_neg_distrib, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by
        rw [if_neg (Finset.mem_compl.1 hi), one_mul]
    · exact Finset.sum_congr rfl fun i hi => by rw [if_pos hi, neg_one_mul, neg_smul]

/-- **The theta functions are the frozen products of the bracelets**, one for every exponent. -/
theorem setOf_isThetaFunction_eq (hb : S.BoundaryMarked) (hι : IsFractionDivisionRing ι)
    (hQ : T.IsTriangulationSeed ι Q) :
    (∀ m, ∃ θ, Q.IsThetaFunction m θ) ∧
      {θ | ∃ m, Q.IsThetaFunction m θ} = {θ | IsFrozenProduct ι Q θ} := by
  refine ⟨fun m => (exists_isFrozenProduct_isThetaFunction hb hι hQ m).imp fun _ h => h.2,
    Set.Subset.antisymm ?_ fun θ => exists_isThetaFunction_of_isFrozenProduct hb hι hQ⟩
  rintro θ ⟨m, hm⟩
  obtain ⟨θ', hθ', hm'⟩ := exists_isFrozenProduct_isThetaFunction hb hι hQ m
  exact hm'.unique hm ▸ hθ'

end Canon.IdealTriangulation.IsTriangulationSeed

end
