import Canon.Bridge.Proofs.MullerSkein.CoefficientChange
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.FlipSeed

/-!
# The exchange relation of two diagonals over rings in any universe

The relations of the links on the sides and diagonals of a quadrilateral hold over every ring, as
they hold over `ℤ[q^(±1/2)]` and coefficients can be changed. So the class of the new diagonal is
the exchange sum in every skew field with a seed of the triangulation.

## Main results

* `Canon.IdealTriangulation.ExchangeLinks.map_eq_exchangeSum_any`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.IdealTriangulation.ExchangeLinks

open MarkedSurface

variable {S : MarkedSurface} {T : IdealTriangulation S} {f₁ f₂ : Fin T.numFaces} {k₁ k₂ : Fin 3}
  {X Y A B C D' : Link S} {τ σ₁ σ₂ : ℤ}
  (hE : T.ExchangeLinks f₁ k₁ f₂ k₂ X Y A B C D' τ σ₁ σ₂)
include hE

/-- The relation of the old and the new diagonal in a skew field with a seed of the
triangulation, over any ring. -/
lemma map_diagonal_relation {k : Type*} [CommRing k] {v : kˣ} {D : Type*} [DivisionRing D]
    [Algebra k D] {ι : MullerAlgebra S k v →ₐ[k] D}
    {Q : QuantumSeed v D T.gluing.interiorEdges} (hQ : T.IsTriangulationSeed ι Q) :
    Q.M (Pi.single (T.side f₁ k₁) 1) * ι (MullerAlgebra.mk k v Y) =
      ((v ^ (τ + 2 - σ₂) : kˣ) : k) • (Q.M (Pi.single (T.side f₁ (k₁ + 2)) 1) *
          Q.M (Pi.single (T.side f₂ (k₂ + 2)) 1)) +
        ((v ^ (τ - 2 - σ₁) : kˣ) : k) • (Q.M (Pi.single (T.side f₁ (k₁ + 1)) 1) *
          Q.M (Pi.single (T.side f₂ (k₂ + 1)) 1)) := by
  simp only [(hQ.2.2.2 _).2 _ hE.isEdgeLink_diagonal, (hQ.2.2.2 _).2 _ hE.isEdgeLink_northEast,
    (hQ.2.2.2 _).2 _ hE.isEdgeLink_northWest, (hQ.2.2.2 _).2 _ hE.isEdgeLink_southWest,
    (hQ.2.2.2 _).2 _ hE.isEdgeLink_southEast]
  obtain ⟨f, hf⟩ := exists_eval_halfVariable v
  obtain ⟨Φ, hΦ, hmk⟩ := MullerAlgebra.exists_coeffChange S f hf
  have hz : ∀ n : ℤ, f ((halfVariable ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = ((v ^ n : kˣ) : k) :=
    fun n => by
      rw [show v = Units.map (f : ℤ[T;T⁻¹] →* k) halfVariable from Units.ext hf.symm, ← map_zpow]
      rfl
  have h := congrArg Φ (hE.relations ℤ[T;T⁻¹] halfVariable).1
  simp only [map_add, map_mul, hΦ, hmk, hz] at h
  simp only [← map_mul, ← map_smul, ← map_add]
  exact congrArg ι h

/-- **The exchange relation over any ring**: in a skew field with a seed of the triangulation the
class of the new diagonal is the sum of the two monomials of the exchange relation, if the
triangulation has a seed over `ℤ[q^(±1/2)]` as well. -/
theorem map_eq_exchangeSum_any (hne : f₁ ≠ f₂) (h : T.side f₁ k₁ = T.side f₂ k₂)
    {D₀ : Type*} [DivisionRing D₀] [Algebra ℤ[T;T⁻¹] D₀]
    {ι₀ : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D₀}
    {Q₀ : QuantumSeed halfVariable D₀ T.gluing.interiorEdges}
    (hQ₀ : T.IsTriangulationSeed ι₀ Q₀)
    {k : Type*} [CommRing k] {v : kˣ} {D : Type*} [DivisionRing D] [Algebra k D]
    {ι : MullerAlgebra S k v →ₐ[k] D} {Q : QuantumSeed v D T.gluing.interiorEdges}
    (hQ : T.IsTriangulationSeed ι Q) (i : T.gluing.interiorEdges)
    (hi : (i : Fin T.numEdges) = T.side f₁ k₁) :
    ι (MullerAlgebra.mk k v Y) = Q.exchangeSum i := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hE.map_relations hQ₀
  obtain ⟨hpos₀, hneg₀⟩ := T.exchange_exponents_eq hQ₀.1 hQ₀.2.1 hne h i hi
  obtain ⟨hpos, hneg⟩ := T.exchange_exponents_eq hQ.1 hQ.2.1 hne h i hi
  obtain ⟨ha, hb, hn, hp⟩ := Q₀.exponents_of_exchange halfVariable_zpow_injective _ _ _ _ _
    (fun H => Q₀.exchangePos_ne_exchangeNeg i (by rw [hpos₀, hneg₀, H])) h₁ h₂ h₃ h₄
  have hpair : ∀ α β, Q.pairing α β = Q₀.pairing α β := fun α β => by
    simp only [QuantumSeed.pairing, hQ.2.2.1, hQ₀.2.2.1]
  rw [Q.eq_of_M_mul_eq _ _ _ _ _ (hE.map_diagonal_relation hQ), hpair, hpair, hpair, hpair, ha,
    hb, hn, hp, sub_add_cancel, sub_add_cancel, sub_self, sub_self,
    QuantumSeed.units_zpow_zero_smul, QuantumSeed.units_zpow_zero_smul, Q.exchangeSum_eq, hpos,
    hneg]

end Canon.IdealTriangulation.ExchangeLinks

end
