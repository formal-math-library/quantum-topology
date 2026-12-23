/-
The locus of a cap on a product of intersections of charts.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapDivisor
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CompositeIdeal

/-!
# The locus of a cap on a product of intersections of charts

On a product of intersections of charts of the longer and of the shorter chains the quotient by the
ideal of a cap is a principal localisation of the zeros of its equation.  With the shorter chains
first, the equation of a cap at another place is regular on that quotient.

## Main results

* `CautisKamnitzer.exists_isAwayPiece_capRel`
* `CautisKamnitzer.isSMulRegular_quotient_capRel`
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {R P : Type} [CommRing R] [Algebra ℂ R] [CommRing P] [Algebra ℂ P] {N n j : ℕ}
  {S : Finset (Frame N n)} {T : Finset (Frame N (n + 2))} {M₀ : Chain R N n}
  {V : Chain P N (n + 2)}

/-- **The quotient by the ideal of a cap is a piece of the zeros of its equation.** -/
theorem exists_isAwayPiece_capRel (hj : j ≤ n) (hN : n + 2 ≤ N) (hM : M₀.IsUniversalFor S)
    (hV : V.IsUniversalFor T) {w : ℕ → Fin 2} (hw : stackFrame w hN ∈ T) {e : P}
    (he : IsCapDivisor V j e) {I : Ideal (P ⊗[ℂ] R)}
    (hI : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : P ⊗[ℂ] R →ₐ[ℂ] A),
      (∀ x ∈ I, φ x = 0) ↔ CapRel j (M₀.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)
        (V.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)) :
    ∃ h : P, IsAwayPiece (Algebra.TensorProduct.includeLeft : P →ₐ[ℂ] P ⊗[ℂ] R).toRingHom
      (Ideal.span {e}) h I := by
  obtain ⟨g, M, hL⟩ := exists_isLocusRing_capRel_right hj hN hV hw he S
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective g
  obtain ⟨K, M', hq, hK, -⟩ := exists_isLocusRing_of_ideal
    (Rel := fun C _ L M => CapRel j (A := C) M L) hV hM hI
  obtain ⟨hS₁, hS₂, hrel, huniv⟩ := hq
  have hq' : IsLocusRing (fun C _ M L => CapRel j (A := C) M L) S T M' K :=
    ⟨hS₂, hS₁, hrel, fun A _ _ M'' L'' h₁ h₂ h₃ => by
      simpa only [and_comm] using huniv A L'' M'' h₂ h₁ h₃⟩
  obtain ⟨ε, -, hεL⟩ := hq'.exists_algEquiv hL
  let inl : P →ₐ[ℂ] P ⊗[ℂ] R := Algebra.TensorProduct.includeLeft
  let π : P ⊗[ℂ] R →ₐ[ℂ] (P ⊗[ℂ] R) ⧸ I := IsScalarTower.toAlgHom ℂ _ _
  let ι := IsScalarTower.toAlgHom ℂ P (Localization.Away (Ideal.Quotient.mk (Ideal.span {e}) h))
  have key : (ε.toAlgHom.comp π).comp inl = ι := hV.algHom_ext <| by
    refine ((V.map_map (π.comp inl).toRingHom ε.toAlgHom.toRingHom).symm.trans ?_).trans hεL
    rw [hK]
    rfl
  exact ⟨h, IsAwayPiece.of_ringEquiv ε.toRingEquiv fun r => DFunLike.congr_fun key r⟩

/-- **The equation of another cap is regular on the quotient by the ideal of a cap.** -/
theorem isSMulRegular_quotient_capRel {a : ℕ} (hj : j ≤ n) (hN : n + 2 ≤ N)
    (hM : M₀.IsUniversalFor S) (hV : V.IsUniversalFor T) {w : ℕ → Fin 2}
    (hw : stackFrame w hN ∈ T) {e : P} (ha : a ≤ n) (haj : a ≠ j) (he : IsCapDivisor V a e)
    {I : Ideal (R ⊗[ℂ] P)}
    (hI : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R ⊗[ℂ] P →ₐ[ℂ] A),
      (∀ x ∈ I, φ x = 0) ↔ CapRel j (M₀.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
        (V.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)) :
    IsSMulRegular ((R ⊗[ℂ] P) ⧸ I) (Ideal.Quotient.mk I ((1 : R) ⊗ₜ[ℂ] e)) := by
  obtain ⟨K, L, hq, -, hL⟩ := exists_isLocusRing_of_ideal
    (Rel := fun C _ M L => CapRel j (A := C) M L) hM hV hI
  subst hL
  exact isSMulRegular_capRel_right hj hN hV hw (by omega) haj he hq

end CautisKamnitzer

end
