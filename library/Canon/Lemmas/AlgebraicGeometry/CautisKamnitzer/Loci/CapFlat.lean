/-
Flatness of the ideals of caps over the shorter chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Cap
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CompositeTor

/-!
# Flatness of caps over the shorter chains, and Tor independence from it

The quotient by the ideal of a cap is flat over the shorter chains, on either side of the product.
If the second of two loci is flat over the middle factor, their pullbacks to the triple product are
Tor-independent.

## Main results

* `CautisKamnitzer.flat_quotient_capRel`, `CautisKamnitzer.flat_quotient_cupRel`
* `CautisKamnitzer.exists_resolution_exactAt_tensorRight_of_flat_or`
* `CautisKamnitzer.exists_resolution_exactAt_tensorRight_of_flat`
-/

noncomputable section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {R P : Type} [CommRing R] [Algebra ℂ R] [CommRing P] [Algebra ℂ P] {N n j : ℕ}
  {S : Finset (Frame N n)} {T : Finset (Frame N (n + 2))} {U : Chain R N n}
  {V : Chain P N (n + 2)}

/-- The quotient by the ideal of a cap is flat over the shorter chains. -/
theorem flat_quotient_capRel (hj : j ≤ n) (hN : n + 2 ≤ N) (hS : S.Nonempty)
    (hSw : ∀ s ∈ S, ∃ w, s = stackFrame w (show n ≤ N by omega)) (hT : T.Nonempty)
    (hU : U.IsUniversalFor S) (hV : V.IsUniversalFor T) {I : Ideal (R ⊗[ℂ] P)}
    (hI : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R ⊗[ℂ] P →ₐ[ℂ] A),
      (∀ x ∈ I, φ x = 0) ↔ CapRel j (U.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
        (V.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)) :
    ((Ideal.Quotient.mk I).comp
      (Algebra.TensorProduct.includeLeft : R →ₐ[ℂ] R ⊗[ℂ] P).toRingHom).Flat := by
  obtain ⟨K, L, hB, hK, -⟩ := exists_isLocusRing_of_ideal
    (Rel := fun C _ M L => CapRel j (A := C) M L) hU hV hI
  exact flat_capRel_left hj hN hS hSw hT hU hB hK.symm

/-- The same with the factors in the other order. -/
theorem flat_quotient_cupRel (hj : j ≤ n) (hN : n + 2 ≤ N) (hS : S.Nonempty)
    (hSw : ∀ s ∈ S, ∃ w, s = stackFrame w (show n ≤ N by omega)) (hT : T.Nonempty)
    (hU : U.IsUniversalFor S) (hV : V.IsUniversalFor T) {I : Ideal (P ⊗[ℂ] R)}
    (hI : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : P ⊗[ℂ] R →ₐ[ℂ] A),
      (∀ x ∈ I, φ x = 0) ↔ CapRel j (U.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)
        (V.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)) :
    ((Ideal.Quotient.mk I).comp
      (Algebra.TensorProduct.includeRight : R →ₐ[ℂ] P ⊗[ℂ] R).toRingHom).Flat := by
  obtain ⟨L, K, hq, -, hK⟩ := exists_isLocusRing_of_ideal
    (Rel := fun C _ L M => CapRel j (A := C) M L) hV hU hI
  obtain ⟨h₁, h₂, hrel, huniv⟩ := hq
  exact flat_capRel_left hj hN hS hSw hT hU (K := K) (L := L) ⟨h₂, h₁, hrel, fun A _ _ M' L' a b c =>
    by simpa only [and_comm] using huniv A L' M' b a c⟩ hK.symm

variable {Q : Type} [CommRing Q] [Algebra ℂ Q]

/-- Tor independence is decided over the middle ring. -/
theorem exists_resolution_exactAt_tensorRight_of_middle (I₁ : Ideal (R ⊗[ℂ] P))
    (I₂ : Ideal (P ⊗[ℂ] Q))
    (h : letI := ((Ideal.Quotient.mk I₁).comp
        (Algebra.TensorProduct.includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom).toAlgebra
      ∀ (G : CochainComplex (ModuleCat.{0} P) ℤ) (_ : G.IsStrictlyLE 0)
        (_ : ∀ p, Module.Flat P (G.X p))
        (ρ : G ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
          ((ModuleCat.restrictScalars
            (Algebra.TensorProduct.includeLeft : P →ₐ[ℂ] P ⊗[ℂ] Q).toRingHom).obj
              (ModuleCat.of (P ⊗[ℂ] Q) ((P ⊗[ℂ] Q) ⧸ I₂)))), QuasiIso ρ → ∀ n : ℤ, n ≠ 0 →
        (((tensorRight (ModuleCat.of P ((R ⊗[ℂ] P) ⧸ I₁))).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj G).ExactAt n) :
    ∃ (F : CochainComplex (ModuleCat.{0} (P ⊗[ℂ] (R ⊗[ℂ] Q))) ℤ) (_ : F.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat (P ⊗[ℂ] (R ⊗[ℂ] Q)) (F.X p))
      (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of _ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₁.map (firstPairHom R P Q).toRingHom))),
      QuasiIso π ∧ ∀ n : ℤ, n ≠ 0 →
        (((tensorRight (ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
          ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₂.map (secondPairHom R P Q).toRingHom))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj F).ExactAt n := by
  let M := ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
    ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₁.map (firstPairHom R P Q).toRingHom)
  let F := projectiveResolution M
  let π : F.cochainComplex ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M := F.π'
  have hπ : QuasiIso π := inferInstanceAs (QuasiIso F.π')
  refine ⟨F.cochainComplex, inferInstance, CochainComplex.flat_cochainComplex F, π, hπ,
    fun n hn => ?_⟩
  let χ := (Ideal.Quotient.mk I₁).comp
    (Algebra.TensorProduct.includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom
  let : Algebra P ((R ⊗[ℂ] P) ⧸ I₁) := χ.toAlgebra
  obtain ⟨eM⟩ := nonempty_restrictScalars_quotient_iso (Q := Q) I₁
  let i : P →+* P ⊗[ℂ] Q :=
    (Algebra.TensorProduct.includeLeft : P →ₐ[ℂ] P ⊗[ℂ] Q).toRingHom
  have hi : i.Flat := RingHom.flat_algebraMap_iff.2 inferInstance
  let N₀ := ModuleCat.of (P ⊗[ℂ] Q) ((P ⊗[ℂ] Q) ⧸ I₂)
  let := (secondPairHom R P Q).toRingHom.toAlgebra
  let eN : (ModuleCat.extendScalars (secondPairHom R P Q).toRingHom).obj N₀ ≅
      ModuleCat.of _ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₂.map (secondPairHom R P Q).toRingHom) :=
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot (P ⊗[ℂ] (R ⊗[ℂ] Q))
      I₂).toLinearEquiv.symm).toModuleIso
  exact (CochainComplex.exactAt_tensorRight_of_baseChanges secondPairHom_flat hi eM
    (CochainComplex.flat_cochainComplex F) π (N₀ := N₀) fun G hG₀ hG ρ hρ =>
      h G hG₀ hG ρ hρ n hn).of_iso
      ((NatIso.mapHomologicalComplex ((tensoringRight _).mapIso eN) _).app _)

/-- **Tor independence from flatness** of either locus over the middle factor. -/
theorem exists_resolution_exactAt_tensorRight_of_flat_or (I₁ : Ideal (R ⊗[ℂ] P))
    (I₂ : Ideal (P ⊗[ℂ] Q))
    (h : ((Ideal.Quotient.mk I₁).comp
        (Algebra.TensorProduct.includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom).Flat ∨
      ((Ideal.Quotient.mk I₂).comp
        (Algebra.TensorProduct.includeLeft : P →ₐ[ℂ] P ⊗[ℂ] Q).toRingHom).Flat) :
    ∃ (F : CochainComplex (ModuleCat.{0} (P ⊗[ℂ] (R ⊗[ℂ] Q))) ℤ) (_ : F.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat (P ⊗[ℂ] (R ⊗[ℂ] Q)) (F.X p))
      (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of _ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₁.map (firstPairHom R P Q).toRingHom))),
      QuasiIso π ∧ ∀ n : ℤ, n ≠ 0 →
        (((tensorRight (ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
          ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₂.map (secondPairHom R P Q).toRingHom))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj F).ExactAt n := by
  refine exists_resolution_exactAt_tensorRight_of_middle I₁ I₂ fun G hG₀ hG ρ hρ n hn => ?_
  let := ((Ideal.Quotient.mk I₁).comp
    (Algebra.TensorProduct.includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom).toAlgebra
  let N₀ := (ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeLeft : P →ₐ[ℂ] P ⊗[ℂ] Q).toRingHom).obj
      (ModuleCat.of (P ⊗[ℂ] Q) ((P ⊗[ℂ] Q) ⧸ I₂))
  let L := ModuleCat.of P ((R ⊗[ℂ] P) ⧸ I₁)
  have : QuasiIso (((tensorRight L).mapHomologicalComplex _).map ρ) := by
    rcases h with h₁ | h₂
    · -- the first ring is flat over the middle one
      have : Module.Flat P L := h₁
      exact CochainComplex.quasiIso_tensorRight_of_flat_coefficient ρ L
    · -- the second ring is flat over the middle one
      have : Module.Flat P N₀ := h₂
      exact CochainComplex.quasiIso_tensorRight_of_flat ρ hG L
  have := this.quasiIsoAt n
  exact (exactAt_iff_of_quasiIsoAt (((tensorRight L).mapHomologicalComplex _).map ρ) n).2
    (ShortComplex.exact_of_isZero_X₂ _ ((tensorRight L).map_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ n hn)))

/-- Tor independence from flatness of the second locus over the middle factor. -/
theorem exists_resolution_exactAt_tensorRight_of_flat (I₁ : Ideal (R ⊗[ℂ] P))
    {I₂ : Ideal (P ⊗[ℂ] Q)} (hI₂ : ((Ideal.Quotient.mk I₂).comp
      (Algebra.TensorProduct.includeLeft : P →ₐ[ℂ] P ⊗[ℂ] Q).toRingHom).Flat) :
    ∃ (F : CochainComplex (ModuleCat.{0} (P ⊗[ℂ] (R ⊗[ℂ] Q))) ℤ) (_ : F.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat (P ⊗[ℂ] (R ⊗[ℂ] Q)) (F.X p))
      (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of _ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₁.map (firstPairHom R P Q).toRingHom))),
      QuasiIso π ∧ ∀ n : ℤ, n ≠ 0 →
        (((tensorRight (ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
          ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₂.map (secondPairHom R P Q).toRingHom))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj F).ExactAt n :=
  exists_resolution_exactAt_tensorRight_of_flat_or I₁ I₂ (Or.inr hI₂)

end CautisKamnitzer

end
