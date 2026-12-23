/-
Tor independence of the loci of a cap or cup and a crossing at another place.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapCrossComposite
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapPiece
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CompositeTorFirst

/-!
# Tor independence of a cap or cup and a crossing at another place

With the longer chains in the middle, the locus of a cap is a piece of the zeros of its equation,
which is regular on the locus of a crossing that changes another member.  So the pullbacks of the
loci to a triple product are Tor-independent, in either order.

## Main results

* `CautisKamnitzer.exists_resolution_capRel_crossRel`,
  `CautisKamnitzer.exists_resolution_crossRel_capRel`
-/

noncomputable section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

/-- A piece of the zeros of an element is carried to one by an isomorphism of the target. -/
theorem IsAwayPiece.map_equiv {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {q : A →+* B}
    {I : Ideal A} {g : A} {J : Ideal B} (h : IsAwayPiece q I g J) (e : B ≃+* B') {J' : Ideal B'}
    (hJ : ∀ x, e x ∈ J' ↔ x ∈ J) : IsAwayPiece (e.toRingHom.comp q) I g J' := by
  obtain ⟨hin, hunit, hsurj, hker⟩ := h
  refine ⟨fun r hr => (hJ _).2 (hin r hr), ?_, fun y => ?_, fun r hr => hker r ((hJ _).1 hr)⟩
  · exact hunit.map (Ideal.quotientMap J' e.toRingHom fun x hx => (hJ x).2 hx)
  · obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨m, r, hr⟩ := hsurj x
    exact ⟨m, r, by simpa using (hJ _).2 hr⟩

variable {R P Q : Type} [CommRing R] [Algebra ℂ R] [CommRing P] [Algebra ℂ P] [CommRing Q]
  [Algebra ℂ Q] {N n a j : ℕ} {T : Finset (Frame N (n + 2))} {V : Chain P N (n + 2)}
  (hN : n + 2 ≤ N) (hj : j ≤ n) (ha : a ≤ n) (hja : j ≠ a) (hV : V.IsUniversalFor T)
  {v : ℕ → Fin 2} (hv : stackFrame v hN ∈ T)

include hN hj ha hja hV hv

/-- **A cap and a crossing above it are Tor-independent.** -/
theorem exists_resolution_capRel_crossRel {S : Finset (Frame N n)}
    {S' : Finset (Frame N (n + 2))} {M₀ : Chain R N n} {K₀ : Chain Q N (n + 2)}
    (hM : M₀.IsUniversalFor S) (hK : K₀.IsUniversalFor S') (hS' : S'.Nonempty)
    {I₁ : Ideal (R ⊗[ℂ] P)} {I₂ : Ideal (P ⊗[ℂ] Q)}
    (hI₁ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R ⊗[ℂ] P →ₐ[ℂ] A),
      (∀ x ∈ I₁, φ x = 0) ↔ CapRel j (M₀.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
        (V.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom))
    (hI₂ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : P ⊗[ℂ] Q →ₐ[ℂ] A),
      (∀ x ∈ I₂, φ x = 0) ↔ CrossRel a (V.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
        (K₀.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)) :
    ∃ (F : CochainComplex (ModuleCat.{0} (P ⊗[ℂ] (R ⊗[ℂ] Q))) ℤ) (_ : F.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat (P ⊗[ℂ] (R ⊗[ℂ] Q)) (F.X p))
      (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of _ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₁.map (firstPairHom R P Q).toRingHom))),
      QuasiIso π ∧ ∀ k : ℤ, k ≠ 0 →
        (((tensorRight (ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
          ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₂.map (secondPairHom R P Q).toRingHom))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj F).ExactAt k := by
  obtain ⟨δ, hδ⟩ := exists_capDivisor hN (show j + 2 ≤ n + 2 by omega) hV hv
  let e := (Algebra.TensorProduct.comm ℂ P R).toRingEquiv
  obtain ⟨h, hh⟩ := exists_isAwayPiece_capRel hj hN hM hV hv hδ (I := I₁.comap e.toRingHom)
    fun A _ _ φ => by
      let ψ : R ⊗[ℂ] P →ₐ[ℂ] A := φ.comp (Algebra.TensorProduct.comm ℂ R P).toAlgHom
      have hl : ψ.comp Algebra.TensorProduct.includeLeft =
          φ.comp Algebra.TensorProduct.includeRight := AlgHom.ext fun r => by simp [ψ]
      have hr : ψ.comp Algebra.TensorProduct.includeRight =
          φ.comp Algebra.TensorProduct.includeLeft := AlgHom.ext fun r => by simp [ψ]
      rw [← hl, ← hr]
      refine Iff.trans ⟨fun H x hx => H _ ?_, fun H x hx => ?_⟩ (hI₁ A ψ)
      · refine Ideal.mem_comap.2 ?_
        convert hx using 1
        exact (Algebra.TensorProduct.comm ℂ R P).symm_apply_apply x
      · have := H (e x) hx
        rwa [show ψ (e x) = φ x from
          congrArg φ ((Algebra.TensorProduct.comm ℂ P R).symm_apply_apply x)] at this
  have hh' := hh.map_equiv e (J' := I₁) fun x => Iff.rfl
  rw [show e.toRingHom.comp (Algebra.TensorProduct.includeLeft : P →ₐ[ℂ] P ⊗[ℂ] R).toRingHom =
    (Algebra.TensorProduct.includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom from
      RingHom.ext fun p => by simp [e]] at hh'
  refine exists_resolution_exactAt_tensorRight_first (isSMulRegular_iff_right_eq_zero_of_smul.2
    fun x hx => capDivisor_eq_zero hN hV hv (by omega) hδ hx) hh' ?_
  obtain ⟨K, L, hq, hKV, -⟩ := exists_isLocusRing_of_ideal
    (Rel := fun C _ L K => CrossRel a (A := C) L K) hV hK hI₂
  obtain ⟨hS₁, hS₂, hrel, huniv⟩ := hq
  subst hKV
  exact isSMulRegular_crossRel hN (by omega) (by omega) hja hS' ⟨_, hv⟩ hV hδ
    (χ := (Ideal.Quotient.mkₐ ℂ I₂).comp Algebra.TensorProduct.includeLeft) (K := L)
    ⟨hS₂, hS₁, hrel.symm, fun A _ _ M M' h₁ h₂ h₃ => by
      obtain ⟨θ, ⟨hl, hr⟩, hu⟩ := huniv A M' M h₂ h₁ h₃.symm
      exact ⟨θ, ⟨hr, hl⟩, fun θ' h => hu θ' ⟨h.2, h.1⟩⟩⟩

/-- **A crossing and a cup below it are Tor-independent.** -/
theorem exists_resolution_crossRel_capRel {S : Finset (Frame N (n + 2))}
    {S' : Finset (Frame N n)} {K₀ : Chain R N (n + 2)} {M₀ : Chain Q N n}
    (hK : K₀.IsUniversalFor S) (hM : M₀.IsUniversalFor S') (hS : S.Nonempty)
    {I₁ : Ideal (R ⊗[ℂ] P)} {I₂ : Ideal (P ⊗[ℂ] Q)}
    (hI₁ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R ⊗[ℂ] P →ₐ[ℂ] A),
      (∀ x ∈ I₁, φ x = 0) ↔
        CrossRel a (K₀.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
          (V.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom))
    (hI₂ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : P ⊗[ℂ] Q →ₐ[ℂ] A),
      (∀ x ∈ I₂, φ x = 0) ↔
        CapRel j (M₀.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)
          (V.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)) :
    ∃ (F : CochainComplex (ModuleCat.{0} (P ⊗[ℂ] (R ⊗[ℂ] Q))) ℤ) (_ : F.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat (P ⊗[ℂ] (R ⊗[ℂ] Q)) (F.X p))
      (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of _ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₁.map (firstPairHom R P Q).toRingHom))),
      QuasiIso π ∧ ∀ k : ℤ, k ≠ 0 →
        (((tensorRight (ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
          ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₂.map (secondPairHom R P Q).toRingHom))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj F).ExactAt k := by
  obtain ⟨δ, hδ⟩ := exists_capDivisor hN (show j + 2 ≤ n + 2 by omega) hV hv
  obtain ⟨h, hh⟩ := exists_isAwayPiece_capRel hj hN hM hV hv hδ (I := I₂) hI₂
  refine exists_resolution_exactAt_tensorRight (isSMulRegular_iff_right_eq_zero_of_smul.2
    fun x hx => capDivisor_eq_zero hN hV hv (by omega) hδ hx) ?_ hh
  obtain ⟨K, L, hq, -, hL⟩ := exists_isLocusRing_of_ideal
    (Rel := fun C _ K L => CrossRel a (A := C) K L) hK hV hI₁
  subst hL
  exact isSMulRegular_crossRel hN (by omega) (by omega) hja hS ⟨_, hv⟩ hV hδ
    (χ := (Ideal.Quotient.mkₐ ℂ I₁).comp Algebra.TensorProduct.includeRight) (K := K) hq

end CautisKamnitzer

end
