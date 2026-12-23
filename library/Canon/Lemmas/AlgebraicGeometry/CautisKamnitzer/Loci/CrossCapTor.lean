/-
Tor independence with the cap as the first locus.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapFlat
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapPiece
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CrossingRing

/-!
# Tor independence with the cap as the first locus, and of caps and crossings

The criterion of Tor independence of pullbacks to a triple product by a regular element holds as
well with the roles of the two loci exchanged: the first may be a piece of the zeros of a regular
element regular on the second.  On the longer chains the equation of a cap is regular
on a crossing at another place, whichever of its two chains is the middle one.

## Main results

* `CautisKamnitzer.exists_resolution_exactAt_tensorRight_of_piece_left`
* `CautisKamnitzer.exists_isAwayPiece_capRel_swap`
* `CautisKamnitzer.isSMulRegular_quotient_crossRel`,
  `CautisKamnitzer.isSMulRegular_quotient_crossRel_swap`
* `CautisKamnitzer.exists_resolution_capCross`, `CautisKamnitzer.exists_resolution_crossCup`
-/

noncomputable section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {R P Q : Type} [CommRing R] [Algebra ℂ R] [CommRing P] [Algebra ℂ P] [CommRing Q]
  [Algebra ℂ Q]

/-- **Tor independence**: the first locus is a localisation of the zeros of a regular element which
is regular on the second. -/
theorem exists_resolution_exactAt_tensorRight_of_piece_left {I₁ : Ideal (R ⊗[ℂ] P)}
    {I₂ : Ideal (P ⊗[ℂ] Q)} {e h : P} (he : IsSMulRegular P e)
    (h₁ : IsAwayPiece (Algebra.TensorProduct.includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom
      (Ideal.span {e}) h I₁)
    (he₂ : IsSMulRegular ((P ⊗[ℂ] Q) ⧸ I₂) (Ideal.Quotient.mk I₂ (e ⊗ₜ[ℂ] (1 : Q)))) :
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
  obtain ⟨j, hjs, hj, hjk⟩ := h₁.exists_localization_quotient
  let T := Localization.Away h
  let g : ModuleCat.of P T ⟶ ModuleCat.of P ((R ⊗[ℂ] P) ⧸ I₁) := ModuleCat.ofHom
    { toFun := fun t => j t
      map_add' := map_add j
      map_smul' := fun p t => by
        rw [Algebra.smul_def, map_mul, hj]
        exact (Algebra.smul_def p (j t)).symm }
  have : Module.Flat P (ModuleCat.of P T) := IsLocalization.flat T (Submonoid.powers h)
  have heT : IsSMulRegular T e := (TensorProduct.rid P T).isSMulRegular_congr e |>.1 (he.lTensor T)
  let i : P →+* P ⊗[ℂ] Q :=
    (Algebra.TensorProduct.includeLeft : P →ₐ[ℂ] P ⊗[ℂ] Q).toRingHom
  let N := (ModuleCat.restrictScalars i).obj (ModuleCat.of (P ⊗[ℂ] Q) ((P ⊗[ℂ] Q) ⧸ I₂))
  have heN : IsSMulRegular N e := fun x y hxy => he₂ hxy
  exact CochainComplex.exactAt_tensorRight_swap (M := N) hG ρ fun H _ hH σ _ =>
    CochainComplex.exactAt_tensorRight_of_regular g hjs hjk heT (heN.lTensor T) hH σ hn

variable {N n j a : ℕ} {S : Finset (Frame N n)} {T : Finset (Frame N (n + 2))}
  {M₀ : Chain R N n} {V : Chain P N (n + 2)}

/-- **A cap on the shorter and longer chains is a piece of the zeros of its equation.** -/
theorem exists_isAwayPiece_capRel_swap (hj : j ≤ n) (hN : n + 2 ≤ N) (hM : M₀.IsUniversalFor S)
    (hV : V.IsUniversalFor T) {w : ℕ → Fin 2} (hw : stackFrame w hN ∈ T) {e : P}
    (he : IsCapDivisor V j e) {I : Ideal (R ⊗[ℂ] P)}
    (hI : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R ⊗[ℂ] P →ₐ[ℂ] A),
      (∀ x ∈ I, φ x = 0) ↔ CapRel j (M₀.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
        (V.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)) :
    ∃ h : P, IsAwayPiece (Algebra.TensorProduct.includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom
      (Ideal.span {e}) h I := by
  let c := Algebra.TensorProduct.comm ℂ P R
  obtain ⟨h, hh⟩ := exists_isAwayPiece_capRel (I := I.comap c.toAlgHom.toRingHom) hj hN hM hV hw he
    fun A _ _ φ => by
      have e₁ : (φ.comp c.symm.toAlgHom).comp Algebra.TensorProduct.includeLeft =
          φ.comp Algebra.TensorProduct.includeRight := AlgHom.ext fun r => by simp [c]
      have e₂ : (φ.comp c.symm.toAlgHom).comp Algebra.TensorProduct.includeRight =
          φ.comp Algebra.TensorProduct.includeLeft := AlgHom.ext fun r => by simp [c]
      rw [← e₁, ← e₂]
      refine Iff.trans ⟨fun h y hy => h _ ?_, fun h x hx => ?_⟩ (hI A (φ.comp c.symm.toAlgHom))
      · show c (c.symm y) ∈ I
        rwa [c.apply_symm_apply]
      · simpa using h (c x) hx
  exact ⟨h, hh.of_comap c.toRingEquiv fun r => Algebra.TensorProduct.comm_tmul ℂ r (1 : R)⟩

variable {U' V' : Finset (Frame N (n + 2))} {L₀ : Chain Q N (n + 2)}

/-- **The equation of a cap is regular on a crossing elsewhere**, with the middle chains first. -/
theorem isSMulRegular_quotient_crossRel (hj : j ≤ n) (ha : a ≤ n) (hja : j ≠ a) (hN : n + 2 ≤ N)
    (hV : V.IsUniversalFor T) (hL : L₀.IsUniversalFor U') (hT : T.Nonempty) (hU : U'.Nonempty)
    {e : P} (he : IsCapDivisor V j e) {I : Ideal (P ⊗[ℂ] Q)}
    (hI : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : P ⊗[ℂ] Q →ₐ[ℂ] A),
      (∀ x ∈ I, φ x = 0) ↔
        CrossRel a (V.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
          (L₀.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)) :
    IsSMulRegular ((P ⊗[ℂ] Q) ⧸ I) (Ideal.Quotient.mk I (e ⊗ₜ[ℂ] (1 : Q))) := by
  obtain ⟨K, L, ⟨hK, hL', hrel, hu⟩, rfl, -⟩ := exists_isLocusRing_of_ideal
    (Rel := fun C _ M M' => CrossRel a (A := C) M M') hV hL hI
  exact isSMulRegular_crossRel hN (show j + 2 ≤ n + 2 by omega) (show a + 2 ≤ n + 2 by omega)
    hja hU hT hV he (K := L) (χ := (Ideal.Quotient.mkₐ ℂ I).comp Algebra.TensorProduct.includeLeft)
    ⟨hL', hK, hrel.symm, fun A _ _ M' M hM' hM h => by
      simpa only [and_comm] using hu A M M' hM hM' h.symm⟩

/-- **The equation of a cap is regular on a crossing elsewhere**, with the middle chains last. -/
theorem isSMulRegular_quotient_crossRel_swap (hj : j ≤ n) (ha : a ≤ n) (hja : j ≠ a)
    (hN : n + 2 ≤ N) (hV : V.IsUniversalFor T) (hL : L₀.IsUniversalFor U') (hT : T.Nonempty)
    (hU : U'.Nonempty) {e : P} (he : IsCapDivisor V j e) {I : Ideal (Q ⊗[ℂ] P)}
    (hI : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : Q ⊗[ℂ] P →ₐ[ℂ] A),
      (∀ x ∈ I, φ x = 0) ↔
        CrossRel a (L₀.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
          (V.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)) :
    IsSMulRegular ((Q ⊗[ℂ] P) ⧸ I) (Ideal.Quotient.mk I ((1 : Q) ⊗ₜ[ℂ] e)) := by
  obtain ⟨K, L, hq, -, rfl⟩ := exists_isLocusRing_of_ideal
    (Rel := fun C _ M M' => CrossRel a (A := C) M M') hL hV hI
  exact isSMulRegular_crossRel hN (show j + 2 ≤ n + 2 by omega) (show a + 2 ≤ n + 2 by omega)
    hja hU hT hV he (K := K)
    (χ := (Ideal.Quotient.mkₐ ℂ I).comp Algebra.TensorProduct.includeRight) hq

/-- **The cap is Tor-independent of the crossing** on the longer chains in the middle. -/
theorem exists_resolution_capCross {m j c : ℕ} {S : Finset (Frame N m)}
    {T T' : Finset (Frame N (m + 2))} {M₀ : Chain R N m} {V : Chain P N (m + 2)}
    {L₀ : Chain Q N (m + 2)} (hj : j ≤ m) (hc : c ≤ m) (hjc : j ≠ c) (hm : m + 2 ≤ N)
    (hM : M₀.IsUniversalFor S) (hV : V.IsUniversalFor T) (hL : L₀.IsUniversalFor T')
    {v : ℕ → Fin 2} (hv : stackFrame v hm ∈ T) (hT' : T'.Nonempty) {I₁ : Ideal (R ⊗[ℂ] P)}
    (h₁ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R ⊗[ℂ] P →ₐ[ℂ] A),
      (∀ x ∈ I₁, φ x = 0) ↔ CapRel j (M₀.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
        (V.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom))
    {I₂ : Ideal (P ⊗[ℂ] Q)}
    (h₂ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : P ⊗[ℂ] Q →ₐ[ℂ] A),
      (∀ x ∈ I₂, φ x = 0) ↔ CrossRel c (V.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
        (L₀.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)) :
    ∃ (F : CochainComplex (ModuleCat.{0} (P ⊗[ℂ] (R ⊗[ℂ] Q))) ℤ) (_ : F.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat (P ⊗[ℂ] (R ⊗[ℂ] Q)) (F.X p))
      (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of _ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₁.map (firstPairHom R P Q).toRingHom))),
      QuasiIso π ∧ ∀ k : ℤ, k ≠ 0 →
        (((tensorRight (ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
          ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₂.map (secondPairHom R P Q).toRingHom))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj F).ExactAt k := by
  obtain ⟨δ, hδ⟩ := exists_capDivisor hm (show j + 2 ≤ m + 2 by omega) hV hv
  obtain ⟨g, hg⟩ := exists_isAwayPiece_capRel_swap hj hm hM hV hv hδ h₁
  exact exists_resolution_exactAt_tensorRight_of_piece_left
    (isSMulRegular_iff_right_eq_zero_of_smul.2 fun x hx =>
      capDivisor_eq_zero hm hV hv (by omega) hδ hx) hg
    (isSMulRegular_quotient_crossRel hj hc hjc hm hV hL ⟨_, hv⟩ hT' hδ h₂)

/-- **The crossing is Tor-independent of the cup** on the longer chains in the middle. -/
theorem exists_resolution_crossCup {m j c : ℕ} {S : Finset (Frame N m)}
    {T T' : Finset (Frame N (m + 2))} {M₀ : Chain Q N m} {V : Chain P N (m + 2)}
    {L₀ : Chain R N (m + 2)} (hj : j ≤ m) (hc : c ≤ m) (hjc : j ≠ c) (hm : m + 2 ≤ N)
    (hM : M₀.IsUniversalFor S) (hV : V.IsUniversalFor T) (hL : L₀.IsUniversalFor T')
    {v : ℕ → Fin 2} (hv : stackFrame v hm ∈ T) (hT' : T'.Nonempty) {I₁ : Ideal (R ⊗[ℂ] P)}
    (h₁ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R ⊗[ℂ] P →ₐ[ℂ] A),
      (∀ x ∈ I₁, φ x = 0) ↔
        CrossRel c (L₀.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
          (V.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom))
    {I₂ : Ideal (P ⊗[ℂ] Q)}
    (h₂ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : P ⊗[ℂ] Q →ₐ[ℂ] A),
      (∀ x ∈ I₂, φ x = 0) ↔ CapRel j (M₀.map (φ.comp Algebra.TensorProduct.includeRight).toRingHom)
        (V.map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)) :
    ∃ (F : CochainComplex (ModuleCat.{0} (P ⊗[ℂ] (R ⊗[ℂ] Q))) ℤ) (_ : F.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat (P ⊗[ℂ] (R ⊗[ℂ] Q)) (F.X p))
      (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of _ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₁.map (firstPairHom R P Q).toRingHom))),
      QuasiIso π ∧ ∀ k : ℤ, k ≠ 0 →
        (((tensorRight (ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
          ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₂.map (secondPairHom R P Q).toRingHom))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj F).ExactAt k := by
  obtain ⟨δ, hδ⟩ := exists_capDivisor hm (show j + 2 ≤ m + 2 by omega) hV hv
  obtain ⟨g, hg⟩ := exists_isAwayPiece_capRel (I := I₂) hj hm hM hV hv hδ h₂
  exact exists_resolution_exactAt_tensorRight
    (isSMulRegular_iff_right_eq_zero_of_smul.2 fun x hx =>
      capDivisor_eq_zero hm hV hv (by omega) hδ hx)
    (isSMulRegular_quotient_crossRel_swap hj hc hjc hm hV hL ⟨_, hv⟩ hT' hδ h₁) hg

end CautisKamnitzer

end
