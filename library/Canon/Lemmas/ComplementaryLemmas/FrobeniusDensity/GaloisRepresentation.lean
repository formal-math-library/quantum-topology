import Canon.Lemmas.ComplementaryLemmas.FrobeniusDensity.Density
import Canon.Lemmas.ComplementaryLemmas.FrobeniusDensity.BrauerNesbitt
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite

/-!
# Galois representations with the same Frobenius polynomials

Two semisimple representations of the absolute Galois group of a number field over an algebraically
closed field of positive characteristic, both with open kernel, are conjugate if the Frobenius
elements at almost all places have the same characteristic polynomials. It is enough to know this
outside a set of places `v` for which the sum of `1 / N(v)` converges.
-/

open IsDedekindDomain NumberField
open scoped Pointwise

namespace ComplementaryLemmas.FrobeniusDensity

variable {F : Type*} [Field F] [NumberField F]

/-- The integers of the algebraic closure that the absolute Galois group fixes are those of the
field. -/
theorem isInvariant_integers :
    Algebra.IsInvariant (𝓞 F) (𝓞 (AlgebraicClosure F)) Gal(AlgebraicClosure F/F) := by
  refine ⟨fun b hb => ?_⟩
  have h1 : (b : AlgebraicClosure F) ∈ IntermediateField.fixedField
      (⊥ : IntermediateField F (AlgebraicClosure F)).fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    exact fun σ _ => congrArg (fun y : 𝓞 (AlgebraicClosure F) => (y : AlgebraicClosure F)) (hb σ)
  rw [InfiniteGalois.fixedField_fixingSubgroup, IntermediateField.mem_bot] at h1
  obtain ⟨a, ha⟩ := h1
  have hint : IsIntegral ℤ a :=
    (isIntegral_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).1
      (by rw [ha]; exact b.isIntegral_coe)
  exact ⟨⟨a, hint⟩, RingOfIntegers.ext ha⟩

/-- There is a Frobenius element in the absolute Galois group at every prime over a place. -/
theorem exists_frobenius (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 (AlgebraicClosure F)))
    [Q.IsPrime] (hQ : Q.under (𝓞 F) = v.asIdeal) :
    ∃ σ : Gal(AlgebraicClosure F/F), ∀ x : 𝓞 (AlgebraicClosure F),
      σ • x - x ^ Nat.card (𝓞 F ⧸ v.asIdeal) ∈ Q := by
  let : TopologicalSpace (𝓞 (AlgebraicClosure F)) := ⊥
  have : DiscreteTopology (𝓞 (AlgebraicClosure F)) := ⟨rfl⟩
  have : ContinuousSMul Gal(AlgebraicClosure F/F) (𝓞 (AlgebraicClosure F)) :=
    continuousSMul_iff_stabilizer_isOpen.2 fun x => by
      convert! stabilizer_isOpen_of_isIntegral (K := F) (x : AlgebraicClosure F)
      ext σ
      exact RingOfIntegers.ext_iff
  have := isInvariant_integers (F := F)
  have : SMulCommClass Gal(AlgebraicClosure F/F) (𝓞 F) (𝓞 (AlgebraicClosure F)) :=
    ⟨fun σ a x => by
      rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
      exact congrArg (· * σ • x) (RingOfIntegers.ext (σ.commutes (a : F)))⟩
  have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
  have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q v.asIdeal
  let _ := Ideal.Quotient.field Q
  let _ := Ideal.Quotient.field v.asIdeal
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨⟨σ, hσs⟩, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := Gal(AlgebraicClosure F/F)) v.asIdeal Q
    (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 (AlgebraicClosure F) ⧸ Q))
  refine ⟨σ, fun x => ?_⟩
  have h1 : Ideal.Quotient.mk Q (σ • x) =
      Ideal.Quotient.mk Q x ^ Fintype.card (𝓞 F ⧸ v.asIdeal) :=
    DFunLike.congr_fun hσ (Ideal.Quotient.mk Q x)
  rw [Nat.card_eq_fintype_card, ← Ideal.Quotient.eq, map_pow]
  exact h1

/-- Finitely many places may be added to a set of places with a convergent sum of `1 / N(v)`. -/
theorem summable_inv_absNorm_union {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : Summable fun v : S => (Ideal.absNorm v.1.asIdeal : ℝ)⁻¹)
    (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Summable fun v : (S ∪ T : Set (HeightOneSpectrum (𝓞 F))) =>
      (Ideal.absNorm v.1.asIdeal : ℝ)⁻¹ := by
  let f (v : HeightOneSpectrum (𝓞 F)) : ℝ := (Ideal.absNorm v.asIdeal : ℝ)⁻¹
  have h1 : Summable (S.indicator f) := summable_subtype_iff_indicator.1 hS
  have h2 : Summable ((T : Set (HeightOneSpectrum (𝓞 F))).indicator f) :=
    summable_of_hasFiniteSupport (T.finite_toSet.subset Set.support_indicator_subset)
  have hf (U : Set (HeightOneSpectrum (𝓞 F))) (v) : 0 ≤ U.indicator f v :=
    Set.indicator_nonneg (fun v _ => by positivity) v
  refine (summable_subtype_iff_indicator (f := f)).2
    (Summable.of_nonneg_of_le (hf _) (fun v => ?_) (h1.add h2))
  by_cases hv : v ∈ S
  · rw [Set.indicator_of_mem (Set.mem_union_left _ hv), Set.indicator_of_mem hv]
    exact le_add_of_nonneg_right (hf _ v)
  · rw [Set.indicator_of_notMem hv, zero_add]
    by_cases hv' : v ∈ (T : Set (HeightOneSpectrum (𝓞 F)))
    · rw [Set.indicator_of_mem (Set.mem_union_right _ hv'), Set.indicator_of_mem hv']
    · rw [Set.indicator_of_notMem (by simp_all), Set.indicator_of_notMem hv']

/-- Let `S` be a set of places such that the sum of `1 / N(v)` over `v` in `S` converges. Every
element of the absolute Galois group agrees with a power of a Frobenius element at a place outside
`S`, up to an element of a given open subgroup. -/
theorem exists_frobenius_pow_mul_mem {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : Summable fun v : S => (Ideal.absNorm v.1.asIdeal : ℝ)⁻¹)
    {N : Subgroup Gal(AlgebraicClosure F/F)} (hN : IsOpen (N : Set Gal(AlgebraicClosure F/F)))
    (g : Gal(AlgebraicClosure F/F)) :
    ∃ v ∉ S, ∃ Q : Ideal (𝓞 (AlgebraicClosure F)), Q.IsPrime ∧ Q.under (𝓞 F) = v.asIdeal ∧
      ∃ (τ : Gal(AlgebraicClosure F/F)) (m : ℕ), (∀ x : 𝓞 (AlgebraicClosure F),
        τ • x - x ^ Nat.card (𝓞 F ⧸ v.asIdeal) ∈ Q) ∧ (τ ^ m)⁻¹ * g ∈ N := by
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F) N).1
    (hN.mem_nhds N.one_mem)
  have : NumberField E := NumberField.of_module_finite F E
  have : IsGalois F E := ⟨⟩
  obtain ⟨P, φ, hPS, hP, hφ, hzp⟩ := exists_isArithFrobAt_zpowers_eq (F := F) (L := E)
    (AlgEquiv.restrictNormalHom E g) hS
  obtain ⟨m, hm⟩ : ∃ m : ℕ, φ ^ m = AlgEquiv.restrictNormalHom E g := by
    have h1 : AlgEquiv.restrictNormalHom E g ∈ Subgroup.zpowers φ := hzp ▸ Subgroup.mem_zpowers _
    exact mem_powers_iff_mem_zpowers.2 h1
  obtain ⟨Q, hQ, hQP⟩ := (Ideal.nonempty_primesOver (S := 𝓞 (AlgebraicClosure F)) P.asIdeal).some
  have hQv : Q.under (𝓞 F) = (P.under (𝓞 F)).asIdeal :=
    (Ideal.under_under (B := 𝓞 E) Q).symm.trans (congrArg (Ideal.under (𝓞 F)) hQP.over.symm)
  obtain ⟨τ, hτ⟩ := exists_frobenius (P.under (𝓞 F)) Q hQv
  refine ⟨P.under (𝓞 F), hPS, Q, hQ, hQv, τ, m, hτ, hE ?_⟩
  have hτφ : AlgEquiv.restrictNormalHom E τ = φ := eq_of_forall_sub_mem hP fun x => by
    have h1 : AlgEquiv.restrictNormalHom E τ • x -
        x ^ Nat.card (𝓞 F ⧸ (P.under (𝓞 F)).asIdeal) ∈ P.asIdeal := by
      have h2 : algebraMap (𝓞 E) (𝓞 (AlgebraicClosure F)) (AlgEquiv.restrictNormalHom E τ • x) =
          τ • algebraMap (𝓞 E) (𝓞 (AlgebraicClosure F)) x :=
        RingOfIntegers.ext (τ.restrictNormal_commutes E (x : E))
      rw [hQP.over, Ideal.mem_comap, map_sub, map_pow, h2]
      exact hτ _
    simpa using sub_mem h1 (hφ x)
  rw [SetLike.mem_coe, ← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul,
    map_inv, map_pow, hτφ, hm, inv_mul_cancel]

/-- Let two semisimple representations of the absolute Galois group of a number field over an
algebraically closed field of positive characteristic have open kernels, and let `S` be a set of
places such that the sum of `1 / N(v)` over `v` in `S` converges. If the arithmetic Frobenius
elements at the places outside `S` have the same characteristic polynomials, then the
representations are conjugate. -/
theorem exists_conj_of_charpoly_frobenius_eq_of_summable {k : Type*} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} {ρ σ : Field.absoluteGaloisGroup F →* GL (Fin n) k}
    (hρ : IsOpen (ρ.ker : Set (Field.absoluteGaloisGroup F)))
    (hσ : IsOpen (σ.ker : Set (Field.absoluteGaloisGroup F)))
    (hρs : Representation.IsSemisimpleRepresentation
      ((MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := k))).comp
        ((Units.coeHom (Matrix (Fin n) (Fin n) k)).comp ρ)))
    (hσs : Representation.IsSemisimpleRepresentation
      ((MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := k))).comp
        ((Units.coeHom (Matrix (Fin n) (Fin n) k)).comp σ)))
    {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : Summable fun v : S => (Ideal.absNorm v.1.asIdeal : ℝ)⁻¹)
    (h : ∀ v ∉ S, ∀ Q : Ideal (integralClosure ℤ (AlgebraicClosure F)), Q.IsPrime →
      (∀ (a : 𝓞 F) (y : integralClosure ℤ (AlgebraicClosure F)),
        (y : AlgebraicClosure F) = algebraMap F _ a → (y ∈ Q ↔ a ∈ v.asIdeal)) →
      ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        (∀ x y : integralClosure ℤ (AlgebraicClosure F), τ x = y →
          y - x ^ Nat.card (𝓞 F ⧸ v.asIdeal) ∈ Q) →
        (ρ τ : Matrix (Fin n) (Fin n) k).charpoly = (σ τ : Matrix (Fin n) (Fin n) k).charpoly) :
    ∃ P : GL (Fin n) k, ∀ g, σ g = P * ρ g * P⁻¹ := by
  refine BrauerNesbitt.exists_conj_eq p hρs hσs fun g => ?_
  obtain ⟨v, hv, Q, hQ, hQv, τ, m, hτ, hg⟩ := exists_frobenius_pow_mul_mem hS
    (N := ρ.ker ⊓ σ.ker) (hρ.inter hσ) g
  have h1 := h v hv Q hQ (fun a y hy => by
    rw [← hQv, show y = algebraMap (𝓞 F) (𝓞 (AlgebraicClosure F)) a from Subtype.ext hy]
    exact Iff.rfl) τ fun x y hxy => by
    rw [show y = τ • x from Subtype.ext hxy.symm]
    exact hτ x
  have h2 : ρ g = ρ τ ^ m := (ρ.eq_iff.2 hg.1).trans (map_pow ρ τ m)
  have h3 : σ g = σ τ ^ m := (σ.eq_iff.2 hg.2).trans (map_pow σ τ m)
  rw [h2, h3, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  exact BrauerNesbitt.charpoly_pow_eq h1 m

/-- Let two semisimple representations of the absolute Galois group of a number field over an
algebraically closed field of positive characteristic have open kernels. If the arithmetic Frobenius
elements at almost all places have the same characteristic polynomials, then the representations are
conjugate. -/
theorem exists_conj_of_charpoly_frobenius_eq {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {n : ℕ} {ρ σ : Field.absoluteGaloisGroup F →* GL (Fin n) k}
    (hρ : IsOpen (ρ.ker : Set (Field.absoluteGaloisGroup F)))
    (hσ : IsOpen (σ.ker : Set (Field.absoluteGaloisGroup F)))
    (hρs : Representation.IsSemisimpleRepresentation
      ((MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := k))).comp
        ((Units.coeHom (Matrix (Fin n) (Fin n) k)).comp ρ)))
    (hσs : Representation.IsSemisimpleRepresentation
      ((MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := k))).comp
        ((Units.coeHom (Matrix (Fin n) (Fin n) k)).comp σ)))
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (h : ∀ v ∉ S, ∀ Q : Ideal (integralClosure ℤ (AlgebraicClosure F)), Q.IsPrime →
      (∀ (a : 𝓞 F) (y : integralClosure ℤ (AlgebraicClosure F)),
        (y : AlgebraicClosure F) = algebraMap F _ a → (y ∈ Q ↔ a ∈ v.asIdeal)) →
      ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        (∀ x y : integralClosure ℤ (AlgebraicClosure F), τ x = y →
          y - x ^ Nat.card (𝓞 F ⧸ v.asIdeal) ∈ Q) →
        (ρ τ : Matrix (Fin n) (Fin n) k).charpoly = (σ τ : Matrix (Fin n) (Fin n) k).charpoly) :
    ∃ P : GL (Fin n) k, ∀ g, σ g = P * ρ g * P⁻¹ :=
  exists_conj_of_charpoly_frobenius_eq_of_summable (S := S) p hρ hσ hρs hσs
    (summable_of_hasFiniteSupport (Set.toFinite _)) h

end ComplementaryLemmas.FrobeniusDensity
