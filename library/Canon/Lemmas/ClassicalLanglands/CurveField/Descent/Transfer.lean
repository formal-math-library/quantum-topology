/-
The number of halves over any algebraically closed field of characteristic zero.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Count
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Extension
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Model
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# From the complex numbers to every field

A curve field with a divisor comes from a countable algebraically closed field of constants, and
such a field embeds in `ℂ`.  As extensions of the constants keep the number of halves and the
genus, a count valid over `ℂ` is valid over every algebraically closed field of characteristic
zero.

## Main results

* `CurveField.Descent.nonempty_ringHom_complex`, `CurveField.Descent.exists_extendDivisor_eq`,
  `CurveField.Descent.natCard_halves_of_complex`.
-/

open AlgebraicSet Cardinal

namespace CurveField.Descent

universe u v

/-- A countable field of characteristic zero embeds in `ℂ`. -/
theorem nonempty_ringHom_complex (F : Type u) [Field F] [Countable F] [CharZero F] :
    Nonempty (F →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ F
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hTinf : Infinite T := by
    rw [Cardinal.infinite_iff]
    have h := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ hT
      Cardinal.mk_le_aleph0 (mk_complex ▸ aleph0_lt_continuum)
    rw [← lift_injective h, mk_complex]
    exact aleph0_le_continuum
  obtain ⟨i, hi⟩ := Countable.exists_injective_nat s
  let g : s → ℂ := fun a => (Infinite.natEmbedding T (i a) : ℂ)
  have hg : AlgebraicIndependent ℚ g :=
    hT.1.comp _ ((Infinite.natEmbedding T).injective.comp hi)
  let R := Algebra.adjoin ℚ (Set.range ((↑) : s → F))
  let φ : R →+* ℂ :=
    ((MvPolynomial.aeval g).comp hs.1.aevalEquiv.symm.toAlgHom).toRingHom
  let : Algebra R ℂ := φ.toAlgebra
  have hφ : Function.Injective φ := fun a b hab =>
    hs.1.aevalEquiv.symm.injective ((algebraicIndependent_iff_injective_aeval.1 hg) hab)
  have : Module.IsTorsionFree R ℂ := Module.isTorsionFree_iff_algebraMap_injective.2 hφ
  have : Algebra.IsAlgebraic R F := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : F →ₐ[R] ℂ).toRingHom⟩

/-- **Every divisor comes from a field of constants inside `ℂ`.** -/
theorem exists_extendDivisor_eq {k : Type u} {K : Type v} [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [Algebra k K] [IsCurveField k K] (D : Place k K →₀ ℤ) :
    ∃ (k₀ : Subfield k) (K₀ : IntermediateField k₀ K) (_ : IsAlgClosed k₀)
      (_ : IsCurveField k₀ K₀) (h : IsConstantExtension k₀ K₀ k K) (G : Place k₀ K₀ →₀ ℤ),
      Nonempty (k₀ →+* ℂ) ∧ extendDivisor h G = D := by
  classical
  choose z hz using fun x : Place k K => x.exists_notMem_ring
  obtain ⟨k₀, K₀, _, _, _, h, hS⟩ := exists_countable_model (k := k) (D.support.image z)
  have hsupp : (D.support : Set (Place k K)) ⊆ Set.range (extendPlace h) := fun x hx => by
    rcases forall_mem_or_eq_extendPlace h x with hall | ⟨P, hP⟩
    · exact absurd (hall ⟨z x, hS _ (Finset.mem_image_of_mem z hx)⟩) (hz x)
    · exact ⟨P, hP.symm⟩
  exact ⟨k₀, K₀, ‹_›, ‹_›, h, D.comapDomain (extendPlace h) (extendPlace_injective h).injOn,
    nonempty_ringHom_complex k₀,
    Finsupp.mapDomain_comapDomain _ (extendPlace_injective h) D hsupp⟩

/-- **A count of halves over `ℂ` holds over every algebraically closed field of characteristic
zero.** -/
theorem natCard_halves_of_complex
    (hC : ∀ (K : Type v) [Field K] [Algebra ℂ K] [IsCurveField ℂ K] (G : Place ℂ K →₀ ℤ) (d : ℤ),
      degree G = 2 * d → Nat.card (halves (G : DivisorClass ℂ K)) = 2 ^ (2 * genus ℂ K))
    {k : Type u} {K : Type v} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]
    [IsCurveField k K] {G : Place k K →₀ ℤ} {d : ℤ} (hG : degree G = 2 * d) :
    Nat.card (halves (G : DivisorClass k K)) = 2 ^ (2 * genus k K) := by
  obtain ⟨k₀, K₀, _, _, h, G₀, ⟨φ⟩, rfl⟩ := exists_extendDivisor_eq G
  rw [degree_extendDivisor] at hG
  let := φ.toAlgebra
  obtain ⟨K', _, _, _, _, _, _, h'⟩ := exists_constantExtension k₀ K₀ ℂ
  have := h'.isCurveField
  rw [← extendClass_mk h, natCard_halves_extendClass h hG, genus_eq h,
    ← natCard_halves_extendClass h' hG, extendClass_mk, ← genus_eq h']
  exact hC K' _ d (by rw [degree_extendDivisor, hG])

end CurveField.Descent
