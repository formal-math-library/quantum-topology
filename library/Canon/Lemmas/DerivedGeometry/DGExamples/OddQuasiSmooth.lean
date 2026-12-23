import Canon.DerivedGeometry.DG.SingularityLocus
import Canon.DerivedGeometry.QuasiSmooth.Basic
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.Finite
import Canon.Lemmas.DerivedGeometry.SingularSupport.OddGeneratorClass

/-!
# The self-intersection of the origin of a line is quasi-smooth

The dual numbers with `ε` in degree one and no differential have one free generator, of degree one.

* `DerivedGeometry.DGExamples.isQuasiSmooth_closedOdd`: they are quasi-smooth, of finite type.
* `DerivedGeometry.DGExamples.exists_notMem_zeroSectionLocus_closedOdd`: their singularities are
  more than the zero section.
-/

noncomputable section

namespace DerivedGeometry.DGExamples

open CommDGAlgCat

/-- Free generators of the closed odd dual numbers are a single one. -/
theorem subsingleton_index (G : FreeGenerators closedOddDual) : Subsingleton G.Index := by
  have h₂ : Module.finrank ℚ closedOddDual.obj.carrier = 2 :=
    (Module.finrank_prod (R := ℚ) (M := ℚ) (M' := ℚ)).trans (by simp)
  have : Module.Finite ℚ closedOddDual.obj.carrier := Module.finite_of_finrank_eq_succ h₂
  have := Module.Finite.finite_basis G.basis
  let f : Option G.Index → {e : G.Index →₀ ℕ // ∀ i, Odd (G.degree i) → e i ≤ 1} := fun o =>
    o.elim ⟨0, fun _ _ => Nat.zero_le 1⟩ fun i => ⟨Finsupp.single i 1, fun j _ => by
      classical
      rw [Finsupp.single_apply]
      split <;> omega⟩
  have hf : Function.Injective f := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd (congrArg Subtype.val h).symm (Finsupp.single_ne_zero.2 one_ne_zero)
    · exact absurd (congrArg Subtype.val h) (Finsupp.single_ne_zero.2 one_ne_zero)
    · exact congrArg some (Finsupp.single_left_injective one_ne_zero (congrArg Subtype.val h))
  have : Finite (Option G.Index) := Finite.of_injective f hf
  have : Finite G.Index := Finite.of_injective _ (Option.some_injective _)
  have h := (Nat.card_le_card_of_injective f hf).trans_eq
    ((Module.finrank_eq_nat_card_basis G.basis).symm.trans h₂)
  rw [Finite.card_option] at h
  exact Finite.card_le_one_iff_subsingleton.1 (by omega)

/-- The closed odd dual numbers are quasi-smooth, of finite type. -/
theorem isQuasiSmooth_closedOdd : Algebra.FiniteType ℚ closedOddDual.zeroHomology ∧
    DG.IsQuasiSmoothAlgebra ⟨closedOddDual, isSemifree_closedOddDual⟩ := by
  refine ⟨Algebra.FiniteType.of_surjective (Algebra.ofId ℚ _) fun c => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective c
    obtain ⟨q, hq⟩ := a.2.1
    exact ⟨q, congrArg (toZeroHomology closedOddDual)
      (Subtype.ext hq : algebraMap ℚ (zeroCycles closedOddDual) q = a)⟩
  · obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree isSemifree_closedOddDual
    have := subsingleton_index G
    obtain ⟨i, hi⟩ := exists_degree_eq_one G
    refine G.isPerfectOfTorAmplitude_differentials fun j => ?_
    obtain rfl := Subsingleton.elim i j
    simp [hi]

/-- Some point of the singularities of the closed odd dual numbers is not on the zero section. -/
theorem exists_notMem_zeroSectionLocus_closedOdd :
    haveI : Fact (IsSemifree closedOddDual) := ⟨isSemifree_closedOddDual⟩
    ∃ q, q ∉ DG.zeroSectionLocus closedOddDual := by
  obtain ⟨ξ, l, hl⟩ := exists_linearMap_degreeTwoClass
  have := nontrivial_zeroHomology_closedOdd
  obtain ⟨P⟩ : Nonempty (PrimeSpectrum closedOddDual.zeroHomology) := inferInstance
  refine ⟨PrimeSpectrum.comap (SymmetricAlgebra.lift l).toRingHom P, fun h =>
    P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
  have h : SymmetricAlgebra.lift l (SymmetricAlgebra.ι _ _ ξ) ∈ P.asIdeal := h ⟨ξ, rfl⟩
  rwa [SymmetricAlgebra.lift_ι_apply, hl] at h

end DerivedGeometry.DGExamples
