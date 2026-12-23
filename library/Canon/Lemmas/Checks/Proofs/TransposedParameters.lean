import Canon.Lemmas.FurtherTheory.ClassicalLimit.SpecialisationIso
import Canon.Lemmas.FurtherTheorems.SymmetricPair.ParityImage
import Canon.Lemmas.RootSystem.SmallRank
import Canon.QuantumGroup.SymmetricPairClassical.Proofs.Symmetrised

/-!
# The condition on the parameters `s` of a quantum symmetric pair

Let the parameters `c`, `s` of a split quantum symmetric pair have at `q = 1` the values of the
involution and zero. Then the subalgebra `B` gives at `q = 1` the enveloping algebra `U(𝔨)` of the
fixed points if `s j ≠ 0` only for indices `j` with `a i j` even for all other `i`. It does not
suffice that `a j i` is even for these `i`.

In the split pair of type `B₂`, with the short root `α_0` and the long root `α_1`, the number
`a_01 = -2` is even and `a_10 = -1` is odd. For `s_0 = q - 1`, `s_1 = 0` the element `K_1⁻² K_0⁻¹`
lies in `B` (`FurtherTheorems.SymmetricPair.K_mem_wordSubalgebra`), and the class of
`(K_1⁻² K_0⁻¹ - 1) / (q - 1)` is no element of `U(𝔨)`.

## Main result

* `Checks.TransposedParameters.exists_image_ne_adjoin`: the pair, the specialisation and the
  involution exist, the parameters are as described, and the image is not `U(𝔨)`.
-/

open QuantumGroup QuantumGroup.CartanDatum FurtherTheory.ClassicalLimit
open FurtherTheory (classicalRing classicalEval)

noncomputable section

namespace Checks.TransposedParameters

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The empty set with the identity is an admissible pair, that of the split form. -/
theorem isAdmissiblePair : typeB2.IsAdmissiblePair ∅ 1 where
  isDiagramAutomorphism := ⟨fun _ _ => rfl⟩
  involutive _ := rfl
  apply_mem_iff _ := Iff.rfl
  exists_isLongestWordIn := ⟨[], by simp, isReducedWord_nil typeB2, fun w hw _ => by
    rw [List.eq_nil_iff_forall_not_mem.2 fun i hi => hw i hi]⟩
  wordProd_single _ _ j hj := absurd hj (Set.notMem_empty j)
  even_corootSum w hw i _ _ := by
    obtain rfl := List.eq_nil_iff_forall_not_mem.2 fun i hi => hw.1 i hi
    simp [corootSum]

/-- The character one is twisting. -/
theorem isTwistingCharacter (k : Type*) [Field k] :
    typeB2.IsTwistingCharacter ∅ 1 (1 : Fin 2 → k) :=
  ⟨isAdmissiblePair, fun _ => one_ne_zero, fun _ _ => rfl, fun _ _ h => absurd rfl h⟩

/-- The parameters `s`: `q - 1` at the short root and zero at the long one. -/
def parameter (i : {i : Fin 2 // i ∉ (∅ : Set (Fin 2))}) : RatFunc ℂ :=
  if (i : Fin 2) = 0 then RatFunc.X - 1 else 0

/-- **The parity of the transposed entries does not suffice.** In the split pair of type `B₂`
there are parameters `s`, regular at `q = 1` with the value zero, such that `a i j` is even
whenever `s i ≠ 0` and `j ≠ i`, and the image of `B` is not `U(𝔨)`. -/
theorem exists_image_ne_adjoin :
    typeB2.IsFiniteType ∧ typeB2.IsAdmissiblePair ∅ 1 ∧
      (∀ i, parameter i ≠ 0 → ∀ j, j ≠ (i : Fin 2) → Even (typeB2.cartan i j)) ∧
      (∀ i, ∃ a : classicalRing, (a : RatFunc ℂ) = parameter i ∧ classicalEval a = 0) ∧
      ∃ (φ : Uq.ClassicalSpecialisation typeB2 ≃ₐ[ℂ] typeB2.Enveloping)
        (θ : Matrix.ToLieAlgebra ℂ typeB2.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ typeB2.cartan),
        (∀ x, φ (Uq.specialise typeB2 (Uq.classicalGenerator typeB2 x)) =
          (UniversalEnvelopingAlgebra.ι ℂ (typeB2.serreGenerator x) : typeB2.Enveloping)) ∧
        typeB2.IsSymmetricPairInvolution ∅ 1 1 θ ∧
        (fun x => φ (Uq.specialise typeB2 x)) '' {x |
            (x : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice typeB2)) ∈
            Uq.symmetricPairSubalgebra (RatFunc ℂ)
              (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) typeB2 ∅ 1
              ⟨1, isTwistingCharacter _⟩ 1 parameter} ≠
          (Algebra.adjoin ℂ {z : typeB2.Enveloping | ∃ x, θ x = x ∧
            z = (UniversalEnvelopingAlgebra.ι ℂ x : typeB2.Enveloping)} :
              Set typeB2.Enveloping) := by
  have hC := typeB2_isFiniteType_and_isIndecomposable.1
  obtain ⟨sp, hsp⟩ := Uq.exists_isQuotientSpecialisation hC
  obtain ⟨φ, hφ⟩ := hsp.exists_algEquiv
  obtain ⟨θ, hθ, -⟩ := (isAdmissiblePair.existsUnique_involution_and_fixed_iff typeB2 hC
    (isTwistingCharacter ℂ)).1
  have h (x) := (hφ _).trans (hsp.apply_classicalGenerator x)
  obtain ⟨x, hx, hx1⟩ := X_mem_classicalRing_one
  refine ⟨hC, isAdmissiblePair, fun ⟨i, _⟩ hi j hj => ?_, fun ⟨i, _⟩ => ?_, φ, θ, h, hθ,
    fun e => ?_⟩
  · obtain rfl : i = 0 := by
      by_contra h0
      exact hi (if_neg h0)
    obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
    exact (by decide : Even (typeB2.cartan 0 1))
  · by_cases h0 : i = 0
    · exact ⟨x - 1, by simp [parameter, h0, hx], by simp [hx1]⟩
    · exact ⟨0, by simp [parameter, h0], map_zero _⟩
  · rw [funext hφ] at e
    exact FurtherTheorems.SymmetricPair.not_image_subset hC
      (typeB2.isLongestWordIn_longestWordOf isAdmissiblePair.exists_isLongestWordIn).1
      (i := ⟨1, Set.notMem_empty 1⟩) (j := ⟨0, Set.notMem_empty 0⟩)
      ⟨rfl, fun _ h => absurd h (Set.notMem_empty _)⟩
      ⟨rfl, fun _ h => absurd h (Set.notMem_empty _)⟩ (by decide) (by simp) (if_neg one_ne_zero)
      X_sub_one_ne_zero hsp ((isSymmetricPairInvolution_iff hC hsp fun _ => rfl).1 hθ).2.2 e.subset

end Checks.TransposedParameters
