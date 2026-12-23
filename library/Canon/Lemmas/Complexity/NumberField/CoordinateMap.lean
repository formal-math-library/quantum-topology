import Canon.Lemmas.Complexity.NumberField.InterpolationValue
import Canon.Lemmas.Complexity.NumberField.Write

/-!
# The word of the image of an element under a homomorphism of number fields

Let `K` and `M` be fields with finite bases `b` and `bM` over `ℚ` and let `φ : K →+* M` be a
homomorphism of rings. The word `Complexity.coordinateCode bM (φ x)` that writes the image of an
element `x` of `K` is computed in polynomial time from the word `Complexity.coordinateCode b x`
(`Complexity.exists_polyTime_coordinateCode_map`): the image is read from the word as an element
of `M` (`Complexity.exists_fieldPolyTime_read`) and written in the basis `bM`
(`Complexity.FieldPolyTime.coordinateCode`).
-/

namespace Complexity

open PCode Computability

attribute [local instance] Complexity.instPCodeMachineLetter

variable {n : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-- **The word of the image under a homomorphism of fields.** Let `K` and `M` be fields with
finite bases `b` and `bM` over `ℚ` and let `φ : K →+* M` be a homomorphism of rings. Some
function of words computed in polynomial time sends the word that writes an element `x` of `K`
by its coordinates in `b` to the word that writes `φ x` by its coordinates in `bM`. -/
theorem exists_polyTime_coordinateCode_map {M : Type*} [Field M] [Algebra ℚ M] {d : ℕ}
    (b : Module.Basis (Fin n) ℚ K) (bM : Module.Basis (Fin d) ℚ M) (φ : K →+* M) :
    ∃ C : List Γ' → List Γ', PolyTime C ∧ ∀ x : K, C (coordinateCode b x) =
      coordinateCode bM (φ x) := by
  obtain ⟨R, hR, hR'⟩ := exists_fieldPolyTime_read b φ bM
  exact ⟨fun w => coordinateCode bM (R w), hR.coordinateCode,
    fun x => congrArg (coordinateCode bM) (hR' x)⟩

end Complexity
