import Canon.Lemmas.ComplementaryLemmas.Hecke.Level
import Canon.Lemmas.ComplementaryLemmas.Hecke.Pair
import Canon.RepresentationTheory.Smooth.Satake

/-!
# The Hecke pair of `GL_n` at a finite place

Let `v` be a finite place of a number field `F`. The group `GL_n(𝒪_v)` is a compact open subgroup of
`GL_n(F_v)`. So the two groups are a Hecke pair.
-/

open IsDedekindDomain NumberField

namespace ComplementaryLemmas.Hecke

variable {F : Type} [Field F] [NumberField F] (n : ℕ) (v : HeightOneSpectrum (𝓞 F))

/-- The matrices with entries in `𝒪_v`. -/
def integralMatrices : Submonoid (Matrix (Fin n) (Fin n) (v.adicCompletion F)) where
  carrier := {A | ∀ i j, A i j ∈ v.adicCompletionIntegers F}
  one_mem' i j := by
    rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  mul_mem' hA hB i j := by
    rw [Matrix.mul_apply]
    exact sum_mem fun k _ => mul_mem (hA i k) (hB k j)

variable {n v} in
/-- A matrix is in `GL_n(𝒪_v)` if and only if it and its inverse have entries in `𝒪_v`. -/
theorem mem_glIntegral_iff {g : GL (Fin n) (v.adicCompletion F)} :
    g ∈ glIntegral F n v ↔ (∀ i j, g.1 i j ∈ v.adicCompletionIntegers F) ∧
      ∀ i j, g⁻¹.1 i j ∈ v.adicCompletionIntegers F := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨fun i j => (h.1 i j).2, fun i j => (h⁻¹.1 i j).2⟩
  · rintro ⟨h₁, h₂⟩
    have hinj : Function.Injective fun A : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) =>
        A.map (v.adicCompletionIntegers F).subtype := Matrix.map_injective Subtype.val_injective
    refine ⟨⟨.of fun i j => ⟨_, h₁ i j⟩, .of fun i j => ⟨_, h₂ i j⟩, hinj ?_, hinj ?_⟩, Units.ext rfl⟩
    · simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      exact g.mul_inv
    · simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      exact g.inv_mul

theorem glIntegral_eq_units : glIntegral F n v = (integralMatrices n v).units :=
  Subgroup.ext fun g =>
    mem_glIntegral_iff.trans (Submonoid.mem_units_iff (integralMatrices n v) g).symm

/-- `GL_n(𝒪_v)` is compact. -/
theorem isCompact_glIntegral :
    IsCompact (glIntegral F n v : Set (GL (Fin n) (v.adicCompletion F))) := by
  rw [glIntegral_eq_units]
  refine Submonoid.units_isCompact ?_
  have h := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
    Level.isCompact_adicCompletionIntegers v
  simp only [Set.pi, Set.mem_univ, true_imp_iff] at h
  exact h

/-- `GL_n(𝒪_v)` is open in `GL_n(F_v)`. -/
theorem isOpen_glIntegral :
    IsOpen (glIntegral F n v : Set (GL (Fin n) (v.adicCompletion F))) := by
  rw [glIntegral_eq_units]
  refine Submonoid.isOpen_units ?_
  have h : IsOpen {A : Matrix (Fin n) (Fin n) (v.adicCompletion F) |
      ∀ i j, A i j ∈ v.adicCompletionIntegers F} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (Valued.isOpen_valuationSubring _).preimage (continuous_id.matrix_elem i j)
  exact h

/-- `GL_n(𝒪_v)` and `GL_n(F_v)` are a Hecke pair. -/
theorem isHeckeTriple_glIntegral :
    IsHeckeTriple (⊤ : Submonoid (GL (Fin n) (v.adicCompletion F))) (glIntegral F n v)
      (glIntegral F n v) :=
  isHeckeTriple_of_isCompact_isOpen _ (isCompact_glIntegral n v) (isOpen_glIntegral n v)

end ComplementaryLemmas.Hecke
