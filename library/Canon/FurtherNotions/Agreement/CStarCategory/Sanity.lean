import Canon.FurtherNotions.Agreement.CStarCategory
import Canon.Lemmas.FurtherNotions.Agreement.CStarCategory
import Canon.Lemmas.FurtherNotions.TensorCat.HilbertSpaces
import Canon.Lemmas.FurtherNotions.TensorCat.SpectralRadius
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# Tests for C*-categories by the formula for the norm

Agreement: the C*-categories of `TensorCat.IsCStarCategory`, defined by the laws of the norm.
Examples: Hilbert spaces with the bounded linear maps, where the formula gives the operator norm;
one object whose endomorphisms are a C*-algebra; unitary fusion categories.
Non-examples, each of which violates one law only: the two lines with signed conjugation (not
positive); all sequences of numbers (the norm is infinite); the dual numbers (the norm vanishes on
`ε`); the sequences with finitely many values (not complete).
Properties: the printed formula, as we read and formalise it, is the square of the norm, and in Lean this reading is not homogeneous; a multiple of
the identity has the absolute value of the factor as its norm; the dagger is isometric.
-/

noncomputable section

namespace FurtherNotions.CStarCategorySanity

universe v u

open CategoryTheory TensorCat TensorCat.DaggerCategory Filter Topology
open FurtherNotions.FunctionAlgebra
open scoped ENNReal

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- The definition by the formula for the norm and the definition by the laws of the norm agree. -/
theorem isSpectralCStarCategory_iff : IsSpectralCStarCategory C ↔ IsCStarCategory C :=
  (isCStarCategory_iff_isSpectralCStarCategory C).symm

/-- The square of the norm is the supremum of `|z|` over the numbers `z` for which `f† ∘ f - z` is
not invertible. -/
theorem cstarENorm_sq {X Y : C} (f : X ⟶ Y) :
    cstarENorm f ^ 2 = ⨆ (z : ℂ) (_ : ¬ IsIso (f ≫ dagger f - z • 𝟙 X)), ‖z‖ₑ := by
  have h : ∀ b : X ⟶ X, IsIso b → IsIso (-b) := fun b hb => ⟨-inv b, by simp, by simp⟩
  have key : ∀ z : ℂ, z ∈ spectrum ℂ (End.of (f ≫ dagger f)) ↔
      ¬ IsIso (f ≫ dagger f - z • 𝟙 X) := by
    intro z
    rw [spectrum.mem_iff, isUnit_iff_isIso]
    change ¬ IsIso (z • 𝟙 X - f ≫ dagger f) ↔ _
    refine not_congr ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [← neg_sub]
      exact h _ hb
    · rw [← neg_sub]
      exact h _ hb
  rw [cstarENorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  unfold spectralRadius
  simp only [key]
  rfl

/-- The norm of a multiple of the identity of a non-zero object is the absolute value of the
factor. -/
theorem cstarENorm_smul_id {X : C} (hX : 𝟙 X ≠ 0) (z : ℂ) : cstarENorm (z • 𝟙 X) = ‖z‖ₑ := by
  rw [cstarENorm, spectralRadius_smul_id hX, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Read literally, the formula with the square of the norm is not homogeneous on a non-zero object: it gives
`4` and `1` for twice the identity and the identity. -/
theorem cstarENorm_sq_not_homogeneous {X : C} (hX : 𝟙 X ≠ 0) :
    cstarENorm ((2 : ℂ) • 𝟙 X) ^ 2 = 4 ∧ cstarENorm (𝟙 X) ^ 2 = 1 := by
  have h1 := cstarENorm_smul_id hX 1
  rw [one_smul] at h1
  rw [cstarENorm_smul_id hX, h1, enorm_eq_nnnorm, enorm_eq_nnnorm, nnnorm_one, Complex.nnnorm_ofNat]
  norm_num

/-- In a C*-category the dagger preserves the norm. -/
theorem cstarENorm_dagger (h : IsSpectralCStarCategory C) {X Y : C} (f : X ⟶ Y) :
    cstarENorm (dagger f) = cstarENorm f := by
  have hle : ∀ {X Y : C} (f : X ⟶ Y), cstarENorm f ≤ cstarENorm (dagger f) := by
    intro X Y f
    obtain h0 | h0 := eq_or_ne (cstarENorm f) 0
    · rw [h0]
      exact zero_le
    · have h1 := h.comp_le f (dagger f)
      rw [h.comp_dagger_self, sq] at h1
      exact (ENNReal.mul_le_mul_iff_right h0 (h.ne_top f)).1 h1
  refine le_antisymm ?_ (hle f)
  have h1 := hle (dagger f)
  rwa [dagger_dagger] at h1

end General

/-! ### Examples -/

/-- Cauchy sequences of a Banach space converge in norm. -/
theorem exists_tendsto_norm_sub {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (u : ℕ → E)
    (hu : ∀ ε > 0, ∃ n, ∀ p ≥ n, ∀ q ≥ n, ‖u p - u q‖ < ε) :
    ∃ b, Tendsto (fun n => ‖u n - b‖) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (u := u) <| Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨m, hm⟩ := hu ε hε
    exact ⟨m, fun p hp q hq => (dist_eq_norm (u p) (u q)).trans_lt (hm p hp q hq)⟩
  exact ⟨b, tendsto_iff_norm_sub_tendsto_zero.1 hb⟩

section Hil

attribute [local instance] HilbertSpaces.preadditive HilbertSpaces.linear
  HilbertSpaces.daggerCategory

/-- In the category of Hilbert spaces and bounded linear maps the formula gives the operator
norm. -/
theorem cstarENorm_hil {X Y : Hil.{u}} (f : X ⟶ Y) : cstarENorm f = ‖HilbertSpaces.toMap f‖ₑ := by
  rw [cstarENorm, HilbertSpaces.spectralRadius_comp_dagger, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

/-- Hilbert spaces of all dimensions and bounded linear maps are a C*-category. -/
theorem isSpectralCStarCategory_hil : IsSpectralCStarCategory Hil.{u} :=
  isSpectralCStarCategory_iff.2
    { cstarPositive := HilbertSpaces.isCStarPositive
      exists_cstarNorm := ⟨fun X Y => normSeminorm ℂ (X →L[ℂ] Y), fun _ _ f hf =>
          (norm_eq_zero (a := HilbertSpaces.toMap f)).1 hf,
        fun X Y u hu => exists_tendsto_norm_sub (E := X →L[ℂ] Y) u hu,
        fun _ _ _ f g => (ContinuousLinearMap.opNorm_comp_le (HilbertSpaces.toMap g)
          (HilbertSpaces.toMap f)).trans_eq (mul_comm _ _),
        fun _ _ f => (ContinuousLinearMap.norm_adjoint_comp_self (HilbertSpaces.toMap f)).trans
          (sq _).symm⟩ }

end Hil

/-- One object whose endomorphisms are a C*-algebra is a C*-category. -/
theorem isSpectralCStarCategory_oneObject (A : Type u) [CStarAlgebra A] :
    IsSpectralCStarCategory (OneObject A) :=
  isSpectralCStarCategory_iff.2
    { cstarPositive := OneObject.isCStarPositive
      exists_cstarNorm := ⟨fun _ _ => normSeminorm ℂ A, fun _ _ _ hf => norm_eq_zero.1 hf,
        fun _ _ u hu => exists_tendsto_norm_sub (E := A) u hu,
        fun _ _ _ f g => (norm_mul_le (OneObject.toElem g) (OneObject.toElem f)).trans_eq
          (mul_comm _ _),
        fun _ _ f => (CStarRing.norm_star_mul_self (x := OneObject.toElem f)).trans (sq _).symm⟩ }

/-- The continuous functions on the unit interval, as the endomorphisms of one object, are a
C*-category. -/
theorem isSpectralCStarCategory_continuousMap :
    IsSpectralCStarCategory (OneObject C(unitInterval, ℂ)) :=
  isSpectralCStarCategory_oneObject C(unitInterval, ℂ)

/-- A unitary fusion category is a C*-category. -/
theorem isSpectralCStarCategory_of_isUnitaryFusion {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] :
    IsSpectralCStarCategory C :=
  have : IsCStarCat C := ⟨fun f hf => IsUnitaryFusion.eq_zero_of_dagger_comp_self f hf,
    fun _ _ f => IsUnitaryFusion.exists_comp_dagger_eq f⟩
  isSpectralCStarCategory_iff.2 (IsSemisimpleCStarCategory.of_isCStarCat C).toIsCStarCategory

/-! ### Non-examples -/

/-- The two lines with signed conjugation are not a C*-category: some `f† ∘ f` is negative. -/
theorem not_isSpectralCStarCategory_signedLine : ¬ IsSpectralCStarCategory SignedLine := by
  intro h
  obtain ⟨g, hg⟩ := h.cstarPositive (SignedLine.ofComplex ⟨false⟩ ⟨true⟩ 1)
  have e := congrArg SignedLine.toComplex hg
  rw [SignedLine.comp_dagger_self, SignedLine.comp_dagger_self] at e
  have e' := congrArg Complex.re e
  have h1 : SignedLine.toComplex (SignedLine.ofComplex ⟨false⟩ ⟨true⟩ 1) = 1 := rfl
  simp [SignedLine.sign, h1] at e'
  nlinarith [Complex.normSq_nonneg (SignedLine.toComplex g)]

/-- All sequences of numbers, as the endomorphisms of one object, are not a C*-category: the norm
of an unbounded sequence is infinite. -/
theorem not_isSpectralCStarCategory_sequences :
    ¬ IsSpectralCStarCategory (OneObject (ℕ → ℂ)) := by
  intro h
  refine h.ne_top (OneObject.ofElem ⟨⟩ ⟨⟩ fun n : ℕ => (n : ℂ)) ?_
  refine (spectralRadius_rpow (StarAlgHom.id ℂ (ℕ → ℂ)) (fun b hb => ?_) _).trans ?_
  · exact Pi.isUnit_iff.2 fun i => (hb i).isUnit
  · refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine le_trans ?_ (le_iSup _ n)
    change (r : ℝ≥0∞) ≤ ‖(n : ℂ)‖ₑ
    rw [enorm_eq_nnnorm, Complex.nnnorm_natCast]
    exact_mod_cast hn

/-- The dual numbers, as the endomorphisms of one object, are not a C*-category: the norm of `ε`
is zero. -/
theorem not_isSpectralCStarCategory_dual : ¬ IsSpectralCStarCategory (OneObject Dual) := by
  intro h
  have h0 := h.eq_zero (OneObject.ofElem ⟨⟩ ⟨⟩ (Dual.mk 0 1)) <|
    (spectralRadius_rpow Dual.value Dual.isUnit _).trans <| by
      rw [iSup_unique]
      exact enorm_zero
  exact one_ne_zero (α := ℂ) (congrArg Dual.snd h0)

/-- The sequences with finitely many values, as the endomorphisms of one object, are not a
C*-category: they are not complete for the supremum norm. -/
theorem not_isSpectralCStarCategory_finitelyValued :
    ¬ IsSpectralCStarCategory (OneObject FinitelyValued) := by
  intro h
  obtain ⟨u, hu, hlim⟩ := FinitelyValued.not_complete
  have key : ∀ f : (⟨⟩ : OneObject FinitelyValued) ⟶ ⟨⟩,
      cstarENorm f = ⨆ i, ‖(OneObject.toElem f).1 i‖ₑ := fun f =>
    spectralRadius_rpow FinitelyValued.subtype FinitelyValued.isUnit f
  obtain ⟨f, hf⟩ := h.complete (fun n => OneObject.ofElem ⟨⟩ ⟨⟩ (u n)) fun ε hε => by
    obtain ⟨n, hn⟩ := hu ε hε
    exact ⟨n, fun p hp q hq => (key _).trans_lt (hn p hp q hq)⟩
  refine hlim (OneObject.toElem f) ?_
  simp only [key] at hf
  exact hf

end FurtherNotions.CStarCategorySanity

end
