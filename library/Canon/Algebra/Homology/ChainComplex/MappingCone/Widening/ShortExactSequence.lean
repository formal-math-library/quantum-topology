import Canon.Algebra.Homology.ChainComplex.MappingCone
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

namespace ShortExactSequenceWidening

open CategoryTheory Limits

/-- Agreement in Hatcher's case: a short complex `0 → A → B → C → 0` of `ℤ`-graded chain
complexes of abelian groups underlies an object of the library's category of short exact
sequences if and only if in every degree `n` the map `A_n → B_n` is one-to-one, the map
`B_n → C_n` is onto, and the image of the first is the kernel of the second.
Regime: Hatcher's standing case, abelian groups and chain complexes indexed by `ℤ` with
`∂ : C_n → C_{n-1}`; the library relaxes both the coefficients and the shape.
See more: Friedl, Algebraic Topology I–VI, §43.4, definition p. 1115; Stacks Project, Tag 010Y (4);
Powell, Algebraic Topology IV, Definition 3.2; Gathmann, Algebraic Topology of Smooth Manifolds,
Definition 4.4. -/
theorem exists_shortExactSequence_iff_degreewise
    (S : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℤ)) :
    (∃ T : HomologicalComplex.ShortExactSequence (ModuleCat.{0} ℤ) (ComplexShape.down ℤ),
        T.obj = S) ↔
      ∀ n : ℤ, Function.Injective (S.f.f n).hom ∧ Function.Surjective (S.g.f n).hom ∧
        LinearMap.range (S.f.f n).hom = LinearMap.ker (S.g.f n).hom := by
  constructor
  · rintro ⟨T, rfl⟩ n
    have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact T.obj).1 T.property n
    exact ⟨h.moduleCat_injective_f, h.moduleCat_surjective_g,
      (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 h.exact⟩
  · intro h
    refine ⟨⟨S, (HomologicalComplex.shortExact_iff_degreewise_shortExact S).2 fun n => ?_⟩, rfl⟩
    obtain ⟨hi, hs, he⟩ := h n
    exact ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 he)
      ((ModuleCat.mono_iff_injective _).2 hi) ((ModuleCat.epi_iff_surjective _).2 hs)

/-- An instance outside Hatcher's case: the split sequence `ℤ[0] → ℤ[0] ⊞ ℤ[0] → ℤ[0]` of
complexes of the shape `ComplexShape.up ℤ` (differentials `C_n → C_{n+1}`) is an object of the
library's category of short exact sequences, and this shape is not Hatcher's
`ComplexShape.down ℤ`.
Regime: the shape of the complexes is relaxed; Hatcher's differentials lower the degree.
See more: Friedl, Algebraic Topology I–VI, §43.4, definition p. 1115; Stacks Project, Tag 010Y (4);
Powell, Algebraic Topology IV, Definition 3.2; Gathmann, Algebraic Topology of Smooth Manifolds,
Definition 4.4. -/
theorem exists_shortExactSequence_up_split :
    (∃ T : HomologicalComplex.ShortExactSequence (ModuleCat.{0} ℤ) (ComplexShape.up ℤ),
      T.obj = ShortComplex.mk
        (biprod.inl : (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
            (ModuleCat.of ℤ ℤ) ⟶ _ ⊞
          (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
            (ModuleCat.of ℤ ℤ))
        biprod.snd (by simp)) ∧
      ComplexShape.up ℤ ≠ ComplexShape.down ℤ := by
  refine ⟨⟨⟨_, (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact⟩, rfl⟩, ?_⟩
  intro h
  have h01 : (ComplexShape.up ℤ).Rel 0 1 := by simp
  rw [h] at h01
  simp at h01

end ShortExactSequenceWidening
