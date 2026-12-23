import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.RingTheory.FiniteLength

/-!
# Objects that a power of an element kills

Let `a` be an element of a ring `R`. The objects of an `R`-linear abelian category that a power of
`a` kills are iterated extensions of objects that `a` kills. If `a` generates a maximal ideal, then
the finite modules that a power of `a` kills are iterated extensions of copies of `R ⧸ a`.
-/

universe v u

namespace CategoryTheory.ObjectProperty

open Limits

/-- A property that is closed under extensions holds for the objects that a power of `a` kills, if
it holds for the objects that `a` kills. -/
theorem prop_of_pow_smul_eq_zero {C R : Type*} [Category* C] [Abelian C] [Semiring R] [Linear R C]
    {P Q : ObjectProperty C} [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients]
    [Q.IsClosedUnderExtensions] [Q.ContainsZero] [Q.IsClosedUnderIsomorphisms] {a : R}
    (h : ∀ M, P M → a • 𝟙 M = 0 → Q M) {n : ℕ} {M : C} (hM : P M) (hn : a ^ n • 𝟙 M = 0) :
    Q M := by
  induction n generalizing M with
  | zero => exact Q.prop_of_isZero ((IsZero.iff_id_eq_zero M).2 (by simpa using hn))
  | succ n ih =>
    obtain ⟨I, p, i, hp, _, _⟩ : ∃ (I : C) (p : M ⟶ I) (i : I ⟶ M), p ≫ i = a • 𝟙 M ∧ Epi p ∧
      Mono i := ⟨_, _, _, Abelian.image.fac _, inferInstance, inferInstance⟩
    have hS : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
      { exact := ShortComplex.exact_kernel p }
    have h₀ : kernel.ι p ≫ (a • 𝟙 M) = 0 := by rw [← hp, kernel.condition_assoc, zero_comp]
    refine Q.prop_X₂_of_shortExact hS (h _ (P.prop_of_mono (kernel.ι p) hM) ?_)
      (ih (P.prop_of_mono i hM) ?_)
    · refine zero_of_comp_mono (kernel.ι p) (Eq.trans ?_ h₀)
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
    · rw [← cancel_mono i, ← cancel_epi p, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
        hp, smul_smul, ← pow_succ, hn, zero_comp, comp_zero]

end CategoryTheory.ObjectProperty

namespace ModuleCat

open CategoryTheory

/-- If `a` generates a maximal ideal, then a property that is closed under extensions holds for the
finite modules that a power of `a` kills, if it holds for `R ⧸ a`. -/
theorem prop_of_pow_smul_eq_zero {R : Type u} [CommRing R] {a : R} [(Ideal.span {a}).IsMaximal]
    {Q : ObjectProperty (ModuleCat.{u} R)} [Q.IsClosedUnderExtensions] [Q.ContainsZero]
    [Q.IsClosedUnderIsomorphisms] (h : Q (.of R (R ⧸ Ideal.span {a}))) {M : ModuleCat.{u} R}
    [Finite M] {n : ℕ} (hn : a ^ n • 𝟙 M = 0) : Q M := by
  suffices H : ∀ (M : Type u) [AddCommGroup M] [Module R M], IsFiniteLength R M →
      (∀ x : M, a ^ n • x = 0) → Q (.of R M) from
    H M (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩)
      fun x ↦ congr(($hn).hom x)
  intro M _ _ hM hn
  induction hM with
  | of_subsingleton => exact Q.prop_of_isZero (ModuleCat.isZero_of_subsingleton _)
  | @of_simple_quotient M _ _ N _ _ ih =>
    have hS : (ModuleCat.shortComplexOfCompEqZero N.subtype N.mkQ
        (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero).ShortExact :=
      ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ N) N.injective_subtype
        N.mkQ_surjective
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 ‹IsSimpleModule R (M ⧸ N)›
    obtain rfl : Ideal.span {a} = I := by
      refine Ideal.IsMaximal.eq_of_le ‹_› hI.ne_top ((Ideal.span_singleton_le_iff_mem _).2
        (hI.isPrime.mem_of_pow_mem n ?_))
      rw [← I.annihilator_quotient, ← e.annihilator_eq]
      refine Module.mem_annihilator.2 (N.mkQ_surjective.forall.2 fun x ↦ ?_)
      rw [← map_smul, hn, map_zero]
    exact Q.prop_X₂_of_shortExact hS (ih fun x ↦ Subtype.ext (hn x)) (Q.prop_of_iso
      e.symm.toModuleIso h)

end ModuleCat
