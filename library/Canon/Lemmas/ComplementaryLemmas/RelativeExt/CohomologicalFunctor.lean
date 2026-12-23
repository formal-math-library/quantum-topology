import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Injective.Basic

/-!
# Cohomological functors

A cohomological functor between abelian categories is a sequence of functors with connecting
morphisms that turn short exact sequences into long exact sequences.

## Main results

* `ComplementaryLemmas.CohomologicalFunctor.IsEffaceable.exists_iso`: a cohomological functor that vanishes
  on injective objects in positive degrees is determined by its functor in degree zero.
-/

open CategoryTheory Limits

namespace ComplementaryLemmas

variable (C D : Type*) [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- A sequence of functors with connecting morphisms that give long exact sequences. -/
structure CohomologicalFunctor where
  /-- The functor in degree `n`. -/
  functor (n : ℕ) : C ⥤ D
  preservesZeroMorphisms (n : ℕ) : (functor n).PreservesZeroMorphisms := by infer_instance
  /-- The connecting morphism of a short exact sequence. -/
  δ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (functor n).obj S.X₃ ⟶ (functor (n + 1)).obj S.X₁
  δ_naturality {S S' : ShortComplex C} (hS : S.ShortExact) (hS' : S'.ShortExact) (u : S ⟶ S')
    (n : ℕ) : δ hS n ≫ (functor (n + 1)).map u.τ₁ = (functor n).map u.τ₃ ≫ δ hS' n
  map_δ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) : (functor n).map S.g ≫ δ hS n = 0
  δ_map {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    δ hS n ≫ (functor (n + 1)).map S.f = 0
  mono_map {S : ShortComplex C} (hS : S.ShortExact) : Mono ((functor 0).map S.f)
  exact₂ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) : (S.map (functor n)).Exact
  exact₃ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk _ _ (map_δ hS n)).Exact
  exact₁ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk _ _ (δ_map hS n)).Exact

variable {C D}

namespace CohomologicalFunctor

/-- The functors in positive degrees vanish on injective objects. -/
def IsEffaceable (T : CohomologicalFunctor C D) : Prop :=
  ∀ (n : ℕ) (X : C) [Injective X], IsZero ((T.functor (n + 1)).obj X)

variable [EnoughInjectives C]

/-- The short exact sequence of an embedding in an injective object. -/
noncomputable abbrev injectiveSequence (X : C) : ShortComplex C :=
  .mk (Injective.ι X) (cokernel.π _) (cokernel.condition _)

/-- The sequence of an embedding in an injective object is exact. -/
theorem shortExact_injectiveSequence (X : C) : (injectiveSequence X).ShortExact where
  exact := ShortComplex.exact_cokernel _

/-- A morphism from the first term of a short exact sequence extends to a morphism to the sequence
of an embedding in an injective object. -/
theorem exists_hom_injectiveSequence {S : ShortComplex C} (hS : S.ShortExact) {X : C}
    (f : S.X₁ ⟶ X) : ∃ u : S ⟶ injectiveSequence X, u.τ₁ = f := by
  have := hS.mono_f
  have := hS.epi_g
  have h : S.f ≫ Injective.factorThru (f ≫ Injective.ι X) S.f = f ≫ Injective.ι X :=
    Injective.comp_factorThru ..
  exact ⟨{
    τ₁ := f
    τ₂ := Injective.factorThru (f ≫ Injective.ι X) S.f
    τ₃ := hS.exact.desc (Injective.factorThru (f ≫ Injective.ι X) S.f ≫ cokernel.π _) (by
      rw [reassoc_of% h, cokernel.condition, comp_zero])
    comm₁₂ := h.symm
    comm₂₃ := (hS.exact.g_desc _ _).symm }, rfl⟩

variable {T T' : CohomologicalFunctor C D}

/-- The connecting morphism of an embedding in an injective object is surjective. -/
theorem IsEffaceable.epi_δ (hT : T.IsEffaceable) (n : ℕ) (X : C) :
    Epi (T.δ (shortExact_injectiveSequence X) n) :=
  (T.exact₁ (shortExact_injectiveSequence X) n).epi_f ((hT n _).eq_of_tgt _ _)

/-- A natural transformation to a cohomological functor extends to the next degree. -/
theorem IsEffaceable.existsUnique_succ (hT : T.IsEffaceable) (n : ℕ)
    (f : T.functor n ⟶ T'.functor n) : ∃! f' : T.functor (n + 1) ⟶ T'.functor (n + 1),
      ∀ {S : ShortComplex C} (hS : S.ShortExact),
        T.δ hS n ≫ f'.app S.X₁ = f.app S.X₃ ≫ T'.δ hS n := by
  have hd (X : C) := hT.epi_δ n X
  have h (X : C) : ∃ g : (T.functor (n + 1)).obj X ⟶ (T'.functor (n + 1)).obj X,
      T.δ (shortExact_injectiveSequence X) n ≫ g =
        f.app _ ≫ T'.δ (shortExact_injectiveSequence X) n :=
    ⟨_, (T.exact₃ (shortExact_injectiveSequence X) n).g_desc
      (f.app _ ≫ T'.δ (shortExact_injectiveSequence X) n) ((f.naturality_assoc _ _).trans (by
        rw [T'.map_δ, comp_zero]))⟩
  choose g hg using h
  have key {S : ShortComplex C} (hS : S.ShortExact) {X : C} (a : S.X₁ ⟶ X) :
      T.δ hS n ≫ (T.functor (n + 1)).map a ≫ g X =
        f.app S.X₃ ≫ T'.δ hS n ≫ (T'.functor (n + 1)).map a := by
    obtain ⟨u, rfl⟩ := exists_hom_injectiveSequence hS a
    rw [reassoc_of% (T.δ_naturality hS (shortExact_injectiveSequence X) u n), hg,
      T'.δ_naturality hS (shortExact_injectiveSequence X) u n, f.naturality_assoc]
  refine ⟨⟨g, fun X Y a ↦ ?_⟩, fun hS ↦ ?_, fun f' hf' ↦ ?_⟩
  · rw [← cancel_epi (T.δ (shortExact_injectiveSequence X) n), key, reassoc_of% (hg X)]
  · simpa using key hS (𝟙 _)
  · ext X
    rw [← cancel_epi (T.δ (shortExact_injectiveSequence X) n), hf', hg]

/-- Cohomological functors that vanish on injective objects are determined by degree zero. -/
theorem IsEffaceable.exists_iso (hT : T.IsEffaceable) (hT' : T'.IsEffaceable)
    (e₀ : T.functor 0 ≅ T'.functor 0) : ∃ e : ∀ n, T.functor n ≅ T'.functor n, e 0 = e₀ ∧
      ∀ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ),
        T.δ hS n ≫ (e (n + 1)).hom.app S.X₁ = (e n).hom.app S.X₃ ≫ T'.δ hS n := by
  have h (n : ℕ) (e : T.functor n ≅ T'.functor n) : ∃ e' : T.functor (n + 1) ≅ T'.functor (n + 1),
      ∀ {S : ShortComplex C} (hS : S.ShortExact),
        T.δ hS n ≫ e'.hom.app S.X₁ = e.hom.app S.X₃ ≫ T'.δ hS n := by
    obtain ⟨f, hf, -⟩ := hT.existsUnique_succ n e.hom
    obtain ⟨g, hg, -⟩ := hT'.existsUnique_succ n e.inv
    refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
    · refine (hT.existsUnique_succ n (𝟙 _)).unique (fun hS ↦ ?_) fun hS ↦ ?_
      · rw [NatTrans.comp_app, reassoc_of% (hf hS), hg]
        simp
      · simp
    · refine (hT'.existsUnique_succ n (𝟙 _)).unique (fun hS ↦ ?_) fun hS ↦ ?_
      · rw [NatTrans.comp_app, reassoc_of% (hg hS), hf]
        simp
      · simp
  choose s hs using h
  exact ⟨fun n ↦ n.rec e₀ s, rfl, fun hS n ↦ hs n _ hS⟩

end CohomologicalFunctor

end ComplementaryLemmas
