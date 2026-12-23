import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Composite
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Gaunt
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.LevelInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathStart
import Mathlib.AlgebraicTopology.Quasicategory.StrictSegal

/-!
# Composite algebras along categorical equivalences over the base

Invertible paths in an infinity-category over `N((Δⁿ)ᵒᵖ)` are vertical, so a categorical
equivalence over the base is, up to its section of constant paths, the end of its paths: a trivial
fibration over the base. Hence it preserves and reflects composite algebras, and naturally
equivalent maps from the chains of maps into a shape are composite algebras at the same time.

## Main results

* `InfinityCat.exists_span_of_isCategoricalEquivalence`
* `InfinityCat.DeltaAlg.isComposite_comp_iff_of_isCategoricalEquivalence`
* `InfinityCat.DeltaAlg.isComposite_iff_of_areNaturallyEquivalent`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {n : ℕ} {C C' : SSet.{u}}

/-- An inner fibration over `N((Δⁿ)ᵒᵖ)` has a quasicategory as its source. -/
theorem quasicategory_of_innerFibration_nDelta (p : C ⟶ NDelta.{u} n) [InnerFibration p] :
    Quasicategory C :=
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve (DeltaN.{u} n)ᵒᵖ))
  quasicategory_of_innerFibration p

variable (p : C ⟶ NDelta.{u} n) [InnerFibration p]

/-- The ends of the invertible paths of a map lie over the same simplices of the base as the images
of their starts. -/
theorem pathEnd_comp (f : C' ⟶ C) : pathEnd f ≫ p = pathStart f ≫ f ≫ p := by
  have := quasicategory_of_innerFibration_nDelta p
  obtain ⟨H, hH, -⟩ := exists_homotopy_pathSpace (f := f) (𝟙 (pathSpace_o f))
  have h := (areNaturallyEquivalent_iff.2 ⟨H, hH⟩).comp_right p
  simp only [Category.id_comp, Category.assoc] at h
  exact (eq_of_areNaturallyEquivalent_nDelta h).symm

/-- A categorical equivalence over the base is a section followed by a trivial fibration, for a
trivial fibration onto its source and one onto its target over the base. -/
theorem exists_span_of_isCategoricalEquivalence (f : C' ⟶ C) [InnerFibration (f ≫ p)]
    (hf : IsCategoricalEquivalence_o f) :
    ∃ (P : SSet.{u}) (σ : P ⟶ C') (τ : P ⟶ C) (c : C' ⟶ P),
      (MorphismProperty.monomorphisms SSet.{u}).rlp σ ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp τ ∧
          τ ≫ p = σ ≫ f ≫ p ∧ c ≫ σ = 𝟙 C' ∧ c ≫ τ = f :=
  have := quasicategory_of_innerFibration_nDelta p
  have := quasicategory_of_innerFibration_nDelta (f ≫ p)
  ⟨pathSpace_o f, pathStart f, pathEnd f, constPath f, rlp_pathStart f,
    rlp_pathEnd hf.hasHomotopyLifts, pathEnd_comp p f, rfl, constPath_pathEnd f⟩

/-- A categorical equivalence over the base preserves and reflects composite algebras. -/
theorem DeltaAlg.isComposite_comp_iff_of_isCategoricalEquivalence (f : C' ⟶ C)
    [InnerFibration (f ≫ p)]
    (hf : IsCategoricalEquivalence_o f) (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ C') :
    DeltaAlg.IsComposite (f ≫ p) I M ↔ DeltaAlg.IsComposite p I (M ≫ f) := by
  obtain ⟨P, σ, τ, c, hσ, hτ, hbase, hcσ, hcτ⟩ :=
    exists_span_of_isCategoricalEquivalence p f hf
  conv_lhs => rw [show M = (M ≫ c) ≫ σ by rw [Category.assoc, hcσ, Category.comp_id],
    ← DeltaAlg.isComposite_comp_iff_of_rlp hσ (f ≫ p) I (M ≫ c), ← hbase,
    DeltaAlg.isComposite_comp_iff_of_rlp hτ p I (M ≫ c), Category.assoc, hcτ]

/-- Naturally equivalent maps are composite algebras at the same time. -/
theorem DeltaAlg.isComposite_iff_of_areNaturallyEquivalent (I : Fin n → SimplexCategory)
    {M M' : NDelta.over.{u} I ⟶ C} (h : AreNaturallyEquivalent M M') :
    DeltaAlg.IsComposite p I M ↔ DeltaAlg.IsComposite p I M' := by
  have := quasicategory_of_innerFibration_nDelta p
  obtain ⟨H₀, hH₀⟩ := areNaturallyEquivalent_iff.1 h
  have hσ : (MorphismProperty.monomorphisms SSet.{u}).rlp (pathStart (𝟙 C)) := rlp_pathStart _
  have hτ : (MorphismProperty.monomorphisms SSet.{u}).rlp (pathEnd (𝟙 C)) :=
    rlp_pathEnd (hasHomotopyLifts_id _)
  obtain ⟨L, hL₀, hL₁, -⟩ := exists_hom_pathSpace (f := 𝟙 C) M (b := M')
    (Homotopy.ofCylinder H₀.h (H₀.h₀.trans (Category.comp_id M).symm) H₀.h₁)
    fun x => isEquivalenceEdge_of_edge_eq (e := H₀.track x) rfl (hH₀ x)
  rw [← hL₀, ← hL₁, ← DeltaAlg.isComposite_comp_iff_of_rlp hσ p I L,
    ← DeltaAlg.isComposite_comp_iff_of_rlp hτ p I L, pathEnd_comp p (𝟙 C), Category.id_comp]

end InfinityCat
