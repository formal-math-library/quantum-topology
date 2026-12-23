import Canon.Bridge.Proofs.InfinityCat.IndCompletion.ExactFunctorAdjoint
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndTransport
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SmallModel
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Ind-completions of essentially small stable infinity-categories

For stable infinity-categories with small mapping spaces and small sets of objects up to
isomorphism the Ind-completions are stable, cocomplete and locally small, an exact functor extends
to them, and the extension has a right adjoint preserving small colimits.

See more: Lurie, *Higher algebra*, Proposition 1.1.3.6; *Higher topos theory*, Propositions
5.3.5.10 and 5.5.1.9.

## Main results

* `InfinityCat.IsIndCompletion.isStableCategory_of_hasSmallFillers`: properties of the target.
* `InfinityCat.IsIndCompletion.exists_exact_extension`: existence of the extension.
* `InfinityCat.IsIndCompletion.exists_cocontinuous_rightAdjoint`: the right adjoint.
-/

universe w

open CategoryTheory SSet Simplicial Opposite
open scoped Cardinal

namespace InfinityCat

variable {C C' : SSet.{w + 1}}

/-- An Ind-completion of an essentially small stable infinity-category is stable, cocomplete and
has small fillers. -/
theorem IsIndCompletion.isStableCategory_of_hasSmallFillers {D : SSet.{w + 1}} {j : C ⟶ D}
    (hj : IsIndCompletion.{w} j) (hst : SSet.IsStableCategory C) (hC : HasSmallFillers.{w} C)
    (S : Set (C _⦋0⦌)) [Small.{w} S] (hS : ∀ c, ∃ s ∈ S, C.VertexIso s c) :
    SSet.IsStableCategory D ∧ SSet.IsCocomplete.{w} D ∧ HasSmallFillers.{w} D := by
  have : Quasicategory C := hj.fst
  have : Quasicategory D := hj.snd.fst
  obtain ⟨A, _, φ, hφ⟩ := exists_small_model hC S hS
  obtain ⟨hA, hCq, ψ, h₁, h₂⟩ := id hφ
  have : Quasicategory A := hA
  have hAst : SSet.IsStableCategory A :=
    isStableCategory_of_isEquivalence (F := ψ) ⟨hCq, hA, φ, h₂.symm, h₁.symm⟩ hst
  have hjA := hj.equivalence_comp hφ
  obtain ⟨_, hcol, hloc, -⟩ :=
    IsIndCompletion.isPresentable.{w, w + 1} hjA (hasFiniteColimits_of_stable hAst)
  exact ⟨IsIndCompletion.isStableCategory.{w, w + 1} hjA hAst, hcol,
    hasSmallFillers_of_locallySmall hloc⟩

/-- Every functor from an essentially small infinity-category to an Ind-completion extends to an
Ind-completion of its source. -/
theorem IsIndCompletion.exists_exact_extension {D D' : SSet.{w + 1}} {j : C ⟶ D} {j' : C' ⟶ D'}
    (hj : IsIndCompletion.{w} j) (hj' : IsIndCompletion.{w} j') (hC : HasSmallFillers.{w} C)
    (S : Set (C _⦋0⦌)) [Small.{w} S] (hS : ∀ c, ∃ s ∈ S, C.VertexIso s c) (f : C ⟶ C') :
    ∃ F : D ⟶ D', IsFilteredExtension.{w} j (f ≫ j') F := by
  have : Quasicategory C := hj.fst
  obtain ⟨_, hD', hcol, -⟩ := hj'
  have : Quasicategory D' := hD'
  obtain ⟨A, _, φ, hφ⟩ := exists_small_model hC S hS
  exact hj.exists_isFilteredExtension hφ (fun K hK hfil p => hcol K hK p hfil) _

/-- **The extension of a right exact functor of essentially small stable infinity-categories to
their Ind-completions has a right adjoint, and this preserves small colimits.** -/
theorem IsIndCompletion.exists_cocontinuous_rightAdjoint {D D' : SSet.QCat.{w + 1}}
    {j : C ⟶ D.obj} {j' : C' ⟶ D'.obj} (hj : IsIndCompletion.{w} j)
    (hj' : IsIndCompletion.{w} j') (hst : SSet.IsStableCategory C)
    (hst' : SSet.IsStableCategory C') (hC : HasSmallFillers.{w} C)
    (hC' : HasSmallFillers.{w} C') (S : Set (C _⦋0⦌)) [Small.{w} S]
    (hS : ∀ c, ∃ s ∈ S, C.VertexIso s c) (S' : Set (C' _⦋0⦌)) [Small.{w} S']
    (hS' : ∀ c, ∃ s ∈ S', C'.VertexIso s c) {f : C ⟶ C'} (hf : SSet.IsRightExact f)
    {F : D ⟶ D'} (hF : IsFilteredExtension.{w} j (f ≫ j') F.hom) :
    (∃ G : D' ⟶ D, Nonempty (Adjunction F G)) ∧
      ∀ G : D' ⟶ D, ∀ _ : Adjunction F G, SSet.PreservesSmallColimits.{w} G.hom := by
  have : Quasicategory C := hj.fst
  obtain ⟨hD, hDc, hDs⟩ := hj.isStableCategory_of_hasSmallFillers hst hC S hS
  obtain ⟨hD', hD'c, hD's⟩ := hj'.isStableCategory_of_hasSmallFillers hst' hC' S' hS'
  exact ⟨hj.exists_adjunction_of_extension hj' (hasFiniteColimits_of_stable hst) hDc hD'c hDs
      hD's hf S hS hF,
    fun G adj => hj.preservesSmallColimits_adjoint_of_extension hj' hD hD' hDc hD'c hDs hD's S hS
      S' hS' hF adj⟩

end InfinityCat
