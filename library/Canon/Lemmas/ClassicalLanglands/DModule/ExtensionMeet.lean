/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.Holonomic
import Canon.Lemmas.ClassicalLanglands.LocalFrame.ModuleLocalization
import Canon.Lemmas.ClassicalLanglands.DModule.OpenRestriction
import Mathlib.Topology.Irreducible

/-!
# Modules living on an irreducible subset

Let `B` be a module whose sections on an open inside `W` are non-zero when it is an affine
neighbourhood of a point of `Z` and zero when it is an affine open missing `Z`, as for `j_* L`
with `L` a non-zero connection on `Z`. If `Z` is irreducible, two affine opens in `W` on which
`B` is non-zero share one, and `B` is non-zero on `W` when `Z` meets it.

## Main results

* `ClassicalLanglands.exists_nontrivial_le_inf_of_isPreirreducible`
* `ClassicalLanglands.not_isZero_over_of_nontrivial`
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry TopologicalSpace

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf X)} {W : X.left.Opens}

/-- Two affine opens in `W` on which a module living on an irreducible subset is non-zero share
an affine open on which it is non-zero. -/
theorem exists_nontrivial_le_inf_of_isPreirreducible {Z : Set X.left} (hZ : IsPreirreducible Z)
    (hzero : ∀ U : X.left.Opens, IsAffineOpen U → U ≤ W → Disjoint (U : Set X.left) Z →
      Subsingleton (sectionsModule X B U))
    (hnon : ∀ U : X.left.Opens, IsAffineOpen U → U ≤ W → ((U : Set X.left) ∩ Z).Nonempty →
      Nontrivial (sectionsModule X B U))
    {U₁ U₂ : X.left.Opens} (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) (h₁W : U₁ ≤ W)
    (h₂W : U₂ ≤ W) (h₁ : Nontrivial (sectionsModule X B U₁))
    (h₂ : Nontrivial (sectionsModule X B U₂)) :
    ∃ V ≤ U₁ ⊓ U₂, Nontrivial (sectionsModule X B V) := by
  have hmeet : ∀ {U : X.left.Opens}, IsAffineOpen U → U ≤ W →
      Nontrivial (sectionsModule X B U) → (Z ∩ (U : Set X.left)).Nonempty := fun {U} hU hUW h => by
    by_contra hne
    exact not_subsingleton_iff_nontrivial.2 h (hzero U hU hUW (Set.disjoint_iff_inter_eq_empty.2
      ((Set.inter_comm _ _).trans (Set.not_nonempty_iff_eq_empty.1 hne))))
  obtain ⟨x, hxZ, hx⟩ := hZ _ _ U₁.isOpen U₂.isOpen (hmeet hU₁ h₁W h₁) (hmeet hU₂ h₂W h₂)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ ((U₁ ⊓ U₂ : X.left.Opens) :
      Set X.left) from hx) (U₁ ⊓ U₂).isOpen
  exact ⟨V, hVU, hnon V hV ((SetLike.coe_subset_coe.1 hVU).trans (inf_le_left.trans h₁W))
    ⟨x, hxV, hxZ⟩⟩

/-- A module with a non-zero section inside `W` is not zero on `W`. -/
theorem not_isZero_over_of_nontrivial {V : X.left.Opens} (hV : V ≤ W)
    (h : Nontrivial (sectionsModule X B V)) : ¬ IsZero (B.over W) := fun h0 =>
  not_subsingleton_iff_nontrivial.2 h ((SheafOfModules.isZero_over_iff B).1 h0 V hV)

end ClassicalLanglands
