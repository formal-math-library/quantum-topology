/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Labels
import Canon.Lemmas.TensorCat.GCentre.Induction

/-!
# Colours split into the colours of slits

A colour of degree `a` in the `G`-centre splits into colours of slits: objects induced from
`lo ⊗ hiᘁ` for pairs of labels of the degrees `1` and `a⁻¹`, in which it splits.

## Main definitions

* `FurtherProofs.HQFTComparison.ColourSplit`: such splittings.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open TensorCat.Grading.GCentre HQFT.StateSum CenterInduction

universe w w' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

/-- A splitting of a colour of degree `a` into colours of slits. -/
structure ColourSplit (a : G) (A : γ.GCentre) where
  /-- The pairs of labels. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The upper labels. -/
  hi : ι → R.Label
  /-- The lower labels. -/
  lo : ι → R.Label
  deg_hi : ∀ l, (hi l).1 = a⁻¹
  deg_lo : ∀ l, (lo l).1 = 1
  /-- The maps to the colours of slits. -/
  p : ∀ l, A ⟶ induced (R.isRepresentative 1) (R.obj (lo l) ⊗ ((R.obj (hi l))ᘁ : C))
  /-- The maps back. -/
  q : ∀ l, induced (R.isRepresentative 1) (R.obj (lo l) ⊗ ((R.obj (hi l))ᘁ : C)) ⟶ A
  sum_p_q : ∑ l, p l ≫ q l = 𝟙 A
  p_q_p : ∀ l, p l ≫ q l ≫ p l = p l
  q_p_q : ∀ l, q l ≫ p l ≫ q l = q l

instance {a : G} {A : γ.GCentre} (D : ColourSplit R a A) : Fintype D.ι :=
  D.fintype

end FurtherProofs.HQFTComparison

end
