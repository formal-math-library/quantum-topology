/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.VectorialStack.TermwiseTensor
import Canon.Lemmas.ComplementaryLemmas.VectorialStack.TruncatedNerve
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves

/-!
# Complexes tensored with a constant simplicial module

The normalised chains of a constant simplicial module `M` are `M` in degree zero. So for a complex
`V` that begins in degree minus one the simplicial set of the part in degrees `≤ 0` of `V ⊗ M` is
the nerve of the action groupoid of `V⁻¹ ⊗ M → ker (V⁰ ⊗ M → V¹ ⊗ M)`.
-/

universe u v

open CategoryTheory Limits Simplicial Opposite HomologicalComplex AlgebraicTopology MonoidalCategory
open AlgebraicTopology.NormalizedMooreComplex (objX)
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas

section Constant

variable {k : Type u} [CommRing k] (M : SimplicialObject (ModuleCat.{u} k))

/-- The normalised chains of a simplicial module, in cohomological degrees. -/
abbrev chainsUp : CochainComplex (ModuleCat.{u} k) ℤ :=
  (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} k)).obj (Abelian.DoldKan.N.obj M)

/-- The normalised chains of degree zero are the points. -/
def chainsUpZeroIso : (chainsUp M).X 0 ≅ M _⦋0⦌ :=
  let e : ((⊤ : Subobject (M _⦋0⦌)) : ModuleCat.{u} k) ≅ M _⦋0⦌ := asIso (Subobject.arrow ⊤)
  (Abelian.DoldKan.N.obj M).extendXIso ComplexShape.embeddingDownNat (i := 0) rfl ≪≫ e

variable {M}

/-- The normalised chains of a simplicial module without structure maps vanish above degree
zero. -/
theorem isZero_normalizedMooreComplex (hM : ∀ n, IsIso (M.δ (n := n) 1)) (n : ℕ) :
    IsZero ((Abelian.DoldKan.N.obj M).X (n + 1)) := by
  have h : (objX M (n + 1)).arrow = 0 :=
    (cancel_mono (M.δ 1)).1 ((objX_arrow_δ_succ M n 0).trans zero_comp.symm)
  exact @IsZero.of_mono_eq_zero _ _ _ _ _ (objX M (n + 1)).arrow (Subobject.arrow_mono _) h

theorem isZero_chainsUp (hM : ∀ n, IsIso (M.δ (n := n) 1)) {j : ℤ} (hj : j ≠ 0) :
    IsZero ((chainsUp M).X j) := by
  by_cases h : ∃ n : ℕ, -(n : ℤ) = j
  · obtain ⟨n, rfl⟩ := h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by rintro rfl; simp at hj)
    exact (isZero_normalizedMooreComplex hM m).of_iso
      ((Abelian.DoldKan.N.obj M).extendXIso ComplexShape.embeddingDownNat (i := m + 1) rfl)
  · exact (Abelian.DoldKan.N.obj M).isZero_extend_X _ _ fun i hi => h ⟨i, hi⟩

end Constant

section Points

variable {k : Type u} [Field k] (V : CochainComplex (ModuleCat.{u} k) ℤ)
  {M : SimplicialObject (ModuleCat.{u} k)}

/-- The differential from degree minus one of a complex tensored with a module, with values in the
cycles of degree zero. -/
def tensorToKernel (N : ModuleCat.{u} k) :
    V.X (-1) ⊗[k] N →ₗ[k] LinearMap.ker (LinearMap.rTensor N (V.d 0 1).hom) :=
  toKernel (((tensorRight N).mapHomologicalComplex _).obj V)

/-- The complex tensored with normalised chains in degree zero only. -/
def tensorChainsIso (hM : ∀ n, IsIso (M.δ (n := n) 1)) :
    V ⊗ chainsUp M ≅ ((tensorRight (M _⦋0⦌)).mapHomologicalComplex _).obj V :=
  (termwiseTensorIso V fun _ => isZero_chainsUp hM).symm ≪≫
    (NatIso.mapHomologicalComplex ((tensoringRight _).mapIso (chainsUpZeroIso M)) _).app V

/-- **The simplicial set of a complex that begins in degree minus one, tensored with a constant
simplicial module**: the nerve of the action groupoid of the differential from degree minus one to
the cycles of degree zero. -/
def tensorNerveIso (hV : ∀ i < -1, IsZero (V.X i)) (hM : ∀ n, IsIso (M.δ (n := n) 1)) :
    (spaceOf k).obj (V ⊗ chainsUp M) ≅ nerve (ActionGroupoid (tensorToKernel V (M _⦋0⦌))) :=
  (spaceOf k).mapIso (tensorChainsIso V hM) ≪≫
    truncNerveIso _ fun i hi => (tensorRight (M _⦋0⦌)).map_isZero (hV i hi)

end Points

end ComplementaryLemmas
