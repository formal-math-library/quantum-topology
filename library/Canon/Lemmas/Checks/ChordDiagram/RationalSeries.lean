/-
Rational series of chord diagrams, by their coefficients in a basis and by extension of scalars.
-/
import Canon.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.BaseChange
import Canon.Lemmas.ChordDiagram.DegreeQuotient
import Canon.Lemmas.ChordDiagram.Rational
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Rational series of chord diagrams

The Kontsevich integral of a link is a series of chord diagrams with complex coefficients. It is
rational in the sense that its coefficients in an arbitrary basis consisting of chord diagrams are
rational numbers. For the integral of framed links the same is said without a basis: the space of
chord diagrams over the complex numbers is the extension of scalars of the space over the rational
numbers, and the terms of the series lie in the latter. Here `ChordDiagram.Completed.IsRational`
and `ChordDiagram.Space.Completed.IsRational` are shown to have these two meanings.

## Main results

* `Checks.RationalSeries.isRational_iff_repr`, `Checks.RationalSeries.exists_basis`: coefficients in
  a basis consisting of chord diagrams.
* `Checks.RationalSeries.space_isRational_iff_tmul`: series with coefficients in `ℚ`.
-/

open ChordDiagram
open scoped TensorProduct

namespace Checks.RationalSeries

variable {k : ℕ}

/-- The part of degree `d` of a combination of chord diagrams. -/
theorem exists_part (R : Type*) [CommRing R] (k d : ℕ) :
    ∃ π : ReducedSpace R k →ₗ[R] ReducedSpace R k, ∀ D : OnCircles k,
      π (ReducedSpace.of R D) = if D.order = d then ReducedSpace.of R D else 0 := by
  refine ReducedSpace.exists_linearMap_of_diagram R _
    (fun w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne => ?_) fun D hD => ?_
  · have hi₁ := (List.getElem?_eq_some_iff.1 ha₁).1
    have hi₂ := (List.getElem?_eq_some_iff.1 ha₂).1
    rw [order_mk_insertAt_eq hi₁.le h₁, order_mk_insertAt_eq hi₁ h₂, order_mk_insertAt_eq hi₂.le h₃,
      order_mk_insertAt_eq hi₂ h₄]
    split_ifs
    · exact ReducedSpace.of_sub_of_add_of_sub_of R w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
    · simp
  · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord R hD, ite_self]

/-- The terms of a series are homogeneous. -/
theorem part_term {R : Type*} [CommRing R] (x : Completed R k) {d : ℕ}
    {π : ReducedSpace R k →ₗ[R] ReducedSpace R k}
    (hπ : ∀ D : OnCircles k,
      π (ReducedSpace.of R D) = if D.order = d then ReducedSpace.of R D else 0) :
    π (x.term d) = x.term d := by
  refine LinearMap.eqOn_span (f := π) (g := LinearMap.id) ?_ (x d).2
  rintro _ ⟨D, hD, rfl⟩
  exact (hπ D).trans (if_pos hD)

/-- **Rational coefficients in a basis.** A series of chord diagrams is rational exactly when its
coefficients in a basis that consists of chord diagrams are rational numbers, whichever such basis
is taken. -/
theorem isRational_iff_repr {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*}
    (b : Module.Basis ι R (ReducedSpace R k)) (hb : ∀ i, ∃ D, b i = ReducedSpace.of R D)
    (x : Completed R k) :
    x.IsRational ↔ ∀ d i, b.repr (x.term d) i ∈ Set.range (algebraMap ℚ R) := by
  choose D hD using hb
  have hsum : ∀ d, x.term d = (b.repr (x.term d)).sum fun i r => r • ReducedSpace.of R (D i) := by
    intro d
    conv_lhs => rw [← b.linearCombination_repr (x.term d), Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun i _ => by rw [hD]
  constructor
  · intro hx d i
    obtain ⟨q, -, hq⟩ := hx d
    refine ReducedSpace.coeff_mem_range_of_linearIndependent R D ?_ q _ (hq.symm.trans (hsum d)) i
    simpa only [← hD] using b.linearIndependent
  · intro h
    refine Completed.isRational_iff.2 fun d => ?_
    obtain ⟨π, hπ⟩ := exists_part R k d
    have hx : x.term d = ∑ i ∈ (b.repr (x.term d)).support,
        b.repr (x.term d) i • π (ReducedSpace.of R (D i)) := by
      conv_lhs => rw [← part_term x hπ, hsum d, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul π _ _
    show x.term d ∈ _
    rw [hx]
    refine sum_mem fun i _ => ?_
    obtain ⟨q, hq⟩ := h d i
    rw [← hq, hπ]
    split_ifs with hi
    · exact ReducedSpace.smul_mem_ratDegree q (hi ▸ ReducedSpace.of_mem_ratDegree (D i))
    · rw [smul_zero]
      exact zero_mem _

/-- The space of unframed chord diagrams over a field has a basis consisting of chord diagrams. -/
theorem exists_basis (K : Type*) [Field K] (k : ℕ) :
    ∃ (ι : Type) (b : Module.Basis ι K (ReducedSpace K k)),
      ∀ i, ∃ D, b i = ReducedSpace.of K D := by
  obtain ⟨ι, D, -, hspan, hli⟩ := exists_linearIndependent' K (ReducedSpace.of K (k := k))
  refine ⟨ι, Module.Basis.mk hli ?_, fun i => ⟨D i, Module.Basis.mk_apply _ _ i⟩⟩
  rw [hspan]
  rintro x -
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction f using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem hf hg
  | single D r =>
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single]
    exact Submodule.smul_mem (Submodule.span K (Set.range (ReducedSpace.of K))) r
      (Submodule.subset_span ⟨D, rfl⟩)

/-- **Series with coefficients in the rational numbers.** The space of framed chord diagrams over a
ring `R` that contains the rational numbers is the extension of scalars of the space over the
rational numbers, and a series over `R` is rational exactly when it is a series over the rational
numbers. -/
theorem space_isRational_iff_tmul (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    ∃ e : R ⊗[ℚ] Space ℚ k ≃ₗ[R] Space R k,
      (∀ (r : R) (D : OnCircles k), e (r ⊗ₜ Space.of ℚ D) = r • Space.of R D) ∧
      ∀ x : Space.Completed R k, x.IsRational ↔
        ∃ y : Space.Completed ℚ k, ∀ d, x.term d = e (1 ⊗ₜ y.term d) := by
  obtain ⟨e, he⟩ := Space.exists_baseChange_linearEquiv ℚ R k
  have hq : ∀ (q : ℚ) (v : Space ℚ k), e (1 ⊗ₜ (q • v)) = algebraMap ℚ R q • e (1 ⊗ₜ v) :=
    fun q v => by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
  refine ⟨e, he, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · choose c hc hcx using hx
    refine ⟨fun d => ⟨(c d).sum fun D q => q • Space.of ℚ D, Submodule.sum_mem _ fun D hD =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hc d D hD, rfl⟩)⟩, fun d => ?_⟩
    refine (hcx d).trans ?_
    show _ = e (1 ⊗ₜ (c d).sum fun D q => q • Space.of ℚ D)
    rw [Finsupp.sum, Finsupp.sum, TensorProduct.tmul_sum, map_sum]
    exact Finset.sum_congr rfl fun D _ => by rw [hq, he, one_smul]
  · rintro ⟨y, hy⟩
    have key : ∀ d, ∀ v ∈ Space.degree ℚ k d, e (1 ⊗ₜ v) ∈ Space.ratDegree R k d := by
      intro d v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨D, hD, rfl⟩ := hv
        rw [he, one_smul]
        exact hD ▸ Space.of_mem_ratDegree D
      | zero =>
        rw [TensorProduct.tmul_zero, map_zero]
        exact zero_mem _
      | add v w _ _ hv hw =>
        rw [TensorProduct.tmul_add, map_add]
        exact add_mem hv hw
      | smul q v _ hv =>
        rw [hq]
        exact Space.smul_mem_ratDegree q hv
    refine Space.Completed.isRational_iff.2 fun d => ?_
    show x.term d ∈ _
    rw [hy]
    exact key d _ (y d).2

end Checks.RationalSeries
