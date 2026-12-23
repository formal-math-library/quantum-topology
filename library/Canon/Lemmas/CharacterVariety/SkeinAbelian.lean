/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.CharRingTraces
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The skein algebra of a commutative group

For a commutative group `Γ` and a commutative ring `k` in which `2` is invertible, the skein
algebra `S(Γ; k)` is the symmetric part of the group algebra: the homomorphism
`S(Γ; k) → k[Γ]` that sends the class of `g` to `g + g⁻¹`, the trace homomorphism of the diagonal
representation `g ↦ diag(g, g⁻¹)`, is injective, and its image consists of the elements whose
coefficients are invariant under inversion.  Consequently the homomorphism from the skein
algebra to the universal character ring is injective, and over a field of characteristic zero
it is an isomorphism: this is the theorem of Przytycki and Sikora (Theorem 7.1) for commutative
groups, for instance for the groups of the annulus and of the torus.

## Main results

* `CharacterVariety.GroupSkeinAlgebra.span_range_of`: the classes span the skein algebra of any
  group as a module, if `2` is invertible.
* `CharacterVariety.GroupSkeinAlgebra.diagRep`: the diagonal representation of a commutative
  group over its group algebra.
* `CharacterVariety.GroupSkeinAlgebra.traceHom_diagRep_injective`: the skein algebra of a
  commutative group embeds in the group algebra.
* `CharacterVariety.GroupSkeinAlgebra.toCharRing_injective_of_comm`,
  `CharacterVariety.GroupSkeinAlgebra.equivCharRingOfComm`: the isomorphism with the universal
  character ring.
-/

namespace CharacterVariety

namespace GroupSkeinAlgebra

variable {k : Type*} [CommRing k] {Γ : Type*}

section Span

variable [Group Γ]

/-- The product of a class with an element of the span of the classes is in that span. -/
theorem of_mul_mem_span (g : Γ) {y : GroupSkeinAlgebra k Γ}
    (hy : y ∈ Submodule.span k (Set.range (of k : Γ → GroupSkeinAlgebra k Γ))) :
    of k g * y ∈ Submodule.span k (Set.range (of k : Γ → GroupSkeinAlgebra k Γ)) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨h, rfl⟩ := hy
    rw [of_mul_of]
    exact add_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hx

/-- If `2` is invertible, the classes of the elements of a group span its skein algebra as a
module: a product of two classes is the sum of two classes. -/
theorem span_range_of [Invertible (2 : k)] :
    Submodule.span k (Set.range (of k : Γ → GroupSkeinAlgebra k Γ)) = ⊤ := by
  rw [eq_top_iff, ← Algebra.top_toSubmodule, ← adjoin_range_of, Algebra.adjoin_eq_span,
    Submodule.span_le]
  intro x hx
  induction hx using Submonoid.closure_induction_left with
  | one =>
    have h : (1 : GroupSkeinAlgebra k Γ) = (⅟2 : k) • of k (1 : Γ) := by
      rw [of_one, Algebra.smul_def, ← map_ofNat (algebraMap k (GroupSkeinAlgebra k Γ)) 2,
        ← map_mul, invOf_mul_self, map_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  | mul_left x hx y _ hy =>
    obtain ⟨g, rfl⟩ := hx
    exact of_mul_mem_span g hy

end Span

section Comm

variable (k) (Γ) [CommGroup Γ]

/-- The diagonal representation of a commutative group over its group algebra: an element `g`
goes to the diagonal matrix with entries `g` and `g⁻¹`. -/
noncomputable def diagRep : Γ →* Matrix.SpecialLinearGroup (Fin 2) (MonoidAlgebra k Γ) where
  toFun g := ⟨!![MonoidAlgebra.of k Γ g, 0; 0, MonoidAlgebra.of k Γ g⁻¹], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← map_mul, mul_inv_cancel, map_one]⟩
  map_one' := by
    refine Subtype.ext ?_
    change !![MonoidAlgebra.of k Γ 1, 0; 0, MonoidAlgebra.of k Γ 1⁻¹] = 1
    rw [inv_one, map_one, Matrix.one_fin_two]
  map_mul' g h := by
    refine Subtype.ext ?_
    change !![MonoidAlgebra.of k Γ (g * h), 0; 0, MonoidAlgebra.of k Γ (g * h)⁻¹] =
      !![MonoidAlgebra.of k Γ g, 0; 0, MonoidAlgebra.of k Γ g⁻¹] *
        !![MonoidAlgebra.of k Γ h, 0; 0, MonoidAlgebra.of k Γ h⁻¹]
    rw [Matrix.mul_fin_two, mul_inv, map_mul, map_mul]
    simp only [mul_zero, zero_mul, add_zero, zero_add]

variable {k Γ}

/-- The trace of the diagonal representation at `g` is `g + g⁻¹`. -/
theorem trace_diagRep (g : Γ) :
    Matrix.trace (diagRep k Γ g).1 = MonoidAlgebra.of k Γ g + MonoidAlgebra.of k Γ g⁻¹ := by
  change Matrix.trace !![MonoidAlgebra.of k Γ g, 0; 0, MonoidAlgebra.of k Γ g⁻¹] = _
  rw [Matrix.trace_fin_two_of]

/-- The coefficients of the image of a combination of classes under the trace homomorphism of
the diagonal representation. -/
theorem coeff_traceHom_diagRep_linearCombination (f : Γ →₀ k) (h : Γ) :
    (traceHom (R := k) (diagRep k Γ) (Finsupp.linearCombination k (of k) f)).coeff h =
      f h + f h⁻¹ := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, Finsupp.add_apply,
      Finsupp.add_apply]
    ring
  | single g c =>
    classical
    rw [Finsupp.linearCombination_single, map_smul, traceHom_of, trace_diagRep,
      MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add, MonoidAlgebra.of_apply,
      MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
      Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul, mul_add, mul_ite, mul_ite,
      mul_one, mul_zero, inv_eq_iff_eq_inv]

/-- The combination of the classes with the coefficients of a function that is odd under
inversion vanishes, because the classes of `g` and `g⁻¹` agree. -/
theorem linearCombination_eq_zero_of_odd [Invertible (2 : k)] (f : Γ →₀ k)
    (hf : ∀ h, f h + f h⁻¹ = 0) : Finsupp.linearCombination k (of k) f = 0 := by
  have h₁ : Finsupp.mapDomain (fun g : Γ => g⁻¹) f = -f := by
    ext h
    have h₂ := Finsupp.mapDomain_apply inv_injective f h⁻¹
    rw [inv_inv] at h₂
    rw [h₂, Finsupp.neg_apply, eq_neg_iff_add_eq_zero, add_comm]
    exact hf h
  have h₃ : Finsupp.linearCombination k (of k) (Finsupp.mapDomain (fun g : Γ => g⁻¹) f) =
      Finsupp.linearCombination k (of k) f := by
    rw [Finsupp.linearCombination_mapDomain]
    have h₅ : (of k ∘ fun g : Γ => g⁻¹) = (of k : Γ → GroupSkeinAlgebra k Γ) :=
      funext fun g => of_inv g
    rw [h₅]
  rw [h₁, map_neg, neg_eq_iff_add_eq_zero, ← two_smul k] at h₃
  have h₄ := congrArg (fun x => (⅟2 : k) • x) h₃
  simpa [smul_smul] using h₄

/-- **The skein algebra of a commutative group embeds in the group algebra.**  If `2` is
invertible, the trace homomorphism of the diagonal representation, which sends the class of `g`
to `g + g⁻¹`, is injective. -/
theorem traceHom_diagRep_injective [Invertible (2 : k)] :
    Function.Injective (traceHom (R := k) (diagRep k Γ)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨f, rfl⟩ : ∃ f : Γ →₀ k, Finsupp.linearCombination k (of k) f = x := by
    have h := span_range_of (k := k) (Γ := Γ)
    rw [← Finsupp.range_linearCombination] at h
    exact LinearMap.range_eq_top.1 h x
  refine linearCombination_eq_zero_of_odd f fun h => ?_
  rw [← coeff_traceHom_diagRep_linearCombination, hx]
  rfl

variable (k Γ)

/-- For a commutative group and a ring of coefficients in which `2` is invertible, the
homomorphism from the skein algebra to the universal character ring is injective. -/
theorem toCharRing_injective_of_comm [Invertible (2 : k)] :
    Function.Injective (toCharRing k (Γ := Γ)) :=
  toCharRing_injective_of_traceHom_injective (diagRep k Γ) traceHom_diagRep_injective

end Comm

section Field

variable (k : Type*) [Field k] [CharZero k] (Γ : Type*) [CommGroup Γ]

/-- **The skein algebra of a commutative group is its universal character ring** (the theorem
of Przytycki and Sikora for commutative groups).  Over a field of characteristic zero, the
homomorphism that sends the class of `γ` to the trace of the universal matrix of `γ` is an
isomorphism of algebras. -/
noncomputable def equivCharRingOfComm : GroupSkeinAlgebra k Γ ≃ₐ[k] CharRing k Γ :=
  haveI : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  AlgEquiv.ofBijective (toCharRing k)
    ⟨toCharRing_injective_of_comm k Γ, toCharRing_surjective k Γ⟩

/-- The isomorphism of the skein algebra of a commutative group with its universal character
ring sends the class of `γ` to the trace of the universal matrix of `γ`. -/
theorem equivCharRingOfComm_of (γ : Γ) :
    equivCharRingOfComm k Γ (of k γ) = CharRing.tr k Γ γ :=
  toCharRing_of k γ

end Field

end GroupSkeinAlgebra

end CharacterVariety
