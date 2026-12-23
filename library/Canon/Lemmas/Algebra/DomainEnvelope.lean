/-
Algebras whose tensor products are finitely generated domains of polynomial growth.
-/
import Canon.Lemmas.Algebra.LeadingLiftTensor
import Canon.Lemmas.Algebra.TwistedBasisTensor
import Canon.RingTheory.OreDomain
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.TensorProduct.Opposite
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finitely generated domains of polynomial growth that are stable under tensor products

A tensor product of domains need not be a domain.  This file gives a property of an algebra `A`
over a domain `R` with a field `K ⊇ R` which is stable under tensor products and implies that `A`
is a finitely generated domain of polynomial growth, hence a two-sided Ore domain.

* `Algebra.HasDomainEnvelope K A`: the `K`-algebra `A` embeds in a tensor product, of polynomial
  growth, of an algebra with leading terms of lifts and an algebra with a twisted basis.
* `Algebra.HasWeightedGrowth R A`: `A` is spanned by elements with a weight, subadditive on
  products, with polynomially many of each bounded weight.
* `Algebra.IsOreFactor R K A`: `A` is flat and finitely generated, and `K ⊗[R] A` has a domain
  envelope.

`Algebra.IsOreFactor.base`, `tensor`, `retract`, `op` and `of_algEquiv` are the closure
properties, `isDomain`, `injective_algebraMap` and `rightOreCondition` the consequences: the
last takes common multiples in `K ⊗[R] A` to common multiples in `A`.
-/

open Submodule
open scoped TensorProduct

universe u v

noncomputable section

namespace Algebra

/-- The algebra `A` is spanned by a family with a weight, subadditive on products, which has
polynomially many members of each bounded weight. This is a form of polynomial growth that passes
to tensor products and to images. -/
def HasWeightedGrowth (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A] : Prop :=
  ∃ (ι : Type) (b : ι → A) (w : ι → ℕ) (C d : ℕ),
    span R (Set.range b) = ⊤ ∧
    (∀ i j, b i * b j ∈ span R (b '' {k | w k ≤ w i + w j})) ∧
    ∀ n, ∃ s : Finset ι, s.card ≤ C * (n + 1) ^ d ∧ ∀ i, w i ≤ n → i ∈ s

/-- The `K`-algebra `A` embeds in `Y ⊗ T` for an algebra `Y` with leading terms of lifts and an
algebra `T` with a twisted basis on a group with unique sums: so it has no zero divisors, and nor
has its tensor product with another algebra of this kind.  Besides, `Y ⊗ T` is of polynomial
growth, so that `A` satisfies the Ore conditions. -/
def HasDomainEnvelope (K : Type u) [Field K] (A : Type v) [Ring A] [Algebra K A] : Prop :=
  ∃ (T Y : Type u) (_ : Ring T) (_ : Algebra K T) (_ : Ring Y) (_ : Algebra K Y) (Λ : Type)
    (_ : AddCommGroup Λ) (_ : UniqueSums Λ) (b : Module.Basis Λ K T) (c : Λ → Λ → K),
    (∀ u v, b u * b v = c u v • b (u + v)) ∧ (∀ u v, c u v ≠ 0) ∧
      Nonempty (Skein.GradedDomain.LeadingLift K Y) ∧ HasWeightedGrowth K (Y ⊗[K] T) ∧
      ∃ f : A →ₐ[K] Y ⊗[K] T, Function.Injective f

/-- The algebra `A` over `R` is flat and finitely generated, and over the field `K` it has a
domain envelope. -/
structure IsOreFactor (R K : Type u) [CommRing R] [Field K] [Algebra R K] (A : Type v) [Ring A]
    [Algebra R A] : Prop where
  flat : Module.Flat R A
  finiteType : FiniteType R A
  envelope : HasDomainEnvelope K (K ⊗[R] A)

namespace HasWeightedGrowth

variable {R : Type u} [CommRing R] {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- Polynomial growth passes to surjective images. -/
theorem of_surjective (h : HasWeightedGrowth R A) (f : A →ₐ[R] B) (hf : Function.Surjective f) :
    HasWeightedGrowth R B := by
  obtain ⟨ι, b, w, C, d, hspan, hmul, hfin⟩ := h
  refine ⟨ι, f ∘ b, w, C, d, ?_, fun i j => ?_, hfin⟩
  · rw [Set.range_comp]
    refine (Submodule.map_span f.toLinearMap _).symm.trans ?_
    rw [hspan, Submodule.map_top, LinearMap.range_eq_top]
    exact hf
  · rw [Set.image_comp, Function.comp_apply, Function.comp_apply, ← map_mul]
    exact Submodule.map_span f.toLinearMap _ ▸ Submodule.mem_map_of_mem (hmul i j)

/-- Polynomial growth passes to tensor products: the weights add. -/
theorem tensor (hA : HasWeightedGrowth R A) (hB : HasWeightedGrowth R B) :
    HasWeightedGrowth R (A ⊗[R] B) := by
  classical
  obtain ⟨ι, b, w, C, d, hspan, hmul, hfin⟩ := hA
  obtain ⟨ι', b', w', C', d', hspan', hmul', hfin'⟩ := hB
  refine ⟨ι × ι', fun p => b p.1 ⊗ₜ b' p.2, fun p => w p.1 + w' p.2, C * C', d + d', ?_,
    fun i j => ?_, fun n => ?_⟩
  · refine top_le_iff.1 ((TensorProduct.span_tmul_eq_top R A B).ge.trans (span_le.2 ?_))
    rintro _ ⟨x, y, rfl⟩
    rw [← Set.image_univ] at hspan hspan' ⊢
    exact Skein.GradedDomain.LeadingLift.tmul_mem_span (R := R) (hspan.ge (Submodule.mem_top (x := x)))
      (hspan'.ge (Submodule.mem_top (x := y))) fun _ _ _ _ => Set.mem_univ _
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact Skein.GradedDomain.LeadingLift.tmul_mem_span (hmul _ _) (hmul' _ _)
      fun k (hk : w k ≤ _) k' (hk' : w' k' ≤ _) =>
        show w k + w' k' ≤ w i.1 + w' i.2 + (w j.1 + w' j.2) by omega
  · obtain ⟨s, hs, hmem⟩ := hfin n
    obtain ⟨s', hs', hmem'⟩ := hfin' n
    refine ⟨s ×ˢ s', ?_, fun i hi => Finset.mem_product.2
      ⟨hmem _ (Nat.le_of_add_right_le hi), hmem' _ (Nat.le_of_add_left_le hi)⟩⟩
    rw [Finset.card_product, pow_add, mul_mul_mul_comm]
    exact Nat.mul_le_mul hs hs'

/-- The ring of coefficients is of polynomial growth. -/
theorem base : HasWeightedGrowth R R :=
  ⟨Unit, fun _ => 1, fun _ => 0, 1, 0,
    top_le_iff.1 fun x _ => by
      simp,
    fun _ _ => subset_span ⟨(), Nat.zero_le _, (one_mul _).symm⟩,
    fun _ => ⟨{()}, by simp, fun _ _ => by simp⟩⟩

/-- Polynomial growth passes to the opposite algebra. -/
theorem op (h : HasWeightedGrowth R A) : HasWeightedGrowth R Aᵐᵒᵖ := by
  obtain ⟨ι, b, w, C, d, hspan, hmul, hfin⟩ := h
  refine ⟨ι, fun i => MulOpposite.op (b i), w, C, d, ?_, fun i j => ?_, hfin⟩
  · have h := congrArg (Submodule.map (MulOpposite.opLinearEquiv R (M := A)).toLinearMap) hspan
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
      LinearEquiv.range] at h
    exact h
  · have h := mem_map_of_mem (f := (MulOpposite.opLinearEquiv R (M := A)).toLinearMap) (hmul j i)
    rw [map_span, ← Set.image_comp, add_comm] at h
    exact h

/-- In an algebra of polynomial growth the words of some length `n` in two elements lie in the
span of fewer than `2 ^ n` elements. -/
theorem exists_span_pow_le (h : HasWeightedGrowth R A) (x y : A) :
    ∃ (n : ℕ) (S : Finset A), S.card < 2 ^ n ∧
      span R ({x, y} : Set A) ^ n ≤ span R (S : Set A) := by
  classical
  obtain ⟨ι, b, w, C, d, hspan, hmul, hfin⟩ := h
  -- the span of the members of weight at most `n`
  let V : ℕ → Submodule R A := fun n => span R (b '' {i | w i ≤ n})
  have hVmono : Monotone V := fun m n hmn => span_mono (Set.image_mono fun i hi => le_trans hi hmn)
  have hVmul : ∀ m n, V m * V n ≤ V (m + n) := fun m n => by
    rw [span_mul_span, span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    exact span_mono (Set.image_mono fun l hl => le_trans hl (Nat.add_le_add hi hj)) (hmul i j)
  have hmem : ∀ z, ∃ m, z ∈ V m := fun z => by
    obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hspan.ge (Submodule.mem_top (x := z)))
    exact ⟨f.support.sup w, sum_mem fun i hi => smul_mem _ _ (subset_span
      ⟨i, show w i ≤ f.support.sup w from Finset.le_sup hi, rfl⟩)⟩
  obtain ⟨mx, hx⟩ := hmem x
  obtain ⟨my, hy⟩ := hmem y
  have hxy : span R ({x, y} : Set A) ≤ V (mx + my) :=
    span_le.2 (Set.pair_subset (hVmono (Nat.le_add_right _ _) hx)
      (hVmono (Nat.le_add_left _ _) hy))
  have hpow : ∀ n, span R ({x, y} : Set A) ^ (n + 1) ≤ V ((n + 1) * (mx + my)) := fun n => by
    induction n with
    | zero => simpa using hxy
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (mul_le_mul' ih hxy).trans (hVmul _ _)
  -- exponentials beat polynomials
  have hlim : ∀ K : ℕ, ∃ n, K * (n + 1) ^ d < 2 ^ n := fun K => by
    obtain ⟨n, hn⟩ := ((((tendsto_pow_const_div_const_pow_of_one_lt d (r := (2 : ℝ))
      one_lt_two).comp (Filter.tendsto_add_atTop_nat 1)).const_mul (2 * (K : ℝ))).eventually_lt_const
      (show 2 * (K : ℝ) * 0 < 1 by simp)).exists
    refine ⟨n, ?_⟩
    have h2 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    rw [Function.comp_apply, mul_div_assoc', div_lt_one h2, pow_succ' (2 : ℝ), mul_assoc,
      mul_lt_mul_iff_of_pos_left two_pos] at hn
    exact_mod_cast hn
  obtain ⟨n, hn⟩ := hlim (C * (mx + my + 1) ^ d * 2 ^ d)
  obtain ⟨s, hs, hall⟩ := hfin ((n + 1) * (mx + my))
  refine ⟨n + 1, s.image b, ?_, (hpow n).trans (span_mono ?_)⟩
  · refine lt_of_le_of_lt (Finset.card_image_le.trans (hs.trans ?_))
      (hn.trans (Nat.pow_lt_pow_right one_lt_two n.lt_succ_self))
    rw [mul_assoc C, mul_assoc C, ← mul_pow, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
  · rw [Finset.coe_image]
    exact Set.image_mono fun i hi => Finset.mem_coe.2 (hall i hi)

/-- An algebra with a twisted basis on a subgroup of a finite power of `ℤ` is of polynomial
growth: its weight is the sum of the absolute values of the coordinates. -/
theorem of_twistedBasis {T : Type*} [Ring T] [Algebra R T] {Λ : Type} [AddCommGroup Λ]
    (b : Module.Basis Λ R T) (c : Λ → Λ → R) (hc : ∀ u v, b u * b v = c u v • b (u + v))
    {ι : Type*} [Fintype ι] (f : Λ →+ ι → ℤ) (hf : Function.Injective f) :
    HasWeightedGrowth R T := by
  classical
  refine ⟨Λ, b, fun v => ∑ i, (f v i).natAbs, 2 ^ Fintype.card ι, Fintype.card ι, b.span_eq,
    fun u v => ?_, fun n => ?_⟩
  · rw [hc]
    refine smul_mem _ _ (subset_span ⟨u + v, ?_, rfl⟩)
    change ∑ i, (f (u + v) i).natAbs ≤ ∑ i, (f u i).natAbs + ∑ i, (f v i).natAbs
    rw [← Finset.sum_add_distrib, map_add]
    exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _
  · let box := Fintype.piFinset fun _ : ι => Finset.Icc (-(n : ℤ)) n
    refine ⟨box.preimage f hf.injOn, ?_, fun v hv => Finset.mem_preimage.2
      (Fintype.mem_piFinset.2 fun i => ?_)⟩
    · refine (Finset.card_le_card_of_injOn f (fun v hv => Finset.mem_preimage.1 hv)
        hf.injOn).trans ?_
      simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    · have h := (Finset.single_le_sum (fun j _ => Nat.zero_le (f v j).natAbs)
        (Finset.mem_univ i)).trans hv
      rw [Finset.mem_Icc]
      omega

end HasWeightedGrowth

namespace HasDomainEnvelope

variable {K : Type u} [Field K] {A B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B]

/-- An algebra with a domain envelope has no zero divisors. -/
theorem noZeroDivisors (h : HasDomainEnvelope K A) : NoZeroDivisors A := by
  obtain ⟨T, Y, _, _, _, _, Λ, _, _, b, c, hc, hc0, ⟨X⟩, hgr, f, hf⟩ := h
  have := X.noZeroDivisors
  have := TwistedBasis.noZeroDivisors_tensorProduct (C := Y) b c hc hc0
  exact hf.noZeroDivisors f (map_zero f) (map_mul f)

/-- An algebra with a domain envelope is nontrivial. -/
theorem nontrivial (h : HasDomainEnvelope K A) : Nontrivial A := by
  obtain ⟨T, Y, _, _, _, _, Λ, _, _, b, c, hc, hc0, ⟨X⟩, hgr, f, hf⟩ := h
  have : Nontrivial (Y ⊗[K] T) :=
    ⟨⟨(X.b.tensorProduct b) (X.cls X.pivot, 0), 0, (X.b.tensorProduct b).ne_zero _⟩⟩
  exact f.toRingHom.domain_nontrivial

/-- A subalgebra of an algebra with a domain envelope has one. -/
theorem of_injective (h : HasDomainEnvelope K B) (f : A →ₐ[K] B) (hf : Function.Injective f) :
    HasDomainEnvelope K A := by
  obtain ⟨T, Y, _, _, _, _, Λ, _, _, b, c, hc, hc0, hX, hgr, g, hg⟩ := h
  exact ⟨T, Y, inferInstance, inferInstance, inferInstance, inferInstance, Λ, inferInstance,
    inferInstance, b, c, hc, hc0, hX, hgr, g.comp f, hg.comp hf⟩

/-- A subalgebra of a twisted polynomial algebra of polynomial growth has a domain envelope. -/
theorem of_twistedBasis {T : Type u} [Ring T] [Algebra K T] {Λ : Type} [AddCommGroup Λ]
    [UniqueSums Λ] (b : Module.Basis Λ K T) (c : Λ → Λ → K)
    (hc : ∀ u v, b u * b v = c u v • b (u + v)) (hc0 : ∀ u v, c u v ≠ 0)
    (hT : HasWeightedGrowth K T) (f : A →ₐ[K] T) (hf : Function.Injective f) :
    HasDomainEnvelope K A :=
  ⟨T, K, inferInstance, inferInstance, inferInstance, inferInstance, Λ, inferInstance,
    inferInstance, b, c, hc, hc0, ⟨Skein.GradedDomain.LeadingLift.base K⟩,
    hT.of_surjective (Algebra.TensorProduct.lid K T).symm.toAlgHom
      (Algebra.TensorProduct.lid K T).symm.surjective,
    (Algebra.TensorProduct.lid K T).symm.toAlgHom.comp f,
    (Algebra.TensorProduct.lid K T).symm.injective.comp hf⟩

/-- An algebra with leading lifts and polynomial growth has a domain envelope. -/
theorem of_leadingLift {Y : Type u} [Ring Y] [Algebra K Y]
    (X : Skein.GradedDomain.LeadingLift K Y) (hY : HasWeightedGrowth K Y) :
    HasDomainEnvelope K Y :=
  ⟨K, Y, inferInstance, inferInstance, inferInstance, inferInstance, Fin 0 → ℤ, inferInstance,
    inferInstance, Module.Basis.singleton (Fin 0 → ℤ) K, fun _ _ => 1,
    fun _ _ => by simp, fun _ _ => one_ne_zero, ⟨X⟩,
    hY.of_surjective (Algebra.TensorProduct.rid K K Y).symm.toAlgHom
      (Algebra.TensorProduct.rid K K Y).symm.surjective,
    (Algebra.TensorProduct.rid K K Y).symm.toAlgHom,
    (Algebra.TensorProduct.rid K K Y).symm.injective⟩

/-- Domain envelopes pass to tensor products. -/
theorem tensor (hA : HasDomainEnvelope K A) (hB : HasDomainEnvelope K B) :
    HasDomainEnvelope K (A ⊗[K] B) := by
  obtain ⟨T, Y, _, _, _, _, Λ, _, _, b, c, hc, hc0, ⟨X⟩, hgr, f, hf⟩ := hA
  obtain ⟨T', Y', _, _, _, _, Λ', _, _, b', c', hc', hc0', ⟨X'⟩, hgr', g, hg⟩ := hB
  refine ⟨T ⊗[K] T', Y ⊗[K] Y', inferInstance, inferInstance, inferInstance, inferInstance,
    Λ × Λ', inferInstance, inferInstance, b.tensorProduct b',
    fun u v => c u.1 v.1 * c' u.2 v.2, TwistedBasis.tensorProduct_mul b c hc b' c' hc',
    fun u v => mul_ne_zero (hc0 _ _) (hc0' _ _), ⟨X.tensor X'⟩,
    (hgr.tensor hgr').of_surjective
      (Algebra.TensorProduct.tensorTensorTensorComm K K K K Y T Y' T').toAlgHom
      (Algebra.TensorProduct.tensorTensorTensorComm K K K K Y T Y' T').surjective,
    (Algebra.TensorProduct.tensorTensorTensorComm K K K K Y T Y' T').toAlgHom.comp
      (Algebra.TensorProduct.map f g),
    (Algebra.TensorProduct.tensorTensorTensorComm K K K K Y T Y' T').injective.comp ?_⟩
  exact TensorProduct.map_injective_of_flat_flat f.toLinearMap g.toLinearMap hf hg

/-- Domain envelopes pass to opposite algebras. -/
theorem op (h : HasDomainEnvelope K A) : HasDomainEnvelope K Aᵐᵒᵖ := by
  obtain ⟨T, Y, _, _, _, _, Λ, _, _, b, c, hc, hc0, ⟨X⟩, hgr, f, hf⟩ := h
  refine ⟨Tᵐᵒᵖ, Yᵐᵒᵖ, inferInstance, inferInstance, inferInstance, inferInstance, Λ,
    inferInstance, inferInstance, b.map (MulOpposite.opLinearEquiv K), fun u v => c v u,
    fun u v => ?_, fun u v => hc0 _ _, ⟨X.op⟩,
    hgr.op.of_surjective (Algebra.TensorProduct.opAlgEquiv K K Y T).symm.toAlgHom
      (Algebra.TensorProduct.opAlgEquiv K K Y T).symm.surjective,
    (Algebra.TensorProduct.opAlgEquiv K K Y T).symm.toAlgHom.comp (AlgHom.op f),
    (Algebra.TensorProduct.opAlgEquiv K K Y T).symm.injective.comp
      (MulOpposite.op_injective.comp (hf.comp MulOpposite.unop_injective))⟩
  simp [← MulOpposite.op_mul, hc, add_comm v u]

end HasDomainEnvelope

/-- The tensor product of two finitely generated algebras is finitely generated. -/
theorem FiniteType.tmul {R : Type u} [CommRing R] {A B : Type*} [Ring A] [Algebra R A] [Ring B]
    [Algebra R B] (hA : FiniteType R A) (hB : FiniteType R B) : FiniteType R (A ⊗[R] B) := by
  classical
  obtain ⟨s, hs⟩ := hA.1
  obtain ⟨t, ht⟩ := hB.1
  refine ⟨⟨s.image (fun a => a ⊗ₜ[R] (1 : B)) ∪ t.image (fun b => (1 : A) ⊗ₜ[R] b),
    Algebra.eq_top_iff.2 fun x => ?_⟩⟩
  set S := Algebra.adjoin R
    (↑(s.image (fun a => a ⊗ₜ[R] (1 : B)) ∪ t.image (fun b => (1 : A) ⊗ₜ[R] b)) : Set (A ⊗[R] B))
  induction x using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | tmul a b =>
    have ha : (⊤ : Subalgebra R A) ≤ S.comap (Algebra.TensorProduct.includeLeft (R := R)) :=
      hs.ge.trans (Algebra.adjoin_le fun a ha => Algebra.subset_adjoin
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)))
    have hb : (⊤ : Subalgebra R B) ≤ S.comap Algebra.TensorProduct.includeRight :=
      ht.ge.trans (Algebra.adjoin_le fun b hb => Algebra.subset_adjoin
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)))
    simpa using S.mul_mem (ha (x := a) trivial) (hb (x := b) trivial)

namespace IsOreFactor

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] {A B : Type*} [Ring A] [Algebra R A]
  [Ring B] [Algebra R B]

variable (R K A B) in
/-- Change of coefficients commutes with the tensor product, as algebras. -/
def tensorEquiv : K ⊗[R] (A ⊗[R] B) ≃ₐ[K] (K ⊗[R] A) ⊗[K] (K ⊗[R] B) :=
  AlgEquiv.ofLinearEquiv (TensorProduct.AlgebraTensorModule.distribBaseChange R K A B) rfl
    (LinearMap.map_mul_iff _ |>.mpr <| by ext; simp)

variable (R K A) in
/-- Change of coefficients commutes with passing to the opposite algebra. -/
def opEquiv : K ⊗[R] Aᵐᵒᵖ ≃ₐ[K] (K ⊗[R] A)ᵐᵒᵖ :=
  (Algebra.TensorProduct.congr (AlgEquiv.toOpposite K K) AlgEquiv.refl).trans
    (Algebra.TensorProduct.opAlgEquiv R K K A)

/-- The ring of coefficients is an Ore factor. -/
theorem base : IsOreFactor R K R where
  flat := inferInstance
  finiteType := inferInstance
  envelope := (HasDomainEnvelope.of_leadingLift (Skein.GradedDomain.LeadingLift.base K)
    HasWeightedGrowth.base).of_injective
    (Algebra.TensorProduct.rid R K K).toAlgHom (Algebra.TensorProduct.rid R K K).injective

/-- A retract of an Ore factor is an Ore factor. -/
theorem retract (h : IsOreFactor R K A) (i : B →ₐ[R] A) (r : A →ₐ[R] B)
    (hri : r.comp i = AlgHom.id R B) : IsOreFactor R K B where
  flat := have := h.flat
    Module.Flat.of_retract i.toLinearMap r.toLinearMap
      (LinearMap.ext fun x => DFunLike.congr_fun hri x)
  finiteType := have := h.finiteType
    FiniteType.of_surjective r fun x => ⟨i x, DFunLike.congr_fun hri x⟩
  envelope := h.envelope.of_injective (Algebra.TensorProduct.map (AlgHom.id K K) i)
    (Function.LeftInverse.injective (g := Algebra.TensorProduct.map (AlgHom.id K K) r) fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul k b => simp [show r (i b) = b from DFunLike.congr_fun hri b])

/-- An algebra isomorphic to an Ore factor is one. -/
theorem of_algEquiv (h : IsOreFactor R K A) (e : A ≃ₐ[R] B) : IsOreFactor R K B :=
  h.retract e.symm.toAlgHom e.toAlgHom (AlgHom.ext fun x => e.apply_symm_apply x)

/-- The tensor product of two Ore factors is an Ore factor. -/
theorem tensor (hA : IsOreFactor R K A) (hB : IsOreFactor R K B) :
    IsOreFactor R K (A ⊗[R] B) where
  flat := have := hA.flat; have := hB.flat; inferInstance
  finiteType := hA.finiteType.tmul hB.finiteType
  envelope := (hA.envelope.tensor hB.envelope).of_injective (tensorEquiv R K A B).toAlgHom
    (tensorEquiv R K A B).injective

/-- The opposite of an Ore factor is an Ore factor. -/
theorem op (h : IsOreFactor R K A) : IsOreFactor R K Aᵐᵒᵖ where
  flat := have := h.flat; Module.Flat.of_linearEquiv (MulOpposite.opLinearEquiv R).symm
  finiteType := by
    classical
    obtain ⟨s, hs⟩ := h.finiteType.1
    refine ⟨⟨s.image MulOpposite.op, Algebra.eq_top_iff.2 fun x => ?_⟩⟩
    have key : ∀ a ∈ Algebra.adjoin R (s : Set A), MulOpposite.op a ∈
        Algebra.adjoin R (↑(s.image MulOpposite.op) : Set Aᵐᵒᵖ) := fun a ha => by
      induction ha using Algebra.adjoin_induction with
      | mem a ha => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ ha)
      | algebraMap r => exact Subalgebra.algebraMap_mem _ r
      | add a b _ _ ha hb => exact add_mem ha hb
      | mul a b _ _ ha hb => exact mul_mem hb ha
    exact key x.unop (hs.ge trivial)
  envelope := h.envelope.op.of_injective (opEquiv R K A).toAlgHom (opEquiv R K A).injective

variable (hRK : Function.Injective (algebraMap R K))

include hRK

/-- An Ore factor over a field containing the coefficients is a domain. -/
theorem isDomain (h : IsOreFactor R K A) : IsDomain A := by
  have := h.flat
  have := h.envelope.noZeroDivisors
  have := h.envelope.nontrivial
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A) :=
    Algebra.TensorProduct.includeRight_injective hRK
  have := hinj.noZeroDivisors _ (map_zero _) (map_mul _)
  have := (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A).toRingHom.domain_nontrivial
  exact NoZeroDivisors.to_isDomain A

/-- The coefficients embed in an Ore factor over a field containing them. -/
theorem injective_algebraMap (h : IsOreFactor R K A) : Function.Injective (algebraMap R A) := by
  have := h.envelope.nontrivial
  intro r s hrs
  refine hRK ((algebraMap K (K ⊗[R] A)).injective ?_)
  have e := congrArg (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A) hrs
  rwa [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply R K (K ⊗[R] A),
    IsScalarTower.algebraMap_apply R K (K ⊗[R] A)] at e

/-- Common right multiples in `K ⊗[R] A` give common right multiples in `A`. -/
theorem rightOreCondition [IsDomain R] (h : IsOreFactor R K A)
    (hK : RightOreCondition (K ⊗[R] A)) : RightOreCondition A := by
  classical
  have := h.flat
  have := h.isDomain hRK
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 hRK
  let := FractionRing.liftAlgebra R K
  have := FractionRing.isScalarTower_liftAlgebra R K
  let Q := FractionRing R
  -- the coordinates of `K ⊗ A` in a basis of `K` over the field of fractions
  let B := Module.Free.chooseBasis Q K
  let φ := (TensorProduct.AlgebraTensorModule.cancelBaseChange R Q Q K A).symm.trans
    (TensorProduct.equivFinsuppOfBasisLeft B)
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A) :=
    Algebra.TensorProduct.includeRight_injective hRK
  have hinjQ : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[R] Q ⊗[R] A) :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R Q)
  have hmul : ∀ (a : A) (x : K ⊗[R] A) i, φ (1 ⊗ₜ[R] a * x) i = 1 ⊗ₜ[R] a * φ x i := by
    intro a x i
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [mul_add, hx, hy]
    | tmul k z =>
      simp [φ, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul, Finsupp.mapRange_apply,
        TensorProduct.smul_tmul']
  -- every element of `Q ⊗ A` has a denominator
  have hden : ∀ x : Q ⊗[R] A, ∃ r : R, r ≠ 0 ∧ ∃ z : A, r • x = 1 ⊗ₜ[R] z := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
    | tmul q z =>
      obtain ⟨⟨r, s⟩, hq⟩ := IsLocalization.surj (nonZeroDivisors R) q
      refine ⟨s, nonZeroDivisors.ne_zero s.2, r • z, ?_⟩
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
        Algebra.smul_def, mul_one, mul_comm, hq]
    | add x y hx hy =>
      obtain ⟨r, hr, z, hz⟩ := hx
      obtain ⟨r', hr', z', hz'⟩ := hy
      refine ⟨r' * r, mul_ne_zero hr' hr, r' • z + r • z', ?_⟩
      rw [smul_add, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        ← hz, ← hz', smul_smul, smul_smul, mul_comm r r']
  intro a b ha hb
  obtain ⟨x, y, hxy, hne⟩ := hK (1 ⊗ₜ a) (1 ⊗ₜ b) ((map_ne_zero_iff _ hinj).2 ha)
    ((map_ne_zero_iff _ hinj).2 hb)
  obtain ⟨i, hi⟩ : ∃ i, φ (1 ⊗ₜ[R] a * x) i ≠ (0 : _ →₀ Q ⊗[R] A) i :=
    Finsupp.ne_iff.1 (φ.map_ne_zero_iff.2 hne)
  rw [Finsupp.zero_apply] at hi
  obtain ⟨r, hr, z, hz⟩ := hden (φ x i)
  obtain ⟨r', hr', z', hz'⟩ := hden (φ y i)
  refine ⟨r' • z, r • z', hinjQ ?_, fun h0 => hi ?_⟩
  · simp only [Algebra.TensorProduct.includeRight_apply]
    rw [← one_mul (1 : Q), ← Algebra.TensorProduct.tmul_mul_tmul,
      ← Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      ← hz, ← hz', mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, ← hmul, ← hmul,
      hxy, smul_smul, smul_smul, mul_comm r' r]
  · rw [hmul]
    have e : (r' * r) • (1 ⊗ₜ[R] a * φ x i) = 0 := by
      rw [mul_smul, ← mul_smul_comm, hz, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        ← TensorProduct.tmul_smul, ← mul_smul_comm, h0, TensorProduct.tmul_zero]
    rw [← algebraMap_smul Q, smul_eq_zero] at e
    exact e.resolve_left
      ((map_ne_zero_iff _ (IsFractionRing.injective R Q)).2 (mul_ne_zero hr' hr))

end IsOreFactor

end Algebra
