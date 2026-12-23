/-
Sections of extended divisors.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Halves
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Place
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Trace.Basic

/-!
# Sections of extended divisors

The sections of the extension of a divisor `D` of `K₀` are the `k`-span of the sections of `D`:
traces against the dual of a basis of `K₀` over `k₀(t)` bound the denominators of a section by a
polynomial over `k₀`, and the leading coefficients at each place do not cancel.  So dimensions,
the genus and non-equivalence of divisors are kept.

## Main results

* `CurveField.Descent.H0_extendDivisor`, `CurveField.Descent.finrank_H0_extendDivisor`,
  `CurveField.Descent.genus_eq`, `CurveField.Descent.extendClass_injective`.
-/

open Polynomial IntermediateField AlgebraicSet Module
open scoped IntermediateField.algebraAdjoinAdjoin

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

omit [IsAlgClosed k] in
/-- A transcendental element takes every value of `k` at some place. -/
theorem exists_ord_sub_pos {t : K} (ht : Transcendental k t) (a : k) :
    ∃ x : Place k K, 0 < ord x (t - algebraMap k K a) := by
  obtain ⟨x, hx⟩ := exists_notMem_ring (k := k) (t := (t - algebraMap k K a)⁻¹) fun halg =>
    ht (by simpa using (IsAlgebraic.inv_iff.1 halg).add (isAlgebraic_algebraMap a))
  refine ⟨x, ?_⟩
  have := ord_neg_of_notMem x hx
  rw [ord_inv] at this
  omega

/-- An element of `k(t)` regular where `t` is finite is a polynomial in `t`. -/
theorem exists_eq_aeval_of_forall_mem {t c : K} (ht : Transcendental k t) (hc : c ∈ k⟮t⟯)
    (hreg : ∀ x : Place k K, t ∈ x.ring → c ∈ x.ring) : ∃ p : k[X], c = aeval t p := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k c).1 hc
  induction hn : s.natDegree using Nat.strong_induction_on generalizing r s with
  | _ n ih =>
    subst hn
    rcases Nat.eq_zero_or_pos s.natDegree with hs | hs
    · rw [eq_C_of_natDegree_eq_zero hs, aeval_C]
      exact ⟨C (s.coeff 0)⁻¹ * r, by rw [map_mul, aeval_C, map_inv₀, mul_comm, div_eq_mul_inv]⟩
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root s
      (fun h => by rw [natDegree_eq_of_degree_eq_some (n := 0) h] at hs; omega)
    obtain ⟨s', rfl⟩ := dvd_iff_isRoot.2 ha
    obtain ⟨x, hx⟩ := exists_ord_sub_pos ht a
    have htx : t ∈ x.ring := by
      simpa using add_mem (mem_ring_of_ord_nonneg x hx.le) (x.algebraMap_mem a)
    have hs' : s' ≠ 0 := fun h => by simp [h] at hs
    have hne : ∀ q : k[X], q ≠ 0 → aeval t q ≠ 0 := fun q hq h => ht ⟨q, hq, h⟩
    have hta : t - algebraMap k K a ≠ 0 := fun h => by rw [h, ord_zero] at hx; omega
    have hra : r.eval a = 0 := by
      by_contra hra
      obtain ⟨hr0, hr1⟩ := ord_aeval_eq_zero x hx hra
      have hs0 := hne _ (mul_ne_zero (X_sub_C_ne_zero a) hs')
      have h := (mem_ring_iff x (div_ne_zero hr0 hs0)).1 (hreg x htx)
      rw [div_eq_mul_inv, ord_mul x hr0 (inv_ne_zero hs0), ord_inv, hr1, map_mul, map_sub, aeval_X,
        aeval_C, ord_mul x hta (hne s' hs')] at h
      have := (mem_ring_iff x (hne s' hs')).1 (aeval_mem_ring x htx s')
      omega
    obtain ⟨r', rfl⟩ := dvd_iff_isRoot.2 (show r.IsRoot a from hra)
    have hq : aeval t ((X - C a) * r') / aeval t ((X - C a) * s') = aeval t r' / aeval t s' := by
      rw [map_mul, map_mul, mul_div_mul_left _ _ (hne _ (X_sub_C_ne_zero a))]
    rw [hq] at hreg hc ⊢
    exact ih s'.natDegree
      (by rw [natDegree_mul (X_sub_C_ne_zero a) hs', natDegree_X_sub_C]; omega) r' s' hc hreg rfl

/-- The trace to `k(t)` of an element regular where `t` is finite is a polynomial in `t`. -/
theorem exists_trace_eq_aeval {t g : K} (ht : Transcendental k t)
    (hg : ∀ x : Place k K, t ∈ x.ring → g ∈ x.ring) :
    ∃ p : k[X], ((Algebra.trace k⟮t⟯ K g : k⟮t⟯) : K) = aeval t p := by
  have := finiteDimensional_adjoin (k := k) ht
  have hint : IsIntegral (Algebra.adjoin k {t}) g := mem_integralClosure_iff.2 hg
  exact exists_eq_aeval_of_forall_mem ht (Algebra.trace k⟮t⟯ K g).2
    (mem_integralClosure_iff.1 ((Algebra.isIntegral_trace (L := k⟮t⟯) hint).algebraMap (B := K)))

omit [IsAlgClosed k] [IsCurveField k K] in
/-- The only effective divisor of degree zero is zero. -/
theorem eq_zero_of_degree_eq_zero {D : Place k K →₀ ℤ} (h : ∀ x, 0 ≤ D x) (hD : degree D = 0) :
    D = 0 := Finsupp.ext fun x => by
  by_contra hne
  rw [degree, Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg fun y _ => h y] at hD
  exact hne (hD x (Finsupp.mem_support_iff.2 hne))

namespace Descent

variable {k₀ K₀ : Type*} [Field k₀] [Field K₀] [Algebra k₀ K₀] [Algebra k₀ k] [Algebra K₀ K]
  [Algebra k₀ K] [IsScalarTower k₀ k K] [IsScalarTower k₀ K₀ K]

omit [IsAlgClosed k] [IsCurveField k K] in
/-- The coordinates of an element of `K₀` in an extended basis. -/
theorem repr_algebraMap {t : K₀} {ι : Type*} [Fintype ι] (b : Basis ι k₀⟮t⟯ K₀)
    (B : Basis ι k⟮algebraMap K₀ K t⟯ K) (hB : ∀ i, B i = algebraMap K₀ K (b i)) (y : K₀) (i : ι) :
    B.repr (algebraMap K₀ K y) i = adjoinMap t (b.repr y i) := by
  have h : algebraMap K₀ K y = ∑ j, adjoinMap (k := k) (K := K) t (b.repr y j) • B j := by
    conv_lhs => rw [← b.sum_repr y, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, map_mul, hB j, Algebra.smul_def]
    rfl
  rw [h, B.repr_sum_self]

omit [IsAlgClosed k] [IsCurveField k K] in
/-- The trace commutes with the extension. -/
theorem trace_algebraMap {t : K₀} {ι : Type*} [Fintype ι] (b : Basis ι k₀⟮t⟯ K₀)
    (B : Basis ι k⟮algebraMap K₀ K t⟯ K) (hB : ∀ i, B i = algebraMap K₀ K (b i)) (y : K₀) :
    Algebra.trace k⟮algebraMap K₀ K t⟯ K (algebraMap K₀ K y) =
      adjoinMap t (Algebra.trace k₀⟮t⟯ K₀ y) := by
  classical
  rw [Algebra.trace_eq_matrix_trace B, Algebra.trace_eq_matrix_trace b, Matrix.trace, Matrix.trace,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, hB i, ← map_mul, repr_algebraMap b B hB]

variable [IsAlgClosed k₀] [IsCurveField k₀ K₀] [CharZero k₀] (h : IsConstantExtension k₀ K₀ k K)

include h in
/-- A section of an extended divisor is a combination of elements of `K₀`. -/
theorem mem_scalarSpan_of_mem_H0 {D : Place k₀ K₀ →₀ ℤ} {f : K}
    (hf : f ∈ H0 (divisorLattice (extendDivisor h D))) : f ∈ scalarSpan K₀ k K := by
  classical
  obtain ⟨t, ht⟩ := exists_transcendental (k := k₀) (K := K₀)
  have hX := h.transcendental ht
  have := finiteDimensional_adjoin (k := k₀) ht
  have : CharZero k₀⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k₀ k₀⟮t⟯).injective
  have : Algebra.IsSeparable k₀⟮t⟯ K₀ := inferInstance
  let b := finBasis k₀⟮t⟯ K₀
  obtain ⟨B, hB⟩ := h.exists_basis_adjoin ht b
  -- denominators over `k₀`
  let s₁ : Finset (Place k₀ K₀) := ((Set.finite_iUnion fun i =>
    finite_setOf_notMem (k := k₀) (b.traceDual i)).inter_of_left {P | t ∈ P.ring}).toFinset
  choose q hq0 _ hq using fun i => exists_aeval_mul_mem ht s₁
    (fun P hP => ((Set.Finite.mem_toFinset _).1 hP).2) (b.traceDual i) 0
  let q₁ := ∏ i, q i
  have hq₁ : ∀ i (P : Place k₀ K₀), t ∈ P.ring → aeval t q₁ * b.traceDual i ∈ P.ring :=
    fun i P hP => by
      rw [show q₁ = q i * ∏ j ∈ Finset.univ.erase i, q j from
        (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm, map_mul, mul_right_comm]
      refine mul_mem ?_ (aeval_mem_ring P hP _)
      by_cases hb : b.traceDual i ∈ P.ring
      · exact mul_mem (aeval_mem_ring P hP _) hb
      · exact (hq i P ((Set.Finite.mem_toFinset _).2 ⟨Set.mem_iUnion.2 ⟨i, hb⟩, hP⟩)).1
  let s₀ : Finset (Place k₀ K₀) := D.support.filter fun P => t ∈ P.ring
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ P ∈ s₀, D P ≤ N := ⟨∑ P ∈ s₀, (D P).natAbs, fun P hP => by
    have := Finset.single_le_sum (f := fun P => (D P).natAbs) (fun _ _ => Nat.zero_le _) hP
    omega⟩
  obtain ⟨q₀, hq₀, -, hq₀N⟩ :=
    exists_aeval_mul_mem ht s₀ (fun P hP => (Finset.mem_filter.1 hP).2) 1 N
  set g := algebraMap K₀ K (aeval t q₀) * f with hgdef
  have hg : ∀ x : Place k K, (algebraMap K₀ K t) ∈ x.ring → g ∈ x.ring := fun x hx => by
    rcases eq_or_ne f 0 with hf0 | hf0
    · simp [hgdef, hf0]
    have hord := (mem_H0_divisorLattice.1 hf).resolve_left hf0 x
    rcases forall_mem_or_eq_extendPlace h x with hall | ⟨P, rfl⟩
    · rw [extendDivisor_of_forall_mem h D hall, add_zero] at hord
      exact mul_mem (hall _) (mem_ring_of_ord_nonneg x hord)
    have hP : t ∈ P.ring := (liesOver_extendPlace h P).mem_iff.1 hx
    rw [extendDivisor_extendPlace] at hord
    have hne : aeval t q₀ ≠ 0 := fun h0 => ht ⟨q₀, hq₀, h0⟩
    refine mem_ring_of_ord_nonneg _ ?_
    rw [hgdef, ord_mul _ ((_root_.map_ne_zero _).2 hne) hf0,
      (liesOver_extendPlace h P).ord_algebraMap h]
    by_cases hDP : P ∈ s₀
    · have h1 := (hq₀N P hDP).2 one_ne_zero
      rw [mul_one] at h1
      have := hN P hDP
      omega
    · have h1 := (mem_ring_iff P hne).1 (aeval_mem_ring P hP _)
      have h2 : D P = 0 := Finsupp.notMem_support_iff.1 fun hsup =>
        hDP (Finset.mem_filter.2 ⟨hsup, hP⟩)
      omega
  -- the coordinates
  have hrepr : ∀ i, B.repr g i =
      Algebra.trace k⟮algebraMap K₀ K t⟯ K (g * algebraMap K₀ K (b.traceDual i)) := fun i => by
    conv_rhs => rw [← B.sum_repr g, Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single i (fun j _ hji => ?_) fun hn => absurd (Finset.mem_univ i) hn]
    · rw [smul_mul_assoc, map_smul, hB i, ← map_mul, trace_algebraMap b B hB,
        b.trace_mul_traceDual, if_pos rfl, map_one, smul_eq_mul, mul_one]
    · rw [smul_mul_assoc, map_smul, hB j, ← map_mul, trace_algebraMap b B hB,
        b.trace_mul_traceDual, if_neg hji, map_zero, smul_zero]
  have hmem : ∀ i, ∃ p : k[X],
      (B.repr g i : K) * algebraMap K₀ K (aeval t q₁) = aeval (algebraMap K₀ K t) p := fun i => by
    obtain ⟨p, hp⟩ := exists_trace_eq_aeval hX
      (g := g * algebraMap K₀ K (aeval t q₁ * b.traceDual i)) fun x hx => by
        refine mul_mem (hg x hx) ?_
        rcases forall_mem_or_eq_extendPlace h x with hall | ⟨P, rfl⟩
        · exact hall _
        · exact (liesOver_extendPlace h P).mem_iff.2
            (hq₁ i P ((liesOver_extendPlace h P).mem_iff.1 hx))
    refine ⟨p, ?_⟩
    let c : k₀⟮t⟯ := ⟨aeval t q₁, (mem_adjoin_simple_iff k₀ _).2 ⟨q₁, 1, by simp⟩⟩
    rw [← hp, show g * algebraMap K₀ K (aeval t q₁ * b.traceDual i) =
        adjoinMap (k := k) (K := K) t c • (g * algebraMap K₀ K (b.traceDual i)) by
      rw [Algebra.smul_def, map_mul]
      change _ = algebraMap K₀ K (aeval t q₁) * _
      ring, map_smul, ← hrepr i, smul_eq_mul, MulMemClass.coe_mul, coe_adjoinMap, mul_comm]
  choose p hp using hmem
  have hspan : g * algebraMap K₀ K (aeval t q₁) ∈ scalarSpan K₀ k K := by
    rw [← B.sum_repr g, Finset.sum_mul]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_right_comm, hp i, hB i]
    refine mul_mem ?_ (algebraMap_mem_scalarSpan _)
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (algebraMap_mem_scalarSpan t))
      (aeval_mem_adjoin_singleton k (algebraMap K₀ K t))
  have hc : aeval t q₀ * aeval t q₁ ≠ 0 :=
    mul_ne_zero (fun h0 => ht ⟨q₀, hq₀, h0⟩)
      (fun h0 => ht ⟨q₁, Finset.prod_ne_zero_iff.2 fun i _ => hq0 i, h0⟩)
  have : f = algebraMap K₀ K (aeval t q₀ * aeval t q₁)⁻¹ * (g * algebraMap K₀ K (aeval t q₁)) := by
    rw [hgdef, map_inv₀, eq_inv_mul_iff_mul_eq₀ ((_root_.map_ne_zero _).2 hc), map_mul]
    ring
  exact this ▸ mul_mem (algebraMap_mem_scalarSpan _) hspan

include h in
/-- **The sections of an extended divisor are spanned by those of the divisor.** -/
theorem H0_extendDivisor (D : Place k₀ K₀ →₀ ℤ) :
    H0 (divisorLattice (extendDivisor h D)) =
      Submodule.span k (algebraMap K₀ K '' (H0 (divisorLattice D) : Set K₀)) := by
  refine le_antisymm (fun f hf => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨n, c, u, hc, rfl⟩ :=
      IsConstantExtension.exists_linearIndependent_repr (k₀ := k₀) (mem_scalarSpan_of_mem_H0 h hf)
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u i, ?_, rfl⟩)
    refine mem_H0.2 fun P => ?_
    refine (liesOver_extendPlace h P).mem_ordGE_of_repr h hc ?_ i
    simpa [divisorLattice] using mem_H0.1 hf (extendPlace h P)
  · rintro _ ⟨u, hu, rfl⟩
    refine mem_H0_divisorLattice.2 (or_iff_not_imp_left.2 fun hu0 x => ?_)
    have hu0' : u ≠ 0 := fun h0 => hu0 (by rw [h0, map_zero])
    have hord := (mem_H0_divisorLattice.1 hu).resolve_left hu0'
    rcases forall_mem_or_eq_extendPlace h x with hall | ⟨P, rfl⟩
    · rw [extendDivisor_of_forall_mem h D hall, add_zero]
      exact (mem_ring_iff x hu0).1 (hall u)
    · rw [extendDivisor_extendPlace, (liesOver_extendPlace h P).ord_algebraMap h]
      exact hord P

include h in
/-- **The dimension of the sections is kept.** -/
theorem finrank_H0_extendDivisor (D : Place k₀ K₀ →₀ ℤ) :
    finrank k (H0 (divisorLattice (extendDivisor h D))) = finrank k₀ (H0 (divisorLattice D)) := by
  classical
  have := (isLatticeFamily_divisorLattice D).isFiniteFamily.1
  let b := finBasis k₀ (H0 (divisorLattice D))
  have hli := h.linearIndependent (b.linearIndependent.map' _ (Submodule.ker_subtype _))
  rw [H0_extendDivisor h D]
  have hspan : Submodule.span k (algebraMap K₀ K '' (H0 (divisorLattice D) : Set K₀)) =
      Submodule.span k (Set.range fun i => algebraMap K₀ K (b i : K₀)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨u, hu, rfl⟩
      have hu' := congrArg (H0 (divisorLattice D)).subtype (b.sum_repr ⟨u, hu⟩)
      rw [map_sum] at hu'
      rw [show u = _ from hu'.symm, map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_smul, Submodule.subtype_apply, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply k₀ K₀ K, IsScalarTower.algebraMap_apply k₀ k K,
        ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, (b i).2, rfl⟩
  rw [hspan]
  exact (finrank_span_eq_card hli).trans (Fintype.card_fin _)

include h in
/-- **The genus is kept.** -/
theorem genus_eq [CharZero k] : genus k K = genus k₀ K₀ := by
  classical
  obtain ⟨t, ht⟩ := exists_transcendental (k := k₀) (K := K₀)
  obtain ⟨P, -⟩ := exists_notMem_ring (K := K₀) ht
  set n : ℤ := 2 * (genus k K : ℤ) + 2 * genus k₀ K₀
  have hdeg : degree (Finsupp.single P n) = n := Finsupp.sum_single_index rfl
  have h1 := finrank_H0_of_lt_degree (D := Finsupp.single P n) (by rw [hdeg]; omega)
  have h2 := finrank_H0_of_lt_degree (D := extendDivisor h (Finsupp.single P n))
    (by rw [degree_extendDivisor, hdeg]; omega)
  rw [finrank_H0_extendDivisor h, degree_extendDivisor, h1] at h2
  omega

/-- The extension of divisor classes. -/
noncomputable def extendClass (h : IsConstantExtension k₀ K₀ k K) :
    DivisorClass k₀ K₀ →+ DivisorClass k K :=
  QuotientAddGroup.map _ _ (extendDivisor h) fun _ hD => by
    obtain ⟨f, hf, rfl⟩ := hD
    exact ⟨algebraMap K₀ K f, (_root_.map_ne_zero _).2 hf, (extendDivisor_principal h f).symm⟩

omit [CharZero k₀] in
/-- The class of an extended divisor. -/
@[simp]
theorem extendClass_mk (D : Place k₀ K₀ →₀ ℤ) :
    extendClass h (D : DivisorClass k₀ K₀) = (extendDivisor h D : DivisorClass k K) :=
  rfl

/-- **Divisor classes inject under extension of the constants.** -/
theorem extendClass_injective : Function.Injective (extendClass h) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [extendClass_mk, QuotientAddGroup.eq_zero_iff] at hc
  obtain ⟨f, hf, hfD⟩ := hc
  have hfH : f ∈ H0 (divisorLattice (extendDivisor h (-D))) :=
    mem_H0_divisorLattice.2 <| Or.inr fun x => by
      rw [map_neg, Finsupp.neg_apply, ← hfD, principal_apply]
      omega
  have hne : H0 (divisorLattice (-D)) ≠ ⊥ := fun hbot => hf <| by
    rw [H0_extendDivisor h, hbot, Submodule.bot_coe, Set.image_singleton, map_zero,
      Submodule.span_zero_singleton] at hfH
    simpa using hfH
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hord := (mem_H0_divisorLattice.1 hu).resolve_left hu0
  have hdeg : degree D = 0 := by
    rw [← degree_extendDivisor h D, ← hfD, degree_principal]
  have hz : principal u - D = 0 := eq_zero_of_degree_eq_zero
    (fun P => by
      have := hord P
      rw [Finsupp.neg_apply] at this
      rw [Finsupp.sub_apply, principal_apply]
      omega)
    (by rw [degree_sub, degree_principal, hdeg, sub_zero])
  exact (QuotientAddGroup.eq_zero_iff D).2 ⟨u, hu0, sub_eq_zero.1 hz⟩

end Descent

end CurveField
