/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.CoefficientTransfer.Monomials
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Transfer of spans and independence between coefficient systems

A Laurent polynomial in cluster and coefficient variables is homogeneous of degree `δ` for the
matrix `B` if each of its exponents `(b, a)` has `b - B a = δ`.  If no non-zero `a` has both
`B a = 0` and a trivial coefficient, the evaluation at a seed is injective in each degree, and
spans and independence over the group ring of the coefficients are decided by spans and
independence among the homogeneous polynomials, so they are the same for all such seeds.

## Main results

* `Cluster.SemifieldSeed.mem_span_of_laurentEval_mem_span`, `laurentEval_mem_span`: spans.
* `Cluster.SemifieldSeed.linearIndependent_laurentEval`,
  `linearIndependent_shift_of_laurentEval`: independence.
-/

namespace Cluster

open ClusterAlgebra

variable {ι : Type*} [Fintype ι]

/-- Homogeneous of degree `δ`: each exponent `(b, a)` has `b = δ + B a`. -/
def IsHomogeneousFor (B : Matrix ι ι ℤ) (δ : ι → ℤ)
    (G : AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))) : Prop :=
  ∀ e ∈ G.coeff.support, e.1 = δ + B.mulVec e.2

namespace IsHomogeneousFor

variable {B : Matrix ι ι ℤ} {δ : ι → ℤ} {G H : AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))}

/-- Zero is homogeneous of each degree. -/
theorem zero : IsHomogeneousFor B δ 0 := by
  simp [IsHomogeneousFor]

/-- Sums are homogeneous. -/
theorem add (hG : IsHomogeneousFor B δ G) (hH : IsHomogeneousFor B δ H) :
    IsHomogeneousFor B δ (G + H) := fun e he => by
  classical
  rw [AddMonoidAlgebra.coeff_add] at he
  rcases Finset.mem_union.1 (Finsupp.support_add he) with h | h
  exacts [hG e h, hH e h]

/-- Integer multiples are homogeneous. -/
theorem zsmul (hG : IsHomogeneousFor B δ G) (z : ℤ) : IsHomogeneousFor B δ (z • G) :=
  fun e he => hG e (Finsupp.support_smul (by rwa [AddMonoidAlgebra.coeff_smul] at he))

/-- Finite sums are homogeneous. -/
theorem sum {τ : Type*} (s : Finset τ) {f : τ → AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))}
    (hf : ∀ t ∈ s, IsHomogeneousFor B δ (f t)) : IsHomogeneousFor B δ (∑ t ∈ s, f t) :=
  Finset.sum_induction f _ (fun _ _ => add) zero hf

/-- Differences are homogeneous. -/
theorem sub (hG : IsHomogeneousFor B δ G) (hH : IsHomogeneousFor B δ H) :
    IsHomogeneousFor B δ (G - H) := by
  rw [sub_eq_add_neg, ← neg_one_zsmul]
  exact hG.add (hH.zsmul _)

/-- A monomial is homogeneous. -/
theorem single (e : (ι → ℤ) × (ι → ℤ)) (z : ℤ) :
    IsHomogeneousFor B (e.1 - B.mulVec e.2) (AddMonoidAlgebra.single e z) := fun e' he => by
  rw [AddMonoidAlgebra.coeff_single] at he
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset he)]
  simp

/-- Products add degrees. -/
theorem mul {δ' : ι → ℤ} (hG : IsHomogeneousFor B δ G) (hH : IsHomogeneousFor B δ' H) :
    IsHomogeneousFor B (δ + δ') (G * H) := fun e he => by
  classical
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset G H he)
  simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, hG u hu, hH v hv]
  abel

end IsHomogeneousFor

/-- Multiplying by a monomial in the coefficient variables. -/
noncomputable def shift (a : ι → ℤ) (G : AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))) :
    AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ)) :=
  AddMonoidAlgebra.single (0, a) 1 * G

/-- A shift lowers the degree by `B a`. -/
theorem IsHomogeneousFor.shift {B : Matrix ι ι ℤ} {δ : ι → ℤ}
    {G : AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))} (hG : IsHomogeneousFor B δ G) (a : ι → ℤ) :
    IsHomogeneousFor B (δ - B.mulVec a) (Cluster.shift a G) := by
  have h := (IsHomogeneousFor.single (B := B) ((0 : ι → ℤ), a) 1).mul hG
  rwa [show (0 : ι → ℤ) - B.mulVec a + δ = δ - B.mulVec a by abel] at h

namespace SemifieldSeed

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F ι) {B : Matrix ι ι ℤ}

/-- The evaluation of a shift. -/
theorem laurentEval_shift (a : ι → ℤ) (G : AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))) :
    S.laurentEval (shift a G) = coeff (∏ j, S.y j ^ a j) * S.laurentEval G := by
  rw [shift, map_mul, laurentEval_single, one_smul]
  simp [monomial]

/-- The evaluation is injective in each degree. -/
theorem eq_zero_of_mapDomain_eq_zero
    (hS : Function.Injective fun a : ι → ℤ => (B.mulVec a, ∏ j, S.y j ^ a j)) {δ : ι → ℤ}
    {D : AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))} (hD : IsHomogeneousFor B δ D) (p : P)
    (h : Finsupp.mapDomain (fun e => (e.1, p * ∏ j, S.y j ^ e.2 j)) D.coeff = 0) : D = 0 := by
  have hinj : Set.InjOn (fun e : (ι → ℤ) × (ι → ℤ) => (e.1, p * ∏ j, S.y j ^ e.2 j))
      (↑D.coeff.support : Set ((ι → ℤ) × (ι → ℤ))) := by
    intro e he e' he' hee
    obtain ⟨h1, h2⟩ := Prod.mk.inj hee
    have h3 : B.mulVec e.2 = B.mulVec e'.2 := by
      have := h1
      rwa [hD e he, hD e' he', add_right_inj] at this
    exact Prod.ext h1 (hS (Prod.ext h3 (mul_left_cancel h2)))
  rw [← AddMonoidAlgebra.coeff_eq_zero]
  refine Finsupp.ext fun e => ?_
  by_cases he : e ∈ D.coeff.support
  · have := DFunLike.congr_fun h (e.1, p * ∏ j, S.y j ^ e.2 j)
    rwa [Finsupp.mapDomain_apply' (↑D.coeff.support) _ subset_rfl hinj he] at this
  · exact Finsupp.notMem_support_iff.1 he

/-- An equation between evaluations, with coefficients, holds among the polynomials for its
terms of the right degree. -/
theorem eq_sum_filter_of_laurentEval_eq
    (hS : Function.Injective fun a : ι → ℤ => (B.mulVec a, ∏ j, S.y j ^ a j)) {δ : ι → ℤ}
    {G : AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))} (hG : IsHomogeneousFor B δ G) {τ : Type*}
    (T : Finset τ) (z : τ → ℤ) (q : τ → P) (δE : τ → ι → ℤ)
    (E : τ → AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ)))
    (hE : ∀ t, IsHomogeneousFor B (δE t) (E t)) (p : P) (a : τ → ι → ℤ)
    (good : τ → Prop) [DecidablePred good]
    (hgood : ∀ t, good t → δE t = δ + B.mulVec (a t) ∧ q t = p * ∏ j, S.y j ^ a t j)
    (hbad : ∀ t a', δE t = δ + B.mulVec a' → q t = p * ∏ j, S.y j ^ a' j → good t)
    (h : ∑ t ∈ T, z t • (coeff (q t) * S.laurentEval (E t)) = coeff p * S.laurentEval G) :
    G = ∑ t ∈ T.filter good, z t • shift (a t) (E t) := by
  classical
  set G' := ∑ t ∈ T.filter good, z t • shift (a t) (E t)
  have hG' : IsHomogeneousFor B δ G' := by
    refine .sum _ fun t ht => ?_
    have := (hE t).shift (B := B) (a t)
    rw [(hgood t (Finset.mem_filter.1 ht).2).1, add_sub_cancel_right] at this
    exact this.zsmul _
  have hval : coeff p * S.laurentEval (G - G') =
      ∑ t ∈ T.filter (fun t => ¬ good t), z t • (coeff (q t) * S.laurentEval (E t)) := by
    rw [map_sub, mul_sub, ← h, ← Finset.sum_filter_add_sum_filter_not T good, sub_eq_iff_eq_add,
      add_comm, map_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [map_zsmul, mul_smul_comm, laurentEval_shift, ← mul_assoc, ← map_mul,
      ← (hgood t (Finset.mem_filter.1 ht).2).2]
  simp only [coeff_mul_laurentEval, ← map_zsmul, ← map_sum] at hval
  have hfin := S.linearIndependent_monomial hval
  refine sub_eq_zero.1 (S.eq_zero_of_mapDomain_eq_zero hS (hG.sub hG') p (Finsupp.ext fun k => ?_))
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hk
  obtain ⟨e, he, rfl⟩ :=
    Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hk))
  have hk' := hk
  rw [hfin] at hk'
  obtain ⟨t, ht, hkt⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum
    (Finsupp.mem_support_iff.2 hk'))
  obtain ⟨e', he', hee⟩ := Finset.mem_image.1
    (Finsupp.mapDomain_support (Finsupp.support_smul hkt))
  obtain ⟨h1, h2⟩ := Prod.mk.inj hee
  refine (Finset.mem_filter.1 ht).2 (hbad t (e.2 - e'.2) ?_ ?_)
  · rw [hE t e' he', (hG.sub hG') e he] at h1
    rw [Matrix.mulVec_sub, ← add_sub_assoc, ← h1, add_sub_cancel_right]
  · have e2 : ∏ j, S.y j ^ e.2 j = (∏ j, S.y j ^ (e.2 - e'.2) j) * ∏ j, S.y j ^ e'.2 j := by
      rw [← prod_zpow_add, sub_add_cancel]
    rw [e2, ← mul_assoc] at h2
    exact mul_right_cancel h2

variable {J : Type*} {δE : J → ι → ℤ} {E : J → AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))}

/-- A scalar in the group ring times an element, as a sum over the support. -/
theorem smul_eq_sum_support (c : MonoidAlgebra ℤ P) (v : F) :
    c • v = ∑ p ∈ c.coeff.support, c.coeff p • (coeff p * v) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single c]
  rw [Finsupp.sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Algebra.smul_def, show MonoidAlgebra.single p (c.coeff p) =
    c.coeff p • MonoidAlgebra.of ℤ P p by simp, map_zsmul, smul_mul_assoc]
  rfl

/-- **Spans descend to the homogeneous polynomials.** -/
theorem mem_span_of_laurentEval_mem_span
    (hS : Function.Injective fun a : ι → ℤ => (B.mulVec a, ∏ j, S.y j ^ a j))
    (hE : ∀ j, IsHomogeneousFor B (δE j) (E j)) {δ : ι → ℤ}
    {G : AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))} (hG : IsHomogeneousFor B δ G)
    (h : S.laurentEval G ∈
      Submodule.span (MonoidAlgebra ℤ P) (Set.range fun j => S.laurentEval (E j))) :
    G ∈ Submodule.span ℤ (Set.range fun t : J × (ι → ℤ) => shift t.2 (E t.1)) := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  let T := c.support.sigma fun j => (c j).coeff.support
  have hsum : ∑ t ∈ T, (c t.1).coeff t.2 • (coeff t.2 * S.laurentEval (E t.1)) =
      coeff (1 : P) * S.laurentEval G := by
    rw [map_one, one_mul, ← hc, Finsupp.sum, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_sum_support]
  let good : (Σ _ : J, P) → Prop := fun t =>
    ∃ a, δE t.1 = δ + B.mulVec a ∧ t.2 = 1 * ∏ j, S.y j ^ a j
  let a : (Σ _ : J, P) → ι → ℤ := fun t => if ht : good t then ht.choose else 0
  rw [S.eq_sum_filter_of_laurentEval_eq hS hG T (fun t => (c t.1).coeff t.2) (fun t => t.2)
    (fun t => δE t.1) (fun t => E t.1) (fun t => hE t.1) 1 a good
    (fun t ht => by simp only [a, dif_pos ht]; exact ht.choose_spec)
    (fun t a' h1 h2 => ⟨a', h1, h2⟩) hsum]
  exact sum_mem fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(t.1, a t), rfl⟩)

/-- **Spans of homogeneous polynomials pass to every seed.** -/
theorem laurentEval_mem_span {G : AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))}
    (h : G ∈ Submodule.span ℤ (Set.range fun t : J × (ι → ℤ) => shift t.2 (E t.1))) :
    S.laurentEval G ∈
      Submodule.span (MonoidAlgebra ℤ P) (Set.range fun j => S.laurentEval (E j)) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j, a⟩, rfl⟩ := hx
    rw [laurentEval_shift,
      show (coeff (∏ j, S.y j ^ a j) : F) * S.laurentEval (E j) =
        MonoidAlgebra.of ℤ P (∏ j, S.y j ^ a j) • S.laurentEval (E j) by
          rw [Algebra.smul_def]; rfl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul z x _ hx => rw [map_zsmul]; exact zsmul_mem hx z

/-- **Independence among homogeneous polynomials passes to every seed of full rank.** -/
theorem linearIndependent_laurentEval
    (hS : Function.Injective fun a : ι → ℤ => (B.mulVec a, ∏ j, S.y j ^ a j))
    (hE : ∀ j, IsHomogeneousFor B (δE j) (E j))
    (h : LinearIndependent ℤ fun t : J × (ι → ℤ) => shift t.2 (E t.1)) :
    LinearIndependent (MonoidAlgebra ℤ P) fun j => S.laurentEval (E j) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc j₁ hj₁
  by_contra hne
  obtain ⟨p₁, hp₁⟩ : (c j₁).coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.2 (by simpa using hne)
  let T := s.sigma fun j => (c j).coeff.support
  have hsum : ∑ t ∈ T, (c t.1).coeff t.2 • (coeff t.2 * S.laurentEval (E t.1)) =
      coeff p₁ * S.laurentEval 0 := by
    rw [map_zero, mul_zero, ← hc, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_sum_support]
  let good : (Σ _ : J, P) → Prop := fun t =>
    ∃ a, δE t.1 = δE j₁ + B.mulVec a ∧ t.2 = p₁ * ∏ j, S.y j ^ a j
  let a : (Σ _ : J, P) → ι → ℤ := fun t => if ht : good t then ht.choose else 0
  have ha : ∀ t, good t → δE t.1 = δE j₁ + B.mulVec (a t) ∧ t.2 = p₁ * ∏ j, S.y j ^ a t j :=
    fun t ht => by simp only [a, dif_pos ht]; exact ht.choose_spec
  have key := S.eq_sum_filter_of_laurentEval_eq hS IsHomogeneousFor.zero T
    (fun t => (c t.1).coeff t.2) (fun t => t.2) (fun t => δE t.1) (fun t => E t.1)
    (fun t => hE t.1) p₁ a good ha (fun t a' h1 h2 => ⟨a', h1, h2⟩) hsum
  have hinj : Set.InjOn (fun t : Σ _ : J, P => (t.1, a t)) ↑(T.filter good) := by
    intro t ht t' ht' htt
    obtain ⟨h1, h2⟩ := Prod.mk.inj htt
    refine Sigma.ext h1 (heq_of_eq ?_)
    rw [(ha t (Finset.mem_filter.1 ht).2).2, (ha t' (Finset.mem_filter.1 ht').2).2, h2]
  have hzero := linearIndependent_iff'.1 h ((T.filter good).image fun t => (t.1, a t))
    (fun u => ∑ t ∈ (T.filter good).filter (fun t => (t.1, a t) = u), (c t.1).coeff t.2) (by
      rw [Finset.sum_image hinj, key]
      refine Finset.sum_congr rfl fun t ht => ?_
      congr 1
      rw [Finset.sum_eq_single t]
      · intro t' ht' hne'
        obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht'
        exact absurd (hinj ht1 ht ht2) hne'
      · exact fun hn => (hn (Finset.mem_filter.2 ⟨ht, rfl⟩)).elim)
  have hmem : (⟨j₁, p₁⟩ : Σ _ : J, P) ∈ T.filter good :=
    Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨hj₁, hp₁⟩, 0, by simp, by simp⟩
  have := hzero _ (Finset.mem_image_of_mem _ hmem)
  rw [Finset.sum_eq_single (⟨j₁, p₁⟩ : Σ _ : J, P)] at this
  · exact (Finsupp.mem_support_iff.1 hp₁) this
  · intro t' ht' hne'
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht'
    exact absurd (hinj ht1 hmem ht2) hne'
  · exact fun hn => (hn (Finset.mem_filter.2 ⟨hmem, rfl⟩)).elim

/-- **Independence at one seed of full rank descends to the homogeneous polynomials.** -/
theorem linearIndependent_shift_of_laurentEval
    (hS : Function.Injective fun a : ι → ℤ => (B.mulVec a, ∏ j, S.y j ^ a j))
    (hE : ∀ j, IsHomogeneousFor B (δE j) (E j))
    (h : LinearIndependent (MonoidAlgebra ℤ P) fun j => S.laurentEval (E j)) :
    LinearIndependent ℤ fun t : J × (ι → ℤ) => shift t.2 (E t.1) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc t₁ ht₁
  -- the part of the relation in the degree of the chosen term
  set δ := δE t₁.1 - B.mulVec t₁.2 with hδ
  set s' := s.filter fun t => δE t.1 - B.mulVec t.2 = δ with hs'
  have hc' : ∑ t ∈ s', c t • shift t.2 (E t.1) = 0 := by
    rw [← AddMonoidAlgebra.coeff_eq_zero]
    refine Finsupp.ext fun e => ?_
    by_cases he : e.1 = δ + B.mulVec e.2
    · have := DFunLike.congr_fun (congrArg AddMonoidAlgebra.coeff hc) e
      rw [← Finset.sum_filter_add_sum_filter_not s fun t => δE t.1 - B.mulVec t.2 = δ] at this
      rw [Finsupp.coe_zero, Pi.zero_apply]
      rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
        Finsupp.coe_zero, Pi.zero_apply] at this
      rw [← this, left_eq_add, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun t ht => Finsupp.notMem_support_iff.1 fun hmem => ?_
      refine (Finset.mem_filter.1 ht).2 (add_right_cancel (b := B.mulVec e.2) ?_)
      exact ((((hE t.1).shift t.2).zsmul _) e hmem).symm.trans he
    · by_contra hne
      exact he ((IsHomogeneousFor.sum (B := B) (δ := δ) s'
        (f := fun t => c t • shift t.2 (E t.1)) fun t ht => by
          have h2 := (Finset.mem_filter.1 ht).2
          rw [← h2]
          exact ((hE t.1).shift t.2).zsmul _) e (Finsupp.mem_support_iff.2 hne))
  have hev := congrArg S.laurentEval hc'
  simp only [map_sum, map_zero, map_zsmul, laurentEval_shift] at hev
  let L : J → MonoidAlgebra ℤ P := fun j =>
    ∑ t ∈ s'.filter (fun t => t.1 = j), MonoidAlgebra.single (∏ i, S.y i ^ t.2 i) (c t)
  have hL := linearIndependent_iff'.1 h (s'.image Prod.fst) L (by
    rw [← hev, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := s'.image Prod.fst)
      (fun t ht => Finset.mem_image_of_mem _ ht)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [L, Finset.sum_smul]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain rfl : t.1 = j := (Finset.mem_filter.1 ht).2
    rw [Algebra.smul_def, show MonoidAlgebra.single (∏ i, S.y i ^ t.2 i) (c t) =
      c t • MonoidAlgebra.of ℤ P (∏ i, S.y i ^ t.2 i) by simp, map_zsmul, smul_mul_assoc]
    rfl)
  have ht₁' : t₁ ∈ s' := Finset.mem_filter.2 ⟨ht₁, rfl⟩
  have := congrArg (fun q => q.coeff (∏ i, S.y i ^ t₁.2 i))
    (hL t₁.1 (Finset.mem_image_of_mem _ ht₁'))
  simp only [L, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_zero, Finsupp.finsetSum_apply,
    Finsupp.coe_zero, Pi.zero_apply] at this
  rw [Finset.sum_eq_single t₁] at this
  · simpa using this
  · intro t ht hne
    obtain ⟨hts, hj⟩ := Finset.mem_filter.1 ht
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    intro he
    refine hne (Prod.ext hj (hS (Prod.ext ?_ he)))
    have := (Finset.mem_filter.1 hts).2
    rw [hj, hδ, sub_right_inj] at this
    exact this
  · exact fun hn => (hn (Finset.mem_filter.2 ⟨ht₁', rfl⟩)).elim

end SemifieldSeed

end Cluster
