/-
The first cohomology of the rings of a curve field is finite dimensional.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Basic

/-!
# Finiteness

With `t` transcendental, the adeles are cleared at the places where `t` is finite by strong
approximation and at the others by weak approximation; an element of `K` is, up to a fixed
finite-dimensional space, a sum of one regular where `t` is finite and one regular elsewhere,
because a rational function in `t` is a polynomial, finitely many negative powers and a rest of
high order at infinity.

## Main results

* `CurveField.finiteDimensional_H1_regular`, `CurveField.H0_regular`, `CurveField.finrank_H0_regular`.
-/

open AlgebraicSet Module Polynomial IntermediateField

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A curve field has a transcendental element. -/
theorem exists_transcendental [IsCurveField k K] : ∃ t : K, Transcendental k t := by
  by_contra! h
  have : Algebra.IsAlgebraic k K := ⟨fun t => not_not.1 (h t)⟩
  exact one_ne_zero ((IsCurveField.trdeg_eq_one (k := k) (K := K)).symm.trans
    trdeg_eq_zero)

/-- A rational function of lower degree, times the variable, is regular at the poles. -/
theorem mul_div_mem_of_natDegree_lt (x : Place k K) {t : K} (ht : ord x t < 0) {r q : k[X]}
    (h : r.natDegree < q.natDegree ∨ r = 0) : t * (aeval t r / aeval t q) ∈ x.ring := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  obtain ⟨hr0, hr1⟩ := ord_aeval_of_ord_neg x ht hr
  have hq : q ≠ 0 := fun hq => by simp [hq, hr] at h
  obtain ⟨hq0, hq1⟩ := ord_aeval_of_ord_neg x ht hq
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  refine mem_ring_of_ord_nonneg x ?_
  rw [ord_mul x ht0 (div_ne_zero hr0 hq0), div_eq_mul_inv, ord_mul x hr0 (inv_ne_zero hq0), ord_inv,
    hr1, hq1]
  have h' : (r.natDegree : ℤ) + 1 ≤ q.natDegree := by exact_mod_cast h.resolve_right hr
  nlinarith

/-- A rational function is a polynomial and a part of order at least one at infinity. -/
theorem exists_aeval_add_proper {t : K} {c : K} (hc : c ∈ k⟮t⟯) (ht : Transcendental k t) :
    ∃ p : k[X], ∀ x : Place k K, ord x t < 0 → t * (c - aeval t p) ∈ x.ring := by
  obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k c).1 hc
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, fun x _ => by simp⟩
  refine ⟨r / q, fun x hx => ?_⟩
  have hq0 : aeval t q ≠ 0 := fun h => ht ⟨q, hq, h⟩
  have h : aeval t r / aeval t q - aeval t (r / q) = aeval t (r % q) / aeval t q := by
    have hdiv := congrArg (aeval t) (EuclideanDomain.div_add_mod r q)
    rw [map_add, map_mul] at hdiv
    field_simp
    linear_combination -hdiv
  rw [h]
  refine mul_div_mem_of_natDegree_lt x hx ?_
  by_cases hr : r % q = 0
  · exact Or.inr hr
  · exact Or.inl (natDegree_lt_natDegree hr (EuclideanDomain.mod_lt r hq))

/-- A rational function regular at infinity is a constant and a part of order at least one. -/
theorem exists_const_add_proper {t : K} {c : K} (hc : c ∈ k⟮t⟯) (ht : Transcendental k t)
    {x₀ : Place k K} (hx₀ : ord x₀ t < 0) (hreg : c ∈ x₀.ring) :
    ∃ a : k, ∀ x : Place k K, ord x t < 0 → t * (c - algebraMap k K a) ∈ x.ring := by
  obtain ⟨p, hp⟩ := exists_aeval_add_proper hc ht
  refine ⟨p.coeff 0, ?_⟩
  suffices hdeg : p.natDegree = 0 by
    intro x hx
    have := hp x hx
    rwa [eq_C_of_natDegree_eq_zero hdeg, aeval_C] at this
  by_contra hdeg
  have hp0 : p ≠ 0 := fun h => hdeg (by simp [h])
  obtain ⟨-, h1⟩ := ord_aeval_of_ord_neg x₀ hx₀ hp0
  have ht0 : t ≠ 0 := fun h => by simp [h] at hx₀
  have h2 : c - aeval t p ∈ x₀.ring := by
    have := mul_mem (mem_ring_of_ord_nonneg x₀ (f := t⁻¹) (by rw [ord_inv]; omega)) (hp x₀ hx₀)
    rwa [inv_mul_cancel_left₀ ht0] at this
  refine notMem_ring_of_ord_neg x₀ (f := aeval t p) ?_ ?_
  · rw [h1]; exact mul_neg_of_pos_of_neg (by omega) hx₀
  · simpa using sub_mem hreg h2

/-- A rational function is a polynomial, negative powers up to a bound and a part of high order. -/
theorem exists_expansion {t : K} (ht : Transcendental k t) {x₀ : Place k K} (hx₀ : ord x₀ t < 0)
    (M : ℕ) {c : K} (hc : c ∈ k⟮t⟯) :
    ∃ (p : k[X]) (a : ℕ → k), c - aeval t p - ∑ j ∈ Finset.range M, algebraMap k K (a j) * t⁻¹ ^ j
        ∈ k⟮t⟯ ∧ ∀ x : Place k K, ord x t < 0 →
      t ^ M * (c - aeval t p - ∑ j ∈ Finset.range M, algebraMap k K (a j) * t⁻¹ ^ j) ∈ x.ring := by
  have ht0 : t ≠ 0 := fun h => by simp [h] at hx₀
  have htm : t ∈ k⟮t⟯ := mem_adjoin_simple_self k t
  induction M with
  | zero =>
    obtain ⟨p, hp⟩ := exists_aeval_add_proper hc ht
    refine ⟨p, 0, ?_, fun x hx => ?_⟩
    · simpa using sub_mem hc ((mem_adjoin_simple_iff k _).2 ⟨p, 1, by simp⟩)
    · have := mul_mem (mem_ring_of_ord_nonneg x (f := t⁻¹) (by rw [ord_inv]; omega)) (hp x hx)
      simpa [inv_mul_cancel_left₀ ht0] using this
  | succ M ih =>
    obtain ⟨p, a, hmem, hreg⟩ := ih
    set e := c - aeval t p - ∑ j ∈ Finset.range M, algebraMap k K (a j) * t⁻¹ ^ j
    have hcm : t ^ M * e ∈ k⟮t⟯ := mul_mem (pow_mem htm M) hmem
    obtain ⟨α, hα⟩ := exists_const_add_proper hcm ht hx₀ (hreg x₀ hx₀)
    refine ⟨p, Function.update a M α, ?_, fun x hx => ?_⟩ <;>
      rw [Finset.sum_range_succ, Function.update_self,
        Finset.sum_congr rfl (fun j hj => by
          rw [Function.update_of_ne (Finset.mem_range.1 hj).ne]), ← sub_sub]
    · exact sub_mem hmem (mul_mem (k⟮t⟯.algebraMap_mem α) (pow_mem (inv_mem htm) M))
    · convert hα x hx using 1
      rw [pow_succ, inv_pow]
      linear_combination (-t * algebraMap k K α) * mul_inv_cancel₀ (pow_ne_zero M ht0)

variable [IsAlgClosed k] [IsCurveField k K]

/-- A basis of `K` over `k(t)` regular where `t` is finite. -/
theorem exists_regular_basis {t : K} (ht : Transcendental k t) :
    ∃ b : Basis (Fin (finrank k⟮t⟯ K)) k⟮t⟯ K,
      ∀ i (x : Place k K), t ∈ x.ring → b i ∈ x.ring := by
  classical
  have := finiteDimensional_adjoin (k := k) ht
  let b := finBasis k⟮t⟯ K
  let s : Finset (Place k K) :=
    ((Set.finite_iUnion fun i => finite_setOf_notMem (k := k) (b i)).inter_of_left
      {x | t ∈ x.ring}).toFinset
  choose p hp0 _ hp using fun i => exists_aeval_mul_mem ht s
    (fun x hx => ((Set.Finite.mem_toFinset _).1 hx).2) (b i) 0
  let w : Fin (finrank k⟮t⟯ K) → k⟮t⟯ := fun i =>
    ⟨aeval t (p i), (mem_adjoin_simple_iff k _).2 ⟨p i, 1, by simp⟩⟩
  have hw : ∀ i, w i ≠ 0 := fun i h => ht ⟨p i, hp0 i, congrArg Subtype.val h⟩
  refine ⟨b.isUnitSMul fun i => (hw i).isUnit, fun i x hx => ?_⟩
  rw [Basis.isUnitSMul_apply, Algebra.smul_def]
  change aeval t (p i) * b i ∈ x.ring
  by_cases hb : b i ∈ x.ring
  · exact mul_mem (aeval_mem_ring x hx _) hb
  · exact (hp i x ((Set.Finite.mem_toFinset _).2 ⟨Set.mem_iUnion.2 ⟨i, hb⟩, hx⟩)).1

omit [IsAlgClosed k] in
/-- A place with a pole of `t`. -/
private theorem exists_pole {t : K} (ht : Transcendental k t) : ∃ x : Place k K, ord x t < 0 := by
  obtain ⟨x, hx⟩ := exists_notMem_ring (k := k) ht
  exact ⟨x, ord_neg_of_notMem x hx⟩

/-- **An element is regular where `t` is finite, plus a bounded part, plus one regular elsewhere.** -/
theorem exists_finset_decomposition {t : K} (ht : Transcendental k t) :
    ∃ F : Finset K, ∀ g : K, ∃ h σ : K, (∀ x : Place k K, t ∈ x.ring → h ∈ x.ring) ∧
      σ ∈ Submodule.span k (F : Set K) ∧ ∀ x : Place k K, t ∉ x.ring → g - h - σ ∈ x.ring := by
  classical
  obtain ⟨b, hb⟩ := exists_regular_basis (k := k) ht
  obtain ⟨x₀, hx₀⟩ := exists_pole (k := k) ht
  have hfin := finite_setOf_notMem (k := k) t
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i, ∀ x ∈ hfin.toFinset, (ord x (b i)).natAbs ≤ M :=
    ⟨∑ i, ∑ x ∈ hfin.toFinset, (ord x (b i)).natAbs, fun i x hx =>
      (Finset.single_le_sum (f := fun x => (ord x (b i)).natAbs) (fun _ _ => Nat.zero_le _) hx).trans
        (Finset.single_le_sum (f := fun i => ∑ x ∈ hfin.toFinset, (ord x (b i)).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩
  refine ⟨(Finset.univ ×ˢ Finset.range M).image fun ij : _ × ℕ => t⁻¹ ^ ij.2 * b ij.1, fun g => ?_⟩
  choose p a hmem hreg using fun i => exists_expansion ht hx₀ M (b.repr g i).2
  refine ⟨∑ i, aeval t (p i) * b i,
    ∑ i, (∑ j ∈ Finset.range M, algebraMap k K (a i j) * t⁻¹ ^ j) * b i,
    fun x hx => sum_mem fun i _ => mul_mem (aeval_mem_ring x hx _) (hb i x hx), ?_, fun x hx => ?_⟩
  · refine sum_mem fun i _ => ?_
    rw [Finset.sum_mul]
    refine sum_mem fun j hj => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨Finset.mem_univ i, hj⟩, rfl⟩))
  · have hg : g = ∑ i, (b.repr g i : K) * b i := by
      conv_lhs => rw [← b.sum_repr g]
      simp [Algebra.smul_def]
    rw [hg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [← sub_mul, ← sub_mul]
    have hxt := ord_neg_of_notMem x hx
    have ht0 : t ≠ 0 := fun h => by simp [h] at hxt
    have h1 : (t ^ M)⁻¹ * b i ∈ x.ring := by
      refine mem_ring_of_ord_nonneg x ?_
      rw [ord_mul x (inv_ne_zero (pow_ne_zero _ ht0)) (b.ne_zero i), ord_inv, ord_pow]
      have := hM i x (hfin.mem_toFinset.2 hx)
      nlinarith [abs_le.1 (show |ord x (b i)| ≤ (M : ℤ) by rw [Int.abs_eq_natAbs]; exact_mod_cast this)]
    have := mul_mem (hreg i x hxt) h1
    convert this using 1
    field_simp

/-- **The first cohomology of the rings is finite dimensional.** -/
theorem finiteDimensional_H1_regular :
    FiniteDimensional k (H1 (regular : Place k K → Submodule k K)) := by
  classical
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨F, hF⟩ := exists_finset_decomposition (k := k) ht
  set L := (regular : Place k K → Submodule k K)
  let ind : K →ₗ[k] Place k K → K :=
    LinearMap.pi fun x => if t ∈ x.ring then 0 else LinearMap.id
  have hind : ∀ σ, ind σ ∈ adeles L := fun σ => by
    refine (finite_setOf_notMem (k := k) t).subset fun x hx htx => hx ?_
    simp [ind, htx]
  let Φ : Submodule.span k (F : Set K) →ₗ[k] H1 L :=
    Submodule.mkQ _ ∘ₗ (LinearMap.codRestrict (adeles L) ind hind) ∘ₗ Submodule.subtype _
  refine Module.Finite.of_surjective Φ fun z => ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective _ z
  let S : Finset (Place k K) := (Set.Finite.inter_of_left ha {x | t ∈ x.ring}).toFinset
  obtain ⟨f, hfS, hf⟩ := exists_strong_approximation ht S
    (fun x hx => ((Set.Finite.mem_toFinset _).1 hx).2) a
  obtain ⟨g, hg⟩ := exists_forall_sub_mem (finite_setOf_notMem (k := k) t).toFinset fun x => a x - f
  obtain ⟨h, σ, hh, hσ, hrest⟩ := hF g
  refine ⟨⟨σ, hσ⟩, (Submodule.Quotient.eq _).2 ?_⟩
  change ind σ - a ∈ principalPart L
  rw [show ind σ - a = (ind σ - a + diag k K K (f + h)) + diag k K K (-(f + h)) by
    rw [map_neg]; abel]
  refine Submodule.add_mem_sup (mem_boundedAdeles.2 fun x => ?_) ⟨_, rfl⟩
  change ind σ x - a x + (f + h) ∈ x.ring
  by_cases hx : t ∈ x.ring
  · have hfa : f - a x ∈ x.ring := by
      by_cases hs : x ∈ S
      · exact hfS x hs
      · refine sub_mem (hf x hx hs) (not_not.1 fun h => hs ?_)
        exact (Set.Finite.mem_toFinset _).2 ⟨h, hx⟩
    rw [show ind σ x - a x + (f + h) = (f - a x) + h by simp [ind, hx]; ring]
    exact add_mem hfa (hh x hx)
  · rw [show ind σ x - a x + (f + h) = (g - (a x - f)) - (g - h - σ) by simp [ind, hx]; ring]
    exact sub_mem (hg x ((Set.Finite.mem_toFinset _).2 hx)) (hrest x hx)

/-- **The sections of the rings are the constants.** -/
theorem H0_regular : H0 (regular : Place k K → Submodule k K) = (k ∙ (1 : K)) := by
  ext f
  rw [H0, Submodule.mem_iInf, Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_forall_mem h
    exact ⟨c, by rw [hc, Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨c, rfl⟩ x
    rw [mem_regular, ← Algebra.algebraMap_eq_smul_one]
    exact x.algebraMap_mem c

/-- The sections of the rings have dimension one. -/
theorem finrank_H0_regular : finrank k (H0 (regular : Place k K → Submodule k K)) = 1 := by
  rw [H0_regular]
  exact finrank_span_singleton one_ne_zero

/-- The Euler characteristic of the rings. -/
theorem chi_regular : chi (regular : Place k K → Submodule k K) = 1 - genus k K := by
  rw [chi, finrank_H0_regular, genus]
  simp

end CurveField
