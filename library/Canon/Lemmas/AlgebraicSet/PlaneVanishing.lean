import Canon.Lemmas.AlgebraicSet.PurePart
import Mathlib.Algebra.Polynomial.Roots

/-!
# Vanishing on the curves of a plane set

Small facts on plane sets: outside finitely many points a set with a curve among the components
of its closure lies in these curves, a polynomial that vanishes on a set up to finitely many
points vanishes on these curves, squarefree equations divide what vanishes on their curves, and
divisibility of polynomials descends to a subfield.
-/

namespace MvPolynomial

variable {K : Type*} [Field K]

/-- A component of dimension two is the whole plane and leaves no curve. -/
theorem purePart_one_eq_empty {V : Set (Fin 2 → K)} (h : (purePart K 2 V).Nonempty) :
    purePart K 1 V = ∅ := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨P, hP, hdim, -⟩ := mem_purePart.1 hx
  refine Set.eq_empty_of_forall_notMem fun y hy => ?_
  have hbot : P = ⊥ := eq_bot_of_ringKrullDim_eq_two (by exact_mod_cast hdim)
  exact Set.disjoint_left.1 (disjoint_purePart_fin_two V (by norm_num : (1 : ℕ) ≠ 2)) hy
    (mem_purePart.2 ⟨P, hP, hdim, by simp [hbot]⟩)

/-- A plane set with a curve among the components of its closure lies in these curves up to
finitely many points. -/
theorem exists_finite_subset_purePart_one_union {V : Set (Fin 2 → K)}
    (hne : (purePart K 1 V).Nonempty) :
    ∃ F : Set (Fin 2 → K), F.Finite ∧ V ⊆ purePart K 1 V ∪ F := by
  refine ⟨purePart K 0 V, ?_, fun x hx => ?_⟩
  · refine Set.Finite.biUnion ((Ideal.finite_minimalPrimes_of_isNoetherianRing _
      (vanishingIdeal K V)).subset fun P hP => hP.1) fun P hP => ?_
    refine Set.Subsingleton.finite fun a ha b hb => ?_
    have h1 := eq_vanishingIdeal_singleton_of_ringKrullDim_eq_zero hP.1.1.1
      (by exact_mod_cast hP.2) ha
    rw [h1, zeroLocus_vanishingIdeal_singleton] at hb
    exact hb.symm
  · have h : x ∈ zeroLocus K (vanishingIdeal K V) := zeroLocus_vanishingIdeal_le V hx
    rw [zeroLocus_vanishingIdeal_eq_union_purePart] at h
    rcases h with (h | h) | h
    · exact Or.inr h
    · exact Or.inl h
    · exact absurd (purePart_one_eq_empty ⟨x, h⟩) hne.ne_empty

/-- A polynomial that vanishes on a set up to finitely many points vanishes on the curves of its
closure. -/
theorem aeval_eq_zero_of_mem_purePart_one {V F : Set (Fin 2 → K)} (hF : F.Finite)
    {f : MvPolynomial (Fin 2) K} (hf : ∀ x ∈ V, x ∉ F → aeval x f = 0) {x : Fin 2 → K}
    (hx : x ∈ purePart K 1 V) : aeval x f = 0 := by
  have h1 : purePart K 1 V = purePart K 1 (V \ F) := by
    conv_lhs => rw [← Set.sdiff_union_inter V F]
    exact purePart_union_finite one_ne_zero _ (hF.inter_of_right V)
  rw [h1] at hx
  exact purePart_subset_zeroLocus_vanishingIdeal _ _ hx f fun y hy => hf y hy.1 hy.2

/-- A polynomial that vanishes on infinitely many points of a horizontal line vanishes on the
whole line. -/
theorem aeval_eq_zero_of_infinite {f : MvPolynomial (Fin 2) K} {b : K}
    (h : {a : K | aeval ![a, b] f = 0}.Infinite) (a : K) : aeval ![a, b] f = 0 := by
  set P : Polynomial K := aeval ![Polynomial.X, Polynomial.C b] f
  have hP : ∀ a, P.eval a = aeval ![a, b] f := fun a => by
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext i
    fin_cases i <;> simp
  have h0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (by
    refine h.mono fun a ha => ?_
    show P.eval a = 0
    rw [hP]
    exact ha)
  rw [← hP, h0, Polynomial.eval_zero]

/-- A polynomial without repeated factors divides what vanishes on its zero set. -/
theorem dvd_of_squarefree_of_forall_aeval [IsAlgClosed K] {σ : Type*} [Finite σ]
    {f g : MvPolynomial σ K} (hf : Squarefree f)
    (h : ∀ x : σ → K, aeval x f = 0 → aeval x g = 0) : f ∣ g := by
  have hg : g ∈ vanishingIdeal K (zeroLocus K (Ideal.span {f})) := fun x hx =>
    h x (hx f (Ideal.mem_span_singleton_self f))
  rw [vanishingIdeal_zeroLocus_eq_radical,
    (isRadical_iff_span_singleton.1 hf.isRadical).radical] at hg
  exact Ideal.mem_span_singleton.1 hg

/-- Divisibility of polynomials descends to a subfield. -/
theorem dvd_of_map_algebraMap_dvd {k L σ : Type*} [Field k] [Field L] [Algebra k L]
    {a b : MvPolynomial σ k} (h : map (algebraMap k L) a ∣ map (algebraMap k L) b) : a ∣ b := by
  classical
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k L)
    (LinearMap.ker_eq_bot_of_injective (algebraMap k L).injective)
  have hr' : ∀ x : k, r (algebraMap k L x) = x := fun x => LinearMap.congr_fun hr x
  obtain ⟨c, hc⟩ := h
  refine ⟨∑ e ∈ c.support, monomial e (r (coeff e c)), ?_⟩
  ext d
  have h1 := congrArg (fun p => r (coeff d p)) hc
  simp only [coeff_map, hr'] at h1
  rw [h1, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul, coeff_sum]
  congr 1
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hp
  · rfl
  · rw [notMem_support_iff.1 hp, map_zero]

end MvPolynomial
