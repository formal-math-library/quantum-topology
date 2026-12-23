import Canon.Lemmas.BMW.AdjointTensor
import Canon.Lemmas.BMW.BasicConstruction
import Canon.Lemmas.BMW.Finite
import Canon.Lemmas.BMW.GenericFreeness
import Canon.Lemmas.BMW.HeckeQuotient
import Canon.Lemmas.BMW.MarkovTrace
import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.Semisimple.AdjointCorner
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Generic semisimplicity of the Birman–Murakami–Wenzl algebras

The inductive argument of Wenzl for the semisimplicity of the Birman–Murakami–Wenzl algebras, at
the parameters of the tensor representations of the odd orthogonal family of braiding data, and
the passage from these parameters to all parameters outside the zeros of a polynomial.

## Main results

* `BMWAlgebraB.injective_of_tower`: let `ρ k` be ring homomorphisms on the algebras on `k`
  strands and `τ k` traces that factor through them and satisfy the Markov property for the last
  cup–cap generator.  If `ρ (k + 2) (u e) = 0` forces `ρ k u = 0`, the trace form is
  nondegenerate on the image of every `ρ k`, the algebras with injective `ρ k` are semisimple and
  the kernel of `ρ k` lies in the kernel of the map to the Hecke algebra, then every `ρ k` is
  injective.  The step from `k`, `k + 1` to `k + 2` is the lemma on the ideal of a basic
  construction, `SandwichIdeal.eq_zero_of_mem_span_mul_mul_of_map_eq_zero`.
* `BMWAlgebraB.finrank_center_of_tower`: if the algebras on `k ≤ N` strands are semisimple, the
  centre of the algebra on `k` strands has dimension `∑ j ≤ k / 2, p (k - 2 j)`, where `p` counts
  partitions, as soon as the centres of the Hecke quotients have dimension `p k`: the centre of
  the algebra on `k + 2` strands is the sum of the centres of the Hecke quotient and of the
  corner at the idempotent `δ⁻¹ e`, which is the algebra on `k` strands.
* `BMW.exists_polynomial_finrank_center_hecke`: the Hecke quotients at `z = i (q - q⁻¹)` have
  centres of dimension `p k` for all `q` outside the zeros of a polynomial in `q ^ 2`.
* `BMW.exists_eval_ne_zero_of_infinite`: the points `(-i q ^ (2 m), i (q - q⁻¹))` are dense for
  polynomials in two variables.
* `BMW.rep_injective_of_real`: at these parameters the tensor representation on `n ≤ m` strands
  is injective.
* `BMW.isSemisimpleRing_and_finrank_center_of_real`: at `a = -i q ^ (2 m)`, `z = i (q - q⁻¹)`,
  for real `q > 1` and `n ≤ m`, the algebra on `n` strands over `ℂ` is semisimple with a centre
  of dimension `∑ j ≤ n / 2, p (n - 2 j)`.
* `BMWAlgebraB.generic_semisimple_classification`: for all parameters outside the zeros of a
  nonzero polynomial, the algebra on `n` strands over `ℂ` is semisimple and its simple modules
  are indexed by the partitions of `n - 2 k`, `k ≤ n / 2`.
-/

namespace BMWAlgebraB

section Tower

variable {F : Type*} [Field F] (a z : Fˣ)

/-- On at most one strand there is no cup–cap generator, so the span of the products
`x * e i * y` is zero. -/
theorem eq_zero_of_mem_span_e_of_le_one {n : ℕ} (hn : n ≤ 1) {t : BMWAlgebraB F a z n}
    (ht : t ∈ Submodule.span F
      {s | ∃ (x y : BMWAlgebraB F a z n) (i : Fin (n - 1)), s = x * e a z i * y}) : t = 0 := by
  have hempty : {s | ∃ (x y : BMWAlgebraB F a z n) (i : Fin (n - 1)), s = x * e a z i * y} =
      (∅ : Set (BMWAlgebraB F a z n)) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, i, -⟩
    have := i.2
    omega
  rw [hempty, Submodule.span_empty] at ht
  exact ht

/-- **Wenzl's induction for a tower of representations.** Let `ρ k` be ring homomorphisms on
the Birman–Murakami–Wenzl algebras on `k` strands over a field of characteristic zero, and `τ k`
linear forms with `τ k (x y) = τ k (y x)` that vanish on the kernel of `ρ k` and satisfy
`δ τ (k + 2) (x e) = τ (k + 1) x` for the last cup–cap generator `e`.  Suppose that
`ρ (k + 2) (u e) = 0` implies `ρ k u = 0` for `u` on `k` strands, and that for `k ≤ N`: every
`c` with `ρ k c ≠ 0` has a `y` with `τ k (y c) ≠ 0`; the algebra on `k` strands is semisimple
when `ρ k` is injective; and the kernel of `ρ k` lies in the kernel of the map to the Hecke
algebra.  Then `ρ k` is injective for all `k ≤ N`. -/
theorem injective_of_tower [CharZero F] {D : ℕ → Type*} [∀ k, Ring (D k)]
    (ρ : ∀ k, BMWAlgebraB F a z k →+* D k) (τ : ∀ k, BMWAlgebraB F a z k →ₗ[F] F) (N : ℕ)
    (hτρ : ∀ k x, ρ k x = 0 → τ k x = 0)
    (hτcomm : ∀ k x y, τ k (x * y) = τ k (y * x))
    (hτe : ∀ k (x : BMWAlgebraB F a z (k + 1)),
      delta a z • τ (k + 2) (incl a z (Nat.le_succ (k + 1)) x * eLast a z k) = τ (k + 1) x)
    (hdet : ∀ k (u : BMWAlgebraB F a z k),
      ρ (k + 2) (incl a z (Nat.le_add_right k 2) u * eLast a z k) = 0 → ρ k u = 0)
    (hS1 : ∀ k ≤ N, ∀ c, ρ k c ≠ 0 → ∃ y, τ k (y * c) ≠ 0)
    (hS2 : ∀ k ≤ N, Function.Injective (ρ k) → IsSemisimpleRing (BMWAlgebraB F a z k))
    (hker : ∀ k ≤ N, ∀ t, ρ k t = 0 → toHecke a z k t = 0) :
    ∀ k ≤ N, Function.Injective (ρ k) := by
  have hfin : ∀ k, FiniteDimensional F (BMWAlgebraB F a z k) := fun k => finite a z k
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [injective_iff_map_eq_zero]
    intro t ht
    have ht' := (toHecke_eq_zero_iff a z t).mp (hker k hk t ht)
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · exact eq_zero_of_mem_span_e_of_le_one a z (by omega) ht'
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have hinj0 := ih k (by omega) (by omega)
      have hinj1 := ih (k + 1) (by omega) (by omega)
      have hss : IsSemisimpleRing (BMWAlgebraB F a z k) := hS2 k (by omega) hinj0
      have ht2 := span_mul_e_mul_le_span_incl_mul_eLast_mul_incl a z k ht'
      have hii : ∀ u : BMWAlgebraB F a z k,
          incl a z (Nat.le_succ (k + 1)) (incl a z (Nat.le_succ k) u) =
            incl a z (Nat.le_add_right k 2) u := fun u => incl_incl a z _ _ u
      refine SandwichIdeal.eq_zero_of_mem_span_mul_mul_of_map_eq_zero
        (incl a z (Nat.le_succ k)) (incl a z (Nat.le_succ (k + 1))) (eLast a z k) (ρ (k + 2))
        (eLast_mul_incl_incl a z k) (exists_eLast_mul_incl_mul_eLast a z k) ?_ ?_ t ht2 ht
      · intro u hu
        rw [hii] at hu
        exact (injective_iff_map_eq_zero _).mp hinj0 u (hdet k u hu)
      · intro c hc
        by_contra hc0
        have hρc : ρ (k + 1) c ≠ 0 := fun h => hc0 ((injective_iff_map_eq_zero _).mp hinj1 c h)
        obtain ⟨y, hy⟩ := hS1 (k + 1) (by omega) c hρc
        apply hy
        have h1 := hτρ (k + 2) _ (hc y)
        rw [mul_assoc, hτcomm, mul_assoc, e_mul_e, mul_smul_comm, map_smul] at h1
        rw [← hτe k (y * c)]
        exact h1

open Module in
/-- **The centres of a semisimple tower.** If the Birman–Murakami–Wenzl algebras on `k ≤ N`
strands over a field are semisimple, the loop value is not zero, `u ↦ u e` is injective on the
algebra on `k` strands for the last cup–cap generator `e` on `k + 2` strands, and the centre of
the Hecke quotient on `k` strands has dimension the number of partitions of `k`, then the centre
of the algebra on `k` strands has dimension `∑ j ≤ k / 2, p (k - 2 j)`. -/
theorem finrank_center_of_tower (hδ : delta a z ≠ 0) (N : ℕ)
    (hss : ∀ k ≤ N, IsSemisimpleRing (BMWAlgebraB F a z k))
    (hinj : ∀ k, k + 2 ≤ N → ∀ u : BMWAlgebraB F a z k,
      incl a z (Nat.le_add_right k 2) u * eLast a z k = 0 → u = 0)
    (hH : ∀ k ≤ N, finrank F (Subalgebra.center F (HeckeAlgebraB F (z : F) (-1) k)) =
      Fintype.card (Nat.Partition k)) :
    ∀ k ≤ N, finrank F (Subalgebra.center F (BMWAlgebraB F a z k)) =
      ∑ j ∈ Finset.range (k / 2 + 1), Fintype.card (Nat.Partition (k - 2 * j)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hbij : Function.Bijective (toHecke a z k) := by
        refine ⟨(injective_iff_map_eq_zero _).mpr fun t ht => ?_, toHecke_surjective a z⟩
        exact eq_zero_of_mem_span_e_of_le_one a z (by omega) ((toHecke_eq_zero_iff a z t).mp ht)
      rw [HeckeAlgebraB.finrank_center_eq_of_algEquiv (AlgEquiv.ofBijective (toHecke a z k) hbij),
        hH k hk]
      have h0 : k / 2 = 0 := by omega
      rw [h0]
      simp
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have := hss (k + 2) hk
      have : FiniteDimensional F (BMWAlgebraB F a z (k + 2)) := finite a z (k + 2)
      have hδ' : (delta a z)⁻¹ * delta a z = 1 := inv_mul_cancel₀ hδ
      set f : BMWAlgebraB F a z (k + 2) := (delta a z)⁻¹ • eLast a z k with hfdef
      have hef : eLast a z k = delta a z • f := by
        rw [hfdef, smul_smul, mul_inv_cancel₀ hδ, one_smul]
      have hf : f * f = f := by
        rw [hfdef, smul_mul_smul_comm, e_mul_e, smul_smul, mul_assoc, hδ', mul_one]
      have hcomm : ∀ u : BMWAlgebraB F a z k,
          f * incl a z (Nat.le_add_right k 2) u = incl a z (Nat.le_add_right k 2) u * f := by
        intro u
        rw [hfdef, smul_mul_assoc, mul_smul_comm, ((commute_incl_last a z k u).2).eq]
      have hii : ∀ u : BMWAlgebraB F a z k,
          incl a z (Nat.le_succ (k + 1)) (incl a z (Nat.le_succ k) u) =
            incl a z (Nat.le_add_right k 2) u := fun u => incl_incl a z _ _ u
      -- the kernel of the map to the Hecke algebra is the ideal generated by `f`
      have hker : ∀ t, toHecke a z (k + 2) t = 0 ↔
          t ∈ Submodule.span F {x | ∃ y z' : BMWAlgebraB F a z (k + 2), x = y * f * z'} := by
        intro t
        rw [toHecke_eq_zero_iff]
        constructor
        · intro ht
          have ht2 := span_mul_e_mul_le_span_incl_mul_eLast_mul_incl a z k ht
          refine Submodule.span_le.mpr ?_ ht2
          rintro _ ⟨x, y, rfl⟩
          rw [hef, mul_smul_comm, smul_mul_assoc]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩)
        · intro ht
          refine Submodule.span_le.mpr ?_ ht
          rintro _ ⟨y, z', rfl⟩
          rw [hfdef, mul_smul_comm, smul_mul_assoc]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, z', Fin.last k, rfl⟩)
      -- the corner at `f` is the algebra on `k` strands
      let j : BMWAlgebraB F a z k →ₗ[F] BMWAlgebraB F a z (k + 2) :=
        (LinearMap.mulRight F f).comp (incl a z (Nat.le_add_right k 2)).toLinearMap
      have hjdef : ∀ u, j u = incl a z (Nat.le_add_right k 2) u * f := fun u => rfl
      have hj : Function.Injective j := by
        rw [injective_iff_map_eq_zero]
        intro u hu
        rw [hjdef, hfdef, mul_smul_comm] at hu
        have hu2 : incl a z (Nat.le_add_right k 2) u * eLast a z k = 0 := by
          have := congrArg (fun x => delta a z • x) hu
          simpa [smul_smul, mul_inv_cancel₀ hδ] using this
        exact hinj k hk u hu2
      have hj1 : j 1 = f := by rw [hjdef, map_one, one_mul]
      have hjmul : ∀ x y, j (x * y) = j x * j y := by
        intro x y
        rw [hjdef, hjdef, hjdef, map_mul]
        calc incl a z (Nat.le_add_right k 2) x * incl a z (Nat.le_add_right k 2) y * f
            = incl a z (Nat.le_add_right k 2) x * incl a z (Nat.le_add_right k 2) y * (f * f) := by
              rw [hf]
          _ = incl a z (Nat.le_add_right k 2) x * (incl a z (Nat.le_add_right k 2) y * f) * f := by
              simp only [mul_assoc]
          _ = incl a z (Nat.le_add_right k 2) x * (f * incl a z (Nat.le_add_right k 2) y) * f := by
              rw [hcomm]
          _ = _ := by simp only [mul_assoc]
      have hleft : ∀ x : BMWAlgebraB F a z (k + 2),
          eLast a z k * x ∈ SandwichIdeal.sandwich (incl a z (Nat.le_succ (k + 1)))
            (eLast a z k) := by
        intro x
        refine span_mul_e_mul_le_span_incl_mul_eLast_mul_incl a z k
          (Submodule.subset_span ⟨1, x, Fin.last k, ?_⟩)
        rw [one_mul]
      have hjrange : ∀ t : BMWAlgebraB F a z (k + 2), f * t * f ∈ LinearMap.range j := by
        intro t
        obtain ⟨u, hu⟩ := SandwichIdeal.exists_mul_mul_eq (i := incl a z (Nat.le_succ k))
          (exists_eLast_mul_incl_mul_eLast a z k) hδ (e_mul_e a z (n := k + 2) (Fin.last k))
          hleft t
        rw [hii] at hu
        refine ⟨(delta a z)⁻¹ • u, ?_⟩
        rw [hjdef, map_smul, smul_mul_assoc, hfdef, smul_mul_assoc, mul_smul_comm,
          mul_smul_comm, smul_mul_assoc, hu]
      rw [CornerCenter.finrank_center_eq_add_of_corner f hf (toHecke a z (k + 2))
        (toHecke_surjective a z) hker j hj hj1 hjmul hjrange, hH (k + 2) hk,
        ih k (by omega) (by omega)]
      have h2 : (k + 2) / 2 + 1 = (k / 2 + 1) + 1 := by omega
      rw [h2, Finset.sum_range_succ' _ (k / 2 + 1), add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have : k + 2 - 2 * (j + 1) = k - 2 * j := by omega
      rw [this]

end Tower

/-- The number of pairs of a `k ≤ n / 2` and a partition of `n - 2 k`. -/
theorem card_sigma_partition (n : ℕ) :
    Fintype.card (Σ k : Fin (n / 2 + 1), Nat.Partition (n - 2 * k)) =
      ∑ j ∈ Finset.range (n / 2 + 1), Fintype.card (Nat.Partition (n - 2 * j)) := by
  rw [Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun k => Fintype.card (Nat.Partition (n - 2 * k))) (n / 2 + 1)]

end BMWAlgebraB

namespace BMW

open BMWAlgebraB Module Polynomial

/-- The loop value of the odd orthogonal datum at a real `q > 1` is not zero. -/
theorem loopValue_unit_iter_ne_zero (q : ℝ) (hq : 1 < q) (hqC : (q : ℂ) ≠ 0)
    (hzC : (q : ℂ) ^ 2 - 1 ≠ 0) (m : ℕ) :
    ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).loopValue ≠ 0 := by
  have hw : 0 < q - q⁻¹ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    linarith
  have hQ : (1 : ℝ) ≤ q ^ (2 * m) := one_le_pow₀ hq.le
  have hQi : (q ^ (2 * m))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ
  have hpos : 0 < 1 + (q ^ (2 * m) - (q ^ (2 * m))⁻¹) / (q - q⁻¹) := by
    have : 0 ≤ (q ^ (2 * m) - (q ^ (2 * m))⁻¹) / (q - q⁻¹) := div_nonneg (by linarith) hw.le
    linarith
  have h : ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).loopValue =
      ((1 + (q ^ (2 * m) - (q ^ (2 * m))⁻¹) / (q - q⁻¹) : ℝ) : ℂ) := by
    rw [Datum.loopValue, Datum.iter_q, Datum.iter_a]
    change 1 + (1 * (q : ℂ) ^ (2 * m) - (1 * (q : ℂ) ^ (2 * m))⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹) = _
    push_cast
    ring
  rw [h]
  exact Complex.ofReal_ne_zero.2 hpos.ne'

/-- For every `n` there is a nonzero polynomial `G` such that for every `q ≠ 0` with
`G (q ^ 2) ≠ 0` the centres of the Hecke algebras on `k ≤ n` strands with the relation
`T ^ 2 = i (q - q⁻¹) T - 1` have dimension the number of partitions of `k`. -/
theorem exists_polynomial_finrank_center_hecke (n : ℕ) :
    ∃ G : ℂ[X], G ≠ 0 ∧ ∀ q : ℂ, q ≠ 0 → G.eval (q ^ 2) ≠ 0 → ∀ k ≤ n,
      finrank ℂ (Subalgebra.center ℂ
        (HeckeAlgebraB ℂ (Complex.I * (q - q⁻¹)) (-1) k)) = Fintype.card (Nat.Partition k) := by
  choose f₀ hf₀ hf using fun k => HeckeAlgebraB.exists_forall_isSemisimpleRing_and_finrank_center ℂ k
  refine ⟨∏ k ∈ Finset.range (n + 1), f₀ k, fun h => ?_, fun q hq hG k hk => ?_⟩
  · have h1 := congrArg (eval 1) h
    rw [eval_prod, eval_zero, Finset.prod_eq_zero_iff] at h1
    obtain ⟨k, -, hk⟩ := h1
    exact hf₀ k hk
  · rw [eval_prod] at hG
    have hk' : (f₀ k).eval (q ^ 2) ≠ 0 := fun h0 =>
      hG (Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) h0)
    obtain ⟨-, h2⟩ := hf k (q ^ 2) hk'
    have hc : -(Complex.I * q) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hq)
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have E : HeckeAlgebraB ℂ (Complex.I * (q - q⁻¹)) (-1) k ≃ₐ[ℂ]
        HeckeAlgebraB ℂ (q ^ 2 - 1) (q ^ 2) k :=
      (HeckeAlgebraB.rescale k (Units.mk0 _ hc) (Complex.I * (q - q⁻¹)) (-1)).trans
        (HeckeAlgebraB.congrParam k (by
          rw [Units.val_mk0]
          field_simp
          linear_combination (-(q ^ 2) + 1) * hI) (by
          rw [Units.val_mk0]
          linear_combination (-(q ^ 2)) * hI))
    rw [HeckeAlgebraB.finrank_center_eq_of_algEquiv E, h2, Nat.card_eq_fintype_card]

/-- Evaluation of a polynomial in two variables at a point, as evaluation in the first variable
of the polynomial whose coefficients are evaluated at the second coordinate. -/
theorem eval_pair_eq (x y : ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval ![x, y] p =
      ((MvPolynomial.finSuccEquiv ℂ 1 p).map (MvPolynomial.eval ![y])).eval x :=
  MvPolynomial.eval_eq_eval_mv_eval' ![y] x p

/-- The points `(-i q ^ (2 m), i (q - q⁻¹))`, for `q` in an infinite set of real numbers greater
than one and `m ≥ n`, are dense for polynomials: a nonzero polynomial in two variables does not
vanish at all of them. -/
theorem exists_eval_ne_zero_of_infinite (p : MvPolynomial (Fin 2) ℂ) (hp : p ≠ 0) (S : Set ℝ)
    (hS : S.Infinite) (hS1 : ∀ q ∈ S, 1 < q) (n : ℕ) :
    ∃ q ∈ S, ∃ m, n ≤ m ∧ MvPolynomial.eval
      ![-(Complex.I * (q : ℂ) ^ (2 * m)), Complex.I * ((q : ℂ) - (q : ℂ)⁻¹)] p ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hp
  apply (MvPolynomial.finSuccEquiv ℂ 1).injective
  rw [map_zero]
  -- for `q` in `S` the specialised polynomial has infinitely many roots
  have h1 : ∀ q ∈ S, (MvPolynomial.finSuccEquiv ℂ 1 p).map
      (MvPolynomial.eval ![Complex.I * ((q : ℂ) - (q : ℂ)⁻¹)]) = 0 := by
    intro q hq
    have hq1 := hS1 q hq
    have hq0 : (0 : ℝ) < q := by linarith
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinj : Function.Injective fun m : ℕ => -(Complex.I * (q : ℂ) ^ (2 * (n + m))) := by
      intro m m' h
      simp only [neg_inj] at h
      have h2 := mul_left_cancel₀ Complex.I_ne_zero h
      have h3 : q ^ (2 * (n + m)) = q ^ (2 * (n + m')) := by exact_mod_cast h2
      have h4 := pow_right_injective₀ hq0 hq1.ne' h3
      omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨m, rfl⟩
    change Polynomial.eval _ _ = 0
    rw [← eval_pair_eq]
    exact hall q hq (n + m) (by omega)
  -- hence every coefficient vanishes on an infinite set
  have hzinj : Set.InjOn (fun q : ℝ => Complex.I * ((q : ℂ) - (q : ℂ)⁻¹)) S := by
    intro q hq q' hq' h
    have hq1 := hS1 q hq
    have hq1' := hS1 q' hq'
    have h2 := mul_left_cancel₀ Complex.I_ne_zero h
    have h3 : q - q⁻¹ = q' - q'⁻¹ := by exact_mod_cast h2
    have hq0 : q ≠ 0 := by linarith
    have hq0' : q' ≠ 0 := by linarith
    field_simp at h3
    have h4 : (q - q') * (q * q' + 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp h4 with h5 | h5
    · linarith
    · nlinarith
  refine Polynomial.ext fun j => ?_
  rw [Polynomial.coeff_zero]
  refine MvPolynomial.funext_set
    (fun _ : Fin 1 => (fun q : ℝ => Complex.I * ((q : ℂ) - (q : ℂ)⁻¹)) '' S)
    (fun _ => hS.image hzinj) fun x hx => ?_
  obtain ⟨q, hq, hqx⟩ := hx 0 (Set.mem_univ 0)
  have hx' : x = ![Complex.I * ((q : ℂ) - (q : ℂ)⁻¹)] := by
    funext i
    fin_cases i
    exact hqx.symm
  have h2 := congrArg (fun P : ℂ[X] => P.coeff j) (h1 q hq)
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h2
  rw [hx', map_zero]
  exact h2

/-- The real numbers `q > 1` at which a nonzero polynomial in `q ^ 2` does not vanish form an
infinite set. -/
theorem infinite_setOf_one_lt_eval_sq_ne_zero (G : ℂ[X]) (hG : G ≠ 0) :
    {q : ℝ | 1 < q ∧ G.eval ((q : ℂ) ^ 2) ≠ 0}.Infinite := by
  have hfin : {q : ℝ | 1 < q ∧ G.eval ((q : ℂ) ^ 2) = 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun q : ℝ => (q : ℂ) ^ 2) ?_ ?_
    · refine (G.roots.toFinset.finite_toSet).subset ?_
      rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_roots hG).mpr hq
    · rintro q ⟨hq, -⟩ q' ⟨hq', -⟩ h
      have h1 : (q : ℂ) ^ 2 = (q' : ℂ) ^ 2 := h
      have h2 : q ^ 2 = q' ^ 2 := by exact_mod_cast h1
      nlinarith
  have hdiff := (Set.Ioi_infinite (1 : ℝ)).sdiff hfin
  refine hdiff.mono ?_
  rintro q ⟨hq, hq2⟩
  exact ⟨hq, fun h => hq2 ⟨hq, h⟩⟩

end BMW

namespace BMW

open BMWAlgebraB Module

/-- At `a = -i q ^ (2 m)` and `z = i (q - q⁻¹)`, for real `q > 1`, the tensor representation of
the `m`-th odd orthogonal datum is injective on the algebras on `n ≤ m` strands, by
`BMWAlgebraB.injective_of_tower` with the Markov trace of the datum. -/
theorem rep_injective_of_real (q : ℝ) (hq : 1 < q) (hqC : (q : ℂ) ≠ 0)
    (hzC : (q : ℂ) ^ 2 - 1 ≠ 0) (m n : ℕ) (hnm : n ≤ m) (a z : ℂˣ)
    (ha' : (a : ℂ) = -(Complex.I * ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).a))
    (hz' : (z : ℂ) = Complex.I * (((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).q -
      ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).q⁻¹)) :
    ∀ k ≤ n, Function.Injective
      (((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).rep (Pi.basisFun ℂ (Idx Unit m)) Complex.I
        Complex.I_mul_I a z ha' hz' k) := by
  have hloop := loopValue_unit_iter_ne_zero q hq hqC hzC m
  refine injective_of_tower a z
    (fun k => (((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).rep (Pi.basisFun ℂ (Idx Unit m))
      Complex.I Complex.I_mul_I a z ha' hz' k).toRingHom)
    (fun k => ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).markovTrace (Pi.basisFun ℂ (Idx Unit m))
      Complex.I Complex.I_mul_I a z ha' hz' k) n ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k x hx
    rw [Datum.markovTrace_apply]
    have hx' : ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).rep (Pi.basisFun ℂ (Idx Unit m))
        Complex.I Complex.I_mul_I a z ha' hz' k x = 0 := hx
    rw [hx', zero_mul, map_zero, mul_zero]
  · intro k x y
    exact Datum.markovTrace_mul_comm _ _ _ _ _ _ _ _ k x y
  · intro k x
    exact Datum.markovTrace_mul_e _ _ _ _ _ _ _ _ hloop k x
  · intro k u hu
    exact Datum.rep_eq_zero_of_rep_incl_mul_eLast _ _ _ _ _ _ _ _ hloop k u hu
  · intro k _ c hc
    exact exists_markovTrace_mul_ne_zero q hq hqC hzC m a z ha' hz' hloop k c hc
  · intro k _ hk
    exact isSemisimpleRing_of_rep_injective q hq hqC hzC m a z ha' hz' k hk
  · intro k hk t ht
    exact Datum.toHecke_eq_zero_of_iter_rep_eq_zero _ m _ _ _ a z ha' hz' (hk.trans hnm) t ht

/-- **Semisimplicity at the points of the odd orthogonal family.** For a real number `q > 1` and
`n ≤ m`, the Birman–Murakami–Wenzl algebra on `n` strands over `ℂ` with parameters
`a = -i q ^ (2 m)` and `z = i (q - q⁻¹)` is semisimple, and its centre has dimension
`∑ j ≤ n / 2, p (n - 2 j)`, provided the centres of the Hecke quotients on `k ≤ n` strands have
dimension `p k`.  The tensor representations of the `m`-th odd orthogonal datum are injective on
the algebras on `k ≤ n` strands, by `BMW.rep_injective_of_real`. -/
theorem isSemisimpleRing_and_finrank_center_of_real (q : ℝ) (hq : 1 < q) (m n : ℕ) (hnm : n ≤ m)
    (a z : ℂˣ) (ha : (a : ℂ) = -(Complex.I * (q : ℂ) ^ (2 * m)))
    (hz : (z : ℂ) = Complex.I * ((q : ℂ) - (q : ℂ)⁻¹))
    (hH : ∀ k ≤ n, finrank ℂ (Subalgebra.center ℂ (HeckeAlgebraB ℂ (z : ℂ) (-1) k)) =
      Fintype.card (Nat.Partition k)) :
    IsSemisimpleRing (BMWAlgebraB ℂ a z n) ∧
      finrank ℂ (Subalgebra.center ℂ (BMWAlgebraB ℂ a z n)) =
        ∑ j ∈ Finset.range (n / 2 + 1), Fintype.card (Nat.Partition (n - 2 * j)) := by
  have hq0 : q ≠ 0 := by linarith
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq0
  have hzC : (q : ℂ) ^ 2 - 1 ≠ 0 := by
    have h : q ^ 2 - 1 ≠ 0 := by nlinarith
    exact_mod_cast h
  have hloop := loopValue_unit_iter_ne_zero q hq hqC hzC m
  have ha' : (a : ℂ) = -(Complex.I * ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).a) := by
    rw [Datum.iter_a]
    change (a : ℂ) = -(Complex.I * (1 * (q : ℂ) ^ (2 * m)))
    rw [one_mul]
    exact ha
  have hz' : (z : ℂ) = Complex.I * (((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).q -
      ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).q⁻¹) := by
    rw [Datum.iter_q]
    exact hz
  have hδ : delta a z ≠ 0 := by
    rw [Datum.delta_kauffman _ Complex.I Complex.I_mul_I a z ha' hz']
    exact neg_ne_zero.mpr hloop
  have hinj := rep_injective_of_real q hq hqC hzC m n hnm a z ha' hz'
  have hss : ∀ k ≤ n, IsSemisimpleRing (BMWAlgebraB ℂ a z k) := fun k hk =>
    isSemisimpleRing_of_rep_injective q hq hqC hzC m a z ha' hz' k (hinj k hk)
  refine ⟨hss n le_rfl, finrank_center_of_tower a z hδ n hss ?_ hH n le_rfl⟩
  intro k hk u hu
  have h1 := Datum.rep_eq_zero_of_rep_incl_mul_eLast (Pi.basisFun ℂ (Idx Unit m))
    ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m) Complex.I Complex.I_mul_I a z ha' hz' hloop k u
    (by rw [hu, map_zero])
  exact (injective_iff_map_eq_zero _).mp (hinj k (by omega)) u h1

end BMW

namespace BMWAlgebraB

open Module

/-- **Good points are dense.** Every nonzero polynomial in the two parameters is nonzero at
some point where the Birman–Murakami–Wenzl algebra on `n` strands over `ℂ` is semisimple with a
centre of dimension the number of pairs of a `k ≤ n / 2` and a partition of `n - 2 k`. -/
theorem exists_eval_ne_zero_and_isSemisimpleRing (n : ℕ) (p : MvPolynomial (Fin 2) ℂ)
    (hp : p ≠ 0) :
    ∃ l m : ℂˣ, MvPolynomial.eval ![(l : ℂ), (m : ℂ)] p ≠ 0 ∧
      IsSemisimpleRing (BMWAlgebraB ℂ l m n) ∧
        finrank ℂ (Subalgebra.center ℂ (BMWAlgebraB ℂ l m n)) =
          Fintype.card (Σ k : Fin (n / 2 + 1), Nat.Partition (n - 2 * k)) := by
  obtain ⟨G, hG, hGk⟩ := BMW.exists_polynomial_finrank_center_hecke n
  obtain ⟨q, ⟨hq1, hqG⟩, m, hnm, hpq⟩ := BMW.exists_eval_ne_zero_of_infinite p hp _
    (BMW.infinite_setOf_one_lt_eval_sq_ne_zero G hG) (fun q hq => hq.1) n
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hl0 : -(Complex.I * (q : ℂ) ^ (2 * m)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ hq0))
  have hm0 : Complex.I * ((q : ℂ) - (q : ℂ)⁻¹) ≠ 0 := by
    refine mul_ne_zero Complex.I_ne_zero ?_
    have h : q - q⁻¹ ≠ 0 := by
      have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
      linarith
    exact_mod_cast h
  obtain ⟨hss, hrank⟩ := BMW.isSemisimpleRing_and_finrank_center_of_real q hq1 m n hnm
    (Units.mk0 _ hl0) (Units.mk0 _ hm0) rfl rfl (fun k hk => hGk q hq0 hqG k hk)
  exact ⟨Units.mk0 _ hl0, Units.mk0 _ hm0, hpq, hss, by rw [hrank, card_sigma_partition]⟩

/-- **Generic semisimplicity of the Birman–Murakami–Wenzl algebra.** For every `n` there is a
nonzero polynomial `f` in two variables such that for all nonzero parameters `l`, `m` with
`f (l, m) ≠ 0` the Birman–Murakami–Wenzl algebra on `n` strands over `ℂ` is semisimple and has a
complete list without repetition of simple modules indexed by the pairs of a `k ≤ n / 2` and a
partition of `n - 2 k`. -/
theorem generic_semisimple_classification.{v} (n : ℕ) :
    ∃ f : MvPolynomial (Fin 2) ℂ, f ≠ 0 ∧
      ∀ l m : ℂˣ, MvPolynomial.eval ![(l : ℂ), (m : ℂ)] f ≠ 0 →
        IsSemisimpleRing (BMWAlgebraB ℂ l m n) ∧
        ∃ V : (Σ k : Fin (n / 2 + 1), Nat.Partition (n - 2 * k)) →
            ModuleCat.{0} (BMWAlgebraB ℂ l m n),
          (∀ i, IsSimpleModule (BMWAlgebraB ℂ l m n) (V i)) ∧
          (∀ i j, Nonempty (V i ≃ₗ[BMWAlgebraB ℂ l m n] V j) → i = j) ∧
          ∀ (M : Type v) [AddCommGroup M] [Module (BMWAlgebraB ℂ l m n) M],
            IsSimpleModule (BMWAlgebraB ℂ l m n) M →
              ∃ i, Nonempty (M ≃ₗ[BMWAlgebraB ℂ l m n] V i) :=
  generic_semisimple_classification_of_dense ℂ n (exists_eval_ne_zero_and_isSemisimpleRing n)

end BMWAlgebraB
