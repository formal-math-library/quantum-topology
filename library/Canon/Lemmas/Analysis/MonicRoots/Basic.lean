/-
The roots of monic complex polynomials, located in discs.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Roots of monic polynomials

The monic polynomial of degree `n` with the lower coefficients `c` is the function
`MonicRoots.eval c`, and `MonicRoots.IsRoots c U` says that `U` lists its roots with multiplicity.
If the polynomial is small at a point, one of its roots is near that point; if every one of `n`
disjoint discs contains a root, the roots are simple, one in each disc, and along a connected
parameter the root in each disc keeps its number.

## Main results

* `MonicRoots.exists_isRoots`: a monic polynomial has `n` roots with multiplicity.
* `MonicRoots.exists_norm_sub_lt`: a root is near a point at which the polynomial is small.
* `MonicRoots.exists_equiv_of_disc`: one root in each of `n` disjoint discs.
* `MonicRoots.exists_equiv_of_disc_on`: along a connected parameter the labelling is constant.
-/

open Polynomial Finset

namespace MonicRoots

variable {n : ℕ}

/-- The monic polynomial function `u ↦ uⁿ + ∑ cₗ uˡ`. -/
noncomputable def eval (c : Fin n → ℂ) (u : ℂ) : ℂ := u ^ n + ∑ l, c l * u ^ (l : ℕ)

/-- The derivative in `u` of `uⁿ + ∑ cₗ uˡ`. -/
noncomputable def evalDeriv (c : Fin n → ℂ) (u : ℂ) : ℂ :=
  n * u ^ (n - 1) + ∑ l, c l * ((l : ℕ) * u ^ ((l : ℕ) - 1))

/-- The numbers `U b` are the roots, with multiplicity, of `uⁿ + ∑ cₗ uˡ`. -/
def IsRoots (c : Fin n → ℂ) (U : Fin n → ℂ) : Prop := ∀ u, eval c u = ∏ b, (u - U b)

/-- The derivative of the polynomial function. -/
theorem hasDerivAt_eval (c : Fin n → ℂ) (u : ℂ) : HasDerivAt (eval c) (evalDeriv c u) u := by
  refine ((hasDerivAt_pow n u).add ?_)
  exact HasDerivAt.fun_sum fun l _ => (hasDerivAt_pow (l : ℕ) u).const_mul (c l)

/-- The polynomial with the coefficients `c`, as a polynomial. -/
theorem eval_toPolynomial (c : Fin n → ℂ) (u : ℂ) :
    (X ^ n + ∑ l, C (c l) * X ^ (l : ℕ)).eval u = eval c u := by
  simp [eval, Polynomial.eval_finsetSum]

/-- A monic polynomial of degree `n` has `n` roots, counted with multiplicity. -/
theorem exists_isRoots (c : Fin n → ℂ) : ∃ U, IsRoots c U := by
  set p : ℂ[X] := X ^ n + ∑ l, C (c l) * X ^ (l : ℕ) with hp
  have hlt := degree_sum_fin_lt c
  have hm : p.Monic := monic_X_pow_add hlt
  have hdeg : p.natDegree = n := by
    refine natDegree_eq_of_degree_eq_some ?_
    rw [hp, degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    exact hlt
  have hcard : p.roots.card = n := IsAlgClosed.card_roots_eq_natDegree.trans hdeg
  have hlen : p.roots.toList.length = n := by rw [Multiset.length_toList, hcard]
  refine ⟨fun b => p.roots.toList.get (b.cast hlen.symm), fun u => ?_⟩
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (hcard.trans hdeg.symm)
  have hu : Polynomial.eval u p =
      (Multiset.map ((fun q => Polynomial.eval u q) ∘ fun a => X - C a) p.roots).prod := by
    conv_lhs => rw [← hprod]
    rw [eval_multiset_prod, Multiset.map_map]
  rw [← eval_toPolynomial, ← hp, hu]
  conv_lhs => rw [← Multiset.coe_toList p.roots]
  rw [Multiset.map_coe, Multiset.prod_coe, ← List.ofFn_getElem_eq_map, List.prod_ofFn]
  simp only [Function.comp_apply, Polynomial.eval_sub, eval_X, eval_C, List.get_eq_getElem]
  exact Fintype.prod_equiv (finCongr hlen) _ _ fun b => rfl

/-- The zeros of the polynomial are the roots. -/
theorem IsRoots.eval_eq_zero_iff {c U : Fin n → ℂ} (h : IsRoots c U) {u : ℂ} :
    eval c u = 0 ↔ ∃ b, u = U b := by
  rw [h u, prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- The roots are zeros of the polynomial. -/
theorem IsRoots.eval_apply {c U : Fin n → ℂ} (h : IsRoots c U) (b : Fin n) : eval c (U b) = 0 :=
  h.eval_eq_zero_iff.2 ⟨b, rfl⟩

/-- A root is bounded by one plus the sum of the norms of the coefficients. -/
theorem norm_le_of_eval_eq_zero {c : Fin n → ℂ} {u : ℂ} (h : eval c u = 0) :
    ‖u‖ ≤ 1 + ∑ l, ‖c l‖ := by
  have hs : 0 ≤ ∑ l, ‖c l‖ := sum_nonneg fun _ _ => norm_nonneg _
  rcases le_or_gt ‖u‖ 1 with h1 | h1
  · linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eval] at h
  have hu : u ^ n = -∑ l, c l * u ^ (l : ℕ) := by
    rw [eval] at h
    linear_combination h
  have hle : ‖u‖ ^ n ≤ (∑ l, ‖c l‖) * ‖u‖ ^ (n - 1) := by
    rw [← norm_pow, hu, norm_neg, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (by omega)) (norm_nonneg _)
  have hsplit : ‖u‖ ^ n = ‖u‖ * ‖u‖ ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hsplit] at hle
  have hpos : 0 < ‖u‖ ^ (n - 1) := pow_pos (by linarith) _
  linarith [le_of_mul_le_mul_right hle hpos]

/-- The values of two monic polynomials differ by at most the sum of the differences of the
coefficients, times a bound for the powers of the point. -/
theorem norm_eval_sub_eval_le (c c' : Fin n → ℂ) {u : ℂ} {R : ℝ} (hR : 1 ≤ R) (hu : ‖u‖ ≤ R) :
    ‖eval c u - eval c' u‖ ≤ (∑ l, ‖c l - c' l‖) * R ^ n := by
  have h : eval c u - eval c' u = ∑ l, (c l - c' l) * u ^ (l : ℕ) := by
    simp only [eval, sub_mul, sum_sub_distrib]
    ring
  rw [h, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hu _).trans
    (pow_le_pow_right₀ hR l.2.le)) (norm_nonneg _)

/-- If a product of distances to the points `U b`, `b ∈ s`, is less than `η ^ card s`, one of
the distances is less than `η`. -/
theorem exists_norm_sub_lt_of_prod_lt {ι : Type*} {U : ι → ℂ} {x : ℂ} {η : ℝ} (hη : 0 ≤ η)
    {s : Finset ι} (h : ∏ b ∈ s, ‖x - U b‖ < η ^ s.card) : ∃ b ∈ s, ‖x - U b‖ < η := by
  by_contra! hcon
  exact absurd h (not_lt.2 (by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hη) hcon))

/-- A monic polynomial that is small at a point has a root near it. -/
theorem IsRoots.exists_norm_sub_lt {c U : Fin n → ℂ} (h : IsRoots c U) {x : ℂ} {η : ℝ}
    (hη : 0 ≤ η) (hx : ‖eval c x‖ < η ^ n) : ∃ b, ‖x - U b‖ < η := by
  rw [h x, norm_prod] at hx
  obtain ⟨b, -, hb⟩ := exists_norm_sub_lt_of_prod_lt hη
    (by rwa [card_univ, Fintype.card_fin] : _ < η ^ (univ : Finset (Fin n)).card)
  exact ⟨b, hb⟩

/-- If each of `n` disjoint discs contains one of `n` points, the points are distinct and there
is exactly one in each disc. -/
theorem exists_equiv_of_disc {U ρ : Fin n → ℂ} {d : Fin n → ℝ}
    (hd : ∀ a a', a ≠ a' → d a + d a' < ‖ρ a - ρ a'‖) (h : ∀ a, ∃ b, ‖U b - ρ a‖ ≤ d a) :
    Function.Injective U ∧ ∃ e : Fin n ≃ Fin n,
      ∀ a, ‖U (e a) - ρ a‖ ≤ d a ∧ ∀ b, ‖U b - ρ a‖ ≤ d a → b = e a := by
  choose g hg using h
  have hne : ∀ a a', a ≠ a' → U (g a) ≠ U (g a') := fun a a' hne he => by
    have h1 := hg a
    have h2 := hg a'
    rw [← he] at h2
    have h3 : ‖ρ a - ρ a'‖ ≤ d a + d a' :=
      (norm_sub_le_norm_sub_add_norm_sub _ (U (g a)) _).trans
        (add_le_add (by rwa [norm_sub_rev]) h2)
    linarith [hd a a' hne]
  have hinj : Function.Injective g := fun a a' he => by
    by_contra hne'
    exact hne a a' hne' (congrArg U he)
  let e : Fin n ≃ Fin n := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj)
  refine ⟨fun b b' hbb => ?_, e, fun a => ⟨hg a, fun b hb => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := e.surjective b
    obtain ⟨a', rfl⟩ := e.surjective b'
    by_contra hne'
    exact hne a a' (fun h => hne' (congrArg e h)) hbb
  · obtain ⟨a', rfl⟩ := e.surjective b
    by_contra hne'
    have haa : a ≠ a' := fun h => hne' (congrArg e h).symm
    have h3 : ‖ρ a - ρ a'‖ ≤ d a + d a' :=
      (norm_sub_le_norm_sub_add_norm_sub _ (U (g a')) _).trans
        (add_le_add (by rw [norm_sub_rev]; exact hb) (hg a'))
    linarith [hd a a' haa]

/-- Along a connected parameter, if `n` continuous disjoint discs each contain one of `n`
continuous points, the point in each disc keeps its number. -/
theorem exists_equiv_of_disc_on {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {U ρ : Fin n → X → ℂ} {d : Fin n → X → ℝ}
    (hU : ∀ b, ContinuousOn (U b) S) (hρ : ∀ a, ContinuousOn (ρ a) S)
    (hdc : ∀ a, ContinuousOn (d a) S)
    (hd : ∀ x ∈ S, ∀ a a', a ≠ a' → d a x + d a' x < ‖ρ a x - ρ a' x‖)
    (h : ∀ x ∈ S, ∀ a, ∃ b, ‖U b x - ρ a x‖ ≤ d a x) :
    ∃ e : Fin n ≃ Fin n, ∀ x ∈ S, ∀ a, ‖U (e a) x - ρ a x‖ ≤ d a x := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨Equiv.refl _, by simp⟩
  let E : X → (Fin n ≃ Fin n) := fun x =>
    if hx : x ∈ S then (exists_equiv_of_disc (hd x hx) (h x hx)).2.choose else Equiv.refl _
  have hE : ∀ x ∈ S, ∀ a, ‖U (E x a) x - ρ a x‖ ≤ d a x ∧
      ∀ b, ‖U b x - ρ a x‖ ≤ d a x → b = E x a := fun x hx => by
    simpa [E, hx] using (exists_equiv_of_disc (hd x hx) (h x hx)).2.choose_spec
  refine ⟨E x₀, fun x hx a => ?_⟩
  have hconst : E x a = E x₀ a := by
    refine IsPreconnected.constant hS (f := fun y => E y a) (fun y hy => ?_) hx hx₀
    have hev : ∀ b, b ≠ E y a → ∀ᶠ z in nhdsWithin y S, d a z < ‖U b z - ρ a z‖ := fun b hb => by
      have hlt : d a y < ‖U b y - ρ a y‖ := lt_of_not_ge fun hle => hb ((hE y hy a).2 b hle)
      exact (hdc a y hy).eventually_lt (((hU b y hy).sub (hρ a y hy)).norm) hlt
    have hall : ∀ᶠ z in nhdsWithin y S, ∀ b, b ≠ E y a → d a z < ‖U b z - ρ a z‖ :=
      Filter.eventually_all.2 fun b => by
        by_cases hb : b = E y a
        · exact Filter.Eventually.of_forall fun _ h' => absurd hb h'
        · exact (hev b hb).mono fun _ hz _ => hz
    refine (continuousWithinAt_const (b := E y a)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [hall, self_mem_nhdsWithin] with z hz hzS
    by_contra hne
    exact absurd (hE z hzS a).1 (not_le.2 (hz _ hne))
  rw [← hconst]
  exact (hE x hx a).1

/-- The derivative at a simple root does not vanish. -/
theorem IsRoots.evalDeriv_ne_zero {c U : Fin n → ℂ} (h : IsRoots c U)
    (hU : Function.Injective U) (b : Fin n) : evalDeriv c (U b) ≠ 0 := by
  have h1 : HasDerivAt (fun u => ∏ b, (u - U b))
      (∑ i, (∏ j ∈ univ.erase i, (U b - U j)) • (1 : ℂ)) (U b) :=
    HasDerivAt.fun_finsetProd fun i _ => (hasDerivAt_id (U b)).sub_const (U i)
  have h2 : HasDerivAt (fun u => ∏ b, (u - U b)) (evalDeriv c (U b)) (U b) := by
    simpa [funext h] using hasDerivAt_eval c (U b)
  rw [h2.unique h1, sum_eq_single b ?_ (by simp)]
  · rw [smul_eq_mul, mul_one, prod_ne_zero_iff]
    exact fun j hj => sub_ne_zero.2 fun he => (mem_erase.1 hj).1 (hU he).symm
  · intro i _ hib
    rw [prod_eq_zero (f := fun j => U b - U j) (mem_erase.2 ⟨Ne.symm hib, mem_univ b⟩)
      (sub_self (U b)), zero_smul]

/-- Distinct zeros, as many as the degree, are the roots. -/
theorem isRoots_of_injective {c U : Fin n → ℂ} (hU : Function.Injective U)
    (h : ∀ b, eval c (U b) = 0) : IsRoots c U := by
  obtain ⟨V, hV⟩ := exists_isRoots c
  choose g hg using fun b => hV.eval_eq_zero_iff.1 (h b)
  have hgb : Function.Bijective g := Finite.injective_iff_bijective.1 fun b b' hb =>
    hU ((hg b).trans ((congrArg V hb).trans (hg b').symm))
  intro u
  rw [hV u]
  exact (Fintype.prod_bijective g hgb _ _ fun b => by rw [hg b]).symm

end MonicRoots
