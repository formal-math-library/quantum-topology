/-
The roots of nearby polynomials lie in the same closed sets.
-/
import Canon.Lemmas.SymmetricProduct.Count
import Canon.Lemmas.SymmetricProduct.Vieta

/-!
# Roots of nearby polynomials in closed sets

If a monic polynomial is nearer to `∏ i, (X - a i)` than this is to zero outside some closed sets,
then disjoint closed sets contain as many roots of one as of the other (Rouché).

## Main results

* `MonicRoots.exists_prod_X_sub_C_of_norm_lt`: the roots can be numbered accordingly.
-/

open Polynomial Set SymmetricProductSpace

namespace MonicRoots

/-- **Roots of nearby polynomials in closed sets**: if the sets `B i` with different `f i` are
disjoint, then a polynomial near `∏ i, (X - a i)` outside these sets has as many roots as this one
in the sets with one value of `f`. -/
theorem exists_prod_X_sub_C_of_norm_lt {m : ℕ} {κ : Type*} {a : Fin m → ℂ} {B : Fin m → Set ℂ}
    (hB : ∀ i, IsClosed (B i)) (ha : ∀ i, a i ∈ B i) (f : Fin m → κ)
    (hd : ∀ i j, f i ≠ f j → Disjoint (B i) (B j)) {Q : ℂ[X]} (hQ : Q.Monic) (hQm : Q.natDegree = m)
    (h : ∀ z, (∀ i, z ∉ B i) → ‖Q.eval z - ∏ i, (z - a i)‖ < ‖∏ i, (z - a i)‖) :
    ∃ y : Fin m → ℂ, Q = ∏ i, (X - C (y i)) ∧ ∀ i, ∃ j, f j = f i ∧ y i ∈ B j := by
  classical
  set P : ℂ[X] := ∏ i, (X - C (a i)) with hPdef
  have hP : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)
  have hPm : P.natDegree = m := by
    simp [hPdef, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
  have hPe (z : ℂ) : P.eval z = ∏ i, (z - a i) := by simp [hPdef, eval_prod]
  let e (t : ℝ) (k : Fin m) : ℂ := P.coeff k + t * (Q.coeff k - P.coeff k)
  have he : Continuous e := by fun_prop
  let M (t : ℝ) : SymmetricProductSpace ℂ m := ofCoefficients (fun z => z) (e t)
  have hM : Continuous M := continuous_ofCoefficients_id.comp he
  have heval (t : ℝ) (z : ℂ) :
      (monicPolynomial (e t)).eval z = P.eval z + t * (Q.eval z - P.eval z) := by
    conv_rhs => rw [← monicPolynomial_coeff hP hPm, ← monicPolynomial_coeff hQ hQm]
    simp only [eval_monicPolynomial, e, add_mul, Finset.sum_add_distrib, mul_sub, sub_mul,
      Finset.sum_sub_distrib, mul_add, Finset.mul_sum, mul_assoc]
    ring
  have hroots (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∀ z ∈ points (M t), ∃ i, z ∈ B i := by
    intro z hz
    by_contra! hcon
    have h1 := h z hcon
    rw [points_ofCoefficients, Multiset.map_id', mem_roots_monicPolynomial, heval, hPe] at hz
    have h2 := congrArg norm (eq_neg_of_add_eq_zero_left hz)
    rw [norm_neg, norm_mul, Complex.norm_of_nonneg ht.1] at h2
    nlinarith [ht.1, ht.2, norm_nonneg (Q.eval z - ∏ i, (z - a i))]
  -- the number of roots in the sets of a class is constant
  have hcount (k : κ) : ∃ U : Set ℂ, (∀ i, ∀ z ∈ B i, z ∈ U ↔ f i = k) ∧
      (points (M 0)).countP (· ∈ U) = (points (M 1)).countP (· ∈ U) := by
    obtain ⟨U, V, hU, hV, hAU, hAV, hUV⟩ := normal_separation
      (s := ⋃ i ∈ {i | f i = k}, B i) (t := ⋃ i ∈ {i | f i ≠ k}, B i)
      ((toFinite _).isClosed_biUnion fun i _ => hB i)
      ((toFinite _).isClosed_biUnion fun i _ => hB i)
      (disjoint_iUnion₂_left.2 fun i hi => disjoint_iUnion₂_right.2 fun j hj =>
        hd i j fun hij => hj (hij.symm.trans hi))
    have hiff (i : Fin m) (z : ℂ) (hz : z ∈ B i) : z ∈ U ↔ f i = k := by
      refine ⟨fun hzU => ?_, fun hi => hAU (mem_biUnion (s := {i | f i = k}) hi hz)⟩
      by_contra hi
      exact disjoint_left.1 hUV hzU (hAV (mem_biUnion (s := {i | f i ≠ k}) hi hz))
    refine ⟨U, hiff, isPreconnected_Icc.constant
      (f := fun t => (points (M t)).countP (· ∈ U)) (fun t ht => ?_) (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one)⟩
    have hev := hM.continuousAt.eventually (eventually_countP_eq hU hV hUV (M := M t) fun z hz => by
      obtain ⟨i, hi⟩ := hroots t ht z hz
      by_cases hk : f i = k
      exacts [Or.inl ((hiff i z hi).2 hk), Or.inr (hAV (mem_biUnion (s := {i | f i ≠ k}) hk hi))])
    exact (continuousAt_const.congr (hev.mono fun _ h => h.symm)).continuousWithinAt
  have hpts (q : Fin m → ℂ) : points (mk q) = Finset.univ.val.map q := by
    rw [points_mk, ← Fin.univ_val_map]
  obtain ⟨p, hp⟩ := mk_surjective (M 1)
  have hroot (t : ℝ) : (monicPolynomial (e t)).roots = points (M t) := by
    rw [points_ofCoefficients, Multiset.map_id']
  have h0 : points (M 0) = Finset.univ.val.map a := by
    have : monicPolynomial (e 0) = P := by
      simp only [e, Complex.ofReal_zero, zero_mul, add_zero]
      exact monicPolynomial_coeff hP hPm
    rw [← hroot, this, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map a), Multiset.map_map]
    rfl
  have hpQ : Q = ∏ i, (X - C (p i)) := by
    have : monicPolynomial (e 1) = Q := by
      simp only [e, Complex.ofReal_one, one_mul, add_sub_cancel]
      exact monicPolynomial_coeff hQ hQm
    rw [← this, ← prod_roots_monicPolynomial, hroot, ← hp, hpts, Multiset.map_map]
    rfl
  choose g hg using fun j => hroots 1 (right_mem_Icc.2 zero_le_one) (p j)
    (hp ▸ mem_points_mk.2 ⟨j, rfl⟩)
  have hcard (k : κ) : Nonempty ({i // f i = k} ≃ {j // f (g j) = k}) := by
    obtain ⟨U, hU, h⟩ := hcount k
    rw [h0, ← hp, hpts, Multiset.countP_map, Multiset.countP_map] at h
    simp only [hU _ _ (ha _), hU _ _ (hg _)] at h
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h
  let σ : Fin m ≃ Fin m := Equiv.ofFiberEquiv fun k => (hcard k).some
  have hσ (i : Fin m) : f (g (σ i)) = f i :=
    Equiv.ofFiberEquiv_map (f := f) (g := fun j => f (g j)) (fun k => (hcard k).some) i
  refine ⟨p ∘ σ, ?_, fun i => ⟨g (σ i), hσ i, hg _⟩⟩
  rw [hpQ]
  exact (Equiv.prod_comp σ fun i => X - C (p i)).symm

end MonicRoots
