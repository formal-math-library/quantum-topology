/-
In-trees of a digraph with two marked edges out of every vertex, and their generating polynomial.
-/
import Canon.Lemmas.Combinatorics.MatrixTree
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The tree polynomial of a digraph with two edges out of every vertex

Let `tgt : Bool → V → V` give two edges out of every vertex of a finite set, of weights `w false`
and `w true`.  An in-tree at a root `r` chooses one of the two edges at every other vertex so that
every vertex reaches `r`.  The Laplacian of the digraph without the row and column of `r` has as
determinant the sum over the in-trees of the products of the weights
(`OutTree.det_submatrix_laplacian`).  With the weights `1` and `-T` the coefficient of `T ^ k` is
up to the sign `(-1) ^ k` the number of in-trees with `k` edges of the second kind
(`OutTree.coeff_det_submatrix_laplacian`).  Two in-trees are joined by changes at one vertex at a
time (`OutTree.exists_flip`), so these numbers are positive on an interval
(`OutTree.exists_inTree_of_between`).

This is the counting step of Crowell's proof that alternating links have alternating Alexander
polynomials.
-/

namespace OutTree

variable {V : Type*} [DecidableEq V] (tgt : Bool → V → V) (r : V)

/-- The choice of edges `φ` is an in-tree: along the chosen edges every vertex reaches `r`. -/
def IsInTree (φ : {v // v ≠ r} → Bool) : Prop :=
  ∀ u : {v // v ≠ r}, MatrixTree.Reaches (Prod.fst : V × Bool → V) (fun e => tgt e.2 e.1) r
    (fun u => ((u : V), φ u)) u

/-- The step of a choice of edges. -/
def step (φ : {v // v ≠ r} → Bool) (v : V) : V :=
  if h : v ≠ r then tgt (φ ⟨v, h⟩) v else v

/-- The step of a choice is that of the matrix-tree theorem. -/
theorem next_eq_step (φ : {v // v ≠ r} → Bool) :
    MatrixTree.next (Prod.fst : V × Bool → V) (fun e => tgt e.2 e.1) r (fun u => ((u : V), φ u)) =
      step tgt r φ := by
  funext v
  unfold MatrixTree.next step
  by_cases h : v ≠ r
  · rw [dif_pos h, dif_pos h]
    by_cases he : tgt (φ ⟨v, h⟩) v = v
    · simp [MatrixTree.inc, he]
    · simp [MatrixTree.inc, MatrixTree.other, he]
  · rw [dif_neg h, dif_neg h]

/-- A choice is an in-tree exactly when some iterate of its step sends each vertex to `r`. -/
theorem isInTree_iff (φ : {v // v ≠ r} → Bool) :
    IsInTree tgt r φ ↔ ∀ v, ∃ k, (step tgt r φ)^[k] v = r := by
  unfold IsInTree MatrixTree.Reaches
  rw [next_eq_step]
  constructor
  · intro h v
    by_cases hv : v = r
    · exact ⟨0, hv⟩
    · exact h ⟨v, hv⟩
  · exact fun h u => h u

variable {tgt r}

/-- A vertex outside `r` steps along its chosen edge. -/
theorem step_coe (φ : {v // v ≠ r} → Bool) (u : {v // v ≠ r}) :
    step tgt r φ u = tgt (φ u) u := by
  rw [step, dif_pos u.2]

/-- **Changing one edge.**  If `φ` and `ψ` are different in-trees, then at some vertex where they
differ the edge of `φ` may be changed to that of `ψ` and an in-tree results. -/
theorem exists_flip {φ ψ : {v // v ≠ r} → Bool} (hφ : IsInTree tgt r φ) (hψ : IsInTree tgt r ψ)
    (hne : φ ≠ ψ) :
    ∃ u, φ u ≠ ψ u ∧ IsInTree tgt r (Function.update φ u (ψ u)) := by
  classical
  rw [isInTree_iff] at hφ hψ
  -- Among the vertices where the choices differ take one nearest to the root along `ψ`.
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.1 hne
  have hex : ∃ k, ∃ u : {v // v ≠ r}, φ u ≠ ψ u ∧ (step tgt r ψ)^[k] (u : V) = r :=
    let ⟨k, hk⟩ := hψ u₀
    ⟨k, u₀, hu₀, hk⟩
  obtain ⟨u, hu, hk⟩ := Nat.find_spec hex
  have hmin := fun {j : ℕ} (hj : j < Nat.find hex) => Nat.find_min hex hj
  refine ⟨u, hu, (isInTree_iff tgt r _).2 fun v => ?_⟩
  -- Below the chosen vertex `ψ` and the new choice make the same steps.
  have key : ∀ (j : ℕ) (v : V), j < Nat.find hex → (step tgt r ψ)^[j] v = r →
      (step tgt r (Function.update φ u (ψ u)))^[j] v = r := by
    intro j
    induction j with
    | zero => exact fun v _ h => h
    | succ j ih =>
      intro v hj h
      rw [Function.iterate_succ_apply] at h ⊢
      have hs : step tgt r (Function.update φ u (ψ u)) v = step tgt r ψ v := by
        by_cases hv : v = r
        · simp [step, hv]
        · rw [step, step, dif_pos hv, dif_pos hv]
          by_cases hvu : (⟨v, hv⟩ : {v // v ≠ r}) = u
          · subst hvu
            rw [Function.update_self]
          · rw [Function.update_of_ne hvu]
            by_contra hc
            exact hmin hj ⟨⟨v, hv⟩, fun he => hc (by rw [he]), by
              rwa [Function.iterate_succ_apply]⟩
      rw [hs]
      exact ih _ (by omega) h
  have huReach : ∃ k, (step tgt r (Function.update φ u (ψ u)))^[k] (u : V) = r := by
    cases hN : Nat.find hex with
    | zero => rw [hN] at hk; exact absurd hk u.2
    | succ j =>
      rw [hN, Function.iterate_succ_apply, step_coe] at hk
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply, step_coe, Function.update_self]
      exact key j _ (by omega) hk
  obtain ⟨k, hk'⟩ := hφ v
  induction k generalizing v with
  | zero => exact ⟨0, hk'⟩
  | succ k ih =>
    by_cases hvu : v = u
    · rw [hvu]
      exact huReach
    · rw [Function.iterate_succ_apply] at hk'
      obtain ⟨j, hj⟩ := ih _ hk'
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      have hs : step tgt r (Function.update φ u (ψ u)) v = step tgt r φ v := by
        unfold step
        split_ifs with hv
        · rw [Function.update_of_ne fun h => hvu (congrArg Subtype.val h)]
        · rfl
      rw [hs]
      exact hj

variable [Fintype V]

/-- The number of edges of the second kind in a choice of edges. -/
def weightDegree (φ : {v // v ≠ r} → Bool) : ℕ :=
  (Finset.univ.filter fun u => φ u = true).card

/-- Changing one edge changes the number of edges of the second kind by at most one. -/
theorem weightDegree_update_le (φ : {v // v ≠ r} → Bool) (u : {v // v ≠ r}) (b : Bool) :
    weightDegree (Function.update φ u b) ≤ weightDegree φ + 1 := by
  unfold weightDegree
  refine (Finset.card_le_card ?_).trans (Finset.card_insert_le u _)
  intro v hv
  rw [Finset.mem_filter] at hv
  by_cases h : v = u
  · exact Finset.mem_insert.2 (Or.inl h)
  · rw [Function.update_of_ne h] at hv
    exact Finset.mem_insert_of_mem (Finset.mem_filter.2 hv)

/-- **No gaps.**  Between the numbers of second-kind edges of two in-trees every number is that of
an in-tree. -/
theorem exists_inTree_of_between {φ ψ : {v // v ≠ r} → Bool} (hφ : IsInTree tgt r φ)
    (hψ : IsInTree tgt r ψ) {m : ℕ} (h₁ : weightDegree φ ≤ m) (h₂ : m ≤ weightDegree ψ) :
    ∃ χ, IsInTree tgt r χ ∧ weightDegree χ = m := by
  classical
  suffices h : ∀ (d : ℕ) (φ : {v // v ≠ r} → Bool), IsInTree tgt r φ →
      (Finset.univ.filter fun u => φ u ≠ ψ u).card ≤ d → weightDegree φ ≤ m →
        ∃ χ, IsInTree tgt r χ ∧ weightDegree χ = m from
    h _ φ hφ le_rfl h₁
  intro d
  induction d with
  | zero =>
    intro φ hφ hd hle
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hd
    have he : φ = ψ := funext fun u => not_not.1 (hd (Finset.mem_univ u))
    exact ⟨φ, hφ, le_antisymm hle (he ▸ h₂)⟩
  | succ d ih =>
    intro φ hφ hd hle
    rcases eq_or_lt_of_le hle with he | hlt
    · exact ⟨φ, hφ, he⟩
    have hne : φ ≠ ψ := fun he => by subst he; omega
    obtain ⟨u, hu, hu'⟩ := exists_flip hφ hψ hne
    refine ih _ hu' ?_ ((weightDegree_update_le φ u _).trans hlt)
    have hsub : (Finset.univ.filter fun v => Function.update φ u (ψ u) v ≠ ψ v) ⊆
        (Finset.univ.filter fun v => φ v ≠ ψ v).erase u := by
      intro v hv
      rw [Finset.mem_filter] at hv
      have hvu : v ≠ u := fun h => hv.2 (by rw [h, Function.update_self])
      rw [Function.update_of_ne hvu] at hv
      exact Finset.mem_erase.2 ⟨hvu, Finset.mem_filter.2 hv⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩)] at this
    omega

omit [Fintype V] in
/-- If every vertex reaches the root by directed edges there is an in-tree. -/
theorem exists_inTree_of_reach
    (h : ∀ v, Relation.ReflTransGen (fun a b => ∃ c, tgt c a = b) v r) :
    ∃ φ : {v // v ≠ r} → Bool, IsInTree tgt r φ := by
  classical
  let D : ℕ → V → Prop := fun n => n.rec (fun v => v = r) fun _ p v => ∃ c, p (tgt c v)
  have hex : ∀ v, ∃ k, D k v := fun v => by
    induction h v using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head hac _ ih =>
      obtain ⟨c, rfl⟩ := hac
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, c, hk⟩
  let d : V → ℕ := fun v => @Nat.find _ (fun n => Classical.propDecidable (D n v)) (hex v)
  have hdown : ∀ u : {v // v ≠ r}, ∃ c, d (tgt c u) < d (u : V) :=
    fun u => by
    simp only [d]
    have hs := Nat.find_spec (hex (u : V))
    cases hN : Nat.find (hex (u : V)) with
    | zero => rw [hN] at hs; exact absurd hs u.2
    | succ k =>
      rw [hN] at hs
      obtain ⟨c, hc⟩ := hs
      exact ⟨c, by have := Nat.find_min' (hex (tgt c u)) hc; omega⟩
  choose φ hφ using hdown
  refine ⟨φ, (isInTree_iff tgt r φ).2 fun v => ?_⟩
  suffices h' : ∀ n v, d v ≤ n → ∃ k, (step tgt r φ)^[k] v = r from h' _ v le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn
    by_cases hv : v = r
    · exact ⟨0, hv⟩
    obtain ⟨k, hk⟩ := ih _ (lt_of_lt_of_le (hφ ⟨v, hv⟩) hn) _ le_rfl
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply, step_coe φ ⟨v, hv⟩]
    exact hk

omit [DecidableEq V] in
/-- In a digraph made of two permutations, a weakly connected pair is joined by a directed
path. -/
theorem reflTransGen_of_eqvGen (hp : ∀ c, Function.Bijective (tgt c)) {a b : V}
    (h : Relation.EqvGen (fun a b => ∃ c, tgt c a = b) a b) :
    Relation.ReflTransGen (fun a b => ∃ c, tgt c a = b) a b := by
  have back : ∀ c x, Relation.ReflTransGen (fun a b => ∃ c, tgt c a = b) (tgt c x) x := by
    intro c x
    obtain ⟨k, hk, hper⟩ := (hp c).injective.mem_periodicPts (x := x)
    have walk : ∀ j, Relation.ReflTransGen (fun a b => ∃ c, tgt c a = b) (tgt c x)
        ((tgt c)^[j + 1] x) := by
      intro j
      induction j with
      | zero => exact .refl
      | succ j ih => exact ih.tail ⟨c, (Function.iterate_succ_apply' _ _ _).symm⟩
    have := walk (k - 1)
    rwa [Nat.sub_add_cancel hk, hper.eq] at this
  suffices Relation.ReflTransGen (fun a b => ∃ c, tgt c a = b) a b ∧
      Relation.ReflTransGen (fun a b => ∃ c, tgt c a = b) b a from this.1
  induction h with
  | rel x y hxy => obtain ⟨c, rfl⟩ := hxy; exact ⟨.single ⟨c, rfl⟩, back c x⟩
  | refl x => exact ⟨.refl, .refl⟩
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h₁ h₂ => exact ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

variable {R : Type*} [CommRing R] (tgt) (w : Bool → R)

/-- The Laplacian of the digraph: in the row `u` the weights of the edges out of `u` on the
diagonal, minus each of them at the target of its edge. -/
def laplacian : Matrix V V R :=
  Matrix.of fun u v => ∑ c, w c * ((if u = v then 1 else 0) - if tgt c u = v then 1 else 0)

variable (r)

open scoped Classical in
/-- **The matrix-tree theorem for a digraph with two edges out of every vertex.** -/
theorem det_submatrix_laplacian :
    ((laplacian tgt w).submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val).det =
      ∑ φ ∈ Finset.univ.filter (IsInTree tgt r), ∏ u, w (φ u) := by
  have h1 : (laplacian tgt w).submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val =
      fun u : {v // v ≠ r} => ∑ c, w c • fun v : {v // v ≠ r} =>
        ((if (u : V) = (v : V) then (1 : R) else 0) -
          if tgt c u = (v : V) then 1 else 0) := by
    ext u v
    simp [laplacian, Finset.sum_apply]
  rw [h1]
  change Matrix.detRowAlternating.toMultilinearMap _ = _
  rw [MultilinearMap.map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  have h2 : (Int.castRingHom R).mapMatrix (MatrixTree.choiceMatrix (Prod.fst : V × Bool → V)
      (fun e => tgt e.2 e.1) r fun u => ((u : V), φ u)) =
      fun (u v : {v // v ≠ r}) => ((if (u : V) = (v : V) then (1 : R) else 0) -
        if tgt (φ u) u = (v : V) then 1 else 0) := by
    ext u v
    by_cases h : tgt (φ u) (u : V) = u
    · simp [MatrixTree.choiceMatrix, MatrixTree.inc, h]
    · simp [MatrixTree.choiceMatrix, MatrixTree.inc, h]
  have h3 := RingHom.map_det (Int.castRingHom R) (MatrixTree.choiceMatrix (Prod.fst : V × Bool → V)
      (fun e => tgt e.2 e.1) r fun u => ((u : V), φ u))
  rw [h2] at h3
  refine (congrArg ((∏ u, w (φ u)) * ·) h3.symm).trans ?_
  split_ifs with h
  · rw [MatrixTree.det_choiceMatrix_of_reaches h, map_one, mul_one]
  · obtain ⟨u₀, h₀⟩ := not_forall.1 h
    rw [MatrixTree.det_choiceMatrix_of_not_reaches h₀, map_zero, mul_zero]

open scoped Classical in
/-- **The tree polynomial.**  With the weights `1` and `-T` the coefficient of `T ^ m` of the
reduced determinant is `(-1) ^ m` times the number of in-trees with `m` edges of the second
kind. -/
theorem coeff_det_submatrix_laplacian (m : ℕ) :
    (((laplacian tgt (fun c => if c then -LaurentPolynomial.T 1 else 1)).submatrix
        (Subtype.val : {v // v ≠ r} → V) Subtype.val).det : LaurentPolynomial ℤ).coeff (m : ℤ) =
      (-1) ^ m * ((Finset.univ.filter fun φ : {v // v ≠ r} → Bool =>
        IsInTree tgt r φ ∧ weightDegree φ = m).card : ℤ) := by
  rw [det_submatrix_laplacian, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    ← Finset.filter_filter, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hp : (∏ u, if φ u then -LaurentPolynomial.T (R := ℤ) 1 else 1) =
      LaurentPolynomial.C ((-1 : ℤ) ^ weightDegree φ) *
        LaurentPolynomial.T (weightDegree φ : ℤ) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, neg_pow,
      LaurentPolynomial.T_pow, mul_one, map_pow, map_neg, map_one]
    rfl
  rw [hp, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases h : weightDegree φ = m
  · simp [h]
  · simp [h]

open scoped Classical in
/-- **Alternating coefficients without gaps.**  Between two exponents at which the tree
polynomial has nonzero coefficients the products of neighbouring coefficients are negative. -/
theorem coeff_mul_coeff_succ_neg {φ ψ : {v // v ≠ r} → Bool} (hφ : IsInTree tgt r φ)
    (hψ : IsInTree tgt r ψ) {m : ℕ} (h₁ : weightDegree φ ≤ m) (h₂ : m < weightDegree ψ) :
    let p : LaurentPolynomial ℤ :=
      ((laplacian tgt (fun c => if c then -LaurentPolynomial.T 1 else 1)).submatrix
        (Subtype.val : {v // v ≠ r} → V) Subtype.val).det
    p.coeff (m : ℤ) * p.coeff ((m + 1 : ℕ) : ℤ) < 0 := by
  intro p
  simp only [p, coeff_det_submatrix_laplacian]
  have pos : ∀ j, weightDegree φ ≤ j → j ≤ weightDegree ψ →
      0 < ((Finset.univ.filter fun χ : {v // v ≠ r} → Bool =>
        IsInTree tgt r χ ∧ weightDegree χ = j).card : ℤ) := fun j h h' => by
    obtain ⟨χ, hχ⟩ := exists_inTree_of_between hφ hψ h h'
    exact Int.natCast_pos.2 (Finset.card_pos.2 ⟨χ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hχ⟩⟩)
  have ha := pos m h₁ h₂.le
  have hb := pos (m + 1) (h₁.trans m.le_succ) h₂
  have hs : ((-1 : ℤ) ^ m) * ((-1) ^ (m + 1)) = -1 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  rw [mul_mul_mul_comm, hs, neg_one_mul, neg_lt_zero]
  exact mul_pos ha hb

end OutTree
