/-
The geometric weight and the complementary layer.
-/
import Canon.Lemmas.Cluster.ResidueRank.Move.Reflection

/-!
# The geometric weight

Let all edges of `E` end in `T` and start outside. For block sizes `β` at most the positive parts
of `γ` outside `T`, the residue rank of the geometric weight is the rank of the graph at the
reflected exponents and the sizes complementary to `β` outside `T`: modulo the relations of the
full blocks the geometric sum at a variable is the polynomial of the complementary part.

## Main results

* `Cluster.ResidueRank.rank_geometricWeight`.
-/

noncomputable section

open MvPolynomial

namespace Cluster.ResidueRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- The geometric sums of the variables of a block with an indeterminate. -/
def geometricPoly (K : Type*) [CommRing K] (d : ℕ) (μ : ι → ℕ) (k : ι) :
    Polynomial (MvPolynomial (Var μ) K) :=
  ∏ b : Fin (μ k),
    ∑ i ∈ Finset.range d, Polynomial.C (X ⟨k, b⟩ ^ i) * Polynomial.X ^ (d - 1 - i)

omit [Fintype ι] [DecidableEq ι] in
/-- Its coefficients are block-symmetric. -/
theorem coeff_geometricPoly_mem (d : ℕ) (μ : ι → ℕ) (k : ι) (i : ℕ) :
    (geometricPoly K d μ k).coeff i ∈ blockSymmetric K μ := fun e => by
  have h : (geometricPoly K d μ k).map (rename (Equiv.sigmaCongrRight e)).toRingHom =
      geometricPoly K d μ k := by
    simp only [geometricPoly, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    exact Fintype.prod_equiv (e k) _ _ fun b => by simp [Equiv.sigmaCongrRight]
  conv_rhs => rw [← h, Polynomial.coeff_map]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Its degree. -/
theorem natDegree_geometricPoly_le (d : ℕ) (μ : ι → ℕ) (k : ι) :
    (geometricPoly K d μ k).natDegree ≤ μ k * (d - 1) := by
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (d - 1)
    fun b _ => Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_).trans (by simp))
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

omit [Fintype ι] [DecidableEq ι] in
/-- A variable of a full block is nilpotent modulo the relations. -/
theorem mk_X_pow_eq_zero {n : ι → ℕ} (v : Var n) :
    Ideal.Quotient.mkₐ K (relationIdeal K n) (X v) ^ n v.1 = 0 := by
  set g := Ideal.Quotient.mkₐ K (relationIdeal K n)
  have h := congrArg (Polynomial.eval (g (X v))) (map_mk_blockPoly (K := K) (n := n) v.1)
  rw [Polynomial.eval_pow, Polynomial.eval_X, blockPoly, Polynomial.map_prod,
    Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ v.2) (by simp [g])] at h
  exact h.symm

/-- The geometric sum of a nilpotent inverts the linear polynomial up to a power. -/
theorem X_sub_C_mul_geom {R : Type*} [CommRing R] {x : R} {N : ℕ} (hx : x ^ N = 0) :
    (Polynomial.X - Polynomial.C x) *
        ∑ i ∈ Finset.range N, Polynomial.C x ^ i * Polynomial.X ^ (N - 1 - i) =
      Polynomial.X ^ N := by
  rw [mul_comm, ← neg_sub (Polynomial.C x), mul_neg, geom_sum₂_mul, neg_sub, ← map_pow, hx,
    map_zero, sub_zero]

/-- A product over all vertices with the edges into `j` as exponents. -/
theorem prod_pow_ite_mem {M : Type*} [CommMonoid M] (E : Finset (ι × ι)) (j : ι) (F : ι → M) :
    ∏ k, F k ^ (if (k, j) ∈ E then 1 else 0) = ∏ e ∈ E with e.2 = j, F e.1 := by
  simp only [pow_ite, pow_one, pow_zero, Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_nbij' (fun k => (k, j)) Prod.fst ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simpa using hk
  · rintro ⟨k, j'⟩ hk
    obtain ⟨hk, rfl⟩ := Finset.mem_filter.1 hk
    simpa using hk
  · intro k _
    rfl
  · rintro ⟨k, j'⟩ hk
    obtain ⟨hk, rfl⟩ := Finset.mem_filter.1 hk
    rfl
  · intro k _
    rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The geometric polynomial of a part inverts its polynomial up to a power. -/
theorem map_blockPoly_mul_geometricPoly {μ κ n : ι → ℕ}
    (f : ∀ k, Fin (μ k) ⊕ Fin (κ k) ≃ Fin (n k)) (k : ι) :
    (blockPoly K μ k).map (partHom f K).toRingHom *
        (geometricPoly K (n k) μ k).map (partHom f K).toRingHom =
      Polynomial.X ^ (μ k * n k) := by
  rw [blockPoly, geometricPoly, Polynomial.map_prod, Polynomial.map_prod,
    ← Finset.prod_mul_distrib, Finset.prod_eq_pow_card (b := Polynomial.X ^ n k) fun b _ => ?_,
    Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  set x := partHom f K (X ⟨k, b⟩)
  have hx : x ^ n k = 0 := by
    have := mk_X_pow_eq_zero (K := K) (⟨k, f k (Sum.inl b)⟩ : Var n)
    simpa [x, partHom] using this
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_pow, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact X_sub_C_mul_geom hx

omit [Fintype ι] [DecidableEq ι] in
/-- The geometric weight is block-symmetric. -/
theorem geometricWeight_mem (γ : ι → ℤ) (E : Finset (ι × ι)) (β : ι → ℕ) :
    geometricWeight K γ E β ∈ blockSymmetric K β := fun e => by
  simp only [geometricWeight, map_prod, map_sum, map_mul, map_pow, rename_X]
  refine Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (e d.1) _ _ fun x => Fintype.prod_equiv (e d.2) _ _ fun y => ?_
  simp [Equiv.sigmaCongrRight]

/-- The geometric weight after the splitting. -/
theorem splitVars_geometricWeight {E : Finset (ι × ι)} {T : Finset ι}
    (hE : ∀ e ∈ E, e.1 ∉ T ∧ e.2 ∈ T) (γ : ι → ℤ) {μ ν : ι → ℕ} (hμ : ∀ k ∈ T, μ k = 0)
    (hν : ∀ k ∉ T, ν k = 0) :
    splitVars (sumSplit μ ν) K (geometricWeight K γ E (μ + ν)) = ∏ v : Var ν,
      Polynomial.aeval (X v : MvPolynomial (Var ν) (MvPolynomial (Var μ) K))
        (∏ e ∈ E with e.2 = v.1, geometricPoly K (γ e.1).toNat μ e.1) := by
  simp only [geometricWeight, map_prod, ← Finset.univ_sigma_univ, Finset.prod_sigma]
  rw [← Finset.prod_fiberwise E (fun e => e.2)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin (ν j))))]
  refine Finset.prod_congr rfl fun e he => ?_
  obtain ⟨heE, rfl⟩ := Finset.mem_filter.1 he
  have : IsEmpty (Fin (ν e.1)) := by rw [hν _ (hE e heE).1]; infer_instance
  have : IsEmpty (Fin (μ e.2)) := by rw [hμ _ (hE e heE).2]; infer_instance
  rw [Finset.prod_comm, ← Fintype.prod_equiv (sumSplit μ ν e.2) _ _ fun v => rfl,
    Fintype.prod_sum_type, Fintype.prod_empty, one_mul]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [← Fintype.prod_equiv (sumSplit μ ν e.1) _ _ fun v => rfl, Fintype.prod_sum_type,
    Fintype.prod_empty (ι := Fin (ν e.1)), mul_one]
  simp [geometricPoly, algebraMap_eq]

variable [CharZero K]

/-- A square Hankel matrix whose coefficients end before it does contains all larger ones. -/
theorem isPullback_hankel_square {A : Type*} [CommRing A] {h : Polynomial A} {d : ℕ}
    (hd : h.natDegree ≤ d) {o : ℤ} {q : ℕ} (ho : (d : ℤ) < o + q) (p : ℕ) :
    IsPullback (hankel h o p p) (hankel h o q q) := by
  refine (isPullback_hankel_of_lt hd ho p p).trans ?_
  rw [← transpose_hankel h o q p, ← transpose_hankel h o q q]
  exact (isPullback_hankel_of_lt hd ho q p).transpose

/-- **The geometric weight**: its rank is that of the graph at the complementary sizes. -/
theorem rank_geometricWeight {E : Finset (ι × ι)} {T : Finset ι}
    (hE : ∀ e ∈ E, e.1 ∉ T ∧ e.2 ∈ T) (γ : ι → ℤ) {β : ι → ℕ}
    (hβ : ∀ k ∉ T, β k ≤ (γ k).toNat) :
    rank K (geometricExponent E T γ β) β (geometricWeight K γ E β) =
      graphRank K E (reflect E T γ)
        (fun k => if k ∈ T then β k else (γ k).toNat - β k) := by
  classical
  set μ : ι → ℕ := fun k => if k ∈ T then 0 else β k with hμdef
  set ν : ι → ℕ := fun k => if k ∈ T then β k else 0 with hνdef
  have hμν : β = μ + ν := by
    funext k
    by_cases hk : k ∈ T <;> simp [μ, ν, hk]
  have hμ : ∀ k ∈ T, μ k = 0 := fun k hk => if_pos hk
  have hν : ∀ k ∉ T, ν k = 0 := fun k hk => if_neg hk
  have hμn : ∀ k, μ k ≤ (γ k).toNat := fun k => by
    by_cases hk : k ∈ T
    · simp [μ, hk]
    · simpa [μ, hk] using hβ k hk
  set κ : ι → ℕ := fun k => if k ∈ T then 0 else (γ k).toNat - μ k
  set n : ι → ℕ := fun k => if k ∈ T then 0 else (γ k).toNat
  have hout : (fun k => if k ∈ T then β k else (γ k).toNat - β k) = κ + ν := by
    funext k
    by_cases hk : k ∈ T <;> simp [κ, μ, ν, hk]
  rw [hout, hμν]
  clear hout hμν hμdef hνdef hβ
  clear_value μ ν
  have hsum : ∀ k, μ k + κ k = n k := fun k => by
    by_cases hk : k ∈ T
    · simp [κ, n, hk, hμ k hk]
    · simp only [κ, n, if_neg hk]
      have := hμn k
      omega
  set f : ∀ k, Fin (μ k) ⊕ Fin (κ k) ≃ Fin (n k) := fun k =>
    finSumFinEquiv.trans (finCongr (hsum k))
  have : FiniteDimensional K (flagAlgebra f K) := finiteDimensional_flagAlgebra f
  set l := layerForm f K
  set γg := geometricExponent E T γ (μ + ν)
  set γ' := reflect E T γ
  set U : Finset ι := Tᶜ
  have hκ : ∀ k ∈ T, κ k = 0 := fun k hk => if_pos hk
  have hgμ : ∀ k, μ k ≠ 0 → γg k = n k ∧ 0 < γg k := fun k hk => by
    have hkT : k ∉ T := fun hc => hk (hμ k hc)
    have := hμn k
    simp only [γg, geometricExponent, n, if_neg hkT]
    omega
  have hgκ : ∀ k, κ k ≠ 0 → γ' k = n k ∧ 0 < γ' k := fun k hk => by
    have hkT : k ∉ T := fun hc => hk (hκ k hc)
    simp only [κ, if_neg hkT] at hk
    simp only [γ', reflect, n, if_neg hkT]
    omega
  obtain ⟨c, hc, hl⟩ := exists_layerForm (K := K) f (γ := γg) fun k hk => (hgμ k hk).1
  obtain ⟨c', hc', hl'⟩ :=
    exists_layerForm_coLayerHom (K := K) f (γ := γ') fun k hk => (hgκ k hk).1
  set a : ι → ι → ℕ := fun k j => if k ∈ U ∧ j ∈ T then
    (if (k, j) ∈ E then 1 else 0) + (if (j, k) ∈ E then 1 else 0) else 0
  have ha : ∀ k j, a k j = if (k, j) ∈ E then 1 else 0 := fun k j => by
    simp only [a, U, Finset.mem_compl]
    by_cases h : (k, j) ∈ E
    · have := hE _ h
      have hn : (j, k) ∉ E := fun hc => (hE _ hc).1 this.2
      simp [h, hn, this.1, this.2]
    · by_cases h' : (j, k) ∈ E
      · simp [h, (hE _ h').2]
      · simp [h, h']
  have hfibsum : ∀ (F : ι → ℕ) (j : ι), ∑ k, a k j * F k = ∑ e ∈ E with e.2 = j, F e.1 := by
    intro F j
    have h2 := congrArg Multiplicative.toAdd
      (prod_pow_ite_mem E j fun k => Multiplicative.ofAdd (F k))
    simpa [toAdd_prod, ha, mul_comm, apply_ite Multiplicative.toAdd] using h2
  set m : ι → ℕ := fun j => ∑ k, a k j * μ k
  set mQ : ι → ℕ := fun j => ∑ k, a k j * κ k
  set D : ι → ℕ := fun j => ∑ e ∈ E with e.2 = j, μ e.1 * ((γ e.1).toNat - 1)
  set G : ι → Polynomial (blockSymmetric K μ) := fun j => ∏ e ∈ E with e.2 = j,
    symPoly (geometricPoly K (γ e.1).toNat μ e.1) (coeff_geometricPoly_mem _ _ _)
  have hGdeg : ∀ j, (G j).natDegree ≤ D j := fun j =>
    (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun e _ => by
      rw [natDegree_symPoly]
      exact natDegree_geometricPoly_le _ _ _)
  have hmD : ∀ j, m j + D j = ∑ e ∈ E with e.2 = j, μ e.1 * (γ e.1).toNat := fun j => by
    simp only [m, D, hfibsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases Nat.eq_zero_or_pos (μ e.1) with h | h
    · simp [h]
    · have := hμn e.1
      conv_rhs => rw [show (γ e.1).toNat = 1 + ((γ e.1).toNat - 1) by omega]
      ring
  have hmQ : ∀ j, m j + mQ j = ∑ e ∈ E with e.2 = j, (γ e.1).toNat := fun j => by
    simp only [m, mQ, hfibsum, ← Finset.sum_add_distrib, hsum]
    refine Finset.sum_congr rfl fun e he => ?_
    simp [n, (hE e (Finset.mem_filter.1 he).1).1]
  set e := revLinkPoly (layerHom f K) a
  set h := revLinkPoly (coLayerHom f K) a
  set hG : ι → Polynomial (flagAlgebra f K) := fun j =>
    Polynomial.reflect (D j) ((G j).map (layerHom f K).toRingHom)
  have heG : ∀ j, e j * hG j = 1 := by
    intro j
    simp only [e, hG, revLinkPoly]
    rw [← Polynomial.reflect_mul _ _
      (Polynomial.natDegree_map_le.trans (natDegree_linkPoly a j).le)
      (Polynomial.natDegree_map_le.trans (hGdeg j))]
    have h2 : (linkPoly K a μ j).map (layerHom f K).toRingHom *
        (G j).map (layerHom f K).toRingHom = Polynomial.X ^ (m j + D j) := by
      refine Polynomial.map_injective (flagAlgebra f K).val.toRingHom Subtype.val_injective ?_
      rw [Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map, Polynomial.map_pow,
        Polynomial.map_X]
      change (linkPoly K a μ j).map ((partHom f K).toRingHom.comp
          (blockSymmetric K μ).val.toRingHom) *
        (G j).map ((partHom f K).toRingHom.comp (blockSymmetric K μ).val.toRingHom) = _
      rw [← Polynomial.map_map, ← Polynomial.map_map, map_linkPoly]
      simp only [ha, prod_pow_ite_mem E j (blockPoly K μ)]
      simp only [G, Polynomial.map_prod, map_symPoly, ← Finset.prod_mul_distrib, hmD]
      refine Eq.trans (Finset.prod_congr rfl fun x hx => ?_) (Finset.prod_pow_eq_pow_sum _ _ _)
      have hx' := (hE x (Finset.mem_filter.1 hx).1).1
      have hn : (γ x.1).toNat = n x.1 := by simp [n, hx']
      rw [hn]
      exact map_blockPoly_mul_geometricPoly f x.1
    rw [h2, Polynomial.reflect_monomial, Polynomial.revAt_le le_rfl, Nat.sub_self, pow_zero]
  have hGh : ∀ j, hG j = h j := fun j => by
    have h1 := revLinkPoly_mul (K := K) f a j
    calc hG j = hG j * (e j * h j) := by rw [h1, mul_one]
      _ = (e j * hG j) * h j := by ring
      _ = h j := by rw [heG, one_mul]
  set s : ι → ℕ := fun j => if j ∈ T then (γg j).toNat else 0
  set s' : ι → ℕ := fun j => if j ∈ T then (γ' j).toNat else 0
  set t : ι → Polynomial (flagAlgebra f K) × ℤ × ℕ := fun j => (h j, γ j - m j + 1, s j)
  set t' : ι → Polynomial (flagAlgebra f K) × ℤ × ℕ := fun j => (h j, γ j - m j + 1, s' j)
  have hexp : ∀ j ∈ T, γg j + γ j = ((m j + D j : ℕ) : ℤ) ∧
      γ' j + γ j = ((m j + mQ j : ℕ) : ℤ) := by
    intro j hj
    simp only [γg, γ', geometricExponent, reflect, if_pos hj, sub_add_cancel, hmD, hmQ,
      Nat.cast_sum]
    refine ⟨Finset.sum_congr rfl fun x hx => ?_, Finset.sum_congr rfl fun x hx => ?_⟩
    · simp [hν x.1 (hE x (Finset.mem_filter.1 hx).1).1]
    · simp
  -- the two ranks as ranks of minors
  have hdeg1 : ∀ j, (h j).natDegree ≤ D j := fun j => by
    rw [← hGh j]
    exact natDegree_reflect_map_le _ (hGdeg j)
  have hdeg2 : ∀ j, (h j).natDegree ≤ mQ j := fun j => natDegree_revLinkPoly_le _ a j
  have htt' : tupleRank l t ν = tupleRank l t' ν := by
    refine le_antisymm (tupleRank_le l (fun j => ?_) ν) (tupleRank_le l (fun j => ?_) ν) <;>
      by_cases hj : j ∈ T
    · refine isPullback_hankel_square (hdeg2 j) ?_ _
      have := hexp j hj
      simp only [t, t', if_pos hj, s']
      omega
    · exact ⟨0, 0, Matrix.ext fun i _ => absurd i.isLt (by simp [t, s, hj])⟩
    · refine isPullback_hankel_square (hdeg1 j) ?_ _
      have := hexp j hj
      simp only [t, t', if_pos hj, s]
      omega
    · exact ⟨0, 0, Matrix.ext fun i _ => absurd i.isLt (by simp [t', s', hj])⟩
  have hR : graphRank K E γ' (κ + ν) = tupleRank l t' ν := by
    rw [graphRank_add_eq_tupleRank (coLayerHom f K) (U := U) (T := T)
      (Finset.disjoint_left.2 fun x hx hx' => Finset.mem_compl.1 hx' hx)
      (fun x hx => by simp [U, (hE x hx).1, (hE x hx).2]) (fun k j => rfl)
      (fun k hk => hκ k (by simpa [U] using hk)) hν
      (fun k hk => (hgκ k hk).2) (coLayerHom_surjective f) l hc' hl']
    refine tupleRank_congr l (fun j => ?_) ν
    by_cases hs : s' j = 0
    · exact Or.inr ⟨hs, hs⟩
    · refine Or.inl (Prod.ext rfl (Prod.ext ?_ rfl))
      simp only [s'] at hs
      split_ifs at hs with hj
      · have := hexp j hj
        simp only [t', if_pos hj, mQ, a] at this ⊢
        omega
      · exact absurd rfl hs
  rw [hR, ← htt']
  by_cases hbig : ∃ j, s j < ν j
  · obtain ⟨j, hj⟩ := hbig
    have hjT : j ∈ T := by
      by_contra hc
      simp [s, hc, hν j hc] at hj
    rw [tupleRank_eq_zero l t (j := j) hj, rank_eq_zero_of_lt (k := j)]
    simp only [s, if_pos hjT] at hj
    simp only [Pi.add_apply]
    omega
  · push Not at hbig
    have hνγ : ∀ k, ν k ≠ 0 → k ∈ T ∧ 0 < γg k := fun k hk => by
      have hT : k ∈ T := by
        by_contra hc
        exact hk (hν k hc)
      have := hbig k
      simp only [s, if_pos hT] at this
      exact ⟨hT, by omega⟩
    have hdisj : ∀ k, μ k = 0 ∨ ν k = 0 := fun k => by
      by_cases hk : k ∈ T
      · exact Or.inl (hμ k hk)
      · exact Or.inr (hν k hk)
    rw [rank_eq_formRank_tupleMinor hdisj (geometricWeight_mem γ E _)
      (fun k hk => (hgμ k hk).2) (fun k hk => (hνγ k hk).2) (layerHom f K)
      (layerHom_surjective f) l hc hl G ?_ hGdeg (sz := s) fun j hj => if_pos (hνγ j hj).1]
    · refine tupleRank_congr l (t := fun j => (hG j, (D j : ℤ) - s j + 1, s j)) (fun j => ?_) ν
      by_cases hs : s j = 0
      · exact Or.inr ⟨hs, hs⟩
      · refine Or.inl (Prod.ext (hGh j) (Prod.ext ?_ rfl))
        simp only [s] at hs
        split_ifs at hs with hj
        · have := hexp j hj
          simp only [t, s, if_pos hj]
          omega
        · exact absurd rfl hs
    · rw [splitVars_geometricWeight hE γ hμ hν]
      simp only [G, Polynomial.map_prod, map_symPoly]

end Cluster.ResidueRank

end
