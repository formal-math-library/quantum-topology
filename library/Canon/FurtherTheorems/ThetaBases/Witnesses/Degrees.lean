import Canon.Cluster.GVector
import Canon.Lemmas.FurtherTheorems.ThetaBases.BlockRun
import Canon.Lemmas.FurtherTheorems.ThetaBases.OneIndex
import Canon.Lemmas.FurtherTheorems.ThetaBases.PositiveRun
import Canon.Lemmas.FurtherTheorems.ThetaBases.RegularMonomial

/-!
# Characters of the seeds of `A_prin`

For the tests of global monomials: the degree of a cluster monomial on `A_prin` for the grading with
principal coefficients, its restriction to the part `A`, where the coefficients are `1`, and the
monomials that are the coordinates of `X`.
-/

noncomputable section

namespace FurtherTheorems.ThetaBasesWitnesses

open Cluster GarsideBaxter.DonaldsonThomas MvPolynomial ThetaBases

-- over `ℚ` too the field of fractions is an algebra as a localisation
attribute [local instance 2000] OreLocalization.instAlgebra

variable {J : Type*} [DecidableEq J] {ε : Matrix J J ℤ}

/-- The restriction of a polynomial on `A_prin` to the part where the coefficients are `1`. -/
def restriction : MvPolynomial (J ⊕ J) ℚ →ₐ[ℚ] MvPolynomial J ℚ :=
  aeval (Sum.elim X 1)

/-- The rational function `w` on `A_prin` is homogeneous of degree `g`, and its restriction to the
part where the coefficients are `1` is `z`: it is a quotient of homogeneous polynomials that are
positive at the point with the coordinates `1`, and `z` is the quotient of their restrictions. -/
def HasDegreeAndRestriction (ε : Matrix J J ℤ) (w : FractionRing (MvPolynomial (J ⊕ J) ℚ))
    (g : J → ℤ) (z : FractionRing (MvPolynomial J ℚ)) : Prop :=
  ∃ (P Q : MvPolynomial (J ⊕ J) ℚ) (a b : J → ℤ), (0 < eval 1 P ∧ 0 < eval 1 Q) ∧
    (P.IsWeightedHomogeneous (principalWeight ε) a ∧
      Q.IsWeightedHomogeneous (principalWeight ε) b ∧ g = a - b) ∧
    w * algebraMap _ _ Q = algebraMap _ _ P ∧
    z * algebraMap _ _ (restriction Q) = algebraMap _ _ (restriction P)

namespace HasDegreeAndRestriction

variable {w w' : FractionRing (MvPolynomial (J ⊕ J) ℚ)} {g g' : J → ℤ}
  {z z' : FractionRing (MvPolynomial J ℚ)}

omit [DecidableEq J] in
/-- A polynomial that is positive at the point with the coordinates `1` is not zero, nor is its
restriction. -/
theorem ne_zero_of_eval_pos {P : MvPolynomial (J ⊕ J) ℚ} (h : 0 < eval 1 P) :
    P ≠ 0 ∧ restriction P ≠ 0 := by
  have e : (aeval (1 : J → ℚ)).comp restriction = aeval (1 : J ⊕ J → ℚ) := by
    ext i
    rcases i with i | i <;> simp [restriction]
  have e' : eval 1 (restriction P) = eval 1 P := by
    simpa [aeval_eq_eval] using DFunLike.congr_fun e P
  refine ⟨?_, fun h0 => ?_⟩
  · rintro rfl
    simp at h
  · rw [← e', h0, map_zero] at h
    exact h.ne rfl

/-- Such a function is not zero, nor is its restriction. -/
theorem ne_zero (h : HasDegreeAndRestriction ε w g z) : w ≠ 0 ∧ z ≠ 0 := by
  obtain ⟨P, Q, a, b, ⟨hP, -⟩, -, h1, h2⟩ := h
  constructor
  · rintro rfl
    rw [zero_mul, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h1
    exact (ne_zero_of_eval_pos hP).1 h1
  · rintro rfl
    rw [zero_mul, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h2
    exact (ne_zero_of_eval_pos hP).2 h2

/-- The degree is the g-vector in the sense of the library. -/
theorem isGVector (h : HasDegreeAndRestriction ε w g z) : IsGVector ε w g := by
  have hw := h.ne_zero.1
  obtain ⟨P, Q, a, b, ⟨-, hQ⟩, ⟨hPa, hQb, rfl⟩, h1, -⟩ := h
  exact ⟨hw, P, Q, a, b, (ne_zero_of_eval_pos hQ).1, hPa, hQb, h1, rfl⟩

/-- The constant `1`. -/
theorem one : HasDegreeAndRestriction ε 1 0 1 :=
  ⟨1, 1, 0, 0, by simp, ⟨isWeightedHomogeneous_one _ _, isWeightedHomogeneous_one _ _, by simp⟩,
    by simp, by simp⟩

/-- The variables restrict to the variables, the coefficients to `1`. -/
theorem coordinate (i : J ⊕ J) :
    HasDegreeAndRestriction ε (algebraMap (MvPolynomial (J ⊕ J) ℚ) _ (X i)) (principalWeight ε i)
      (Sum.elim (fun j => algebraMap (MvPolynomial J ℚ) _ (X j)) 1 i) :=
  ⟨X i, 1, _, 0, by simp,
    ⟨isWeightedHomogeneous_X _ _ _, isWeightedHomogeneous_one _ _, by simp⟩, by simp, by
      rcases i with i | i <;> simp [restriction]⟩

/-- Products. -/
theorem mul (h : HasDegreeAndRestriction ε w g z) (h' : HasDegreeAndRestriction ε w' g' z') :
    HasDegreeAndRestriction ε (w * w') (g + g') (z * z') := by
  obtain ⟨P, Q, a, b, ⟨hP, hQ⟩, ⟨hPa, hQb, rfl⟩, h1, h2⟩ := h
  obtain ⟨P', Q', a', b', ⟨hP', hQ'⟩, ⟨hPa', hQb', rfl⟩, h1', h2'⟩ := h'
  refine ⟨P * P', Q * Q', a + a', b + b', ?_, ⟨hPa.mul hPa', hQb.mul hQb', by abel⟩, ?_, ?_⟩
  · rw [map_mul, map_mul]
    exact ⟨mul_pos hP hP', mul_pos hQ hQ'⟩
  · rw [map_mul, map_mul, ← h1, ← h1']
    ring
  · rw [map_mul, map_mul, map_mul, map_mul, ← h2, ← h2']
    ring

/-- Inverses. -/
theorem inv (h : HasDegreeAndRestriction ε w g z) : HasDegreeAndRestriction ε w⁻¹ (-g) z⁻¹ := by
  obtain ⟨hw, hz⟩ := h.ne_zero
  obtain ⟨P, Q, a, b, ⟨hP, hQ⟩, ⟨hPa, hQb, rfl⟩, h1, h2⟩ := h
  exact ⟨Q, P, b, a, ⟨hQ, hP⟩, ⟨hQb, hPa, by abel⟩, by rw [← h1, inv_mul_cancel_left₀ hw],
    by rw [← h2, inv_mul_cancel_left₀ hz]⟩

/-- Sums of functions of one degree. -/
theorem add (h : HasDegreeAndRestriction ε w g z) (h' : HasDegreeAndRestriction ε w' g z') :
    HasDegreeAndRestriction ε (w + w') g (z + z') := by
  obtain ⟨P, Q, a, b, ⟨hP, hQ⟩, ⟨hPa, hQb, rfl⟩, h1, h2⟩ := h
  obtain ⟨P', Q', a', b', ⟨hP', hQ'⟩, ⟨hPa', hQb', e⟩, h1', h2'⟩ := h'
  refine ⟨P * Q' + P' * Q, Q * Q', a + b', b + b', ?_,
    ⟨(hPa.mul hQb').add ?_, hQb.mul hQb', by abel⟩, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul]
    exact ⟨add_pos (mul_pos hP hQ') (mul_pos hP' hQ), mul_pos hQ hQ'⟩
  · rw [sub_eq_sub_iff_add_eq_add.1 e]
    exact hPa'.mul hQb
  · rw [map_add, map_mul, map_mul, map_mul, ← h1, ← h1']
    ring
  · rw [map_add, map_mul, map_mul, map_mul, map_add, map_mul, map_mul, map_mul, ← h2, ← h2']
    ring

/-- Powers. -/
theorem zpow (h : HasDegreeAndRestriction ε w g z) (n : ℤ) :
    HasDegreeAndRestriction ε (w ^ n) (n • g) (z ^ n) := by
  have hn : ∀ n : ℕ, HasDegreeAndRestriction ε (w ^ n) (n • g) (z ^ n) := fun n => by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul h
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast, natCast_zsmul]
    exact hn m
  · rw [zpow_neg, zpow_neg, neg_smul, zpow_natCast, zpow_natCast, natCast_zsmul]
    exact (hn m).inv

/-- Monomials. -/
theorem prod {E : Type*} (s : Finset E) {w : E → FractionRing (MvPolynomial (J ⊕ J) ℚ)}
    {g : E → J → ℤ} {z : E → FractionRing (MvPolynomial J ℚ)}
    (h : ∀ e, HasDegreeAndRestriction ε (w e) (g e) (z e)) (m : E → ℤ) :
    HasDegreeAndRestriction ε (∏ e ∈ s, w e ^ m e) (∑ e ∈ s, m e • g e) (∏ e ∈ s, z e ^ m e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact ((h a).zpow _).mul ih

end HasDegreeAndRestriction

/-- The mutation of the transposed matrix. -/
theorem matrixMutation_transpose {I : Type*} [DecidableEq I] (M : Matrix I I ℤ) (k : I) :
    matrixMutation id M.transpose k = (matrixMutation id M k).transpose := by
  ext i j
  simp only [matrixMutation, Matrix.of_apply, Matrix.transpose_apply, id]
  refine if_congr or_comm rfl ?_
  rw [mul_comm |M k i|, mul_comm (M k i), add_comm (_ * |M k i|)]

/-- A mutation keeps the symmetrisation by the factors `D` of the pairs that meet `ex`. -/
theorem matrixMutation_symmetrizable {I : Type*} [DecidableEq I] {ex : Finset I} {M : Matrix I I ℤ}
    {D : I → ℤ} (hD : ∀ i, 0 < D i) (hM : ∀ i ∈ ex, ∀ j, D i * M i j = -(D j * M j i)) (k : ex) :
    ∀ i ∈ ex, ∀ j, D i * matrixMutation id M k i j = -(D j * matrixMutation id M k j i) := by
  intro i hi j
  by_cases h : i = k ∨ j = k
  · rw [matrixMutation_of_eq id M k.1 i j h, matrixMutation_of_eq id M k.1 j i h.symm]
    linear_combination -hM i hi j
  · rw [not_or] at h
    have h1 : D i * max (M i k) 0 = D k * max (-M k i) 0 := by
      rw [mul_max_of_nonneg _ _ (hD i).le, mul_max_of_nonneg _ _ (hD k).le, mul_zero, mul_zero,
        hM i hi, mul_neg]
    have h2 : D k * max (-M k j) 0 = D j * max (M j k) 0 := by
      rw [mul_max_of_nonneg _ _ (hD j).le, mul_max_of_nonneg _ _ (hD k).le, mul_zero, mul_zero,
        mul_neg, hM k k.2, neg_neg]
    rw [matrixMutation_of_ne id M k.1 i j h.1 h.2, matrixMutation_of_ne id M k.1 j i h.2 h.1]
    simp only [id]
    linear_combination hM i hi j + M k j * h1 + max (-M k j) 0 * hM i hi k - M k i * h2 +
      max (-M k i) 0 * hM k k.2 j

/-- A run of mutations keeps the symmetrisation. -/
theorem foldl_matrixMutation_symmetrizable {I : Type*} [DecidableEq I] {ex : Finset I} {D : I → ℤ}
    (hD : ∀ i, 0 < D i) (ks : List ex) : ∀ {M : Matrix I I ℤ},
      (∀ i ∈ ex, ∀ j, D i * M i j = -(D j * M j i)) → ∀ i ∈ ex, ∀ j,
        D i * (ks.map Subtype.val).foldl (matrixMutation id) M i j =
          -(D j * (ks.map Subtype.val).foldl (matrixMutation id) M j i) := by
  induction ks with
  | nil => exact id
  | cons k ks ih => exact fun hM => ih (matrixMutation_symmetrizable hD hM k)

/-- A matrix that is symmetrised by `D` has no loops at exchangeable indices. -/
theorem apply_self_of_symmetrizable {I : Type*} {ex : Finset I} {M : Matrix I I ℤ} {D : I → ℤ}
    (hD : ∀ i, 0 < D i) (hM : ∀ i ∈ ex, ∀ j, D i * M i j = -(D j * M j i)) (k : ex) :
    M k k = 0 := by
  have := hM k k.2 k
  exact (mul_eq_zero.1 (by omega : D k * M k k = 0)).resolve_left (hD k).ne'

/-- A linear combination after the change of one vector. -/
theorem sum_smul_update {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] (c : I → ℤ)
    (w : I → G) (k : I) (v : G) :
    ∑ j, c j • Function.update w k v j = ∑ j, c j • w j + c k • (v - w k) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self,
    ← Finset.add_sum_erase _ (fun j => c j • w j) (Finset.mem_univ k),
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)],
    smul_sub]
  abel

/-- When the variables have degrees for which the exchange relations are homogeneous, a cluster
monomial is homogeneous, its degree is found from its g-vector, and it restricts to the same
monomial in the restrictions of the variables. -/
theorem hasDegreeAndRestriction_run {I : Type*} [Fintype I] [DecidableEq I] {ex : Finset I}
    {D : I → ℤ} (hD : ∀ i, 0 < D i) (ks : List ex) :
    ∀ {M : Matrix I I ℤ}, (∀ i ∈ ex, ∀ j, D i * M i j = -(D j * M j i)) →
      ∀ {x : I → FractionRing (MvPolynomial (J ⊕ J) ℚ)} {w : I → J → ℤ}
        {y : I → FractionRing (MvPolynomial J ℚ)},
        (∀ i, HasDegreeAndRestriction ε (x i) (w i) (y i)) → (∀ i ∈ ex, ∑ j, M i j • w j = 0) →
          ∀ {η : Matrix I I ℤ}, η = M.transpose → ∀ q : I → ℤ, HasDegreeAndRestriction ε
            (∏ i, principalARun M (ks.map Subtype.val) (Sum.elim x 1) (.inl i) ^
              tropicalXRun η (ks.map Subtype.val) q i) (∑ i, q i • w i)
            (∏ i, principalARun M (ks.map Subtype.val) (Sum.elim y 1) (.inl i) ^
              tropicalXRun η (ks.map Subtype.val) q i) := by
  induction ks with
  | nil => exact fun _ _ _ _ hx _ _ _ q => .prod _ hx q
  | cons k ks ih =>
    intro M hM x w y hx hw η hη q
    have hkk := apply_self_of_symmetrizable hD hM k
    set S := ∑ j, max (-M k j) 0 • w j with hS
    have hS' : ∑ j, max (M k j) 0 • w j = S := by
      rw [← sub_eq_zero, hS, ← Finset.sum_sub_distrib, ← hw k k.2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_smul]
      congr 1
      omega
    have hnat : ∀ {F : Type _} [Field F] (x : I → F) (v : I → ℤ),
        ∏ j, x j ^ (v j).toNat = ∏ j, x j ^ max (v j) 0 := fun x v =>
      Finset.prod_congr rfl fun j _ => by rw [← zpow_natCast, Int.ofNat_toNat]
    have h1 : ∀ i, HasDegreeAndRestriction ε (exchange M k x i) (Function.update w k (S - w k) i)
        (exchange M k y i) := by
      intro i
      by_cases hi : i = k
      · subst hi
        rw [exchange, exchange, Function.update_self, Function.update_self, Function.update_self,
          hnat, hnat, hnat, hnat, div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg]
        exact ((hS' ▸ HasDegreeAndRestriction.prod _ hx _).add (.prod _ hx _)).mul (hx _).inv
      · rw [exchange, exchange, Function.update_of_ne hi, Function.update_of_ne hi,
          Function.update_of_ne hi]
        exact hx i
    have h2 : ∀ i ∈ ex, ∑ j, matrixMutation id M k i j • Function.update w k.1 (S - w k) j = 0 := by
      intro i hi
      rw [sum_smul_update, matrixMutation_of_eq id M k.1 i k.1 (.inr rfl)]
      by_cases hik : i = k
      · rw [hik, hkk, neg_zero, zero_smul, add_zero, ← neg_eq_zero, ← Finset.sum_neg_distrib,
          ← hw k k.2]
        exact Finset.sum_congr rfl fun j _ => by
          rw [matrixMutation_of_eq id M k.1 k.1 j (.inl rfl), neg_smul, neg_neg]
      · have e : ∀ j, matrixMutation id M k i j • w j = M i j • w j +
            (max (M i k) 0 • M k j • w j + M i k • max (-M k j) 0 • w j) -
              if j = k then (2 * M i k) • w k else 0 := by
          intro j
          by_cases hj : j = k
          · rw [if_pos hj, hj, matrixMutation_of_eq id M k.1 i k.1 (.inr rfl), hkk, neg_zero,
              max_self, zero_smul, smul_zero, smul_zero, add_zero, add_zero, ← sub_smul]
            congr 1
            ring
          · rw [if_neg hj, sub_zero, matrixMutation_of_ne id M k.1 i j hik hj, add_smul, add_smul,
              mul_smul, mul_smul, add_assoc]
            rfl
        rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hw i hi, hw k k.2, ← hS,
          Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
        module
    have h3 : ∑ i, tropicalXMutation η k q i • Function.update w k.1 (S - w k) i =
        ∑ i, q i • w i := by
      obtain ⟨s, hs, hsq⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 0 ≤ s * q k :=
        (le_total 0 (q k)).elim (fun h => ⟨1, .inl rfl, by simpa using h⟩)
          fun h => ⟨-1, .inr rfl, by simpa using h⟩
      have e : ∀ i, tropicalXMutation η k q i • w i = q i • w i + q k • max (s * M k i) 0 • w i -
          if i = k then (2 * q k) • w k else 0 := by
        intro i
        by_cases hi : i = k
        · rw [if_pos hi, hi, hkk, mul_zero, max_self, zero_smul, smul_zero, add_zero, ← sub_smul,
            show tropicalXMutation η k q k = -q k from if_pos rfl]
          congr 1
          ring
        · rw [if_neg hi, sub_zero, tropicalXMutation_eq η k q hi hs hsq, hη, Matrix.transpose_apply,
            add_smul, mul_comm, mul_smul]
      have hsS : ∑ i, max (s * M k i) 0 • w i = S := by
        rcases hs with rfl | rfl
        · simpa only [one_mul] using hS'
        · simp only [neg_one_mul, hS]
      rw [sum_smul_update, show tropicalXMutation η k q k = -q k from if_pos rfl,
        Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.smul_sum, hsS, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      module
    rw [List.map_cons, tropicalXRun, ← h3]
    simp only [principalARun_cons]
    exact ih (matrixMutation_symmetrizable hD hM k) h1 h2 (by rw [hη, matrixMutation_transpose]) _

/-- The matrix of `A_prin` is symmetrised by two copies of the factors. -/
theorem symmetrizable_fromBlocks {ex : Finset J} {D : J → ℤ}
    (hε : ∀ i ∈ ex, ∀ j, D i * ε i j = -(D j * ε j i)) :
    ∀ i ∈ ex.map Function.Embedding.inl, ∀ j, Sum.elim D D i * Matrix.fromBlocks ε 1 (-1) 0 i j =
      -(Sum.elim D D j * Matrix.fromBlocks ε 1 (-1) 0 j i) := by
  intro i hi j
  obtain ⟨i, hi', rfl⟩ := Finset.mem_map.1 hi
  rcases j with j | j
  · simpa using hε i hi' j
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]

/-- A character of the torus of a seed of `A_prin`, with its degree and its restriction. -/
theorem hasDegreeAndRestriction_fromBlocks [Fintype J] {ex : Finset J} {D : J → ℤ}
    (hD : ∀ i, 0 < D i) (hε : ∀ i ∈ ex, ∀ j, D i * ε i j = -(D j * ε j i))
    (ks : List (ex.map Function.Embedding.inl : Finset (J ⊕ J))) (q : J ⊕ J → ℤ) :
    HasDegreeAndRestriction ε
      (∏ e, principalARun (Matrix.fromBlocks ε 1 (-1) 0) (ks.map Subtype.val)
        (Sum.elim (fun j => algebraMap (MvPolynomial (J ⊕ J) ℚ) _ (X j)) 1) (.inl e) ^
          tropicalXRun (Matrix.fromBlocks ε 1 (-1) 0).transpose (ks.map Subtype.val) q e)
      (q ∘ Sum.inl - Matrix.vecMul (q ∘ Sum.inr) ε)
      (∏ e, principalARun (Matrix.fromBlocks ε 1 (-1) 0) (ks.map Subtype.val)
        (Sum.elim (Sum.elim (fun j => algebraMap (MvPolynomial J ℚ) _ (X j)) 1) 1) (.inl e) ^
          tropicalXRun (Matrix.fromBlocks ε 1 (-1) 0).transpose (ks.map Subtype.val) q e) := by
  rw [show q ∘ Sum.inl - Matrix.vecMul (q ∘ Sum.inr) ε = ∑ i, q i • principalWeight ε i by
    funext i
    simp [principalWeight, Matrix.vecMul, dotProduct, Pi.single_apply, sub_eq_add_neg]]
  refine hasDegreeAndRestriction_run (D := Sum.elim D D) (by simp [hD]) ks
    (symmetrizable_fromBlocks hε) HasDegreeAndRestriction.coordinate (fun i hi => ?_) rfl q
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hi
  funext j
  simp [principalWeight, Pi.single_apply, Matrix.one_apply]

/-- Along a run the monomials of `A_prin` and the tropical points of weight `0` follow the
coordinates of `X` and the tropical points of its dual. -/
theorem xMutationRun_xLift {I : Type*} [Fintype I] [DecidableEq I] {ex : Finset I} {D : I → ℤ}
    (hD : ∀ i, 0 < D i) {F : Type*} [Field F] {P : Set F} (hP : FockGoncharov.IsPositivePart P)
    (ks : List ex) : ∀ {M : Matrix I I ℤ}, (∀ i ∈ ex, ∀ j, D i * M i j = -(D j * M j i)) →
      ∀ {z : I ⊕ I → F}, (∀ t, z t ∈ P) → ∀ n : I → ℤ,
        xMutationRun M (ks.map Subtype.val) (xLift M z) =
            xLift ((ks.map Subtype.val).foldl (matrixMutation id) M)
              (principalARun M (ks.map Subtype.val) z) ∧
          tropicalXRun M.transpose (ks.map Subtype.val) (M.transpose.mulVec n) =
            ((ks.map Subtype.val).foldl (matrixMutation id) M).transpose.mulVec
              (tropicalARun M.transpose (ks.map Subtype.val) n) := by
  induction ks with
  | nil => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | cons k ks ih =>
    intro M hM z hz n
    have hkk := apply_self_of_symmetrizable hD hM k
    have h := ih (matrixMutation_symmetrizable hD hM k) (principalAMutation_mem hP M k.1 hz)
      (tropicalAMutation M.transpose k n)
    rw [List.map_cons, xMutationRun, xMutationValue_xLift hkk fun s => hP.ne_zero (hz s),
      tropicalXRun, tropicalXMutation_mulVec (η := M.transpose) hkk, matrixMutation_transpose]
    refine ⟨h.1, h.2.trans ?_⟩
    rw [tropicalARun, matrixMutation_transpose, List.foldl_cons]

end FurtherTheorems.ThetaBasesWitnesses

end
