/-
The facets of the cluster chambers lie in the orthogonal complements of c-vectors.
-/
import Canon.Lemmas.Checks.Cluster.Proofs.SignCoherence
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TropicalRun

/-!
# Cluster chambers and c-vectors

The c-vectors of a seed are dual to the g-vectors of its cluster variables, up to the multipliers.
So a cluster chamber consists of the points on which all c-vectors of its seed are non-negative,
and each facet lies in the orthogonal complement of one of them.

## Main statements

* `Checks.CVectors.exists_isGVector_sum_eq`: the duality.
* `Checks.CVectors.mem_clusterChamber_iff_forall_nonneg` and
  `Checks.CVectors.mem_clusterChamber_and_sum_eq_zero_iff`: the chamber and its facets, Lemma 5.12
  of Gross, Hacking, Keel and Kontsevich.
* `Checks.CVectors.mul_cVector_dual`: their c-vectors, those of the Langlands dual seeds, are
  multiples of these.
-/

noncomputable section

open Cluster Cluster.SkewSymmetrizableSeed Matrix MvPolynomial
open Checks.ClusterChamber (dir)

namespace Checks.CVectors

section GVector

variable {κ : Type*} [DecidableEq κ] {k : Type*} [CommRing k] [IsDomain k] {ε : Matrix κ κ ℤ}
  {z w : FractionRing (MvPolynomial (κ ⊕ κ) k)} {g g' : κ → ℤ}

/-- The g-vector is additive on products. -/
theorem isGVector_mul (h : IsGVector ε z g) (h' : IsGVector ε w g') :
    IsGVector ε (z * w) (g + g') := by
  obtain ⟨hz, P, Q, a, b, hQ, hPa, hQb, hPQ, rfl⟩ := h
  obtain ⟨hw, P', Q', a', b', hQ', hPa', hQb', hPQ', rfl⟩ := h'
  refine ⟨mul_ne_zero hz hw, P * P', Q * Q', a + a', b + b', mul_ne_zero hQ hQ', hPa.mul hPa',
    hQb.mul hQb', ?_, by abel⟩
  rw [map_mul, map_mul, ← hPQ, ← hPQ']
  ring

/-- The g-vector of a quotient. -/
theorem isGVector_div (h : IsGVector ε z g) (h' : IsGVector ε w g') :
    IsGVector ε (z / w) (g - g') := by
  obtain ⟨hw, P, Q, a, b, hQ, hPa, hQb, hPQ, rfl⟩ := h'
  have hP : P ≠ 0 := fun hP => mul_ne_zero hw ((map_ne_zero_iff _
    (IsFractionRing.injective _ _)).2 hQ) (by rw [hPQ, hP, map_zero])
  have hinv : IsGVector ε w⁻¹ (b - a) := ⟨inv_ne_zero hw, Q, P, b, a, hP, hQb, hPa,
    by rw [← hPQ, inv_mul_cancel_left₀ hw], rfl⟩
  have h0 := isGVector_mul h hinv
  rwa [← div_eq_mul_inv, ← neg_sub a b, ← sub_eq_add_neg] at h0

/-- A non-zero sum of two elements with one g-vector has it too. -/
theorem isGVector_add (h : IsGVector ε z g) (h' : IsGVector ε w g) (hne : z + w ≠ 0) :
    IsGVector ε (z + w) g := by
  obtain ⟨-, P, Q, a, b, hQ, hPa, hQb, hPQ, hg⟩ := h
  obtain ⟨-, P', Q', a', b', hQ', hPa', hQb', hPQ', hg'⟩ := h'
  have he : a' + b = a + b' := by
    have := hg.symm.trans hg'
    rw [sub_eq_sub_iff_add_eq_add] at this
    exact this.symm
  refine ⟨hne, P * Q' + P' * Q, Q * Q', a + b', b + b', mul_ne_zero hQ hQ',
    (hPa.mul hQb').add (he ▸ hPa'.mul hQb), hQb.mul hQb', ?_, by rw [hg]; abel⟩
  rw [map_add, map_mul, map_mul, map_mul, ← hPQ, ← hPQ']
  ring

/-- The g-vector of a monomial. -/
theorem isGVector_prod_pow {α : Type*} (s : Finset α)
    {y : α → FractionRing (MvPolynomial (κ ⊕ κ) k)} {G : α → κ → ℤ}
    (h : ∀ i ∈ s, IsGVector ε (y i) (G i)) (m : α → ℕ) :
    IsGVector ε (∏ i ∈ s, y i ^ m i) (∑ i ∈ s, m i • G i) := by
  classical
  have h1 : IsGVector ε (1 : FractionRing (MvPolynomial (κ ⊕ κ) k)) 0 :=
    ⟨one_ne_zero, 1, 1, 0, 0, one_ne_zero, isWeightedHomogeneous_one k _,
      isWeightedHomogeneous_one k _, by simp, by simp⟩
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine isGVector_mul ?_ (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    induction m i with
    | zero => simpa using h1
    | succ r hr =>
      rw [pow_succ, succ_nsmul]
      exact isGVector_mul hr (h i (Finset.mem_insert_self i s))

end GVector

variable {n : ℕ} {ε : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℕ+}

/-- The seeds after a list of mutations are reached from the first one. -/
theorem labelledReachable_seedAfter (ε : Matrix (Fin n) (Fin n) ℤ) (ks : List (Fin n)) :
    LabelledReachable (principalInitialSeed ε) (seedAfter ε ks) := by
  induction ks using List.reverseRecOn with
  | nil => exact .refl
  | append_singleton ks k ih => exact ih.tail ⟨dir k, seedAfter_append ε ks k⟩

/-- The cluster variables are not zero. -/
theorem seedAfter_ne_zero (ε : Matrix (Fin n) (Fin n) ℤ) (ks : List (Fin n)) (i : Fin n) :
    (seedAfter ε ks).1 (Fin.castAdd n i) ≠ 0 := by
  have hl : Fin.natAdd n i ∉ (Finset.univ : Finset (Fin n)).map (Fin.castAddEmb n) := fun h => by
    obtain ⟨x, -, hx⟩ := Finset.mem_map.1 h
    exact natAdd_ne_castAdd i x hx.symm
  refine (hasTropicalValue_of_labelledReachable (j := Sum.inr i) hl (fun l => ?_)
    (labelledReachable_seedAfter ε ks) _).ne_zero
  have h := hasTropicalValue_X (σ := Fin n ⊕ Fin n) (Sum.inr i) (finSumFinEquiv.symm l)
  simpa only [principalInitialSeed, Equiv.symm_apply_eq, finSumFinEquiv_apply_right] using h

/-- The coefficients stay, with the opposite rows of the matrix as degrees. -/
theorem isGVector_natAdd (ε : Matrix (Fin n) (Fin n) ℤ) (ks : List (Fin n)) (a : Fin n) :
    IsGVector ε ((seedAfter ε ks).1 (Fin.natAdd n a)) (-ε a) := by
  induction ks using List.reverseRecOn with
  | nil =>
    simp only [seedAfter, List.foldl_nil, principalInitialSeed, finSumFinEquiv_symm_apply_natAdd]
    exact ⟨(map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero _), X (Sum.inr a), 1,
      -ε a, 0, one_ne_zero, isWeightedHomogeneous_X ℚ _ _, isWeightedHomogeneous_one ℚ _,
      by rw [map_one, mul_one], (sub_zero _).symm⟩
  | append_singleton ks k ih =>
    rw [seedAfter_append]
    simp only [mutationAt]
    rwa [Function.update_of_ne (natAdd_ne_castAdd a k)]

/-- The degrees of the monomials in an exchange relation. -/
theorem isGVector_exchange {ks : List (Fin n)} {G : Fin n → Fin n → ℤ}
    (hG : ∀ i, IsGVector ε ((seedAfter ε ks).1 (Fin.castAdd n i)) (G i)) (k : Fin n) (s : ℤ) :
    IsGVector ε (∏ i, (seedAfter ε ks).1 i ^ (s * (seedAfter ε ks).2 i (dir k)).toNat)
      (∑ i, max (s * exchangeBlock ε ks i k) 0 • G i -
        ∑ a, max (s * cVector ε ks k a) 0 • ε a) := by
  have h₁ := isGVector_prod_pow Finset.univ (fun i _ => hG i)
    fun i => (s * exchangeBlock ε ks i k).toNat
  have h₂ := isGVector_prod_pow Finset.univ (fun a _ => isGVector_natAdd ε ks a)
    fun a => (s * cVector ε ks k a).toNat
  simp only [← natCast_zsmul, Int.ofNat_toNat, smul_neg, Finset.sum_neg_distrib] at h₁ h₂
  rw [Fin.prod_univ_add, sub_eq_add_neg]
  exact isGVector_mul h₁ h₂

/-- **Duality** of the g-vectors of the cluster variables and the c-vectors of their seed. -/
theorem exists_isGVector_sum_eq
    (hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)) (ks : List (Fin n)) :
    ∃ G : Fin n → Fin n → ℤ, (∀ i, IsGVector ε ((seedAfter ε ks).1 (Fin.castAdd n i)) (G i)) ∧
      (∀ j, ∑ i, exchangeBlock ε ks i j • G i = ∑ a, cVector ε ks j a • ε a) ∧
      ∀ i j, cVector ε ks i ⬝ᵥ dualBasisPoint d (G j) =
        if i = j then ((multiplierLcm d / d i : ℕ) : ℤ) else 0 := by
  induction ks using List.reverseRecOn with
  | nil =>
    refine ⟨fun i => Pi.single i 1, isGVector_principalInitialSeed ε, fun j => ?_, fun i j => ?_⟩
    · ext l
      simp [exchangeBlock_nil, cVector_nil, Finset.sum_apply, Pi.single_apply, ite_apply]
    · rcases eq_or_ne i j with rfl | h
      · simp [cVector_nil, dualBasisPoint, dotProduct, Pi.single_apply]
      · simp [cVector_nil, dualBasisPoint, dotProduct, Pi.single_apply, h, h.symm]
  | append_singleton ks k ih =>
    obtain ⟨G, hG, hη, hc⟩ := ih
    obtain ⟨s, hs, hsc⟩ := exists_sign_cVector ks hε k
    set η := exchangeBlock ε ks with hηdef
    set m := ∑ i, max (-(s * η i k)) 0 • G i with hmdef
    have hkk : η k k = 0 :=
      (mul_eq_zero.1 (self_eq_neg.1 (exchangeBlock_skew ks hε k k))).resolve_left
        (by exact_mod_cast (d k).ne_zero)
    -- both monomials of the exchange relation have the degree of the one without coefficients
    have hm : ∀ t : ℤ, t = s ∨ t = -s → IsGVector ε
        (∏ i, (seedAfter ε ks).1 i ^ (t * (seedAfter ε ks).2 i (dir k)).toNat) m := by
      intro t ht
      convert isGVector_exchange hG k t using 1
      rcases ht with rfl | rfl
      · have h1 : ∀ i, max (t * η i k) 0 = t * η i k + max (-(t * η i k)) 0 := fun i => by
          linear_combination max_zero_sub_max_neg_zero (t * η i k)
        simp only [← hηdef, h1, max_eq_left (hsc _), add_smul, Finset.sum_add_distrib, mul_smul,
          ← Finset.smul_sum, hη, add_sub_cancel_left, m]
      · simp [m, ← hηdef, max_eq_right (neg_nonpos.2 (hsc _))]
    have hsum : ∀ f : Fin n → ℤ, ∑ i, f i • Function.update G k (m - G k) i =
        ∑ i, f i • G i + f k • (m - G k - G k) := fun f => by
      have h1 : ∀ i, f i • Function.update G k (m - G k) i =
          f i • G i + if i = k then f k • (m - G k - G k) else 0 := fun i => by
        rcases eq_or_ne i k with rfl | hi
        · rw [Function.update_self, if_pos rfl, ← smul_add, add_sub_cancel]
        · rw [Function.update_of_ne hi, if_neg hi, add_zero]
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine ⟨Function.update G k (m - G k), fun i => ?_, fun j => ?_, fun i j => ?_⟩
    · rcases eq_or_ne i k with rfl | hi
      · have hne := seedAfter_ne_zero ε (ks ++ [i]) i
        rw [Function.update_self]
        rw [seedAfter_append] at hne ⊢
        simp only [mutationAt, Function.update_self] at hne ⊢
        have h1 := hm 1 (by omega)
        have h2 := hm (-1) (by omega)
        simp only [one_mul, neg_one_mul] at h1 h2
        exact isGVector_div (isGVector_add h1 h2 (div_ne_zero_iff.1 hne).1) (hG i)
      · rw [Function.update_of_ne hi, seedAfter_append]
        simp only [mutationAt]
        rw [Function.update_of_ne fun h => hi (Fin.castAdd_injective n n h)]
        exact hG i
    · rw [hsum]
      rcases eq_or_ne j k with rfl | hj
      · have h1 : ∀ i, exchangeBlock ε (ks ++ [j]) i j = -η i j := fun i => by
          rw [exchangeBlock_append]
          exact matrixMutation_of_eq id η j i j (.inr rfl)
        simp only [h1, cVector_append_self, neg_smul, Finset.sum_neg_distrib, hη, hkk, zero_smul,
          neg_zero, add_zero]
      · have h1 : ∀ i, exchangeBlock ε (ks ++ [k]) i j = η i j + η k j * max (-(s * η i k)) 0 +
            max (s * η k j) 0 * η i k - if i = k then 2 * η k j else 0 := fun i => by
          rw [exchangeBlock_append]
          rcases eq_or_ne i k with rfl | hi
          · rw [matrixMutation_of_eq id _ i i j (.inl rfl), if_pos rfl, hkk]
            simp
            ring
          · rw [matrixMutation_of_ne id _ k i j hi hj, if_neg hi, sub_zero]
            rcases hs with rfl | rfl
            · simp only [one_mul, id]
              linear_combination η k j * max_zero_sub_max_neg_zero (η i k) -
                η i k * max_zero_sub_max_neg_zero (η k j)
            · simp
              ring
        have h2 : ∑ i, (if i = k then 2 * η k j else 0) • G i = (2 * η k j) • G k := by
          simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        simp only [h1, cVector_append_of_ne ε ks hj hs (hsc _), add_smul, sub_smul, mul_smul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, hη, h2, hkk,
          mul_zero, neg_zero, max_self, if_true, ← hmdef, ← hηdef]
        module
    · have hcm : ∀ i, cVector ε ks i ⬝ᵥ dualBasisPoint d (m - G k) = max (-(s * η i k)) 0 *
          (multiplierLcm d / d i : ℕ) - if i = k then ((multiplierLcm d / d i : ℕ) : ℤ) else 0 :=
        fun i => by
          have h1 : dualBasisPoint d (m - G k) =
              ∑ l, max (-(s * η l k)) 0 • dualBasisPoint d (G l) - dualBasisPoint d (G k) := by
            change dualBasisHom d (m - G k) = _
            simp only [m, map_sub, map_sum, map_zsmul]
            rfl
          rw [h1, dotProduct_sub, dotProduct_sum, hc]
          simp only [dotProduct_smul, hc, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, if_true]
      have hk : cVector ε (ks ++ [k]) k = -cVector ε ks k := funext (cVector_append_self ε ks k)
      rcases eq_or_ne i k with rfl | hi
      · rw [hk, neg_dotProduct]
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self, hcm, hkk]
          simp
        · rw [Function.update_of_ne hj, hc, if_neg hj.symm, neg_zero]
      · have hi' : cVector ε (ks ++ [k]) i = cVector ε ks i + max (s * η k i) 0 • cVector ε ks k :=
          funext fun a => cVector_append_of_ne ε ks hi hs (hsc a)
        rw [hi', add_dotProduct, smul_dotProduct]
        rcases eq_or_ne j k with rfl | hj
        · have h1 : ((multiplierLcm d / d i : ℕ) : ℤ) * max (-(s * η i j)) 0 =
              (multiplierLcm d / d j : ℕ) * max (s * η j i) 0 := by
            rw [mul_max_of_nonneg _ _ (Int.natCast_nonneg _),
              mul_max_of_nonneg _ _ (Int.natCast_nonneg _), mul_zero, mul_zero]
            congr 1
            linear_combination -s * multiplierLcm_div_mul_exchangeBlock ks hε i j
          rw [Function.update_self, hcm, hcm, hkk, if_neg hi, if_pos rfl, mul_zero, neg_zero,
            max_self, smul_eq_mul]
          linear_combination h1
        · rw [Function.update_of_ne hj, hc, hc, if_neg hj.symm, smul_zero, add_zero]

variable {S : (Fin (n + n) → FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ)) ×
    Matrix (Fin (n + n)) (Finset.univ.map (Fin.castAddEmb n) : Finset (Fin (n + n))) ℤ}
  {hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)}

/-- The seeds reached from the first one come from lists of mutations. -/
theorem exists_seedAfter_eq (hS : LabelledReachable (principalInitialSeed ε) S) :
    ∃ ks, seedAfter ε ks = S := by
  induction hS with
  | refl => exact ⟨[], rfl⟩
  | tail _ hstep ih =>
    obtain ⟨ks, rfl⟩ := ih
    obtain ⟨k, rfl⟩ := hstep
    obtain ⟨l, -, hl⟩ := Finset.mem_map.1 k.2
    exact ⟨ks ++ [l], by rw [seedAfter_append, show dir l = k from Subtype.ext hl]⟩

/-- The value of a c-vector at a combination of the g-vectors of the cluster variables. -/
theorem sum_cVector_mul (hS : LabelledReachable (principalInitialSeed ε) S) {g : Fin n → Fin n → ℤ}
    (hg : ∀ i, IsGVector ε (S.1 (Fin.castAdd n i)) (g i))
    (hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)) (c : Fin n → ℝ) (i : Fin n) :
    ∑ a, (S.2 (Fin.natAdd n a) (dir i) : ℝ) * ∑ j, c j * dualBasisPoint d (g j) a =
      c i * (multiplierLcm d / d i : ℕ) := by
  obtain ⟨ks, rfl⟩ := exists_seedAfter_eq hS
  obtain ⟨G, hG, -, hc⟩ := exists_isGVector_sum_eq hε ks
  obtain rfl : G = g := funext fun i => (hG i).unique (hg i)
  have h : ∀ j, ∑ a, ((seedAfter ε ks).2 (Fin.natAdd n a) (dir i) : ℝ) * dualBasisPoint d (G j) a =
      if i = j then ((multiplierLcm d / d i : ℕ) : ℝ) else 0 := fun j => by
    simpa only [dotProduct, cVector, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_zero,
      Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) (hc i j)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm _ (c _), ← Finset.mul_sum, h, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- **Lemma 5.12** of the source: the cluster chamber of a seed consists of the points at which
all c-vectors of the seed are non-negative. -/
theorem mem_clusterChamber_iff_forall_nonneg
    {hS : LabelledReachable (principalInitialSeed ε) S} {x : Fin n → ℝ} :
    x ∈ clusterChamber d ε hε S hS ↔
      ∀ i, 0 ≤ ∑ a, (S.2 (Fin.natAdd n a) (dir i) : ℝ) * x a := by
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Fin n → ℤ, ∀ i, IsGVector ε (S.1 (Fin.castAdd n i)) (g i) := by
    obtain ⟨ks, rfl⟩ := exists_seedAfter_eq hS
    exact (exists_isGVector_sum_eq hε ks).imp fun g hg => hg.1
  have hw : ∀ i, (0 : ℝ) < (multiplierLcm d / d i : ℕ) := fun i =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (by exact_mod_cast multiplierLcm_div_ne_zero d i))
  rw [mem_clusterChamber_iff hg]
  refine ⟨?_, fun hx => ⟨fun j => (∑ a, (S.2 (Fin.natAdd n a) (dir j) : ℝ) * x a) /
    (multiplierLcm d / d j : ℕ), fun j => div_nonneg (hx j) (hw j).le, ?_⟩⟩
  · rintro ⟨c, hc, rfl⟩ i
    rw [sum_cVector_mul hS hg hε]
    exact mul_nonneg (hc i) (hw i).le
  · set L := (Matrix.of fun i a => (S.2 (Fin.natAdd n a) (dir i) : ℝ)).mulVecLin
    have hL : ∀ c : Fin n → ℝ, L (fun a => ∑ j, c j * dualBasisPoint d (g j) a) =
        fun i => c i * (multiplierLcm d / d i : ℕ) := fun c =>
      funext (sum_cVector_mul hS hg hε c)
    have hinj : Function.Injective L := LinearMap.injective_iff_surjective.2 fun y =>
      ⟨_, (hL fun i => y i / (multiplierLcm d / d i : ℕ)).trans
        (funext fun i => div_mul_cancel₀ _ (hw i).ne')⟩
    refine hinj ((hL _).trans (funext fun i => ?_)).symm
    exact div_mul_cancel₀ _ (hw i).ne'

/-- The facet spanned by the g-vectors of the other variables lies in the orthogonal complement of
the c-vector. -/
theorem mem_clusterChamber_and_sum_eq_zero_iff
    {hS : LabelledReachable (principalInitialSeed ε) S} {g : Fin n → Fin n → ℤ}
    (hg : ∀ i, IsGVector ε (S.1 (Fin.castAdd n i)) (g i)) (i : Fin n) {x : Fin n → ℝ} :
    (x ∈ clusterChamber d ε hε S hS ∧ ∑ a, (S.2 (Fin.natAdd n a) (dir i) : ℝ) * x a = 0) ↔
      ∃ c : Fin n → ℝ, (∀ j, 0 ≤ c j) ∧ c i = 0 ∧
        x = fun a => ∑ j, c j * (dualBasisPoint d (g j) a : ℝ) := by
  have hw : ((multiplierLcm d / d i : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast multiplierLcm_div_ne_zero d i
  rw [mem_clusterChamber_iff hg]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, h0⟩
    rw [sum_cVector_mul hS hg hε] at h0
    exact ⟨c, hc, (mul_eq_zero.1 h0).resolve_right hw, rfl⟩
  · rintro ⟨c, hc, h0, rfl⟩
    exact ⟨⟨c, hc, rfl⟩, by rw [sum_cVector_mul hS hg hε, h0, zero_mul]⟩

/-- The exchange matrices of the Langlands dual seeds. -/
theorem exchangeBlock_dual (ε : Matrix (Fin n) (Fin n) ℤ) (ks : List (Fin n)) :
    exchangeBlock (-εᵀ) ks = -(exchangeBlock ε ks)ᵀ := by
  induction ks using List.reverseRecOn with
  | nil => simp [exchangeBlock_nil]
  | append_singleton ks k ih =>
    rw [exchangeBlock_append, exchangeBlock_append, ih,
      GarsideBaxter.DonaldsonThomas.matrixMutation_opposite, matrixMutation_transpose]

/-- The c-vector of the Langlands dual seed has the coordinates `cVector (-εᵀ) ks i` in the basis
`d a • e a`, so it is the multiple `d i` of that of the seed. -/
theorem mul_cVector_dual (hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i))
    (ks : List (Fin n)) (i a : Fin n) :
    ((d a : ℕ) : ℤ) * cVector (-εᵀ) ks i a = (d i : ℕ) * cVector ε ks i a := by
  induction ks using List.reverseRecOn generalizing i with
  | nil =>
    rw [cVector_nil, cVector_nil]
    split_ifs with h <;> simp [h]
  | append_singleton ks k ih =>
    by_cases hi : i = k
    · subst hi
      rw [cVector_append_self, cVector_append_self, mul_neg, mul_neg, ih]
    · obtain ⟨s, hs, hsc⟩ := exists_sign_cVector ks hε k
      have hd : ∀ j : Fin n, (0 : ℤ) < (d j : ℕ) := fun j => by exact_mod_cast (d j).pos
      have hsd : 0 ≤ s * cVector (-εᵀ) ks k a := by
        refine nonneg_of_mul_nonneg_right (a := ((d a : ℕ) : ℤ)) ?_ (hd a)
        rw [mul_left_comm, ih, mul_left_comm]
        exact mul_nonneg (hd k).le (hsc a)
      have hmax : ((d k : ℕ) : ℤ) * max (s * exchangeBlock (-εᵀ) ks k i) 0 =
          (d i : ℕ) * max (s * exchangeBlock ε ks k i) 0 := by
        rw [mul_max_of_nonneg _ _ (hd k).le, mul_max_of_nonneg _ _ (hd i).le, exchangeBlock_dual,
          mul_zero, mul_zero, mul_left_comm, mul_left_comm _ s, neg_apply, transpose_apply, mul_neg,
          exchangeBlock_skew ks hε i k, neg_neg]
      rw [cVector_append_of_ne _ ks hi hs hsd, cVector_append_of_ne _ ks hi hs (hsc a)]
      linear_combination ih i + max (s * exchangeBlock (-εᵀ) ks k i) 0 * ih k +
        cVector ε ks k a * hmax

end Checks.CVectors
