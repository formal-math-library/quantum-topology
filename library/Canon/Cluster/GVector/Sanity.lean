import Canon.Cluster.FieldSeedMutationAt
import Canon.Cluster.GVector
import Canon.Cluster.Scattering.ClusterChamber
import Canon.Lemmas.Checks.GVectorWeight
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.Cluster.TropicalValue
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tests for g-vectors

The degrees of the variables, uniqueness, products and inverses; the g-vectors `(-1, 0)` and
`(1, -1)` of the two first mutated variables of type `A₂`, which are those of the mutation of
the seed with principal coefficients; the degrees of the coefficients of type `B₂`, where rows
and columns differ; elements that are not homogeneous.  The g-vectors are the weights of a torus,
and every cluster monomial, after any mutations, has exactly one.
-/

namespace Cluster.GVectorSanity

open MvPolynomial

variable {κ : Type*} [DecidableEq κ] {k : Type*} [CommRing k] [IsDomain k] {ε : Matrix κ κ ℤ}

/-- A polynomial seen in the field of rational functions. -/
noncomputable abbrev frac (P : MvPolynomial (κ ⊕ κ) k) :
    FractionRing (MvPolynomial (κ ⊕ κ) k) :=
  algebraMap (MvPolynomial (κ ⊕ κ) k) (FractionRing (MvPolynomial (κ ⊕ κ) k)) P

/-- A homogeneous non-zero polynomial has its degree as g-vector. -/
theorem isGVector_frac {P : MvPolynomial (κ ⊕ κ) k} {a : κ → ℤ} (hP : P ≠ 0)
    (h : P.IsWeightedHomogeneous (principalWeight ε) a) : IsGVector ε (frac P) a :=
  ⟨(map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hP, P, 1, a, 0, one_ne_zero, h,
    isWeightedHomogeneous_one k _, by rw [map_one, mul_one], (sub_zero a).symm⟩

/-- The variable `x i` has the g-vector of the `i`-th basis vector, and the coefficient `t j`
minus the `j`-th row of `ε`, that is `-p*(e j)`. -/
theorem isGVector_variables (i : κ) :
    IsGVector ε (frac (X (Sum.inl i) : MvPolynomial (κ ⊕ κ) k)) (Pi.single i 1) ∧
      IsGVector ε (frac (X (Sum.inr i) : MvPolynomial (κ ⊕ κ) k)) (-ε i) :=
  ⟨isGVector_frac (X_ne_zero _) (isWeightedHomogeneous_X k _ _),
    isGVector_frac (X_ne_zero _) (isWeightedHomogeneous_X k _ _)⟩

/-- The g-vector is unique. -/
theorem isGVector_unique {z : FractionRing (MvPolynomial (κ ⊕ κ) k)} {g g' : κ → ℤ}
    (h : IsGVector ε z g) (h' : IsGVector ε z g') : g = g' := by
  obtain ⟨hz, P, Q, a, b, hQ, hPa, hQb, hPQ, rfl⟩ := h
  obtain ⟨-, P', Q', a', b', hQ', hPa', hQb', hPQ', rfl⟩ := h'
  have hP : P ≠ 0 := by
    rintro rfl
    rw [map_zero] at hPQ
    exact mul_ne_zero hz ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hQ) hPQ
  have he : P * Q' = P' * Q := IsFractionRing.injective _
      (FractionRing (MvPolynomial (κ ⊕ κ) k)) (by rw [map_mul, map_mul, ← hPQ, ← hPQ']; ring)
  have h1 := hPa.mul hQb'
  rw [he] at h1
  have h2 := IsWeightedHomogeneous.inj_right (he ▸ mul_ne_zero hP hQ') h1 (hPa'.mul hQb)
  exact sub_eq_sub_iff_add_eq_add.2 h2

/-- The g-vector is additive on products. -/
theorem isGVector_mul {z w : FractionRing (MvPolynomial (κ ⊕ κ) k)} {g g' : κ → ℤ}
    (h : IsGVector ε z g) (h' : IsGVector ε w g') : IsGVector ε (z * w) (g + g') := by
  obtain ⟨hz, P, Q, a, b, hQ, hPa, hQb, hPQ, rfl⟩ := h
  obtain ⟨hw, P', Q', a', b', hQ', hPa', hQb', hPQ', rfl⟩ := h'
  refine ⟨mul_ne_zero hz hw, P * P', Q * Q', a + a', b + b', mul_ne_zero hQ hQ', hPa.mul hPa',
    hQb.mul hQb', ?_, by abel⟩
  rw [map_mul, map_mul, ← hPQ, ← hPQ']
  ring

/-- The g-vector of the inverse is the opposite one. -/
theorem isGVector_inv {z : FractionRing (MvPolynomial (κ ⊕ κ) k)} {g : κ → ℤ}
    (h : IsGVector ε z g) : IsGVector ε z⁻¹ (-g) := by
  obtain ⟨hz, P, Q, a, b, hQ, hPa, hQb, hPQ, rfl⟩ := h
  have hP : P ≠ 0 := by
    rintro rfl
    rw [map_zero] at hPQ
    exact mul_ne_zero hz ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hQ) hPQ
  exact ⟨inv_ne_zero hz, Q, P, b, a, hP, hQb, hPa,
    by rw [← hPQ, inv_mul_cancel_left₀ hz], by abel⟩

/-- Zero has no g-vector. -/
theorem not_isGVector_zero (g : κ → ℤ) :
    ¬ IsGVector ε (0 : FractionRing (MvPolynomial (κ ⊕ κ) k)) g :=
  fun h => h.1 rfl

/-- The element `1 + x i` is not homogeneous, so it has no g-vector. -/
theorem not_isGVector_one_add (i : κ) (g : κ → ℤ) :
    ¬ IsGVector ε (frac (1 + X (Sum.inl i) : MvPolynomial (κ ⊕ κ) k)) g := by
  classical
  rintro ⟨-, P, Q, a, b, hQ, hPa, hQb, hPQ, rfl⟩
  have he : (1 + X (Sum.inl i)) * Q = P := IsFractionRing.injective _
      (FractionRing (MvPolynomial (κ ⊕ κ) k)) (by rw [map_mul, ← hPQ])
  rw [add_mul, one_mul] at he
  obtain ⟨u, hu⟩ := ne_zero_iff.1 hQ
  have hwu := hQb hu
  have h1 := isWeightedHomogeneous_X k (principalWeight ε) (Sum.inl i)
  have hXQ := h1.mul hQb
  have hne : principalWeight ε (Sum.inl i) + b ≠ b := fun h => by
    have := congrFun h i
    simp [principalWeight] at this
  have hQP : coeff u P = coeff u Q := by
    rw [← he, coeff_add]
    simp [hXQ.coeff_eq_zero u (by rw [hwu]; exact hne.symm)]
  have hu' : coeff u P ≠ 0 := hQP ▸ hu
  have hab : a = b := (hPa hu').symm.trans hwu
  subst hab
  set v := Finsupp.single (Sum.inl i) 1 + u
  have hv : Finsupp.weight (principalWeight ε) v = principalWeight ε (Sum.inl i) + a := by
    rw [map_add, hwu, Finsupp.weight_single, one_smul]
  have h2 : coeff v P = coeff u Q := by
    rw [← he, coeff_add, coeff_X_mul, hQb.coeff_eq_zero v (by rw [hv]; exact hne), zero_add]
  exact hne (hv.symm.trans (hPa (h2 ▸ hu)))

/-- The matrix `ε` of type `A₂`. -/
def a2ε : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; -1, 0]

/-- Value. For type `A₂` the mutated variables `(1 + x₂ t₁) / x₁` and `(t₂ + x₁) / x₂` have the
g-vectors `(-1, 0)` and `(1, -1)`, and no other. -/
theorem a2_isGVector :
    IsGVector a2ε
        (frac (1 + X (Sum.inl 1) * X (Sum.inr 0) : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) *
          (frac (X (Sum.inl 0)))⁻¹) ![-1, 0] ∧
      IsGVector a2ε
        (frac (X (Sum.inr 1) + X (Sum.inl 0) : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) *
          (frac (X (Sum.inl 1)))⁻¹) ![1, -1] ∧
      ¬ IsGVector a2ε
        (frac (X (Sum.inr 1) + X (Sum.inl 0) : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) *
          (frac (X (Sum.inl 1)))⁻¹) ![0, -1] := by
  have h1 : (1 + X (Sum.inl 1) * X (Sum.inr 0) :
      MvPolynomial (Fin 2 ⊕ Fin 2) ℚ).IsWeightedHomogeneous (principalWeight a2ε) 0 := by
    refine (isWeightedHomogeneous_one ℚ _).add ?_
    have h := (isWeightedHomogeneous_X ℚ (principalWeight a2ε) (Sum.inl 1)).mul
      (isWeightedHomogeneous_X ℚ (principalWeight a2ε) (Sum.inr 0))
    have e : principalWeight a2ε (Sum.inl 1) + principalWeight a2ε (Sum.inr 0) = 0 := by
      funext j
      fin_cases j <;> simp [principalWeight, a2ε]
    rwa [e] at h
  have h2 : (X (Sum.inr 1) + X (Sum.inl 0) :
      MvPolynomial (Fin 2 ⊕ Fin 2) ℚ).IsWeightedHomogeneous (principalWeight a2ε) ![1, 0] := by
    refine IsWeightedHomogeneous.add ?_ ?_
    · have e : principalWeight a2ε (Sum.inr 1) = ![1, 0] := by
        funext j
        fin_cases j <;> simp [principalWeight, a2ε]
      have h := isWeightedHomogeneous_X ℚ (principalWeight a2ε) (Sum.inr 1)
      rwa [e] at h
    · have e : principalWeight a2ε (Sum.inl 0) = ![1, 0] := by
        funext j
        fin_cases j <;> simp [principalWeight]
      have h := isWeightedHomogeneous_X ℚ (principalWeight a2ε) (Sum.inl 0)
      rwa [e] at h
  have n1 : (1 + X (Sum.inl 1) * X (Sum.inr 0) : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) ≠ 0 :=
    fun h => by simpa using congrArg (eval (0 : Fin 2 ⊕ Fin 2 → ℚ)) h
  have n2 : (X (Sum.inr 1) + X (Sum.inl 0) : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) ≠ 0 :=
    fun h => by simpa using congrArg (eval (fun _ => (1 : ℚ))) h
  have e1 : (0 : Fin 2 → ℤ) + -Pi.single 0 1 = ![-1, 0] := by
    funext j
    fin_cases j <;> simp
  have e2 : (![1, 0] : Fin 2 → ℤ) + -Pi.single 1 1 = ![1, -1] := by
    funext j
    fin_cases j <;> simp
  have g1 := isGVector_mul (isGVector_frac n1 h1)
    (isGVector_inv (isGVector_variables (ε := a2ε) (k := ℚ) 0).1)
  have g2 := isGVector_mul (isGVector_frac n2 h2)
    (isGVector_inv (isGVector_variables (ε := a2ε) (k := ℚ) 1).1)
  rw [e1] at g1
  rw [e2] at g2
  exact ⟨g1, g2, fun h => by simpa using congrFun (isGVector_unique g2 h) 0⟩

/-- Value. For type `A₂` the coefficient `t₁` has the degree `-p*(e 1) = (0, -1)`, not `(0, 1)`. -/
theorem a2_coefficient :
    IsGVector a2ε (frac (X (Sum.inr 0) : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)) ![0, -1] ∧
      ¬ IsGVector a2ε (frac (X (Sum.inr 0) : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)) ![0, 1] := by
  have h := (isGVector_variables (ε := a2ε) (k := ℚ) 0).2
  have e : -a2ε 0 = ![0, -1] := by
    funext j
    fin_cases j <;> simp [a2ε]
  rw [e] at h
  exact ⟨h, fun h' => by simpa using congrFun (isGVector_unique h h') 1⟩

/-- The matrix `ε` of type `B₂`: skew-symmetrizable and not skew-symmetric. -/
def b2ε : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; -2, 0]

/-- Value. For type `B₂` the degree of a coefficient is read along a row of `ε`: `t₁` has the
degree `(0, -1)` and `t₂` the degree `(2, 0)`, as `t₂ + x₁²` is homogeneous. -/
theorem b2_coefficient :
    IsGVector b2ε (frac (X (Sum.inr 0) : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)) ![0, -1] ∧
      IsGVector b2ε (frac (X (Sum.inr 1) : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)) ![2, 0] := by
  have h := fun j => (isGVector_variables (ε := b2ε) (k := ℚ) j).2
  have e₀ : -b2ε 0 = ![0, -1] := by
    funext j
    fin_cases j <;> simp [b2ε]
  have e₁ : -b2ε 1 = ![2, 0] := by
    funext j
    fin_cases j <;> simp [b2ε]
  exact ⟨e₀ ▸ h 0, e₁ ▸ h 1⟩

/-- Link. The element with g-vector `(1, -1)` is the new variable of the mutation at the second
label of the seed of type `A₂` with principal coefficients, whose matrix is `(εᵗ; 1)`. -/
theorem a2_mutationAt :
    (SkewSymmetrizableSeed.mutationAt (ex := ({1} : Finset (Fin 4)))
      ⟨1, Finset.mem_singleton_self 1⟩
      (fun i : Fin 4 => frac (X (finSumFinEquiv.symm i : Fin 2 ⊕ Fin 2) :
        MvPolynomial (Fin 2 ⊕ Fin 2) ℚ))
      (Matrix.of fun i _ => ![a2ε 1 0, a2ε 1 1, 0, 1] i)).1 1 =
      frac (X (Sum.inr 1) + X (Sum.inl 0) : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) *
        (frac (X (Sum.inl 1)))⁻¹ := by
  simp [SkewSymmetrizableSeed.mutationAt, Fin.prod_univ_four, a2ε, frac, finSumFinEquiv,
    Fin.addCases, div_eq_mul_inv, map_add]

/-- Link. Over an infinite field the g-vectors are the weights of the torus that multiplies `x i`
by its coordinate `τ i` and `t j` by the character `-ε j`. -/
theorem isGVector_iff_torus {F : Type*} [Field F] [Infinite F] [Fintype κ]
    (z : FractionRing (MvPolynomial (κ ⊕ κ) F)) (g : κ → ℤ) :
    IsGVector ε z g ↔ z ≠ 0 ∧ ∀ (τ : κ → Fˣ)
      (φ : FractionRing (MvPolynomial (κ ⊕ κ) F) →ₐ[F] FractionRing (MvPolynomial (κ ⊕ κ) F)),
      (∀ i, φ (frac (X (Sum.inl i))) = (τ i : F) • frac (X (Sum.inl i))) →
      (∀ j, φ (frac (X (Sum.inr j))) =
        ((∏ i, τ i ^ (-ε j i) : Fˣ) : F) • frac (X (Sum.inr j))) →
      φ z = ((∏ i, τ i ^ g i : Fˣ) : F) • z := by
  have hC : ∀ c : F, algebraMap (MvPolynomial (κ ⊕ κ) F) (FractionRing (MvPolynomial (κ ⊕ κ) F))
      (C c) = algebraMap F _ c := fun c =>
    (IsScalarTower.algebraMap_apply F (MvPolynomial (κ ⊕ κ) F) _ c).symm
  have hc : ∀ (τ : κ → Fˣ) (c : F), Checks.GVectorWeight.act ε τ (algebraMap F _ c) =
      algebraMap F _ c := fun τ c => by
    rw [← hC, Checks.GVectorWeight.act_algebraMap, Checks.GVectorWeight.scale, aeval_C,
      algebraMap_eq]
  have hX : ∀ (τ : κ → Fˣ) (s : κ ⊕ κ), Checks.GVectorWeight.act ε τ (frac (X s)) =
      Checks.GVectorWeight.character (principalWeight ε s) τ • frac (X s) := fun τ s => by
    rw [Checks.GVectorWeight.act_algebraMap, Checks.GVectorWeight.scale, aeval_X, map_mul, hC,
      Algebra.smul_def]
  have hl : ∀ (τ : κ → Fˣ) (i : κ),
      Checks.GVectorWeight.character (principalWeight ε (Sum.inl i)) τ = τ i := fun τ i => by
    rw [Checks.GVectorWeight.character_apply, principalWeight, Sum.elim_inl,
      Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp),
      Pi.single_eq_same, zpow_one]
  rw [Checks.GVectorWeight.isGVector_iff_act]
  refine and_congr_right fun _ => forall_congr' fun τ => ?_
  constructor
  · intro h φ h1 h2
    have e : (φ : FractionRing (MvPolynomial (κ ⊕ κ) F) →+*
        FractionRing (MvPolynomial (κ ⊕ κ) F)) = Checks.GVectorWeight.act ε τ := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (κ ⊕ κ) F))
        (MvPolynomial.ringHom_ext (fun c => ?_) fun s => ?_)
      · exact (congrArg φ (hC c)).trans ((φ.commutes c).trans
          ((hc τ c).symm.trans (congrArg _ (hC c).symm)))
      · rcases s with i | j
        · exact (h1 i).trans ((hX τ _).trans (by rw [hl])).symm
        · exact (h2 j).trans (hX τ (Sum.inr j)).symm
    rw [Algebra.smul_def]
    exact (RingHom.congr_fun e z).trans (h)
  · intro h
    have h' := h { Checks.GVectorWeight.act ε τ with commutes' := hc τ }
      (fun i => (hX τ _).trans (by rw [hl])) fun j => hX τ _
    rw [Algebra.smul_def] at h'
    exact h'

/-- A non-zero sum of two elements with one g-vector has it too. -/
theorem isGVector_add {z w : FractionRing (MvPolynomial (κ ⊕ κ) k)} {g : κ → ℤ}
    (h : IsGVector ε z g) (h' : IsGVector ε w g) (hne : z + w ≠ 0) : IsGVector ε (z + w) g := by
  obtain ⟨-, P, Q, a, b, hQ, hPa, hQb, hPQ, hg⟩ := h
  obtain ⟨-, P', Q', a', b', hQ', hPa', hQb', hPQ', hg'⟩ := h'
  have he : a' + b = a + b' := (sub_eq_sub_iff_add_eq_add.1 (hg.symm.trans hg')).symm
  refine ⟨hne, P * Q' + P' * Q, Q * Q', a + b', b + b', mul_ne_zero hQ hQ',
    (hPa.mul hQb').add (he ▸ hPa'.mul hQb), hQb.mul hQb', ?_, by rw [hg]; abel⟩
  rw [map_add, map_mul, map_mul, map_mul, ← hPQ, ← hPQ']
  ring

/-- Monomials in elements with g-vectors have the corresponding sums as g-vectors. -/
theorem isGVector_prod_pow {α : Type*} (s : Finset α)
    {z : α → FractionRing (MvPolynomial (κ ⊕ κ) k)} {g : α → κ → ℤ}
    (h : ∀ i ∈ s, IsGVector ε (z i) (g i)) (m : α → ℕ) :
    IsGVector ε (∏ i ∈ s, z i ^ m i) (∑ i ∈ s, m i • g i) := by
  classical
  have h1 : IsGVector ε (1 : FractionRing (MvPolynomial (κ ⊕ κ) k)) 0 := by
    simpa using isGVector_frac (ε := ε) (one_ne_zero (α := MvPolynomial (κ ⊕ κ) k))
      (isWeightedHomogeneous_one k _)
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

/-- A mutation keeps the property that the members of a seed have g-vectors for which the columns
of the exchange matrix have the degree `0`. -/
theorem exists_isGVector_mutationAt {m : ℕ} {ex : Finset (Fin m)} (k : ex)
    {x : Fin m → FractionRing (MvPolynomial (κ ⊕ κ) ℚ)} {B : Matrix (Fin m) ex ℤ}
    {D : Fin m → ℤ} (hD : ∀ i, 0 < D i) (hs : ∀ i j : ex, D j * B i j = -(D i * B j i))
    {G : Fin m → κ → ℤ} (hG : ∀ i, IsGVector ε (x i) (G i)) (hB : ∀ j, ∑ i, B i j • G i = 0)
    (hne : (SkewSymmetrizableSeed.mutationAt k x B).1 k ≠ 0) :
    (∀ i j : ex, D j * (SkewSymmetrizableSeed.mutationAt k x B).2 i j =
      -(D i * (SkewSymmetrizableSeed.mutationAt k x B).2 j i)) ∧
    ∃ G' : Fin m → κ → ℤ, (∀ i, IsGVector ε ((SkewSymmetrizableSeed.mutationAt k x B).1 i) (G' i)) ∧
      ∀ j, ∑ i, (SkewSymmetrizableSeed.mutationAt k x B).2 i j • G' i = 0 := by
  have hkk : B k k = 0 := by
    have h := hs k k
    exact (mul_eq_zero.1 (show D k * B k k = 0 by linarith)).resolve_left (hD k).ne'
  have hinj : Function.Injective fun j : ex => (j : Fin m) := Subtype.val_injective
  refine ⟨fun i j => ?_, Function.update G k (∑ i, (B i k).toNat • G i - G k), fun i => ?_,
    fun j => ?_⟩
  · show D j * matrixMutation (fun j : ex => (j : Fin m)) B k i j =
      -(D i * matrixMutation (fun j : ex => (j : Fin m)) B k j i)
    by_cases h : i = k ∨ j = k
    · rw [matrixMutation_of_eq _ _ _ _ _ (h.imp (congrArg _) id),
        matrixMutation_of_eq _ _ _ _ _ (h.symm.imp (congrArg _) id)]
      linear_combination -hs i j
    · rw [not_or] at h
      rw [matrixMutation_of_ne _ _ _ _ _ (hinj.ne h.1) h.2,
        matrixMutation_of_ne _ _ _ _ _ (hinj.ne h.2) h.1]
      have h1 : D j * max (-B k j) 0 = D k * max (B j k) 0 := by
        rw [mul_max_of_nonneg _ _ (hD j).le, mul_max_of_nonneg _ _ (hD k).le, mul_zero, mul_zero]
        congr 1
        linear_combination -hs k j
      have h2 : D i * max (-B k i) 0 = D k * max (B i k) 0 := by
        rw [mul_max_of_nonneg _ _ (hD i).le, mul_max_of_nonneg _ _ (hD k).le, mul_zero, mul_zero]
        congr 1
        linear_combination -hs k i
      linear_combination hs i j + max (B i k) 0 * hs k j + B i k * h1 + max (B j k) 0 * hs k i +
        B j k * h2
  · show IsGVector ε (Function.update x k ((∏ i, x i ^ (B i k).toNat +
      ∏ i, x i ^ (-B i k).toNat) / x k) i) _
    by_cases h : i = k
    · subst h
      simp only [SkewSymmetrizableSeed.mutationAt, Function.update_self] at hne ⊢
      have h1 := isGVector_prod_pow Finset.univ (fun i _ => hG i) fun i => (B i k).toNat
      have h2 := isGVector_prod_pow Finset.univ (fun i _ => hG i) fun i => (-B i k).toNat
      have he : ∑ i, (-B i k).toNat • G i = ∑ i, (B i k).toNat • G i := by
        rw [← sub_eq_zero, ← neg_eq_zero, ← hB k, neg_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul]
        congr 1
        omega
      rw [he] at h2
      rw [div_eq_mul_inv, sub_eq_add_neg]
      exact isGVector_mul (isGVector_add h1 h2 (div_ne_zero_iff.1 hne).1) (isGVector_inv (hG k))
    · simpa only [Function.update_of_ne h] using hG i
  · show ∑ i, matrixMutation (fun j : ex => (j : Fin m)) B k i j •
      Function.update G k (∑ i, (B i k).toNat • G i - G k) i = 0
    have hsplit : ∀ c : Fin m → ℤ, ∑ i, c i • G i =
        c k • G k + ∑ i ∈ Finset.univ.erase (k : Fin m), c i • G i := fun c =>
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)).symm
    have hupd : ∀ c : Fin m → ℤ, ∑ i, c i • Function.update G k
        (∑ i, (B i k).toNat • G i - G k) i = c k • (∑ i, (B i k).toNat • G i - G k) +
          (∑ i, c i • G i - c k • G k) := fun c => by
      rw [hsplit c, add_sub_cancel_left,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (k : Fin m)), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hN : ∑ i, (B i k).toNat • G i = ∑ i, max (B i k) 0 • G i :=
      Finset.sum_congr rfl fun i _ => by rw [← natCast_zsmul, Int.ofNat_toNat]
    rw [hupd, matrixMutation_of_eq _ _ _ _ _ (.inl rfl)]
    by_cases h : j = k
    · subst h
      simp only [matrixMutation_of_eq _ _ _ _ _ (.inr rfl), neg_smul, Finset.sum_neg_distrib, hB,
        hkk, zero_smul, neg_zero, sub_zero, add_zero]
    · have he : ∑ i, matrixMutation (fun j : ex => (j : Fin m)) B k i j • G i =
          B k j • ∑ i, max (B i k) 0 • G i - (2 * B k j) • G k := by
        have hi : ∀ i, matrixMutation (fun j : ex => (j : Fin m)) B k i j • G i =
            B i j • G i + B k j • max (B i k) 0 • G i + max (-B k j) 0 • B i k • G i -
              if i = k then (2 * B k j) • G k else 0 := fun i => by
          split_ifs with hik
          · subst hik
            rw [matrixMutation_of_eq _ _ _ _ _ (.inl rfl), hkk, max_self]
            module
          · rw [matrixMutation_of_ne _ _ _ _ _ hik h, sub_zero]
            module
        simp only [hi, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, hB,
          smul_zero, zero_add, add_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [he, hN]
      module

/-- Link. After any mutations of the seed with principal coefficients of a skew-symmetrizable
matrix, every cluster monomial has a g-vector, and only one. -/
theorem existsUnique_isGVector_clusterMonomial {n : ℕ} {ε : Matrix (Fin n) (Fin n) ℤ}
    {d : Fin n → ℕ+} (hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i))
    {S : (Fin (n + n) → FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ)) ×
      Matrix (Fin (n + n)) (Finset.univ.map (Fin.castAddEmb n) : Finset (Fin (n + n))) ℤ}
    (hS : SkewSymmetrizableSeed.LabelledReachable (principalInitialSeed ε) S) (m : Fin n → ℕ) :
    ∃! g, IsGVector ε (∏ i, S.1 (Fin.castAdd n i) ^ m i) g := by
  let D : Fin (n + n) → ℤ := fun i => (d (Sum.elim id id (finSumFinEquiv.symm i)) : ℕ)
  have hD : ∀ i, 0 < D i := fun i => Int.natCast_pos.2 (d _).pos
  have key : (∀ i j : (Finset.univ.map (Fin.castAddEmb n) : Finset (Fin (n + n))),
      D j * S.2 i j = -(D i * S.2 j i)) ∧
      ∃ G : Fin (n + n) → Fin n → ℤ, (∀ i, IsGVector ε (S.1 i) (G i)) ∧
        ∀ j, ∑ i, S.2 i j • G i = 0 := by
    induction hS with
    | refl =>
      refine ⟨fun i j => ?_, fun i => principalWeight ε (finSumFinEquiv.symm i), fun i =>
        isGVector_frac (X_ne_zero _) (isWeightedHomogeneous_X ℚ _ _), fun j => ?_⟩
      · obtain ⟨a, -, ha⟩ := Finset.mem_map.1 i.2
        obtain ⟨b, -, hb⟩ := Finset.mem_map.1 j.2
        simp only [D, principalInitialSeed, ← ha, ← hb, Fin.castAddEmb_apply,
          finSumFinEquiv_symm_apply_castAdd, Matrix.of_apply, Sum.elim_inl, id]
        exact hε b a
      · rw [← finSumFinEquiv.sum_comp]
        simp only [principalInitialSeed, Matrix.of_apply, Equiv.symm_apply_apply,
          Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, principalWeight]
        ext a
        simp [Finset.sum_apply, Pi.single_apply, ite_apply]
    | @tail S T hr hstep ih =>
      obtain ⟨k, rfl⟩ := hstep
      obtain ⟨hs, G, hG, hB⟩ := ih
      obtain ⟨a, -, ha⟩ := Finset.mem_map.1 k.2
      refine exists_isGVector_mutationAt k hD hs hG hB ?_
      have hl : Fin.natAdd n a ∉ (Finset.univ.map (Fin.castAddEmb n) : Finset (Fin (n + n))) := by
        rintro h
        obtain ⟨b, -, hb⟩ := Finset.mem_map.1 h
        have := congrArg Fin.val hb
        simp at this
        omega
      refine (hasTropicalValue_of_labelledReachable (j := Sum.inr a) hl (fun i => ?_)
        (hr.tail ⟨k, rfl⟩) k).ne_zero
      have h := hasTropicalValue_X (σ := Fin n ⊕ Fin n) (Sum.inr a) (finSumFinEquiv.symm i)
      simpa only [principalInitialSeed, Equiv.symm_apply_eq, finSumFinEquiv_apply_right] using h
  obtain ⟨-, G, hG, -⟩ := key
  exact ⟨_, isGVector_prod_pow Finset.univ (fun i _ => hG (Fin.castAdd n i)) m,
    fun g h => isGVector_unique h (isGVector_prod_pow Finset.univ (fun i _ => hG _) m)⟩

end Cluster.GVectorSanity
