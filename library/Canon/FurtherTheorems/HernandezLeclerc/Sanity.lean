/-
Tests for the cluster variables and the simple modules attached to almost positive roots.
-/
import Canon.Lemmas.Cluster.Bipartite.GeneratingSubring
import Canon.Lemmas.Cluster.Bipartite.SourceMutated
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SlTwoCategorification
import Canon.Lemmas.QuantumAffine.HighestPolynomialsUnique
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringSimple
import Canon.Lemmas.Tilting.LowRank.DimensionTable
import Canon.FurtherTheorems.HernandezLeclerc
import Canon.QuantumGroup.HernandezLeclerc.Category.Sanity
import Canon.RingTheory.ClusterAlgebra.SurfaceGrading
import Canon.RootSystem.SimplyLaced
import Mathlib.Tactic

/-!
# Tests for the cluster variables and simple modules of almost positive roots

* The almost positive roots of type `A₃`.
* A denominator vector is unique and additive in products; nonzero Laurent polynomials have one,
  `1 / (x + 1)` has none.
* The cluster variables `x[±α_i]` in every type, those of `sl(2)`, and `x[β]` for the other positive
  roots of type `A₃`.
* The modules `S(±α_i)` are the printed fundamental modules; `S(β)` exists, is unique, is in `C_1`
  and determines `β`.
* The isomorphism `ι` exists in types `A`, `D`, `E`; for `sl(2)` there is an isomorphism of the same
  rings that is not `ι`.
-/

noncomputable section

namespace FurtherTheorems.HernandezLeclercSanity

open Cluster SkewSymmetrizableSeed QuantumGroup QuantumGroup.QuantumAffine HernandezLeclerc
open CartanDatum (typeA)

section Roots

/-- **Example.** The nine almost positive roots of type `A₃`. -/
theorem almostPositiveRoots_typeA_three :
    almostPositiveRoots (typeA 3) =
      ↑({![-1, 0, 0], ![0, -1, 0], ![0, 0, -1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0],
        ![0, 1, 1], ![1, 1, 1]} : Finset (Fin 3 → ℤ)) := by
  have h : (Set.range fun i : Fin 3 => -(Pi.single i 1 : Fin 3 → ℤ)) =
      ↑(Finset.univ.image fun i : Fin 3 => -(Pi.single i 1 : Fin 3 → ℤ)) := by simp
  rw [almostPositiveRoots, CartanDatum.positiveRoots_typeA3_eq_toFinset, h, ← Finset.coe_union]
  exact congrArg _ (by decide)

/-- The zero vector, the negative of a root that is not simple and the multiples of a simple root
are no almost positive roots: in finite type a member has square length that of a simple root. -/
theorem notMem_almostPositiveRoots_typeA_three :
    ![0, 0, 0] ∉ almostPositiveRoots (typeA 3) ∧ ![-1, -1, 0] ∉ almostPositiveRoots (typeA 3) ∧
      ![2, 0, 0] ∉ almostPositiveRoots (typeA 3) ∧ ![1, 0, 1] ∉ almostPositiveRoots (typeA 3) := by
  rw [almostPositiveRoots_typeA_three]
  simp only [Finset.mem_coe]
  decide

end Roots

section Denominators

variable {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)} {x : Fin m → F} {d d' : ex → ℤ}
  {z z' : F}

open MvPolynomial

/-- A polynomial that does not vanish at a point with coordinate `0` at `k` is not divisible by the
indeterminate `k`. -/
theorem not_X_dvd {σ : Type*} {N : MvPolynomial σ ℤ} {k : σ} (p : σ → ℤ) (hp : p k = 0)
    (h : eval p N ≠ 0) : ¬ X k ∣ N := by
  rintro ⟨r, rfl⟩
  simp [hp] at h

/-- Members of an algebraically independent family are not zero. -/
theorem ne_zero_of_injective (hx : Function.Injective (eval₂ (Int.castRingHom F) x)) (u : Fin m) :
    x u ≠ 0 := fun h => X_ne_zero (R := ℤ) u (hx (by rw [eval₂_X, eval₂_zero, h]))

/-- An exponent of a denominator vector is at most that of another one. -/
theorem hasDenominatorVector_le (hx : Function.Injective (eval₂ (Int.castRingHom F) x))
    (h : HasDenominatorVector x d z) (h' : HasDenominatorVector x d' z) (k : ex) :
    d' k ≤ d k := by
  obtain ⟨N, hN, hz⟩ := h
  obtain ⟨N', hN', hz'⟩ := h'
  have hx0 : ∀ u, x u ≠ 0 := ne_zero_of_injective hx
  have hprod : ∀ e : ex → ℤ, ∏ l : ex, x l ^ e l ≠ 0 := fun e =>
    Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hx0 _)
  by_contra hk
  have hkey : N' * ∏ l : ex, X (l : Fin m) ^ (d l - d' l).toNat =
      N * ∏ l : ex, X (l : Fin m) ^ (d' l - d l).toNat := by
    refine hx ?_
    simp only [eval₂_mul, eval₂_prod, eval₂_pow, eval₂_X]
    have h1 : eval₂ (Int.castRingHom F) x N' = z * ∏ l : ex, x l ^ d' l := by
      rw [hz', div_mul_cancel₀ _ (hprod _)]
    have h2 : eval₂ (Int.castRingHom F) x N = z * ∏ l : ex, x l ^ d l := by
      rw [hz, div_mul_cancel₀ _ (hprod _)]
    rw [h1, h2, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun l _ => ?_)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 _), ← zpow_add₀ (hx0 _)]
    congr 1
    omega
  have hprime : Prime (X (k : Fin m) : MvPolynomial (Fin m) ℤ) := X_prime
  have hdvd : X (k : Fin m) ∣ N' * ∏ l : ex, X (l : Fin m) ^ (d l - d' l).toNat := by
    rw [hkey]
    exact dvd_mul_of_dvd_right ((dvd_pow_self _ (by omega)).trans
      (Finset.dvd_prod_of_mem (fun l : ex => X (l : Fin m) ^ (d' l - d l).toNat)
        (Finset.mem_univ k))) _
  obtain ⟨l, -, hl⟩ := (Prime.dvd_finsetProd_iff hprime _).1
    ((hprime.dvd_or_dvd hdvd).resolve_left (hN' k))
  have hkl := hprime.dvd_of_dvd_pow hl
  rw [X_dvd_X] at hkl
  obtain rfl : k = l := Subtype.ext hkl
  rw [show (d k - d' k).toNat = 0 by omega, pow_zero] at hl
  exact hprime.not_dvd_one hl

/-- **A denominator vector is unique.** -/
theorem hasDenominatorVector_unique (hx : Function.Injective (eval₂ (Int.castRingHom F) x))
    (h : HasDenominatorVector x d z) (h' : HasDenominatorVector x d' z) : d = d' :=
  funext fun k =>
    le_antisymm (hasDenominatorVector_le hx h' h k) (hasDenominatorVector_le hx h h' k)

/-- The denominator vector of a product is the sum of the denominator vectors. -/
theorem hasDenominatorVector_mul (hx : Function.Injective (eval₂ (Int.castRingHom F) x))
    (h : HasDenominatorVector x d z) (h' : HasDenominatorVector x d' z') :
    HasDenominatorVector x (d + d') (z * z') := by
  obtain ⟨N, hN, rfl⟩ := h
  obtain ⟨N', hN', rfl⟩ := h'
  refine ⟨N * N', fun k hk => (X_prime.dvd_or_dvd hk).elim (hN k) (hN' k), ?_⟩
  rw [div_mul_div_comm, eval₂_mul, ← Finset.prod_mul_distrib]
  exact congrArg _
    (Finset.prod_congr rfl fun k _ => (zpow_add₀ (ne_zero_of_injective hx _) _ _).symm)

/-- A member of the cluster has the negative of a unit vector as denominator vector. -/
theorem hasDenominatorVector_self (k : ex) : HasDenominatorVector x (-Pi.single k 1) (x k) := by
  refine ⟨1, fun l => X_prime.not_dvd_one, ?_⟩
  rw [eval₂_one, Finset.prod_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
  simp

/-- A frozen variable has denominator vector zero. -/
theorem hasDenominatorVector_frozen {u : Fin m} (hu : u ∉ ex) :
    HasDenominatorVector x (0 : ex → ℤ) (x u) :=
  ⟨X u, fun k hk => hu (by rw [X_dvd_X] at hk; exact hk ▸ k.2), by simp⟩

/-- Every nonzero Laurent polynomial has a denominator vector. -/
theorem exists_hasDenominatorVector (hx : Function.Injective (eval₂ (Int.castRingHom F) x))
    {N : MvPolynomial (Fin m) ℤ} (hN : N ≠ 0) (e : ex → ℤ) :
    ∃ d : ex → ℤ, HasDenominatorVector x d
      (eval₂ (Int.castRingHom F) x N / ∏ k : ex, x k ^ e k) := by
  induction hn : N.totalDegree using Nat.strong_induction_on generalizing N e with
  | _ t ih =>
    by_cases h : ∀ k : ex, ¬ X (k : Fin m) ∣ N
    · exact ⟨e, N, h, rfl⟩
    · push Not at h
      obtain ⟨k, N', rfl⟩ := h
      have hN' : N' ≠ 0 := right_ne_zero_of_mul hN
      obtain ⟨d, hd⟩ := ih N'.totalDegree (by
        rw [← hn, totalDegree_mul_of_isDomain (X_ne_zero _) hN', totalDegree_X]
        omega) hN' (e - Pi.single k 1) rfl
      refine ⟨d, ?_⟩
      convert hd using 1
      have h1 : ∏ l : ex, x l ^ (e - Pi.single k 1 : ex → ℤ) l = (∏ l : ex, x l ^ e l) / x k := by
        simp only [Pi.sub_apply, zpow_sub₀ (ne_zero_of_injective hx _), Finset.prod_div_distrib]
        congr 1
        rw [Finset.prod_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
        simp
      rw [h1, eval₂_mul, eval₂_X, div_div_eq_mul_div, mul_comm]

/-- **Non-example.** The inverse of `x k + 1` is no Laurent polynomial and has no denominator
vector. -/
theorem not_exists_hasDenominatorVector
    (hx : Function.Injective (eval₂ (Int.castRingHom F) x)) (k : ex) :
    ¬ ∃ d : ex → ℤ, HasDenominatorVector x d (x k + 1)⁻¹ := by
  rintro ⟨d, N, -, hz⟩
  have hx0 := ne_zero_of_injective hx
  have hk : x k + 1 ≠ 0 := by
    have : (X (k : Fin m) + 1 : MvPolynomial (Fin m) ℤ) ≠ 0 := fun h => by
      simpa using congrArg constantCoeff h
    exact fun h => this (hx (by simpa using h))
  have hkey : ∏ l : ex, X (l : Fin m) ^ (d l).toNat =
      (X (k : Fin m) + 1) * N * ∏ l : ex, X (l : Fin m) ^ (-d l).toNat := by
    refine hx ?_
    have hN : eval₂ (Int.castRingHom F) x N = (x k + 1)⁻¹ * ∏ l : ex, x l ^ d l := by
      rw [hz, div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hx0 _))]
    simp only [eval₂_mul, eval₂_prod, eval₂_pow, eval₂_X, eval₂_add, eval₂_one, hN]
    rw [mul_inv_cancel_left₀ hk, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 _)]
    congr 1
    omega
  have h := congrArg (eval fun _ => (-1 : ℤ)) hkey
  simp only [map_prod, map_pow, eval_X, map_mul, map_add, map_one, neg_add_cancel, zero_mul] at h
  exact Finset.prod_ne_zero_iff.2 (fun l _ => pow_ne_zero _ (by norm_num)) h

/-- With trivial coefficients and no frozen variables these are the denominator vectors of
`ClusterAlgebra.ExchangePattern.IsDenominatorVector`. -/
theorem hasDenominatorVector_iff_isDenominatorVector {P : Type*} [CommGroup P] [Unique P]
    [IsDomain (MonoidAlgebra ℤ P)] (M : ClusterAlgebra.ExchangePattern P (Fin m))
    (t : ClusterAlgebra.RegularTree (Fin m)) (d : Fin m → ℤ)
    (z : ClusterAlgebra.AmbientField P (Fin m)) :
    HasDenominatorVector (ex := Finset.univ) (M.cluster t) (fun k => d k) z ↔
      M.IsDenominatorVector t z d := by
  let e : MvPolynomial (Fin m) (MonoidAlgebra ℤ P) ≃+* MvPolynomial (Fin m) ℤ :=
    mapEquiv _ (MonoidAlgebra.uniqueRingEquiv P)
  have hX : ∀ (k : Fin m) N, X k ∣ e N ↔ X k ∣ N := fun k N => by
    rw [← map_dvd_iff e, mapEquiv_apply, mapEquiv_apply, map_X]
  have heval : ∀ N, eval₂ (Int.castRingHom _) (M.cluster t) (e N) = aeval (M.cluster t) N :=
    fun N => by
      rw [mapEquiv_apply, eval₂_map, aeval_def]
      congr 1
      refine RingHom.ext ((MonoidAlgebra.uniqueRingEquiv P).symm.surjective.forall.2 fun n => ?_)
      simp
  rw [HasDenominatorVector, ClusterAlgebra.ExchangePattern.IsDenominatorVector,
    e.surjective.exists]
  simp only [hX, heval, Finset.prod_coe_sort Finset.univ fun k => M.cluster t k ^ d k]
  simp

end Denominators

section Variables

open MvPolynomial

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (I₀ : Finset (Fin n))

/-- The initial variables are the cluster variables `x[-α_i]`. -/
theorem isRootVariable_neg_simple (i : Fin n) :
    IsRootVariable A I₀ (-Pi.single i 1) ((initialSeed A I₀).1 (Fin.castAdd n i)) := by
  refine ⟨⟨_, .refl, _, rfl⟩, 1, fun k => X_prime.not_dvd_one, ?_⟩
  rw [eval₂_one, Finset.prod_eq_single (mutableEquiv n i) (fun k _ hk => ?_) (by simp)]
  · simp
  · obtain ⟨k, rfl⟩ := (mutableEquiv n).surjective k
    have hki : k ≠ i := fun h => hk (by rw [h])
    simp [hki]

variable {A I₀}

/-- The variable exchanged for `x i` is the cluster variable `x[α_i]`: it is `(f_i + ∏ x j) / x i`,
the product over the neighbours `j` of `i`. -/
theorem isRootVariable_simple (hA : ∀ i j, A i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (i : Fin n) :
    IsRootVariable A I₀ (Pi.single i 1) (((initialSeed A I₀).1 (Fin.natAdd n i) +
      ∏ j with A j i < 0, (initialSeed A I₀).1 (Fin.castAdd n j)) /
        (initialSeed A I₀).1 (Fin.castAdd n i)) := by
  constructor
  · have h := mutationAt_hernandezLeclercMatrix hA i
    rw [mutationAt_neg] at h
    refine ⟨_, .single ⟨mutableEquiv n i, rfl⟩, Fin.castAdd n i, ?_⟩
    refine (congrFun h _).trans ?_
    rw [Function.update_self]
    rfl
  · refine ⟨X (Fin.natAdd n i) + ∏ j with A j i < 0, X (Fin.castAdd n j), fun k => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := (mutableEquiv n).surjective k
      refine not_X_dvd (fun u => if u = Fin.castAdd n k then 0 else 1) (by simp) ?_
      have : 0 ≤ ∏ j with A j i < 0, (if j = k then (0 : ℤ) else 1) :=
        Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num
      simp only [map_add, eval_X, map_prod, natAdd_ne_castAdd, if_false,
        (Fin.castAdd_injective n n).eq_iff]
      omega
    · simp only [eval₂_add, eval₂_X, eval₂_prod]
      rw [Finset.prod_eq_single (mutableEquiv n i) (fun k _ hk => ?_) (by simp)]
      · simp
      · obtain ⟨k, rfl⟩ := (mutableEquiv n).surjective k
        have hki : k ≠ i := fun h => hk (by rw [h])
        simp [hki]

/-- The members of the initial cluster are algebraically independent. -/
theorem initialSeed_injective :
    Function.Injective (eval₂ (Int.castRingHom (FractionRing _)) (initialSeed A I₀).1) :=
  injective_eval₂Hom_int (IsFractionRing.injective _ _) Function.injective_id

/-- A cluster variable is `x[β]` for at most one vector `β`. -/
theorem isRootVariable_injective {β γ : Fin n → ℤ} {z : FractionRing (MvPolynomial (Fin (n + n)) ℚ)}
    (h : IsRootVariable A I₀ β z) (h' : IsRootVariable A I₀ γ z) : β = γ := by
  have h1 := hasDenominatorVector_unique initialSeed_injective h.2 h'.2
  exact funext fun i => by simpa using congrFun h1 (mutableEquiv n i)

/-- **Non-example.** A frozen variable is `x[β]` for `β = 0` only, which is no root. -/
theorem isRootVariable_frozen_iff (i : Fin n) (β : Fin n → ℤ) :
    IsRootVariable A I₀ β ((initialSeed A I₀).1 (Fin.natAdd n i)) ↔ β = 0 := by
  have h : IsRootVariable A I₀ 0 ((initialSeed A I₀).1 (Fin.natAdd n i)) :=
    ⟨⟨_, .refl, _, rfl⟩, hasDenominatorVector_frozen (by simp [mutableLabels])⟩
  exact ⟨fun h' => isRootVariable_injective h' h, fun h' => h' ▸ h⟩

end Variables

section SlTwo

/-- The diagram of `sl(2)` has no edge. -/
theorem slTwo_no_edge (i j : Fin 1) : ¬ CartanDatum.slTwo.cartan i j < 0 := by
  rw [Subsingleton.elim j i, CartanDatum.slTwo.cartan_diag]
  norm_num

/-- **Example.** For `sl(2)` the variables are `x[-α] = x` and `x[α] = (f + 1) / x`; the frozen
variable `f` has denominator vector zero. -/
theorem isRootVariable_slTwo_iff (β : Fin 1 → ℤ) (z : FractionRing (MvPolynomial (Fin (1 + 1)) ℚ)) :
    let y := (initialSeed CartanDatum.slTwo.cartan Finset.univ).1
    IsRootVariable CartanDatum.slTwo.cartan Finset.univ β z ↔
      β = -Pi.single 0 1 ∧ z = y 0 ∨ β = Pi.single 0 1 ∧ z = (y 1 + 1) / y 0 ∨ β = 0 ∧ z = y 1 := by
  intro y
  have hx := isRootVariable_neg_simple CartanDatum.slTwo.cartan Finset.univ 0
  have hf := (isRootVariable_frozen_iff (A := CartanDatum.slTwo.cartan) (I₀ := Finset.univ) 0
    0).2 rfl
  have hx' := isRootVariable_simple (A := CartanDatum.slTwo.cartan) (I₀ := Finset.univ)
    (fun i j h => absurd h (slTwo_no_edge i j)) 0
  rw [Finset.filter_eq_empty_iff.2 fun j _ => slTwo_no_edge j 0, Finset.prod_empty] at hx'
  constructor
  · intro hz
    obtain ⟨T, hT, u, rfl⟩ := (clusterVariables_neg _ _).1.ge hz.1
    rcases fst_eq_of_labelledReachable_slTwoSeed hT with h | h <;> rw [h] at hz ⊢ <;>
      induction u using Fin.addCases with
    | left i =>
      rw [Subsingleton.elim i 0] at hz ⊢
      first
      | exact .inl ⟨isRootVariable_injective hz hx, rfl⟩
      | rw [Function.update_self] at hz ⊢
        exact .inr (.inl ⟨isRootVariable_injective hz hx', rfl⟩)
    | right i =>
      rw [Subsingleton.elim i 0] at hz ⊢
      exact .inr (.inr ⟨isRootVariable_injective hz hf, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [hx, hx', hf]

end SlTwo

section TypeA3

open MvPolynomial

/-- **Example.** The exchange matrix of type `A₃` with `I₀ = {1, 3}`, numbered `{0, 2}` here. -/
theorem initialSeed_matrix_A3 (u : Fin (3 + 3)) (k : Fin 3) :
    (initialSeed (typeA 3).cartan {0, 2}).2 u (mutableEquiv 3 k) =
      ![![0, -1, 0], ![1, 0, 1], ![0, -1, 0], ![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]] u k := by
  have h : ∀ (u : Fin (3 + 3)) (k : Fin 3),
      hernandezLeclercMatrix (typeA 3).cartan {0, 2} u (mutableEquiv 3 k) =
      ![![0, -1, 0], ![1, 0, 1], ![0, -1, 0], ![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]] u k := by decide
  exact h u k

/-- The exchange matrix of type `A₃` with sources `1`, `3`, numbered `0`, `2` here. -/
abbrev matrixA3 : Matrix (Fin (3 + 3)) (mutableLabels 3) ℤ :=
  hernandezLeclercMatrix (typeA 3).cartan {0, 2}

/-- The mutation of the exchange matrix. -/
abbrev mutateA3 (B : Matrix (Fin (3 + 3)) (mutableLabels 3) ℤ) (k : Fin 3) :
    Matrix (Fin (3 + 3)) (mutableLabels 3) ℤ :=
  matrixMutation (fun k : mutableLabels 3 => (k : Fin (3 + 3))) B (mutableEquiv 3 k)

/-- The columns of the outer vertices before they are exchanged, and that of the middle vertex after
the exchange of one or both of its neighbours. -/
theorem columns_A3 (u : Fin (3 + 3)) :
    matrixA3 u (mutableEquiv 3 0) = ![0, 1, 0, -1, 0, 0] u ∧
    matrixA3 u (mutableEquiv 3 2) = ![0, 1, 0, 0, 0, -1] u ∧
    mutateA3 matrixA3 0 u (mutableEquiv 3 2) = ![0, 1, 0, 0, 0, -1] u ∧
    mutateA3 matrixA3 0 u (mutableEquiv 3 1) = ![1, 0, -1, -1, 1, 0] u ∧
    mutateA3 matrixA3 2 u (mutableEquiv 3 1) = ![-1, 0, 1, 0, 1, -1] u ∧
    mutateA3 (mutateA3 matrixA3 0) 2 u (mutableEquiv 3 1) = ![1, 0, 1, -1, 1, -1] u := by
  revert u
  decide

/-- The variable exchanged for the middle one. -/
theorem mutationAt_middle {F : Type*} [Field F] (x : Fin (3 + 3) → F)
    (B : Matrix (Fin (3 + 3)) (mutableLabels 3) ℤ) (c : Fin (3 + 3) → ℤ)
    (h : ∀ u, B u (mutableEquiv 3 1) = c u) :
    (mutationAt (mutableEquiv 3 1) x B).1 1 =
      (∏ u, x u ^ (c u).toNat + ∏ u, x u ^ (-c u).toNat) / x 1 := by
  simp only [mutationAt, h]
  exact Function.update_self ..

/-- **Example.** In type `A₃` the cluster variables of the positive roots that are not simple are
`x[α₁ + α₂] = (f₂ x₂ + f₁ x₁ x₃ + f₁ f₂) / (x₁ x₂)`,
`x[α₂ + α₃] = (f₂ x₂ + f₃ x₁ x₃ + f₂ f₃) / (x₂ x₃)` and
`x[α₁ + α₂ + α₃] =
  (f₂ x₂² + f₁ f₃ x₁ x₃ + f₁ f₂ x₂ + f₂ f₃ x₂ + f₁ f₂ f₃) / (x₁ x₂ x₃)`. -/
theorem isRootVariable_A3 :
    let y := (initialSeed (typeA 3).cartan {0, 2}).1
    IsRootVariable (typeA 3).cartan {0, 2} ![1, 1, 0]
      ((y 4 * y 1 + y 3 * y 0 * y 2 + y 3 * y 4) / (y 0 * y 1)) ∧
    IsRootVariable (typeA 3).cartan {0, 2} ![0, 1, 1]
      ((y 4 * y 1 + y 5 * y 0 * y 2 + y 4 * y 5) / (y 1 * y 2)) ∧
    IsRootVariable (typeA 3).cartan {0, 2} ![1, 1, 1]
      ((y 4 * y 1 ^ 2 + y 3 * y 5 * y 0 * y 2 + y 3 * y 4 * y 1 + y 4 * y 5 * y 1 +
        y 3 * y 4 * y 5) / (y 0 * y 1 * y 2)) := by
  intro y
  have hy : ∀ u, y u ≠ 0 := indeterminates_ne_zero
  have hl0 : ((mutableEquiv 3 0 : mutableLabels 3) : Fin (3 + 3)) = 0 := rfl
  have hl1 : ((mutableEquiv 3 1 : mutableLabels 3) : Fin (3 + 3)) = 1 := rfl
  have hl2 : ((mutableEquiv 3 2 : mutableLabels 3) : Fin (3 + 3)) = 2 := rfl
  let T₀ := mutationAt (mutableEquiv 3 0) y matrixA3
  let T₂ := mutationAt (mutableEquiv 3 2) y matrixA3
  let T := mutationAt (mutableEquiv 3 2) T₀.1 T₀.2
  have h0 : T₀.1 = Function.update y 0 ((y 1 + y 3) / y 0) := by
    simp only [T₀, mutationAt, (columns_A3 _).1, hl0]
    simp [Fin.prod_univ_succ]
  have h2 : T₂.1 = Function.update y 2 ((y 1 + y 5) / y 2) := by
    simp only [T₂, mutationAt, (columns_A3 _).2.1, hl2]
    simp [Fin.prod_univ_succ]
  have h : T.1 = Function.update T₀.1 2 ((y 1 + y 5) / y 2) := by
    simp only [T, mutationAt, T₀, (columns_A3 _).2.2.1, hl2]
    simp [Fin.prod_univ_succ, hl0]
  have hden : ∀ (β : Fin 3 → ℤ) (N : MvPolynomial (Fin (3 + 3)) ℤ) {z : FractionRing _} {w},
      (∀ k : Fin 3, eval (fun u => if u = Fin.castAdd 3 k then 0 else 1) N ≠ 0) →
      w = eval₂ (Int.castRingHom _) y N → z = y 0 ^ β 0 * y 1 ^ β 1 * y 2 ^ β 2 →
      HasDenominatorVector y (fun k => β (mutableVertex k)) (w / z) := by
    rintro β N _ _ hN rfl rfl
    refine ⟨N, fun k => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := (mutableEquiv 3).surjective k
      exact not_X_dvd _ (if_pos (coe_mutableEquiv k)) (hN k)
    · rw [← (mutableEquiv 3).prod_comp, Fin.prod_univ_three, hl0, hl1, hl2]
      simp only [mutableVertex_mutableEquiv]
  have hy0 := hy 0
  have hy1 := hy 1
  have hy2 := hy 2
  refine ⟨⟨⟨_, (Relation.ReflTransGen.single ⟨mutableEquiv 3 0, rfl⟩).tail
    ⟨mutableEquiv 3 1, rfl⟩, 1, ?_⟩, ?_⟩, ⟨⟨_, (Relation.ReflTransGen.single
    ⟨mutableEquiv 3 2, rfl⟩).tail ⟨mutableEquiv 3 1, rfl⟩, 1, ?_⟩, ?_⟩,
    ⟨⟨_, ((Relation.ReflTransGen.single ⟨mutableEquiv 3 0, rfl⟩).tail ⟨mutableEquiv 3 2, rfl⟩).tail
    ⟨mutableEquiv 3 1, rfl⟩, 1, ?_⟩, ?_⟩⟩
  · refine (mutationAt_middle T₀.1 T₀.2 _ fun u => (columns_A3 u).2.2.2.1).trans ?_
    rw [h0]
    simp [Fin.prod_univ_succ]
    field_simp
    ring
  · exact hden ![1, 1, 0] (X 4 * X 1 + X 3 * X 0 * X 2 + X 3 * X 4) (by simp; decide)
      (by simp) (by simp)
  · refine (mutationAt_middle T₂.1 T₂.2 _ fun u => (columns_A3 u).2.2.2.2.1).trans ?_
    rw [h2]
    simp [Fin.prod_univ_succ]
    field_simp
    ring
  · exact hden ![0, 1, 1] (X 4 * X 1 + X 5 * X 0 * X 2 + X 4 * X 5) (by simp; decide)
      (by simp) (by simp)
  · refine (mutationAt_middle T.1 T.2 _ fun u => (columns_A3 u).2.2.2.2.2).trans ?_
    rw [h, h0]
    simp [Fin.prod_univ_succ]
    field_simp
    ring
  · exact hden ![1, 1, 1] (X 4 * X 1 ^ 2 + X 3 * X 5 * X 0 * X 2 + X 3 * X 4 * X 1 +
      X 4 * X 5 * X 1 + X 3 * X 4 * X 5) (by simp; decide) (by simp) (by simp)

end TypeA3

section Modules

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {I₀ : Finset I}

omit [Fintype I] in
/-- `S(α_i)` and `S(-α_i)` are the fundamental modules at the vertex `i` with parameters
`q^(3 ξ_i)` and `q^(2 - ξ_i)`. -/
theorem isRootModule_simple_iff (i : I) (V : TypeOneModule C q) :
    (IsRootModule C q I₀ (Pi.single i 1) V ↔
      IsKirillovReshetikhin C q V i 1 (q ^ (3 * bipartiteHeight I₀ i))) ∧
    (IsRootModule C q I₀ (-Pi.single i 1) V ↔
      IsKirillovReshetikhin C q V i 1 (q ^ (2 - bipartiteHeight I₀ i))) := by
  have h : ∀ a : ℂˣ, krPolynomial C q i 1 a = 1 - Polynomial.C (a : ℂ) * Polynomial.X := fun a => by
    simp [krPolynomial]
  constructor
  all_goals
    refine (and_congr_right fun _ => exists_congr fun v => ?_).trans
      ⟨fun hV => ⟨V.finite, V.typeOne, hV⟩, fun hV => hV.2.2⟩
    rw [iff_iff_eq]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [h]
    · simp [hj]

omit [Fintype I] in
/-- The parameters at the two parts of the diagram: `S(α_i)` and `S(-α_i)` have `1` and `q^2` for
`i` in `I₀`, and `q^3` and `q` for the other `i`. -/
theorem isRootModule_simple_values (i : I) (V : TypeOneModule C q) :
    (i ∈ I₀ → (IsRootModule C q I₀ (Pi.single i 1) V ↔ IsKirillovReshetikhin C q V i 1 1) ∧
      (IsRootModule C q I₀ (-Pi.single i 1) V ↔ IsKirillovReshetikhin C q V i 1 (q ^ 2))) ∧
    (i ∉ I₀ → (IsRootModule C q I₀ (Pi.single i 1) V ↔ IsKirillovReshetikhin C q V i 1 (q ^ 3)) ∧
      (IsRootModule C q I₀ (-Pi.single i 1) V ↔ IsKirillovReshetikhin C q V i 1 q)) := by
  have h := isRootModule_simple_iff (I₀ := I₀) i V
  constructor <;> intro hi <;> simp only [bipartiteHeight, hi, if_true, if_false] at h
  · exact ⟨by simpa using h.1, by simpa using h.2⟩
  · exact ⟨by simpa using h.1, by simpa using h.2⟩

/-- The module `S(β)` exists for every `β`. -/
theorem exists_isRootModule (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) (β : I → ℤ) :
    ∃ V : TypeOneModule C q, IsRootModule C q I₀ β V := by
  have hq' : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1 := fun m hm h =>
    hq (isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero hm, h⟩)
  let a : I → ℂˣ := fun i => if 0 ≤ β i then q ^ (3 * bipartiteHeight I₀ i) else
    q ^ (2 - bipartiteHeight I₀ i)
  obtain ⟨V, _, _, _, _, hf, hs, h1, v, hv⟩ := exists_simple_typeOne_of_points.{0}
    (C := C) hC hq' (N := fun i => (β i).natAbs) (fun i _ => ((a i * qPow C q i : ℂˣ) : ℂ))
    fun i _ => Units.ne_zero _
  refine ⟨{ carrier := V, typeOne := h1 }, hs, v, ?_⟩
  refine Eq.subst (motive := fun P => IsHighestLWeightVector C q V P v) (funext fun i => ?_) hv
  rw [LoweringWord.pointPolynomial, Finset.prod_const, Finset.card_fin, Units.val_mul,
    mul_div_cancel_right₀ _ (qPow C q i).ne_zero]
  rcases le_or_gt 0 (β i) with h | h
  · rw [show (-β i).toNat = 0 by omega, show (β i).toNat = (β i).natAbs by omega, pow_zero, mul_one]
    simp only [a, h, if_true]
  · rw [show (β i).toNat = 0 by omega, show (-β i).toNat = (β i).natAbs by omega, pow_zero, one_mul]
    simp only [a, h.not_ge, if_false]

/-- Two different linear factors have their multiplicities determined by the product. -/
theorem factors_injective {a b : ℂˣ} (hab : a ≠ b) {m k m' k' : ℕ} {P Q : Polynomial ℂ}
    (hP : P = 1 - Polynomial.C (a : ℂ) * Polynomial.X)
    (hQ : Q = 1 - Polynomial.C (b : ℂ) * Polynomial.X)
    (h : P ^ m * Q ^ k = P ^ m' * Q ^ k') : m = m' := by
  have key : ∀ {m k m' k' : ℕ}, m < m' → P ^ m * Q ^ k ≠ P ^ m' * Q ^ k' := by
    intro m k m' k' hm h
    have h0 : P ≠ 0 := fun e => by simpa [hP] using congrArg (Polynomial.eval 0) e
    rw [← Nat.add_sub_cancel' hm.le, pow_add, mul_assoc] at h
    have h1 := congrArg (Polynomial.eval ((a⁻¹ : ℂˣ) : ℂ)) (mul_left_cancel₀ (pow_ne_zero m h0) h)
    have h2 : m' - m ≠ 0 := by omega
    simp only [hP, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Units.mul_inv, sub_self,
      zero_pow h2, zero_mul] at h1
    have h3 := eq_zero_of_pow_eq_zero h1
    rw [sub_eq_zero] at h3
    exact hab (mul_inv_eq_one.1 (Units.ext (by rw [Units.val_mul, ← h3, Units.val_one]))).symm
  rcases lt_trichotomy m m' with hm | hm | hm
  exacts [absurd h (key hm), hm, absurd h.symm (key hm)]

/-- The module `S(β)` determines `β`. -/
theorem isRootModule_injective (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {β γ : I → ℤ}
    {V : TypeOneModule C q} (hβ : IsRootModule C q I₀ β V) (hγ : IsRootModule C q I₀ γ V) :
    β = γ := by
  obtain ⟨hs, v, hv⟩ := hβ
  obtain ⟨-, w, hw⟩ := hγ
  funext i
  have h := congrFun (hv.polynomials_unique hC hq hw) i
  have hne : q ^ (3 * bipartiteHeight I₀ i) ≠ q ^ (2 - bipartiteHeight I₀ i) := fun e => by
    have := injective_zpow_iff_not_isOfFinOrder.2 hq e
    have h01 : bipartiteHeight I₀ i = 0 ∨ bipartiteHeight I₀ i = 1 := by
      unfold bipartiteHeight
      split_ifs <;> simp
    omega
  have h1 := factors_injective hne rfl rfl h
  have h2 := factors_injective hne.symm rfl rfl ((mul_comm _ _).trans (h.trans (mul_comm _ _)))
  omega

/-- The module `S(β)` is unique up to isomorphism. -/
theorem isRootModule_unique (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {β : I → ℤ}
    {V W : TypeOneModule C q} (hV : IsRootModule C q I₀ β V) (hW : IsRootModule C q I₀ β W) :
    Nonempty (V ≃ₗ[QuantumAffine C q] W) := by
  obtain ⟨hs, v, hv⟩ := hV
  obtain ⟨hs', w, hw⟩ := hW
  have : FiniteDimensional ℂ V := V.finite
  have : FiniteDimensional ℂ W := W.finite
  set P : I → Polynomial ℂ := _
  have hfr : (fun i => frPolynomial C q i
      ((P i).comp (Polynomial.C (qPow C q i : ℂ) * Polynomial.X))) = P :=
    funext fun i => by simp [frPolynomial, Polynomial.comp_assoc, ← mul_assoc, ← map_mul]
  have h0 : ∀ {U : TypeOneModule C q} [IsSimpleModule (QuantumAffine C q) U] {u : U},
      IsHighestLWeightVector C q U P u → HasDrinfeldTuple C q U fun i =>
        (P i).comp (Polynomial.C (qPow C q i : ℂ) * Polynomial.X) :=
    fun {U _ u} hu => ⟨fun i => by
      simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, mul_zero]
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact (hu.2.2.2 i).1, U.typeOne, u, hfr.symm ▸ hu,
      IsSimpleModule.span_singleton_eq_top _ hu.1⟩
  exact nonempty_linearEquiv_of_hasDrinfeldTuple hC hq V.typeOne W.typeOne (h0 hv) (h0 hw)

omit [Fintype I] in
/-- The module `S(β)` is in the category `C_1`. -/
theorem isInCategoryC_of_isRootModule {β : I → ℤ} {V : TypeOneModule C q}
    (hV : IsRootModule C q I₀ β V) : IsInCategoryC C q (bipartiteHeight I₀) 1 V := by
  obtain ⟨hs, v, hv⟩ := hV
  refine (HernandezLeclercCategorySanity.isInCategoryC_iff_of_simple _ _ _).2
    ⟨_, v, hv, fun i z hz => ?_⟩
  have key : ∀ (e : ℤ) (m : ℕ),
      ((1 - Polynomial.C ((q ^ e : ℂˣ) : ℂ) * Polynomial.X) ^ m).IsRoot z →
        z = ((q ^ (-e) : ℂˣ) : ℂ) := fun e m h => by
    have h1 := eq_zero_of_pow_eq_zero ((Polynomial.eval_pow _).symm.trans h)
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_eq_zero] at h1
    rw [zpow_neg, Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_right h1.symm
  rcases Polynomial.root_mul.1 hz with h | h <;> rw [key _ _ h] <;> unfold bipartiteHeight <;>
    split_ifs
  exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩]

omit [Fintype I] in
/-- **Example.** For a simply laced diagram with three vertices, the outer ones in `I₀`, the
polynomials of `S(α₁ + α₂ + α₃)` are `1 - u`, `1 - q³ u` and `1 - u`. -/
theorem isRootModule_A3_iff {C : CartanDatum (Fin 3)} (V : TypeOneModule C q) :
    IsRootModule C q {0, 2} ![1, 1, 1] V ↔ IsSimpleModule (QuantumAffine C q) V ∧
      ∃ v : V, IsHighestLWeightVector C q V ![1 - Polynomial.X,
        1 - Polynomial.C ((q ^ 3 : ℂˣ) : ℂ) * Polynomial.X, 1 - Polynomial.X] v := by
  refine and_congr_right fun _ => exists_congr fun v => ?_
  rw [iff_iff_eq]
  congr 1
  funext i
  fin_cases i
  · simp [bipartiteHeight]
  · simp [bipartiteHeight]
  · simp [bipartiteHeight]

omit [Fintype I] in
/-- **Example.** For quantum affine `sl(2)` with its vertex in `I₀` the modules `S(α)` and `S(-α)`
are the evaluation modules at `q` and `q³`; with the vertex in `I₁` they are those at `q⁴` and
`q²`. -/
theorem isRootModule_eval (q : ℂˣ)
    (hv : (qPow (typeA 1) q 0 : ℂ) - ((qPow (typeA 1) q 0)⁻¹ : ℂˣ) ≠ 0) :
    IsRootModule (typeA 1) q {0} (Pi.single 0 1) (QuantumAffineExampleModules.evalTwo q q hv) ∧
    IsRootModule (typeA 1) q {0} (-Pi.single 0 1)
      (QuantumAffineExampleModules.evalTwo q (q ^ 3) hv) ∧
    IsRootModule (typeA 1) q ∅ (Pi.single 0 1)
      (QuantumAffineExampleModules.evalTwo q (q ^ 4) hv) ∧
    IsRootModule (typeA 1) q ∅ (-Pi.single 0 1)
      (QuantumAffineExampleModules.evalTwo q (q ^ 2) hv) := by
  have h : ∀ a b : ℂˣ, a * q⁻¹ = b → IsKirillovReshetikhin (typeA 1) q
      (QuantumAffineExampleModules.evalTwo q a hv) 0 1 b := by
    rintro a _ rfl
    have := QuantumAffineModuleSanity.eval_isKirillovReshetikhin (typeA 1) q a hv
    rwa [QuantumAffineExampleModules.qPow_A1] at this
  refine ⟨((isRootModule_simple_values 0 _).1 (by simp)).1.2 (h _ _ (by simp)),
    ((isRootModule_simple_values 0 _).1 (by simp)).2.2 (h _ _ (by group)),
    ((isRootModule_simple_values 0 _).2 (by simp)).1.2 (h _ _ (by group)),
    ((isRootModule_simple_values 0 _).2 (by simp)).2.2 (h _ _ (by group))⟩

end Modules

section Isomorphism

variable {n : ℕ} {C : CartanDatum (Fin n)} {q : ℂˣ} {I₀ : Finset (Fin n)}

/-- The new variable at the vertex `i` is the cluster variable `x[α_i]`. -/
theorem isRootVariable_neighbourVariable (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (i : Fin n) : IsRootVariable C.cartan I₀ (Pi.single i 1) (neighbourVariable C.cartan i) :=
  isRootVariable_simple hI₀ i

section Simple

variable (hADE : C.IsADE) (hsimple : C.IsIndecomposable)
  (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)

include hADE hsimple hI₀ hq

/-- There is an isomorphism with the values of `ι` at the initial variables and at the variables
exchanged for them. -/
theorem exists_classRingIso_values :
    ∃ Φ : clusterSubring (initialSeed C.cartan I₀) →+ RepGroup C q,
      IsClassRingIso C q (IsInCategoryC C q (bipartiteHeight I₀) 1) Φ ∧
      ∀ (i : Fin n) (a : clusterSubring (initialSeed C.cartan I₀)),
        ((a : DoubledField n) = indeterminates (Fin.castAdd n i) →
          ∃ V, IsRootModule C q I₀ (-Pi.single i 1) V ∧ Φ a = RepGroup.of C q V) ∧
        ((a : DoubledField n) = neighbourVariable C.cartan i →
          ∃ V, IsRootModule C q I₀ (Pi.single i 1) V ∧ Φ a = RepGroup.of C q V) := by
  obtain ⟨-, -, Ψ, hΨ, hval⟩ :=
    exists_classRingIso_neighbours_of_exists_isTensorProduct hADE.2 hsimple hADE.1.1 hI₀ hq
      fun V W => exists_isTensorProduct hADE.2 hsimple hq V W
  have hring : clusterSubring (initialSeed C.cartan I₀) =
      clusterSubring ((indeterminates (n := n)), -hernandezLeclercMatrix C.cartan I₀) := by
    rw [clusterSubring, clusterSubring, (clusterVariables_neg _ _).1]
    rfl
  suffices key : ∀ R : Subring (DoubledField n), R = clusterSubring ((indeterminates (n := n)),
      -hernandezLeclercMatrix C.cartan I₀) → ∃ Φ : R →+ RepGroup C q,
        IsClassRingIso C q (IsInCategoryC C q (bipartiteHeight I₀) 1) Φ ∧
        ∀ (i : Fin n) (a : R), ((a : DoubledField n) = indeterminates (Fin.castAdd n i) →
          ∃ V, IsRootModule C q I₀ (-Pi.single i 1) V ∧ Φ a = RepGroup.of C q V) ∧
        ((a : DoubledField n) = neighbourVariable C.cartan i →
          ∃ V, IsRootModule C q I₀ (Pi.single i 1) V ∧ Φ a = RepGroup.of C q V) from key _ hring
  rintro _ rfl
  refine ⟨Ψ, hΨ, fun i a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨V, hV, b, hb, hΨb⟩ := (hval i).1
    obtain rfl : a = b := Subtype.ext (ha.trans hb.symm)
    exact ⟨V, (isRootModule_simple_iff i V).2.2 hV, hΨb⟩
  · obtain ⟨V, hV, b, hb, hΨb⟩ := (hval i).2.2
    obtain rfl : a = b := Subtype.ext (ha.trans hb.symm)
    exact ⟨V, (isRootModule_simple_iff i V).1.2 hV, hΨb⟩

/-- **Example.** The isomorphism `ι` exists for every simple Lie algebra of type `A`, `D` or `E`. -/
theorem exists_isFundamentalIso : ∃ Φ, IsFundamentalIso C q I₀ Φ := by
  obtain ⟨Φ, hΦ, hval⟩ := exists_classRingIso_values hADE hsimple hI₀ hq
  refine ⟨Φ, hΦ, fun i s => ?_⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · have h := isRootVariable_neighbourVariable hI₀ i
    obtain ⟨V, hV, hΦV⟩ := (hval i ⟨_, Subring.subset_closure h.1⟩).2 rfl
    exact ⟨_, V, h, hV, hΦV⟩
  · have h := isRootVariable_neg_simple C.cartan I₀ i
    obtain ⟨V, hV, hΦV⟩ := (hval i ⟨_, Subring.subset_closure h.1⟩).1 rfl
    rw [Units.val_neg, Units.val_one, Pi.single_neg]
    exact ⟨_, V, h, hV, hΦV⟩

end Simple

/-- An isomorphism onto the Grothendieck ring composed with an automorphism of its source. -/
theorem isClassRingIso_comp {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {F : Type*} [Field F] {A : Subring F} {p : TypeOneModule C q → Prop} {Φ : A →+ RepGroup C q}
    (h : IsClassRingIso C q p Φ) (e : A ≃+* A) :
    IsClassRingIso C q p (Φ.comp (e : A →+* A).toAddMonoidHom) := by
  obtain ⟨hi, hrange, ⟨V, hV, hp, h1⟩, htens, hmul⟩ := h
  refine ⟨hi.comp e.injective, ?_, ⟨V, hV, hp, ?_⟩, htens, fun a b V W T hV hW hT ha hb => ?_⟩
  · rw [← hrange]
    exact SetLike.coe_injective (e.surjective.range_comp Φ)
  · exact (congrArg Φ (map_one e)).trans h1
  · exact (congrArg Φ (map_mul e a b)).trans (hmul _ _ V W T hV hW hT ha hb)

/-- **Non-example.** The values at the variables of every single vertex `k` matter: there is another
isomorphism of the cluster algebra onto the Grothendieck ring of `C_1`, with the values of `ι` at
`x[α_i]` and `x[-α_i]` for all `i ≠ k`, that exchanges the values at `x[α_k]` and `x[-α_k]`. -/
theorem exists_not_isFundamentalIso (hADE : C.IsADE) (hsimple : C.IsIndecomposable)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q) (k : Fin n) :
    ∃ Φ : clusterSubring (initialSeed C.cartan I₀) →+ RepGroup C q,
      IsClassRingIso C q (IsInCategoryC C q (bipartiteHeight I₀) 1) Φ ∧
      (∀ (i : Fin n) (s : ℤˣ), i ≠ k → ∃ (a : clusterSubring (initialSeed C.cartan I₀))
        (V : TypeOneModule C q), IsRootVariable C.cartan I₀ (Pi.single i (s : ℤ)) a ∧
          IsRootModule C q I₀ (Pi.single i (s : ℤ)) V ∧ Φ a = RepGroup.of C q V) ∧
      ¬ IsFundamentalIso C q I₀ Φ := by
  obtain ⟨Φ, hΦ, hval⟩ := exists_classRingIso_values hADE hsimple hI₀ hq
  have hrange : (neighbourHom C.cartan).range = clusterSubring (initialSeed C.cartan I₀) := by
    rw [range_neighbourHom (cartan_comm_of_isSymmetric hADE.1.1) hI₀
      fun i => by rw [C.cartan_diag]; norm_num, clusterSubring, (clusterVariables_neg _ _).1]
    rfl
  let E : MvPolynomial (Fin n ⊕ Fin n) ℤ ≃+* clusterSubring (initialSeed C.cartan I₀) :=
    RingEquiv.ofBijective ((neighbourHom C.cartan).codRestrict _ fun P => hrange.le ⟨P, rfl⟩)
    ⟨fun P Q h => injective_neighbourHom C.cartan (congrArg Subtype.val h), fun a => by
      obtain ⟨P, hP⟩ := RingHom.mem_range.1 (hrange.ge a.2)
      exact ⟨P, Subtype.ext hP⟩⟩
  have hEl : ∀ i, (E (MvPolynomial.X (.inl i)) : DoubledField n) =
      indeterminates (Fin.castAdd n i) := fun i => by
    change neighbourHom C.cartan _ = _
    simp [neighbourHom]
  have hEr : ∀ i, (E (MvPolynomial.X (.inr i)) : DoubledField n) =
      neighbourVariable C.cartan i := fun i => by
    change neighbourHom C.cartan _ = _
    simp [neighbourHom]
  let σ := Equiv.swap (Sum.inl k : Fin n ⊕ Fin n) (.inr k)
  let e := E.symm.trans ((MvPolynomial.renameEquiv ℤ σ).toRingEquiv.trans E)
  have he : ∀ u, e (E (MvPolynomial.X u)) = E (MvPolynomial.X (σ u)) := fun u => by
    simp [e, MvPolynomial.renameEquiv]
  refine ⟨_, isClassRingIso_comp hΦ e, fun i s hi => ?_, fun h => ?_⟩
  · rcases Int.units_eq_one_or s with rfl | rfl
    · obtain ⟨V, hV, hΦV⟩ := (hval i (E (MvPolynomial.X (.inr i)))).2 (hEr i)
      refine ⟨E (MvPolynomial.X (.inr i)), V, ?_, hV, (congrArg Φ ?_).trans hΦV⟩
      · rw [hEr]
        exact isRootVariable_neighbourVariable hI₀ i
      · exact (he _).trans (by rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hi)])
    · obtain ⟨V, hV, hΦV⟩ := (hval i (E (MvPolynomial.X (.inl i)))).1 (hEl i)
      rw [Units.val_neg, Units.val_one, Pi.single_neg]
      refine ⟨E (MvPolynomial.X (.inl i)), V, ?_, hV, (congrArg Φ ?_).trans hΦV⟩
      · rw [hEl]
        exact isRootVariable_neg_simple _ _ i
      · exact (he _).trans (by rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hi) (by simp)])
  · obtain ⟨a, V, ha, hV, hΦa⟩ := h.2 k (-1)
    rw [Units.val_neg, Units.val_one, Pi.single_neg] at ha hV
    obtain ⟨W, hW, hΦW⟩ := (hval k (E (MvPolynomial.X (.inl k)))).1 (hEl k)
    obtain ⟨f⟩ := isRootModule_unique hADE.2 hq hV hW
    have h1 : e a = E (MvPolynomial.X (.inl k)) :=
      hΦ.1 (hΦa.trans ((RepGroup.of_congr f).trans hΦW.symm))
    have h2 : a = E (MvPolynomial.X (.inr k)) := e.injective (h1.trans (by
      rw [he, Equiv.swap_apply_right]))
    rw [h2, hEr] at ha
    have h3 := congrFun (isRootVariable_injective ha (isRootVariable_neighbourVariable hI₀ k)) k
    simp at h3

/-- For `sl(2)` the isomorphism `ι` is the one with `ι(x) = [V_{q²}]` and `ι((f + 1) / x) = [V_1]`,
where `V_a` is the fundamental module of parameter `a`. -/
theorem isFundamentalIso_slTwo_iff (hq : ¬ IsOfFinOrder q)
    (Φ : clusterSubring (initialSeed CartanDatum.slTwo.cartan Finset.univ) →+
      RepGroup CartanDatum.slTwo q) {V V' : TypeOneModule CartanDatum.slTwo q}
    (hV : IsKirillovReshetikhin CartanDatum.slTwo q V 0 1 (q ^ 2))
    (hV' : IsKirillovReshetikhin CartanDatum.slTwo q V' 0 1 1) :
    let y := (initialSeed CartanDatum.slTwo.cartan Finset.univ).1
    IsFundamentalIso CartanDatum.slTwo q Finset.univ Φ ↔
      IsClassRingIso CartanDatum.slTwo q
        (IsInCategoryC CartanDatum.slTwo q (bipartiteHeight Finset.univ) 1) Φ ∧
      ∀ a : clusterSubring (initialSeed CartanDatum.slTwo.cartan Finset.univ),
        ((a : FractionRing _) = y 0 → Φ a = RepGroup.of _ q V) ∧
        ((a : FractionRing _) = (y 1 + 1) / y 0 → Φ a = RepGroup.of _ q V') := by
  intro y
  have hroot : ∀ {β : Fin 1 → ℤ} {z z'}, β ≠ 0 →
      IsRootVariable CartanDatum.slTwo.cartan Finset.univ β z →
      IsRootVariable CartanDatum.slTwo.cartan Finset.univ β z' → z = z' := by
    intro β z z' h0 h h'
    have hne : (-Pi.single 0 1 : Fin 1 → ℤ) ≠ Pi.single 0 1 := fun e => by simpa using congrFun e 0
    rcases (isRootVariable_slTwo_iff _ _).1 h with ⟨hβ, rfl⟩ | ⟨hβ, rfl⟩ | ⟨hβ, -⟩ <;>
      rcases (isRootVariable_slTwo_iff _ _).1 h' with ⟨hβ', rfl⟩ | ⟨hβ', rfl⟩ | ⟨hβ', -⟩
    exacts [rfl, absurd (hβ.symm.trans hβ') hne, absurd hβ' h0, absurd (hβ'.symm.trans hβ) hne, rfl,
      absurd hβ' h0, absurd hβ h0, absurd hβ h0, absurd hβ h0]
  have hx : IsRootVariable CartanDatum.slTwo.cartan Finset.univ (-Pi.single 0 1) (y 0) :=
    (isRootVariable_slTwo_iff _ _).2 (.inl ⟨rfl, rfl⟩)
  have hx' : IsRootVariable CartanDatum.slTwo.cartan Finset.univ (Pi.single 0 1)
      ((y 1 + 1) / y 0) := (isRootVariable_slTwo_iff _ _).2 (.inr (.inl ⟨rfl, rfl⟩))
  have hV := (isRootModule_simple_values (I₀ := Finset.univ) 0 V).1 (Finset.mem_univ 0) |>.2.2 hV
  have hV' := (isRootModule_simple_values (I₀ := Finset.univ) 0 V').1 (Finset.mem_univ 0) |>.1.2 hV'
  have hfin := EvalTensor.slTwo_isFiniteType
  refine and_congr_right fun _ => ⟨fun h a => ⟨fun ha => ?_, fun ha => ?_⟩, fun h i s => ?_⟩
  · obtain ⟨b, W, hb, hW, hΦ⟩ := h 0 (-1)
    rw [Units.val_neg, Units.val_one, Pi.single_neg] at hb hW
    obtain rfl : a = b := Subtype.ext (ha.trans (hroot (by simp) hx hb))
    obtain ⟨e⟩ := isRootModule_unique hfin hq hW hV
    exact hΦ.trans (RepGroup.of_congr e)
  · obtain ⟨b, W, hb, hW, hΦ⟩ := h 0 1
    obtain rfl : a = b := Subtype.ext (ha.trans (hroot (by simp) hx' hb))
    obtain ⟨e⟩ := isRootModule_unique hfin hq hW hV'
    exact hΦ.trans (RepGroup.of_congr e)
  · rw [Subsingleton.elim i 0]
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨⟨_, Subring.subset_closure hx'.1⟩, V', hx', hV', (h _).2 rfl⟩
    · rw [Units.val_neg, Units.val_one, Pi.single_neg]
      exact ⟨⟨_, Subring.subset_closure hx.1⟩, V, hx, hV, (h _).1 rfl⟩

end Isomorphism

end FurtherTheorems.HernandezLeclercSanity

end
