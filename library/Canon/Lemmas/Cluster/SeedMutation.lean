/-
The mutation of a seed in its own lattice and the quantum mutation as a dilogarithm twist.
-/
import Canon.Lemmas.Cluster.SeedCoordinates
import Canon.Lemmas.QuantumTorus.MutationFractionField

/-!
# The mutated seed in the lattice of the seed

Fock and Goncharov mutate a seed inside its lattice: the form stays, and the basis `e i` is
replaced by `e' i = e i + [ε i k]₊ e k` for `i ≠ k` and `e' k = -e k`.  The exchange matrix of
the new basis is the mutation of the exchange matrix.  Between the cluster coordinates of the
two bases, in the one skew field of fractions of the quantum torus of the lattice, the quantum
mutation is conjugation by the quantum dilogarithm of the coordinate `X k` with the parameter
`q_k`: the automorphism that multiplies every generator `e y` by a finite ratio of quantum
dilogarithms.

## Main definitions and results

* `Cluster.mutatedBasis`: the mutated basis.
* `Cluster.form_mutatedBasis_nsmul`, `Cluster.form_mutatedBasis`: its exchange matrix is the
  mutated exchange matrix, for a form with values in `(1 / N) ℤ` and for an integer form.
* `Cluster.columnFunctional`: the exponent of the ratio of quantum dilogarithms at a lattice
  vector.
* `Cluster.isQuantumXMutation_of_conj`: an automorphism given on the generators by the ratios
  of quantum dilogarithms is the quantum mutation between the two bases.
* `Cluster.mutationEquiv_symm_e`: the inverse of the dilogarithm twist of the library is such
  an automorphism.
-/

namespace Cluster

open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField

variable {ι : Type*} [DecidableEq ι] {Λ : Type*} [AddCommGroup Λ]

section Lattice

/-- The functional of the mutation of a basis in the direction `k`: its value on the basis
vector `b i` is the positive part of `ε i k` for `i ≠ k`, and `-2` on `b k`. -/
noncomputable def mutationFunctional (b : Module.Basis ι ℤ Λ) (ε : Matrix ι ι ℤ) (k : ι) :
    Λ →ₗ[ℤ] ℤ :=
  b.constr ℤ fun i => if i = k then -2 else max (ε i k) 0

/-- The functional of the mutation at the basis vector of the direction. -/
theorem mutationFunctional_self (b : Module.Basis ι ℤ Λ) (ε : Matrix ι ι ℤ) (k : ι) :
    mutationFunctional b ε k (b k) = -2 := by
  rw [mutationFunctional, Module.Basis.constr_basis, if_pos rfl]

/-- The functional of the mutation at another basis vector. -/
theorem mutationFunctional_of_ne (b : Module.Basis ι ℤ Λ) (ε : Matrix ι ι ℤ) {k i : ι}
    (hi : i ≠ k) : mutationFunctional b ε k (b i) = max (ε i k) 0 := by
  rw [mutationFunctional, Module.Basis.constr_basis, if_neg hi]

/-- The map `x ↦ x + c x • b k` of the lattice, for the functional `c` of the mutation. -/
noncomputable def mutationMap (b : Module.Basis ι ℤ Λ) (ε : Matrix ι ι ℤ) (k : ι) : Λ →ₗ[ℤ] Λ :=
  LinearMap.id + (mutationFunctional b ε k).smulRight (b k)

/-- The values of the map of the mutation. -/
theorem mutationMap_apply (b : Module.Basis ι ℤ Λ) (ε : Matrix ι ι ℤ) (k : ι) (x : Λ) :
    mutationMap b ε k x = x + mutationFunctional b ε k x • b k := by
  simp [mutationMap]

/-- The map of the mutation is an involution. -/
theorem mutationMap_involutive (b : Module.Basis ι ℤ Λ) (ε : Matrix ι ι ℤ) (k : ι) :
    Function.Involutive (mutationMap b ε k) := by
  intro x
  rw [mutationMap_apply, mutationMap_apply, map_add, map_smul, mutationFunctional_self,
    smul_eq_mul, add_assoc, ← add_smul]
  have h : mutationFunctional b ε k x + (mutationFunctional b ε k x +
      mutationFunctional b ε k x * -2) = 0 := by ring
  rw [h, zero_smul, add_zero]

/-- The *mutated basis* of a lattice with a basis `b`, for an exchange matrix `ε` and a
direction `k`: the basis `b' i = b i + [ε i k]₊ • b k` for `i ≠ k` and `b' k = -b k` of Fock
and Goncharov. -/
noncomputable def mutatedBasis (b : Module.Basis ι ℤ Λ) (ε : Matrix ι ι ℤ) (k : ι) :
    Module.Basis ι ℤ Λ :=
  b.map (LinearEquiv.ofInvolutive (mutationMap b ε k) (mutationMap_involutive b ε k))

/-- The mutated basis vector of the direction is the opposite of the basis vector. -/
theorem mutatedBasis_self (b : Module.Basis ι ℤ Λ) (ε : Matrix ι ι ℤ) (k : ι) :
    mutatedBasis b ε k k = -b k := by
  rw [mutatedBasis, Module.Basis.map_apply, LinearEquiv.coe_ofInvolutive, mutationMap_apply,
    mutationFunctional_self]
  have h : ((-2 : ℤ) • b k : Λ) = -b k + -b k := by
    rw [neg_smul, two_smul, neg_add]
  rw [h, ← add_assoc, add_neg_cancel, zero_add]

/-- The other mutated basis vectors: `b' i = b i + [ε i k]₊ • b k`. -/
theorem mutatedBasis_of_ne (b : Module.Basis ι ℤ Λ) (ε : Matrix ι ι ℤ) {k i : ι} (hi : i ≠ k) :
    mutatedBasis b ε k i = b i + max (ε i k) 0 • b k := by
  rw [mutatedBasis, Module.Basis.map_apply, LinearEquiv.coe_ofInvolutive, mutationMap_apply,
    mutationFunctional_of_ne b ε hi]

/-- The Gram matrix of the mutated basis for a seed with a rational form (Lemma 1.7 of Fock and
Goncharov): if `ω (b i) (b j) * d j = N * ε i j` for positive multipliers `d`, a positive integer
`N` and a skew-symmetrizable matrix `ε`, then `ω (b' i) (b' j) * d j` is `N` times the entry of
the mutation of `ε` in the direction `k`. -/
theorem form_mutatedBasis_nsmul {ω : Λ →+ Λ →+ ℤ} {N : ℕ} {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    {ε : Matrix ι ι ℤ} (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (b : Module.Basis ι ℤ Λ)
    (hb : ∀ i j, ω (b i) (b j) * d j = (N • ε) i j) (k i j : ι) :
    ω (mutatedBasis b ε k i) (mutatedBasis b ε k j) * d j =
      (N • matrixMutation id ε k) i j := by
  have hskew : ∀ i j, ω (b i) (b j) = -ω (b j) (b i) :=
    skew_of_mul_eq hd (fun i j => by
      simp only [Matrix.smul_apply, nsmul_eq_mul]
      linear_combination (N : ℤ) * hε i j) (G := Matrix.of fun i j => ω (b i) (b j)) hb
  have hb' : ∀ i j, ω (b i) (b j) * d j = N * ε i j := fun i j => by
    rw [hb, Matrix.smul_apply, nsmul_eq_mul]
  have hkk : ω (b k) (b k) = 0 := by
    have := hskew k k
    omega
  rw [Matrix.smul_apply, nsmul_eq_mul]
  by_cases hi : i = k
  · subst hi
    rw [matrixMutation_of_eq id ε i i j (Or.inl rfl), mutatedBasis_self, mul_neg, ← hb' i j]
    by_cases hj : j = i
    · subst hj
      simp [mutatedBasis_self, hkk]
    · simp [mutatedBasis_of_ne b ε hj, hkk]
  · by_cases hj : j = k
    · subst hj
      rw [matrixMutation_of_eq id ε j i j (Or.inr rfl), mutatedBasis_self,
        mutatedBasis_of_ne b ε hi, mul_neg, ← hb' i j]
      simp [hkk]
    · rw [matrixMutation_of_ne id ε k i j hi hj, mutatedBasis_of_ne b ε hi,
        mutatedBasis_of_ne b ε hj]
      simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
        smul_eq_mul, hkk, mul_zero, add_zero, id]
      have e1 : max (ε j k) 0 * (d j : ℤ) = max (-ε k j) 0 * d k := by
        rw [max_mul_of_nonneg _ _ (Int.natCast_nonneg _),
          max_mul_of_nonneg _ _ (Int.natCast_nonneg _), zero_mul, zero_mul]
        congr 1
        linear_combination hε j k
      linear_combination ω (b i) (b k) * e1 + max (-ε k j) 0 * hb' i k + hb' i j +
        max (ε i k) 0 * hb' k j

/-- The exchange matrix of the mutated basis is the mutation of the exchange matrix, for an
integer form: `ω (b' i) (b' j) * d j` is the entry of the mutation of `ε` in the direction `k`
if `ω (b i) (b j) * d j = ε i j`. -/
theorem form_mutatedBasis {ω : Λ →+ Λ →+ ℤ} {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    {ε : Matrix ι ι ℤ} (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (b : Module.Basis ι ℤ Λ)
    (hb : ∀ i j, ω (b i) (b j) * d j = ε i j) (k i j : ι) :
    ω (mutatedBasis b ε k i) (mutatedBasis b ε k j) * d j = matrixMutation id ε k i j := by
  have h := form_mutatedBasis_nsmul (N := 1) hd hε b (by simpa using hb) k i j
  rwa [one_smul] at h

/-- The functional whose value on the basis vector `b i` is the entry `ε i k` of the column of
the direction. -/
noncomputable def columnFunctional (b : Module.Basis ι ℤ Λ) (ε : Matrix ι ι ℤ) (k : ι) :
    Λ →+ ℤ :=
  (b.constr ℤ fun i => ε i k).toAddMonoidHom

omit [DecidableEq ι] in
/-- The values of the functional of the column on the basis. -/
theorem columnFunctional_basis (b : Module.Basis ι ℤ Λ) (ε : Matrix ι ι ℤ) (k i : ι) :
    columnFunctional b ε k (b i) = ε i k :=
  b.constr_basis ℤ _ i

omit [DecidableEq ι] in
/-- For a form `ω` with `ω (b i) (b j) * d j = N * ε i j` the functional of the column is
`d k / N` times the form against the basis vector of the direction. -/
theorem columnFunctional_mul {ω : Λ →+ Λ →+ ℤ} {N : ℕ} {d : ι → ℕ} {ε : Matrix ι ι ℤ}
    (b : Module.Basis ι ℤ Λ) (hb : ∀ i j, ω (b i) (b j) * d j = (N • ε) i j) (k : ι) (y : Λ) :
    columnFunctional b ε k y * N = d k * ω y (b k) := by
  have h := b.ext (f₁ := (N • columnFunctional b ε k).toIntLinearMap)
    (f₂ := (d k • ω.flip (b k)).toIntLinearMap) fun i => by
      simp [columnFunctional_basis, mul_comm (d k : ℤ), hb i k]
  simpa [mul_comm] using DFunLike.congr_fun h y

end Lattice

section Twist

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {q qk : Rˣ} {N : ℕ} {d : ι → ℕ} {ε : Matrix ι ι ℤ} {k : ι}

omit [DecidableEq ι] [UniqueSums Λ] in
/-- A biadditive integer form whose matrix in a basis is skew-symmetric is skew-symmetric. -/
theorem skew_of_basis (b : Module.Basis ι ℤ Λ) (h : ∀ i j, ω (b i) (b j) = -ω (b j) (b i))
    (u v : Λ) : ω u v = -ω v u := by
  have h1 : ∀ (i : ι) (u : Λ), ω u (b i) = -ω (b i) u := by
    intro i u
    have h2 := b.ext (f₁ := (ω.flip (b i)).toIntLinearMap)
      (f₂ := -(ω (b i)).toIntLinearMap) (fun j => by simpa using h j i)
    simpa using DFunLike.congr_fun h2 u
  have h3 := b.ext (f₁ := (ω u).toIntLinearMap) (f₂ := -(ω.flip u).toIntLinearMap)
    (fun i => by simpa using h1 i u)
  simpa using DFunLike.congr_fun h3 v

omit [DecidableEq ι] [IsDomain R] in
/-- Powers of `qk` and of `t` with natural exponents `a * N = b * n` agree, so do those with
integer exponents. -/
theorem zpow_eq_zpow_of_root {t : Rˣ} {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (h : ∀ a b : ℕ, a * N = b * n → qk ^ a = t ^ b) {a b : ℤ} (hab : a * N = b * n) :
    qk ^ a = t ^ b := by
  rcases le_total 0 a with ha | ha
  · have hb : 0 ≤ b := nonneg_of_mul_nonneg_left (by rw [← hab]; positivity)
      (Int.natCast_pos.2 hn)
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    rw [zpow_natCast, zpow_natCast, h a b (by exact_mod_cast hab)]
  · have hb : b ≤ 0 := by
      have : (0 : ℤ) < n := Int.natCast_pos.2 hn
      nlinarith
    obtain ⟨a, rfl⟩ := Int.exists_eq_neg_ofNat ha
    obtain ⟨b, rfl⟩ := Int.exists_eq_neg_ofNat hb
    rw [neg_mul, neg_mul, neg_inj] at hab
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, h a b (by exact_mod_cast hab)]

omit [DecidableEq ι] [UniqueSums Λ] [IsDomain R] in
/-- The form of a seed with a skew-symmetrizable exchange matrix is skew-symmetric. -/
theorem skew_of_seed (hd : ∀ i, 0 < d i) (hε : ∀ i j, ε i j * d i = -(ε j i * d j))
    (b : Module.Basis ι ℤ Λ) (hb : ∀ i j, ω (b i) (b j) * d j = (N • ε) i j) (u v : Λ) :
    ω u v = -ω v u :=
  skew_of_basis b (skew_of_mul_eq hd (fun i j => by
    simp only [Matrix.smul_apply, nsmul_eq_mul]
    linear_combination (N : ℤ) * hε i j) (G := Matrix.of fun i j => ω (b i) (b j)) hb) u v

omit [DecidableEq ι] [IsDomain R] [UniqueSums Λ] in
/-- For a seed with the form `ω / N` and a root `qk = q ^ (N / d k)`, the basis vector of the
direction with the functional of the column is a direction for the parameter `qk`. -/
theorem isDirection_column (hN : 0 < N) (hd : ∀ i, 0 < d i)
    (hr : ∀ a b : ℕ, a * N = b * d k → qk ^ a = q ^ b)
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (b : Module.Basis ι ℤ Λ)
    (hb : ∀ i j, ω (b i) (b j) * d j = (N • ε) i j) :
    DilogTwist.IsDirection q qk ω (b k) (columnFunctional b ε k) := by
  have hskew := skew_of_seed hd hε b hb
  refine ⟨?_, fun y => ?_⟩
  · have h1 := hε k k
    have h2 : (0 : ℤ) < d k := Int.natCast_pos.2 (hd k)
    rw [columnFunctional_basis]
    nlinarith
  · rw [hskew (b k) y, sub_neg_eq_add, ← two_mul]
    refine (zpow_eq_zpow_of_root hN (hd k) hr ?_).symm
    linear_combination 2 * columnFunctional_mul b hb k y

omit [DecidableEq ι] in
/-- The factors `1 + p ^ (2 a + 1) • e v` at a generator `e v`, `v ≠ 0`, for any parameter `p`,
do not vanish in the skew field of fractions. -/
theorem dilogFactor_e_ne_zero (p : Rˣ) {v : Λ} (hv : v ≠ 0) (a : ℤ) :
    dilogFactor p (toFractionField (R := R) q ω (e q ω v)) a ≠ 0 := by
  have h : dilogFactor p (toFractionField (R := R) q ω (e q ω v)) a =
      toFractionField q ω (1 + ((p ^ (2 * a + 1) : Rˣ) : R) • e q ω v) := by
    rw [dilogFactor, map_add, map_one, map_smul]
  rw [h]
  exact toFractionField_ne_zero (one_add_smul_e_ne_zero _ hv)

/-- The quantum mutation as conjugation by the quantum dilogarithm: let `b` be a basis of the
lattice with `ω (b i) (b j) * d j = N * ε i j`, for positive multipliers `d`, a positive integer
`N` and a skew-symmetrizable matrix `ε`, and let `qk = q ^ (N / d k)`.  An automorphism of the
skew field of fractions of the quantum torus that sends every generator `e y` to
`e y * G (-s y)`, where `G m` is the ratio `Skein.dilogRatio` of quantum dilogarithms of
`e (b k)` with the parameter `qk` and `s y` is `d k * ω y (b k) / N`, is the quantum mutation in
the direction `k` from the cluster coordinates of the mutated basis onto those of the basis. -/
theorem isQuantumXMutation_of_conj [Finite ι] (hN : 0 < N) (hd : ∀ i, 0 < d i)
    (hr : ∀ a b : ℕ, a * N = b * d k → qk ^ a = q ^ b)
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (b : Module.Basis ι ℤ Λ)
    (hb : ∀ i j, ω (b i) (b j) * d j = (N • ε) i j)
    {μ : FractionField R q ω ≃ₐ[R] FractionField R q ω}
    (hμ : ∀ y : Λ, μ (toFractionField q ω (e q ω y)) = toFractionField q ω (e q ω y) *
      dilogRatio qk (toFractionField q ω (e q ω (b k))) (-columnFunctional b ε k y)) :
    IsQuantumXMutation N q d ε k qk (fun i => toFractionField q ω (e q ω (b i)))
      (fun i => toFractionField q ω (e q ω (mutatedBasis b ε k i))) μ := by
  have hX := isTwisted_toFractionField_e (R := R) q ω
  have hskew := skew_of_seed hd hε b hb
  have hself : ∀ x, ω x x = 0 := fun x => by
    have := hskew x x
    omega
  have hsk : columnFunctional b ε k (b k) = 0 := (isDirection_column hN hd hr hε b hb).1
  refine ⟨hN, hd, hr, hε, ⟨‹Finite ι›, b, hb, fun _ => rfl⟩,
    ⟨‹Finite ι›, mutatedBasis b ε k, form_mutatedBasis_nsmul hd hε b hb k, fun _ => rfl⟩, ?_,
    fun i hi => ⟨fun hle => ?_, fun hge => ?_⟩⟩
  · show μ (toFractionField q ω (e q ω (mutatedBasis b ε k k))) =
      (toFractionField q ω (e q ω (b k)))⁻¹
    rw [mutatedBasis_self, hμ, map_neg, hsk, neg_zero, neg_zero, dilogRatio_zero, mul_one]
    exact hX.map_neg hself (b k)
  · show μ (toFractionField q ω (e q ω (mutatedBasis b ε k i))) =
      toFractionField q ω (e q ω (b i)) * ((List.range (ε i k).natAbs).map fun a : ℕ =>
        1 + (qk : R) ^ (2 * a + 1) • toFractionField q ω (e q ω (b k))).prod
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ε i k = -(n : ℤ) :=
      ⟨(ε i k).natAbs, by rw [Int.ofNat_natAbs_of_nonpos hle, neg_neg]⟩
    have hmax : max (ε i k) 0 = 0 := max_eq_right hle
    have hs : -columnFunctional b ε k (b i) = n := by
      rw [columnFunctional_basis, hn, neg_neg]
    rw [mutatedBasis_of_ne b ε hi, hmax, zero_smul, add_zero, hμ, hs, dilogRatio_natCast,
      dilogPoly_eq_prod_range, hn, Int.natAbs_neg, Int.natAbs_natCast]
  · show μ (toFractionField q ω (e q ω (mutatedBasis b ε k i))) =
      toFractionField q ω (e q ω (b i)) * (((List.range (ε i k).natAbs).map fun a : ℕ =>
        1 + (qk : R) ^ (2 * a + 1) • (toFractionField q ω (e q ω (b k)))⁻¹).prod)⁻¹
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hge
    have hmax : max (ε i k) 0 = n := by
      rw [hn]
      exact max_eq_left (Int.natCast_nonneg n)
    have hs : -columnFunctional b ε k (b i + (n : ℤ) • b k) = -(n : ℤ) := by
      rw [map_add, map_zsmul, hsk, smul_zero, add_zero, columnFunctional_basis, hn]
    rw [mutatedBasis_of_ne b ε hi, hmax, hμ, hs, hn, Int.natAbs_natCast,
      ← dilogPoly_eq_prod_range]
    have hXk0 : toFractionField (R := R) q ω (e q ω (b k)) ≠ 0 := hX.ne_zero (b k)
    have hfac : ∀ a : ℤ, dilogFactor qk (toFractionField (R := R) q ω (e q ω (b k)))⁻¹ a ≠ 0 := by
      intro a
      rw [← hX.map_neg hself (b k)]
      exact dilogFactor_e_ne_zero qk (neg_ne_zero.2 (b.ne_zero k)) a
    have h1 := DilogTwist.ratio_inv_neg_mul_ratio (q := qk) (inv_ne_zero hXk0) hfac (n : ℤ)
    rw [inv_inv] at h1
    have h2 : dilogRatio qk (toFractionField (R := R) q ω (e q ω (b k))) (-(n : ℤ)) =
        (((qk ^ ((n : ℤ) * n) : Rˣ) : R) • (toFractionField q ω (e q ω (b k)))⁻¹ ^ (n : ℤ)) *
          (dilogRatio qk (toFractionField q ω (e q ω (b k)))⁻¹ n)⁻¹ := by
      rw [← h1, mul_assoc, mul_inv_cancel₀ (dilogRatio_ne_zero hfac _), mul_one]
    rw [h2, dilogRatio_natCast, ← mul_assoc]
    congr 1
    have h3 : toFractionField (R := R) q ω (e q ω (b i + (n : ℤ) • b k)) =
        ((q ^ (-ω (b i) ((n : ℤ) • b k)) : Rˣ) : R) • (toFractionField q ω (e q ω (b i)) *
          toFractionField q ω (e q ω ((n : ℤ) • b k))) := hX.map_add _ _
    have h4 : toFractionField (R := R) q ω (e q ω ((n : ℤ) • b k)) =
        toFractionField q ω (e q ω (b k)) ^ (n : ℤ) := (hX.zpow hself (b k) n).symm
    have h5 : (q ^ (-ω (b i) ((n : ℤ) • b k)) : Rˣ) * qk ^ ((n : ℤ) * n) = 1 := by
      have h7 := hb i k
      rw [Matrix.smul_apply, nsmul_eq_mul, hn] at h7
      rw [map_zsmul, smul_eq_mul, zpow_eq_zpow_of_root (qk := qk) hN (hd k) hr
        (b := n * ω (b i) (b k)) (by linear_combination -(n : ℤ) * h7), ← zpow_add,
        neg_add_cancel, zpow_zero]
    rw [h3, h4, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, h5, Units.val_one,
      one_smul, mul_assoc, inv_zpow, mul_inv_cancel₀ (zpow_ne_zero _ hXk0), mul_one]

/-- The inverse of the dilogarithm twist of the library in a direction `(v, s)`, for the
parameter `qk`, sends every generator `e y` to `e y * G (-s y)`: it is conjugation by the quantum
dilogarithm of Fock and Goncharov. -/
theorem mutationEquiv_symm_e (v : Λ) {s : Λ →+ ℤ}
    (hdir : DilogTwist.IsDirection q qk ω v s) (ℓ : Λ →+ ℤ) (hℓ : 0 < ℓ v)
    (hv : v ≠ 0) (y : Λ) :
    (QuantumTorus.mutationEquiv qk v s hdir ℓ hℓ).symm (toFractionField q ω (e q ω y)) =
      toFractionField q ω (e q ω y) *
        dilogRatio qk (toFractionField q ω (e q ω v)) (-s y) := by
  have hfac := dilogFactor_e_ne_zero (R := R) (q := q) (ω := ω) qk hv
  have hA := QuantumTorus.mutationEquiv_e qk v s hdir ℓ hℓ
  have hAv : QuantumTorus.mutationEquiv qk v s hdir ℓ hℓ
      (toFractionField q ω (e q ω v)) = toFractionField q ω (e q ω v) := by
    rw [hA v, hdir.1, dilogRatio_zero, one_mul]
  rw [AlgEquiv.symm_apply_eq, map_mul, hA y,
    ← AlgEquiv.coe_toAlgHom (QuantumTorus.mutationEquiv qk v s hdir ℓ hℓ),
    DilogTwist.map_ratio, AlgEquiv.coe_toAlgHom, hAv, mul_assoc,
    dilogRatio_mul_mul_dilogRatio hfac (hdir.mul_comm (toFractionField (R := R) q ω) y),
    add_neg_cancel, dilogRatio_zero, one_mul]

end Twist

end Cluster
