/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.Rescale
import Canon.Lemmas.Cluster.Scattering.Generic

/-!
# The shears of a mutation

A mutation at the exchangeable index `k` changes the basis `e i` of `N` into `e i + c i • e k` for
`i ≠ k` and `-e k`, with shifts `c i` that are the positive parts of plus or minus the exchange
numbers. This gives a linear involution of points, one of covectors, and the matrix of the new
seed, which is the same for both choices of the sign. A degree `n` keeps non-negative coordinates
when `n k ≤ ∑ i, c i * n i`; on these degrees the involution reflects the coordinate at `k`.

## Main definitions

* `Cluster.shearPoint`, `Cluster.shearCovector`, `Cluster.shearMatrix`;
* `Cluster.shearBound`, `Cluster.shearDegree`;
* `Cluster.mutationShift`: the shifts for a sign and multipliers.

## Main statements

* `Cluster.shearPoint_add_wallExponent`;
* `Cluster.hasMultipliers_shearMatrix`;
* `Cluster.shearBound_mutationShift_sub`: the bounds of the two signs differ by the height.
-/

noncomputable section

namespace Cluster

open Matrix Finset

variable {ι : Type*} [DecidableEq ι] {ex : Finset ι}

/-! ### Points and covectors -/

/-- The coordinates of a point in the basis `e i + c i • e k`, `-e k`. -/
def shearPoint {R : Type*} [CommRing R] (k : ι) (c : ι → ℕ) (y : ι → R) : ι → R :=
  Function.update (fun i => y i + c i * y k) k (-y k)

/-- The coordinate at the index of the shear. -/
@[simp] theorem shearPoint_self {R : Type*} [CommRing R] (k : ι) (c : ι → ℕ) (y : ι → R) :
    shearPoint k c y k = -y k :=
  Function.update_self _ _ _

/-- The other coordinates. -/
theorem shearPoint_of_ne {R : Type*} [CommRing R] {k i : ι} (h : i ≠ k) (c : ι → ℕ) (y : ι → R) :
    shearPoint k c y i = y i + c i * y k :=
  Function.update_of_ne h _ _

/-- The shear is an involution. -/
@[simp] theorem shearPoint_shearPoint {R : Type*} [CommRing R] (k : ι) (c : ι → ℕ) (y : ι → R) :
    shearPoint k c (shearPoint k c y) = y := by
  funext i
  rcases eq_or_ne i k with rfl | h
  · simp
  · rw [shearPoint_of_ne h, shearPoint_of_ne h, shearPoint_self]
    ring

/-- The shear is additive. -/
theorem shearPoint_add {R : Type*} [CommRing R] (k : ι) (c : ι → ℕ) (x y : ι → R) :
    shearPoint k c (x + y) = shearPoint k c x + shearPoint k c y := by
  funext i
  rcases eq_or_ne i k with rfl | h
  · simp [add_comm]
  · simp only [Pi.add_apply, shearPoint_of_ne h]
    ring

/-- The shear is homogeneous. -/
theorem shearPoint_smul {R : Type*} [CommRing R] (k : ι) (c : ι → ℕ) (a : R) (y : ι → R) :
    shearPoint k c (a • y) = a • shearPoint k c y := by
  funext i
  rcases eq_or_ne i k with rfl | h
  · simp
  · simp only [Pi.smul_apply, smul_eq_mul, shearPoint_of_ne h]
    ring

/-- The shear as a linear map. -/
def shearMap (k : ι) (c : ι → ℕ) : (ι → ℝ) →ₗ[ℝ] ι → ℝ where
  toFun := shearPoint k c
  map_add' := shearPoint_add k c
  map_smul' := shearPoint_smul k c

/-- The shear of an integer point, in real coordinates. -/
theorem shearPoint_intCast (k : ι) (c : ι → ℕ) (m : ι → ℤ) :
    shearPoint k c (fun i => (m i : ℝ)) = fun i => ((shearPoint k c m i : ℤ) : ℝ) := by
  funext i
  rcases eq_or_ne i k with rfl | h
  · simp
  · simp [shearPoint_of_ne h]

/-- Shears whose shifts agree off the index agree where the coordinate at it vanishes. -/
theorem shearPoint_congr {R : Type*} [CommRing R] (k : ι) (c c' : ι → ℕ) {y : ι → R}
    (hy : y k = 0) : shearPoint k c y = shearPoint k c' y := by
  funext i
  rcases eq_or_ne i k with rfl | h
  · simp
  · simp [shearPoint_of_ne h, hy]

variable [Fintype ι]

/-- The covector in the new coordinates. -/
def shearCovector (k : ι) (c : ι → ℕ) (a : ι → ℤ) : ι → ℤ :=
  Function.update a k ((∑ i ∈ Finset.univ.erase k, a i * c i) - a k)

/-- The shears of covectors and of points keep the pairing. -/
theorem intPairing_shearCovector (k : ι) (c : ι → ℕ) (a : ι → ℤ) (y : ι → ℝ) :
    intPairing (shearCovector k c a) (shearPoint k c y) = intPairing a y := by
  simp only [intPairing, dotProduct, Function.comp_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun i => (a i : ℝ) * y i) (Finset.mem_univ k), shearPoint_self,
    shearCovector, Function.update_self]
  rw [Finset.sum_congr rfl (g := fun i => (a i : ℝ) * y i + (a i : ℝ) * (c i * y k)) fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
        shearPoint_of_ne (Finset.ne_of_mem_erase hi), mul_add]]
  rw [Finset.sum_add_distrib]
  have h : ∑ i ∈ Finset.univ.erase k, (a i : ℝ) * (c i * y k) =
      (∑ i ∈ Finset.univ.erase k, (a i : ℝ) * c i) * y k := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  push_cast
  ring

/-- The shear of covectors is an involution. -/
@[simp] theorem shearCovector_shearCovector (k : ι) (c : ι → ℕ) (a : ι → ℤ) :
    shearCovector k c (shearCovector k c a) = a := by
  funext i
  rcases eq_or_ne i k with rfl | h
  · have h1 : ∑ j ∈ Finset.univ.erase i, shearCovector i c a j * c j =
        ∑ j ∈ Finset.univ.erase i, a j * c j :=
      Finset.sum_congr rfl fun j hj => by
        rw [shearCovector, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    conv_lhs => rw [shearCovector, Function.update_self, h1]
    rw [shearCovector, Function.update_self]
    ring
  · rw [shearCovector, Function.update_of_ne h, shearCovector, Function.update_of_ne h]

/-- The shear of covectors commutes with multiples. -/
theorem shearCovector_zsmul (k : ι) (c : ι → ℕ) (b : ℤ) (a : ι → ℤ) :
    shearCovector k c (b • a) = b • shearCovector k c a := by
  funext i
  rcases eq_or_ne i k with rfl | h
  · simp [shearCovector, Finset.mul_sum, mul_assoc, mul_sub]
  · simp [shearCovector, Function.update_of_ne h]

/-- The shear of a generic point is generic on the sheared covector. -/
theorem IsGenericOn.shear {n : ι → ℤ} {y : ι → ℝ} (h : IsGenericOn n y) (k : ι) (c : ι → ℕ) :
    IsGenericOn (shearCovector k c n) (shearPoint k c y) := by
  refine ⟨by rw [intPairing_shearCovector, h.1], fun a ha => ?_⟩
  rw [← shearCovector_shearCovector k c a, intPairing_shearCovector] at ha
  obtain ⟨p, q, hp, hpq⟩ := h.2 _ ha
  refine ⟨p, q, hp, ?_⟩
  have := congrArg (shearCovector k c) hpq
  rwa [shearCovector_zsmul, shearCovector_shearCovector, shearCovector_zsmul] at this

/-- The shear of a point on no rational hyperplane lies on none. -/
theorem IsGenericOn.shear_zero {y : ι → ℝ} (h : IsGenericOn 0 y) (k : ι) (c : ι → ℕ) :
    IsGenericOn 0 (shearPoint k c y) := by
  simpa [shearCovector] using h.shear k c

/-- The shear of a generic path is generic. -/
theorem IsGenericPath.shear {γ : ℝ → ι → ℝ} (h : IsGenericPath γ) (k : ι) (c : ι → ℕ) :
    IsGenericPath fun t => shearPoint k c (γ t) := by
  set L : (ι → ℝ) →L[ℝ] ι → ℝ := LinearMap.toContinuousLinearMap (shearMap k c)
  have hd : ∀ t, deriv (fun s => shearPoint k c (γ s)) t = shearPoint k c (deriv γ t) := fun t =>
    (L.hasFDerivAt.comp_hasDerivAt t ((h.1.differentiable (by simp)) t).hasDerivAt).deriv
  refine ⟨L.contDiff.comp h.1, fun t ht h0 => h.2.1 t ht ?_, h.2.2.1.shear_zero k c,
    h.2.2.2.1.shear_zero k c, fun t ht a ha hat => ?_⟩
  · rw [hd] at h0
    rw [← shearPoint_shearPoint k c (deriv γ t), h0]
    exact map_zero (shearMap k c)
  · rw [← shearCovector_shearCovector k c a, intPairing_shearCovector] at hat
    have ha' : shearCovector k c a ≠ 0 := fun e => ha (by
      rw [← shearCovector_shearCovector k c a, e]
      simp [shearCovector])
    obtain ⟨hg, hne⟩ := h.2.2.2.2 t ht _ ha' hat
    refine ⟨by simpa using hg.shear k c, ?_⟩
    rwa [hd, ← shearCovector_shearCovector k c a, intPairing_shearCovector]

/-! ### Degrees -/

/-- The largest coordinate at `k` of a degree that stays non-negative. -/
def shearBound (c : ι → ℕ) (n : ex →₀ ℕ) : ℕ :=
  ∑ i : ex, c i * n i

/-- The degree with the coordinate at `k` reflected in `∑ i, c i * n i + s`. -/
def shearDegree (k : ex) (c : ι → ℕ) (s : ℕ) (n : ex →₀ ℕ) : ex →₀ ℕ :=
  n.update k (shearBound c n + s - n k)

omit [Fintype ι] in
/-- The reflected coordinate. -/
@[simp] theorem shearDegree_self (k : ex) (c : ι → ℕ) (s : ℕ) (n : ex →₀ ℕ) :
    shearDegree k c s n k = shearBound c n + s - n k := by
  simp [shearDegree]

omit [Fintype ι] in
/-- The other coordinates stay. -/
theorem shearDegree_of_ne {k i : ex} (h : i ≠ k) (c : ι → ℕ) (s : ℕ) (n : ex →₀ ℕ) :
    shearDegree k c s n i = n i := by
  simp [shearDegree, Function.update_of_ne h]

omit [Fintype ι] [DecidableEq ι] in
/-- The bound is additive. -/
theorem shearBound_add (c : ι → ℕ) (n n' : ex →₀ ℕ) :
    shearBound c (n + n') = shearBound c n + shearBound c n' := by
  simp [shearBound, Finset.sum_add_distrib, mul_add]

omit [Fintype ι] [DecidableEq ι] in
/-- The bound is homogeneous. -/
theorem shearBound_nsmul (c : ι → ℕ) (j : ℕ) (n : ex →₀ ℕ) :
    shearBound c (j • n) = j * shearBound c n := by
  simp only [shearBound, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype ι] in
/-- The bound does not see the coordinate at `k`. -/
theorem shearBound_update {k : ex} {c : ι → ℕ} (hck : c k = 0) (n : ex →₀ ℕ) (a : ℕ) :
    shearBound c (n.update k a) = shearBound c n := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eq_or_ne i k with rfl | h
  · simp [hck]
  · simp [Function.update_of_ne h]

omit [Fintype ι] in
/-- The reflected degree is below the bound. -/
theorem shearDegree_le {k : ex} {c : ι → ℕ} (hck : c k = 0) (s : ℕ) (n : ex →₀ ℕ) :
    shearDegree k c s n k ≤ shearBound c (shearDegree k c s n) + s := by
  rw [shearDegree_self, shearDegree, shearBound_update hck]
  exact Nat.sub_le _ _

omit [Fintype ι] in
/-- The reflection is an involution below the bound. -/
theorem shearDegree_shearDegree {k : ex} {c : ι → ℕ} (hck : c k = 0) {s : ℕ} {n : ex →₀ ℕ}
    (h : n k ≤ shearBound c n + s) : shearDegree k c s (shearDegree k c s n) = n := by
  ext i
  rcases eq_or_ne i k with rfl | hi
  · rw [shearDegree_self, shearDegree_self, shearDegree, shearBound_update hck]
    omega
  · rw [shearDegree_of_ne hi, shearDegree_of_ne hi]

omit [Fintype ι] in
/-- The reflections add below the bounds. -/
theorem shearDegree_add {k : ex} (c : ι → ℕ) {s : ℕ} {a b : ex →₀ ℕ}
    (ha : a k ≤ shearBound c a + s) (hb : b k ≤ shearBound c b) :
    shearDegree k c s (a + b) = shearDegree k c s a + shearDegree k c 0 b := by
  ext i
  rcases eq_or_ne i k with rfl | hi
  · simp only [shearDegree_self, Finsupp.add_apply, shearBound_add, add_zero]
    omega
  · simp [shearDegree_of_ne hi]

omit [Fintype ι] in
/-- The reflection commutes with multiples below the bound. -/
theorem shearDegree_nsmul {k : ex} (c : ι → ℕ) (j : ℕ) (n : ex →₀ ℕ) :
    shearDegree k c 0 (j • n) = j • shearDegree k c 0 n := by
  ext i
  rcases eq_or_ne i k with rfl | hi
  · simp [shearBound_nsmul, Nat.mul_sub_left_distrib]
  · simp [shearDegree_of_ne hi]

omit [Fintype ι] in
/-- The reflection keeps primitive degrees below the bound primitive. -/
theorem gcd_shearDegree {k : ex} {c : ι → ℕ} (hck : c k = 0) {n : ex →₀ ℕ}
    (h : n k ≤ shearBound c n) (hn : Finset.univ.gcd n = 1) :
    Finset.univ.gcd (shearDegree k c 0 n) = 1 := by
  refine Nat.dvd_one.1 (hn ▸ ?_)
  set g := Finset.univ.gcd (shearDegree k c 0 n)
  have hdvd : ∀ i, g ∣ shearDegree k c 0 n i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  refine Finset.dvd_gcd fun i _ => ?_
  rw [← shearDegree_shearDegree (s := 0) (n := n) hck (by simpa using h)]
  rcases eq_or_ne i k with rfl | hi
  · rw [shearDegree_self, add_zero]
    refine Nat.dvd_sub (Finset.dvd_sum fun j _ => (hdvd j).mul_left _) (hdvd _)
  · rw [shearDegree_of_ne hi]
    exact hdvd i

/-- Below the bound the covector of the reflected degree is the sheared covector. -/
theorem wallNormal_shearDegree {k : ex} {c : ι → ℕ} (hck : c k = 0) {n : ex →₀ ℕ}
    (h : n k ≤ shearBound c n) :
    wallNormal (ι := ι) (shearDegree k c 0 n) = shearCovector (k : ι) c (wallNormal n) := by
  funext i
  rcases eq_or_ne i (k : ι) with rfl | hi
  · rw [shearCovector, Function.update_self, wallNormal_coe, wallNormal_coe, shearDegree_self,
      add_zero, Nat.cast_sub h]
    congr 1
    have h1 : ∑ i ∈ Finset.univ.erase (k : ι), wallNormal n i * (c i : ℤ) =
        (fun i => (c i : ℤ)) ⬝ᵥ wallNormal n := by
      rw [dotProduct, Finset.sum_erase _ (by simp [hck])]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, dotProduct_wallNormal_eq, shearBound, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => Nat.cast_mul _ _
  · rw [shearCovector, Function.update_of_ne hi]
    by_cases hie : i ∈ ex
    · lift i to ex using hie
      rw [wallNormal_coe, wallNormal_coe, shearDegree_of_ne fun e => hi (congrArg Subtype.val e)]
    · rw [wallNormal_of_notMem _ hie, wallNormal_of_notMem _ hie]

/-! ### The matrix -/

/-- The matrix of the form in the sheared basis. -/
def shearMatrix (B : Matrix ι ex ℤ) (k : ex) (c : ι → ℕ) : Matrix ι ex ℤ :=
  Matrix.of fun i j =>
    if i = k ∨ j = k then -B i j else B i j + B i k * c j + c i * B k j

variable {B : Matrix ι ex ℤ}

omit [Fintype ι] in
/-- Shearing twice gives the matrix back. -/
theorem shearMatrix_shearMatrix (k : ex) (c : ι → ℕ) :
    shearMatrix (shearMatrix B k c) k c = B := by
  ext i j
  by_cases h : i = k ∨ j = k
  · simp [shearMatrix, h]
  · simp [shearMatrix, h]
    ring

omit [Fintype ι] in
/-- The sheared matrix is skew-symmetric on the exchangeable indices. -/
theorem shearMatrix_skew (hB : ∀ i j : ex, B i j = -B j i) (k : ex) (c : ι → ℕ) (i j : ex) :
    shearMatrix B k c i j = -shearMatrix B k c j i := by
  by_cases h : (i : ι) = k ∨ j = k
  · have h' : (j : ι) = k ∨ i = k := h.symm.imp (congrArg Subtype.val) Subtype.ext
    simp only [shearMatrix, Matrix.of_apply, if_pos h, if_pos h', hB i j]
  · have h' : ¬((j : ι) = k ∨ i = k) := fun h' =>
      h (h'.symm.imp (congrArg Subtype.val) Subtype.ext)
    simp only [shearMatrix, Matrix.of_apply, if_neg h, if_neg h', hB i j, hB i k, hB k j]
    ring

omit [Fintype ι] in
/-- The values of the sheared matrix. -/
theorem shearMatrix_mulVec (hB : ∀ i j : ex, B i j = -B j i) {k : ex} {c : ι → ℕ}
    (hck : c k = 0) (v : ex → ℤ) (i : ι) :
    (shearMatrix B k c *ᵥ v) i = if i = k then -(B *ᵥ v) k else
      (B *ᵥ v) i + B i k * ((∑ j : ex, (c j : ℤ) * v j) - 2 * v k) + c i * (B *ᵥ v) k := by
  have hkk : B k k = 0 := by have := hB k k; omega
  simp only [Matrix.mulVec, dotProduct]
  split_ifs with hi
  · subst hi
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp [shearMatrix]
  · have h1 : ∀ j : ex, shearMatrix B k c i j * v j = B i j * v j +
        B i k * ((c j : ℤ) * v j) + c i * (B k j * v j) +
          if j = k then -2 * (B i k * v k) else 0 := by
      intro j
      rcases eq_or_ne j k with rfl | hj
      · simp [shearMatrix, hck, hkk]
        ring
      · simp [shearMatrix, hi, hj]
        ring
    rw [Finset.sum_congr rfl fun j _ => h1 j]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    ring

omit [Fintype ι] in
/-- The shear carries `p*(n)` to `p*` of the reflected degree and `s` columns at `k`. -/
theorem shearPoint_wallExponent (hB : ∀ i j : ex, B i j = -B j i) {k : ex} {c : ι → ℕ}
    (hck : c k = 0) {s : ℕ} {n : ex →₀ ℕ} (h : n k ≤ shearBound c n + s) :
    shearPoint (k : ι) c (wallExponent B n) =
      wallExponent (shearMatrix B k c) (shearDegree k c s n) + fun i => (s : ℤ) * B i k := by
  have hkk : B k k = 0 := by have := hB k k; omega
  set C : ℤ := ∑ j : ex, (c j : ℤ) * n j with hC
  set v : ex → ℤ := Nat.cast ∘ n with hv
  set v' : ex → ℤ := Nat.cast ∘ shearDegree k c s n with hv'
  have hv'eq : ∀ j, v' j = v j + if j = k then C + s - 2 * v k else 0 := by
    intro j
    rcases eq_or_ne j k with rfl | hj
    · simp only [hv', hv, Function.comp_apply, shearDegree_self, if_true]
      rw [Nat.cast_sub h]
      simp only [hC, shearBound, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
      ring
    · simp [hv', hv, shearDegree_of_ne hj, hj]
  have hrow : ∀ i, (B *ᵥ v') i = (B *ᵥ v) i + B i k * (C + s - 2 * v k) := fun i => by
    simp only [Matrix.mulVec, dotProduct, hv'eq, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hsum : ∑ j : ex, (c j : ℤ) * v' j = C := by
    simp only [hv'eq, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hck, Nat.cast_zero, zero_mul, add_zero]
    rfl
  funext i
  rw [Pi.add_apply, show wallExponent (shearMatrix B k c) (shearDegree k c s n) i =
    (shearMatrix B k c *ᵥ v') i from rfl, shearMatrix_mulVec hB hck, hrow, hrow, hsum, hkk,
    zero_mul, add_zero, show wallExponent B n = B *ᵥ v from rfl,
    show v' k = C + s - v k by rw [hv'eq, if_pos rfl]; ring]
  split_ifs with hi
  · subst hi
    rw [shearPoint_self, hkk, mul_zero, add_zero]
  · rw [shearPoint_of_ne hi]
    ring

omit [Fintype ι] in
/-- The shear carries `m + p*(n)` to the translate of `p*` of the reflected degree. -/
theorem shearPoint_add_wallExponent (hB : ∀ i j : ex, B i j = -B j i) {k : ex} {c : ι → ℕ}
    (hck : c k = 0) {s : ℕ} {m m' : ι → ℤ}
    (hm : m' = shearPoint (k : ι) c m + fun i => (s : ℤ) * B i k) {n : ex →₀ ℕ}
    (h : n k ≤ shearBound c n + s) :
    shearPoint (k : ι) c (m + wallExponent B n) =
      m' + wallExponent (shearMatrix B k c) (shearDegree k c s n) := by
  rw [shearPoint_add, shearPoint_wallExponent hB hck h, hm]
  abel

omit [Fintype ι] in
/-- The sheared matrix is injective when the matrix is. -/
theorem injective_mulVec_shearMatrix (hB : ∀ i j : ex, B i j = -B j i) {k : ex} {c : ι → ℕ}
    (hck : c k = 0) (hinj : Function.Injective B.mulVec) :
    Function.Injective (shearMatrix B k c).mulVec := by
  have hkk : B k k = 0 := by have := hB k k; omega
  set T : (ex → ℤ) → ex → ℤ := fun v =>
    Function.update v k ((∑ j : ex, (c j : ℤ) * v j) - v k) with hT
  have hTv : ∀ v j, T v j = v j +
      if j = k then (∑ j : ex, (c j : ℤ) * v j) - 2 * v k else 0 := by
    intro v j
    rcases eq_or_ne j k with rfl | hj
    · simp [hT]
      ring
    · simp [hT, hj]
  have hsum : ∀ v, ∑ j : ex, (c j : ℤ) * T v j = ∑ j : ex, (c j : ℤ) * v j := fun v => by
    simp only [hTv, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hck, Nat.cast_zero, zero_mul, add_zero]
  have hTT : ∀ v, T (T v) = v := fun v => by
    funext j
    rw [hTv, hsum, hTv v j, hTv v k, if_pos rfl]
    split_ifs with hj
    · subst hj
      ring
    · ring
  have key : ∀ v, shearMatrix B k c *ᵥ v = shearPoint (k : ι) c (B *ᵥ T v) := by
    intro v
    have hrow : ∀ i, (B *ᵥ T v) i =
        (B *ᵥ v) i + B i k * ((∑ j : ex, (c j : ℤ) * v j) - 2 * v k) := fun i => by
      simp only [Matrix.mulVec, dotProduct, hTv, mul_add, mul_ite, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    funext i
    rw [shearMatrix_mulVec hB hck]
    split_ifs with hi
    · subst hi
      rw [shearPoint_self, hrow, hkk, zero_mul, add_zero]
    · rw [shearPoint_of_ne hi, hrow, hrow, hkk, zero_mul, add_zero]
  intro v w h
  rw [key, key] at h
  have h' := congrArg (shearPoint (k : ι) c) h
  rw [shearPoint_shearPoint, shearPoint_shearPoint] at h'
  rw [← hTT v, hinj h', hTT w]

/-! ### The shifts of a mutation -/

/-- The positive part of `e` times the exchange numbers at `k`, for the multipliers `d`. -/
def mutationShift (B : Matrix ι ex ℤ) (d : ι → ℕ+) (k : ex) (e : ℤ) (i : ι) : ℕ :=
  (e * ((d k : ℕ) * B i k / multiplierLcm d)).toNat

omit [DecidableEq ι] in
/-- There is no shift at the index itself. -/
theorem mutationShift_self (hB : ∀ i j : ex, B i j = -B j i) (d : ι → ℕ+) (k : ex) (e : ℤ) :
    mutationShift B d k e k = 0 := by
  have hkk : B k k = 0 := by have := hB k k; omega
  simp [mutationShift, hkk]

omit [DecidableEq ι] in
/-- The shifts of the two signs differ by the exchange number. -/
theorem mutationShift_sub (d : ι → ℕ+) (k : ex) (e : ℤ) (i : ι) :
    (mutationShift B d k e i : ℤ) - mutationShift B d k (-e) i =
      e * ((d k : ℕ) * B i k / multiplierLcm d) := by
  rw [mutationShift, mutationShift, neg_mul]
  omega

/-- The sheared matrix has the shifts of the opposite sign. -/
theorem mutationShift_shearMatrix {d : ι → ℕ+} (hd : HasMultipliers B d) (k : ex) (c : ι → ℕ) (e : ℤ) :
    mutationShift (shearMatrix B k c) d k (-e) = mutationShift B d k e := by
  funext i
  rw [mutationShift, mutationShift, show shearMatrix B k c i k = -B i k by simp [shearMatrix],
    mul_neg, Int.neg_ediv_of_dvd (hd i k).2, neg_mul_neg]

/-- The sheared matrices of the two signs agree. -/
theorem shearMatrix_mutationShift_neg (hB : ∀ i j : ex, B i j = -B j i) {d : ι → ℕ+}
    (hd : HasMultipliers B d) (k : ex) (e : ℤ) :
    shearMatrix B k (mutationShift B d k (-e)) = shearMatrix B k (mutationShift B d k e) := by
  ext i j
  by_cases h : i = k ∨ j = k
  · simp [shearMatrix, h]
  · simp only [shearMatrix, Matrix.of_apply, if_neg h]
    have h1 := mutationShift_sub (B := B) d k e i
    have h2 := mutationShift_sub (B := B) d k e j
    obtain ⟨a, ha⟩ := (hd i k).2
    obtain ⟨b, hb⟩ := (hd j k).2
    have hD : (multiplierLcm d : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (multiplierLcm_ne_zero d)
    rw [ha, Int.mul_ediv_cancel_left _ hD] at h1
    rw [hb, Int.mul_ediv_cancel_left _ hD] at h2
    have hkj : B k j = -B j k := hB k j
    refine mul_left_cancel₀ hD ?_
    linear_combination (-(B k j) * (multiplierLcm d : ℤ)) * h1
      + (-(B i k) * (multiplierLcm d : ℤ)) * h2 + (e * B k j) * ha + (e * B i k) * hb
      - (e * B i k * (d k : ℕ)) * hkj

/-- The sheared matrix has the multipliers. -/
theorem hasMultipliers_shearMatrix (hB : ∀ i j : ex, B i j = -B j i) {d : ι → ℕ+}
    (hd : HasMultipliers B d) (k : ex) (e : ℤ) :
    HasMultipliers (shearMatrix B k (mutationShift B d k e)) d := by
  intro i j
  by_cases h : i = k ∨ j = k
  · simp only [shearMatrix, Matrix.of_apply, if_pos h, mul_neg, dvd_neg]
    exact hd i j
  simp only [shearMatrix, Matrix.of_apply, if_neg h, mul_add]
  have hD : (multiplierLcm d : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (multiplierLcm_ne_zero d)
  have hshift : ∀ l : ι, ∃ a : ℤ, ((mutationShift B d k e l : ℕ) : ℤ) * multiplierLcm d =
      a * ((d k : ℕ) * B l k) := by
    intro l
    obtain ⟨a, ha⟩ := (hd l k).2
    rw [mutationShift, ha, Int.mul_ediv_cancel_left _ hD]
    rcases le_total 0 (e * a) with h0 | h0
    · exact ⟨e, by rw [Int.toNat_of_nonneg h0]; ring⟩
    · exact ⟨0, by rw [Int.toNat_eq_zero.2 h0]; ring⟩
  obtain ⟨a, ha⟩ := hshift i
  obtain ⟨b, hb⟩ := hshift j
  have hkj : B k j = -B j k := hB k j
  refine ⟨dvd_add (dvd_add (hd i j).1 ?_) ?_, dvd_add (dvd_add (hd i j).2 ?_) ?_⟩
  · exact ((hd i k).1.mul_right _).trans (by rw [mul_assoc])
  · obtain ⟨u, hu⟩ := (hd i k).1
    obtain ⟨v, hv⟩ := (hd k j).1
    refine ⟨a * u * v, mul_right_cancel₀ hD ?_⟩
    linear_combination ((d i : ℕ) * B k j) * ha + (a * ((d k : ℕ) * B k j)) * hu +
      (a * ((multiplierLcm d : ℤ) * u)) * hv
  · obtain ⟨u, hu⟩ := (hd j k).1
    obtain ⟨v, hv⟩ := (hd i k).2
    refine ⟨b * u * v, mul_right_cancel₀ hD ?_⟩
    linear_combination ((d j : ℕ) * B i k) * hb + (b * ((d k : ℕ) * B i k)) * hu +
      (b * ((multiplierLcm d : ℤ) * u)) * hv
  · have h := (hd k j).2.mul_left (mutationShift B d k e i : ℤ)
    rwa [mul_left_comm] at h

omit [DecidableEq ι] [Fintype ι] in
/-- The multiplier of a unit vector is that of its index. -/
theorem normalMultiplier_single (d : ι → ℕ+) (k : ex) :
    normalMultiplier d (Finsupp.single k 1 : ex →₀ ℕ) = (d k : ℕ) := by
  classical
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun j _ => ?_) ?_
  · rcases eq_or_ne j k with rfl | h
    · simp
    · simp [Finsupp.single_eq_of_ne h, Nat.div_self (d j).pos]
  · simpa using dvd_normalMultiplier_mul d (Finsupp.single k 1 : ex →₀ ℕ) k

omit [DecidableEq ι] in
/-- The bounds of the two signs differ by the height of `p*(n)`. -/
theorem shearBound_mutationShift_sub (hB : ∀ i j : ex, B i j = -B j i) {d : ι → ℕ+}
    (hd : HasMultipliers B d) (k : ex) (e : ℤ) (n : ex →₀ ℕ) :
    (multiplierLcm d : ℤ) * ((shearBound (mutationShift B d k (-e)) n : ℤ) -
      shearBound (mutationShift B d k e) n) = e * ((d k : ℕ) * wallExponent B n k) := by
  simp only [shearBound, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_sub_distrib, ← sub_mul,
    wallExponent, Matrix.mulVec, dotProduct, Function.comp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := mutationShift_sub (B := B) d k e (i : ι)
  obtain ⟨a, ha⟩ := (hd i k).2
  rw [ha, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 (multiplierLcm_ne_zero d))] at h
  rw [hB k i]
  linear_combination (-(multiplierLcm d : ℤ) * n i) * h + (e * (n i : ℤ)) * ha

end Cluster
