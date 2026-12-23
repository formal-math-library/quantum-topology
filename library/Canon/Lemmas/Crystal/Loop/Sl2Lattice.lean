/-
Strings, lattices and contravariant forms in integrable modules of quantum `sl₂`.
-/
import Canon.Lemmas.Crystal.StringLattice
import Canon.Lemmas.Crystal.KashiwaraModule
import Canon.Lemmas.Crystal.Loop.Lattice

/-!
# Strings and lattices in modules of quantum `sl₂`

Tools on the decomposition into strings of an integrable module of quantum `sl₂`
(`Crystal.IsSl2`), for the proof of Kashiwara's theorem on crystal bases.

* Iterated shifts: `ẽ ^ j (F^(n) u) = F^(n-j) u` and `f̃ ^ j (F^(n) u) = F^(n+j) u`.
* `Crystal.component_mem_of_stable`: subgroups that are stable under `ẽ` and `f̃` along a string
  of weights contain the string components of their elements.
* `Crystal.IsSl2.torus_component`: the string components of a weight vector are weight vectors.
* `Crystal.IsSl2.form_dividedPower`: a contravariant form along a string,
  `(F^(k) x, F^(k) y) = v ^ (k (m - k)) [m choose k] (x, y)`; different places of strings are
  orthogonal (`Crystal.IsSl2.form_dividedPower_of_ne`).
* `Crystal.evalZero_stringNorm`: over `ℚ(q)` with `v = q ^ d`, the factor
  `v ^ (k (m - k)) [m choose k]` lies in `1 + q A₀`.
* `Crystal.IsSl2.form_lowerTilde_sub_form_raiseTilde_mem`: `(f̃ x, y) ≡ (x, ẽ y)` modulo `q A₀`.
-/

namespace Crystal

open QuantumGroup
open scoped DirectSum

/-- The factor `v ^ (k (m - k)) [m choose k]_v` by which a contravariant form is multiplied
between the head of a string of weight `m` and the place `k` of the string; it is the Gaussian
binomial coefficient in `v ^ 2`. -/
def stringNorm {R : Type*} [CommRing R] (v : Rˣ) (m k : ℕ) : R :=
  ((v ^ ((k : ℤ) * ((m : ℤ) - k)) : Rˣ) : R) * qBinomial v m k

section Generic

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
variable (v : kˣ) (H : ℕ → Submodule k V) (f : Module.End k V)

/-- Iterating the shift by `-1`: `ẽ ^ j (f^(n) u) = f^(n-j) u` for `u` in `H n`, when the family
`H` is decreasing. -/
theorem stringShift_neg_one_pow_apply (hbij : Function.Bijective (stringSum v H f 0))
    (hH : Antitone H) (j n : ℕ) {u : V} (hu : u ∈ H n) :
    (stringShift v H f (-1) ^ j) (dividedPowerInt v f n u) =
      dividedPowerInt v f ((n : ℤ) - j) u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    rcases Nat.lt_or_ge n j with h | h
    · rw [dividedPowerInt_of_neg v f (by omega : (n : ℤ) - j < 0),
        dividedPowerInt_of_neg v f (by push_cast; omega : (n : ℤ) - (j + 1 : ℕ) < 0)]
      simp
    · have e : (n : ℤ) - j = ((n - j : ℕ) : ℤ) := by omega
      rw [e, stringShift_apply v H f hbij (-1) (n - j) (hH (Nat.sub_le n j) hu)]
      rw [show ((n - j : ℕ) : ℤ) + -1 = (n : ℤ) - (j + 1 : ℕ) by
        rw [Nat.cast_sub h]; push_cast; ring]

/-- Iterating the shift by `1`: `f̃ ^ j (f^(n) u) = f^(n+j) u` for `u` in `H (n + j)`, when the
family `H` is decreasing. -/
theorem stringShift_one_pow_apply (hbij : Function.Bijective (stringSum v H f 0))
    (hH : Antitone H) (j n : ℕ) {u : V} (hu : u ∈ H (n + j)) :
    (stringShift v H f 1 ^ j) (dividedPowerInt v f n u) =
      dividedPowerInt v f ((n : ℤ) + j) u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih (hH (by omega) hu)]
    have e : (n : ℤ) + j = ((n + j : ℕ) : ℤ) := by push_cast; ring
    rw [e, stringShift_apply v H f hbij 1 (n + j) (hH (by omega) hu)]
    rw [show ((n + j : ℕ) : ℤ) + 1 = (n : ℤ) + (j + 1 : ℕ) by push_cast; ring]

/-- Let `L 0, L 1, …` be additive subgroups such that the shift by `-1` maps `L j` into
`L (j + 1)` for `j ≥ a` and the shift by `1` maps `L (j + 1)` into `L j` (in a weight module:
`L j` is the part of a lattice of weight `μ + j α`).  If `x = ∑ n, f^(n) u_n` is a string sum
and `ẽ ^ a x` lies in `L a`, then for every `n ≥ a` the head `u_n` lies in `L n` and
`f^(n-j) u_n` lies in `L j` for `j ≤ n`. -/
theorem component_mem_of_stable (hbij : Function.Bijective (stringSum v H f 0))
    (hH : Antitone H) (L : ℕ → AddSubgroup V) (a : ℕ)
    (he : ∀ j, a ≤ j → ∀ x ∈ L j, stringShift v H f (-1) x ∈ L (j + 1))
    (hf : ∀ j, ∀ x ∈ L (j + 1), stringShift v H f 1 x ∈ L j)
    (l : ⨁ n, H n) (hl : (stringShift v H f (-1) ^ a) (stringSum v H f 0 l) ∈ L a)
    {n j : ℕ} (han : a ≤ n) (hjn : j ≤ n) :
    dividedPowerInt v f ((n : ℤ) - j) ((l n : H n) : V) ∈ L j := by
  classical
  have hepow : ∀ (j : ℕ), ∀ x ∈ L a, (stringShift v H f (-1) ^ j) x ∈ L (a + j) := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      rw [pow_succ', Module.End.mul_apply]
      exact he (a + j) (Nat.le_add_right a j) _ (ih x hx)
  have hfpow : ∀ (j m : ℕ), ∀ x ∈ L (m + j), (stringShift v H f 1 ^ j) x ∈ L m := by
    intro j
    induction j with
    | zero => intro m x hx; simpa using hx
    | succ j ih =>
      intro m x hx
      rw [pow_succ, Module.End.mul_apply]
      exact ih m _ (hf _ _ hx)
  have key : ∀ (N : ℕ) (l : ⨁ n, H n), (∀ j, N ≤ j → l j = 0) →
      (stringShift v H f (-1) ^ a) (stringSum v H f 0 l) ∈ L a →
      ∀ n j, a ≤ n → j ≤ n → dividedPowerInt v f ((n : ℤ) - j) ((l n : H n) : V) ∈ L j := by
    intro N
    induction N with
    | zero =>
      intro l hl0 _ n j _ _
      rw [hl0 n (Nat.zero_le n)]
      simp [(L _).zero_mem]
    | succ N ih =>
      intro l hl0 hl
      rcases Nat.lt_or_ge N a with hNa | hNa
      · intro n j han _
        rw [hl0 n (by omega)]
        simp [(L _).zero_mem]
      -- the top component
      have e := stringSum_eq_sum_range v H f 0 l (N + 1) hl0
      have htop : (stringShift v H f (-1) ^ N) (stringSum v H f 0 l) = ((l N : H N) : V) := by
        rw [e, map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, add_zero,
          stringShift_neg_one_pow_apply v H f hbij hH N N (l N).2, sub_self, dividedPowerInt_zero,
          Module.End.one_apply]
        intro j hj
        rw [add_zero, stringShift_neg_one_pow_apply v H f hbij hH N j (l j).2,
          dividedPowerInt_of_neg v f (by have := Finset.mem_range.mp hj; omega)]
        simp
      have h1 : ((l N : H N) : V) ∈ L N := by
        have h := hepow (N - a) _ hl
        rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hNa, htop,
          Nat.add_sub_cancel' hNa] at h
        exact h
      have h2 : ∀ j, j ≤ N → dividedPowerInt v f ((N : ℤ) - j) ((l N : H N) : V) ∈ L j := by
        intro j hj
        have h3 := hfpow (N - j) j _ (by rw [Nat.add_sub_cancel' hj]; exact h1)
        have h4 := stringShift_one_pow_apply v H f hbij hH (N - j) 0 (u := ((l N : H N) : V))
          (hH (by omega) (l N).2)
        rw [Nat.cast_zero, dividedPowerInt_zero, Module.End.one_apply, zero_add] at h4
        rw [h4] at h3
        rwa [Nat.cast_sub hj] at h3
      -- remove the top component
      let l' : ⨁ n, H n := l - DirectSum.of (fun n => H n) N (l N)
      have hl'0 : ∀ j, N ≤ j → l' j = 0 := by
        intro j hj
        rcases Nat.eq_or_lt_of_le hj with rfl | h
        · simp [l']
        · have : (DirectSum.of (fun n => H n) N (l N)) j = 0 :=
            DirectSum.of_eq_of_ne _ _ _ (by omega)
          simp [l', this, hl0 j h]
      have hl' : (stringShift v H f (-1) ^ a) (stringSum v H f 0 l') ∈ L a := by
        simp only [l', map_sub, stringSum_of, add_zero]
        rw [stringShift_neg_one_pow_apply v H f hbij hH a N (l N).2]
        exact (L a).sub_mem hl (h2 a hNa)
      intro n j han hjn
      rcases eq_or_ne n N with rfl | hn
      · exact h2 j hjn
      · have h5 := ih l' hl'0 hl' n j han hjn
        have : (DirectSum.of (fun n => H n) N (l N)) n = 0 :=
          DirectSum.of_eq_of_ne _ _ _ (by omega)
        have e2 : l' n = l n := by simp [l', this]
        rwa [e2] at h5
  refine key (l.support.sup id + 1) l (fun j hj => ?_) hl n j han hjn
  by_contra hcon
  have h1 : j ∈ l.support := DFinsupp.mem_support_iff.mpr hcon
  have h2 : id j ≤ l.support.sup id := Finset.le_sup h1
  simp only [id] at h2
  omega

end Generic

section Sl2

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {v : Kˣ} {E F T : Module.End K V}

/-- The heads of the strings of length at least `n` decrease with `n`. -/
theorem antitone_stringHead (v : Kˣ) (E T : Module.End K V) : Antitone (stringHead v E T) := by
  intro n n' hn
  exact iSup_le fun m => iSup_le fun hm => le_iSup₂_of_le m (hn.trans hm) le_rfl

/-- Lattices along a string of weights contain the string components of their elements.  Let
`L 0, L 1, …` be additive subgroups of a module of quantum `sl₂` such that `ẽ` maps `L j` into
`L (j + 1)` for `j ≥ a` and `f̃` maps `L (j + 1)` into `L j`.  If `x = ∑ n, F^(n) u_n` is the
decomposition into strings of a vector with `ẽ ^ a x` in `L a`, then `F^(n-j) u_n` lies in
`L j` for all `n ≥ a` and `j ≤ n`; in particular `u_n` lies in `L n`. -/
theorem IsSl2.component_mem_of_stable (h : IsSl2 v E F T) (L : ℕ → AddSubgroup V) (a : ℕ)
    (he : ∀ j, a ≤ j → ∀ x ∈ L j, raiseTilde v E F T x ∈ L (j + 1))
    (hf : ∀ j, ∀ x ∈ L (j + 1), lowerTilde v E F T x ∈ L j)
    (l : ⨁ n, stringHead v E T n)
    (hl : (raiseTilde v E F T ^ a) (stringSum v (stringHead v E T) F 0 l) ∈ L a)
    {n j : ℕ} (han : a ≤ n) (hjn : j ≤ n) :
    dividedPowerInt v F ((n : ℤ) - j) ((l n : stringHead v E T n) : V) ∈ L j :=
  Crystal.component_mem_of_stable v _ F h.bijective (antitone_stringHead v E T) L a he hf l hl
    han hjn

/-- The heads of strings are killed by `E`. -/
theorem raise_eq_zero_of_mem_stringHead {n : ℕ} {u : V} (hu : u ∈ stringHead v E T n) :
    E u = 0 := by
  have hle : stringHead v E T n ≤ LinearMap.ker E :=
    iSup_le fun m => iSup_le fun _ => inf_le_left
  exact LinearMap.mem_ker.mp (hle hu)

/-- `T` maps the heads of the strings of length at least `n` to themselves. -/
theorem torus_mem_stringHead {n : ℕ} {u : V}
    (hu : u ∈ stringHead v E T n) : T u ∈ stringHead v E T n := by
  have hle : stringHead v E T n ≤ (stringHead v E T n).comap T := by
    refine iSup_le fun m => iSup_le fun hm => ?_
    rintro x ⟨hx1, hx2⟩
    have hx3 := Module.End.mem_eigenspace_iff.mp hx2
    rw [Submodule.mem_comap, hx3]
    exact Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm ⟨hx1, hx2⟩))
  exact hle hu

/-- In a module of quantum `sl₂`, `T F = v⁻² F T`. -/
theorem IsSl2.torus_lower (h : IsSl2 v E F T) (x : V) :
    T (F x) = ((v ^ (-2 : ℤ) : Kˣ) : K) • F (T x) := by
  have hx : x ∈ ⨆ m : ℤ, Module.End.eigenspace T ((v ^ m : Kˣ) : K) := by
    rw [h.span_weight]
    trivial
  refine Submodule.iSup_induction _
    (motive := fun x => T (F x) = ((v ^ (-2 : ℤ) : Kˣ) : K) • F (T x)) hx ?_ ?_ ?_
  · intro m y hy
    rw [Module.End.mem_eigenspace_iff] at hy
    rw [h.weight_lower m y hy, hy, map_smul, smul_smul, ← Units.val_mul, ← zpow_add]
    congr 3
    ring
  · simp
  · intro a b ha hb
    simp only [map_add, ha, hb, smul_add]

/-- In a module of quantum `sl₂`, `T F^(a) = v^(-2a) F^(a) T`. -/
theorem IsSl2.torus_dividedPower (h : IsSl2 v E F T) (a : ℕ) (x : V) :
    T (dividedPowerInt v F a x) =
      ((v ^ (-2 * (a : ℤ)) : Kˣ) : K) • dividedPowerInt v F a (T x) := by
  have hpow : ∀ (k : ℕ) (y : V),
      T ((F ^ k) y) = ((v ^ (-2 * (k : ℤ)) : Kˣ) : K) • (F ^ k) (T y) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, h.torus_lower, ih, map_smul, smul_smul,
        ← Units.val_mul, ← zpow_add, Module.End.mul_apply]
      congr 3
      push_cast
      ring
  rw [dividedPowerInt_natCast, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hpow,
    smul_comm]

/-- A head of a string of length at least `n` whose weight is less than `n` vanishes. -/
theorem eq_zero_of_mem_stringHead_of_weight_lt (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1) {n : ℕ} {u : V}
    (hu : u ∈ stringHead v E T n) {m : ℤ} (hT : T u = ((v ^ m : Kˣ) : K) • u) (hm : m < n) :
    u = 0 := by
  have hind := Module.End.eigenspaces_iSupIndep T
  have h1 : u ∈ Module.End.eigenspace T ((v ^ m : Kˣ) : K) := Module.End.mem_eigenspace_iff.mpr hT
  have h2 : u ∈ ⨆ (μ : K) (_ : μ ≠ ((v ^ m : Kˣ) : K)), Module.End.eigenspace T μ := by
    have hle : stringHead v E T n ≤
        ⨆ (μ : K) (_ : μ ≠ ((v ^ m : Kˣ) : K)), Module.End.eigenspace T μ := by
      refine iSup_le fun m' => iSup_le fun hm' => ?_
      refine le_trans inf_le_right (le_iSup₂_of_le ((v : K) ^ m') ?_ le_rfl)
      intro heq
      apply hv ((m' : ℤ) - m) (by omega)
      rw [zpow_sub, zpow_natCast, mul_inv_eq_one]
      ext
      rw [Units.val_pow_eq_pow_val]
      exact heq
    exact hle hu
  exact (Submodule.disjoint_def.mp (hind ((v ^ m : Kˣ) : K))) u h1 h2

/-- The string components of a vector of weight `w` are weight vectors: the component at the
place `n` has weight `w + 2 n`. -/
theorem IsSl2.torus_component (h : IsSl2 v E F T) {w : ℤ} (l : ⨁ n, stringHead v E T n)
    (hl : T (stringSum v (stringHead v E T) F 0 l) =
      ((v ^ w : Kˣ) : K) • stringSum v (stringHead v E T) F 0 l) (n : ℕ) :
    T ((l n : stringHead v E T n) : V) =
      ((v ^ (w + 2 * n) : Kˣ) : K) • ((l n : stringHead v E T n) : V) := by
  classical
  let g : ∀ n : ℕ, stringHead v E T n →ₗ[K] stringHead v E T n := fun n =>
    ((v ^ (-(w + 2 * n)) : Kˣ) : K) •
      (T.restrict (p := stringHead v E T n) (q := stringHead v E T n)
        fun u hu => torus_mem_stringHead hu)
  have key : stringSum v (stringHead v E T) F 0 ∘ₗ DirectSum.lmap g =
      (((v ^ (-w) : Kˣ) : K) • T) ∘ₗ stringSum v (stringHead v E T) F 0 := by
    refine DirectSum.linearMap_ext K fun n => LinearMap.ext fun u => ?_
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.lmap_of, stringSum_of,
      add_zero, LinearMap.smul_apply]
    rw [h.torus_dividedPower, smul_smul, ← Units.val_mul, ← zpow_add]
    have e : ((g n u : stringHead v E T n) : V) =
        ((v ^ (-(w + 2 * n)) : Kˣ) : K) • T (u : V) := rfl
    rw [e, map_smul]
    congr 3
    ring
  have h1 : stringSum v (stringHead v E T) F 0 (DirectSum.lmap g l) =
      stringSum v (stringHead v E T) F 0 l := by
    have := congrArg (fun φ => φ l) key
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at this
    rw [this, hl, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_smul]
  have h2 : DirectSum.lmap g l = l := h.bijective.1 h1
  have h3 : g n (l n) = l n := by
    conv_rhs => rw [← h2]
    rfl
  have h4 : ((v ^ (-(w + 2 * n)) : Kˣ) : K) • T ((l n : stringHead v E T n) : V) =
      ((l n : stringHead v E T n) : V) := congrArg (fun u : stringHead v E T n => (u : V)) h3
  have h5 := congrArg (fun u : V => ((v ^ (w + 2 * n) : Kˣ) : K) • u) h4
  simp only [smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
    one_smul] at h5
  exact h5

/-- A contravariant form on a module of quantum `sl₂`: if `(F a, b) = (a, v⁻¹ T E b)` for all
`a`, `b`, then for `y` killed by `E` of weight `m` and every `x`,
`(F ^ k x, F ^ k y) = ∏_{j < k} v ^ (m - 2 j - 1) [j + 1] [m - j] (x, y)`. -/
theorem IsSl2.form_pow_lower (h : IsSl2 v E F T) (B : LinearMap.BilinForm K V)
    (hB : ∀ a b, B (F a) b = B a ((v : K)⁻¹ • T (E b)))
    {m : ℤ} {y : V} (hy : T y = ((v ^ m : Kˣ) : K) • y) (hEy : E y = 0) (x : V) (k : ℕ) :
    B ((F ^ k) x) ((F ^ k) y) =
      (∏ j ∈ Finset.range k,
        ((v ^ (m - 2 * j - 1) : Kˣ) : K) * (qInt v ((j : ℤ) + 1) * qInt v (m - j))) * B x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : (F ^ (k + 1)) x = F ((F ^ k) x) := by rw [pow_succ', Module.End.mul_apply]
    have e3 : (v : K)⁻¹ • T (E ((F ^ (k + 1)) y)) =
        (((v ^ (m - 2 * k - 1) : Kˣ) : K) * (qInt v ((k : ℤ) + 1) * qInt v (m - k))) •
          (F ^ k) y := by
      rw [raise_pow_lower_succ h.weight_lower h.comm hy k, hEy, map_zero, zero_add,
        map_smul, weight_pow_lower h.weight_lower hy k, smul_smul, smul_smul]
      congr 1
      rw [zpow_sub_one, Units.val_mul, Units.val_inv_eq_inv_val]
      ring
    rw [e1, hB, e3, map_smul, smul_eq_mul, ih, Finset.prod_range_succ]
    ring

/-- The scalar by which a contravariant form is multiplied along a string, in closed form. -/
theorem inv_qFactorial_sq_mul_prod (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1) (m k : ℕ) :
    ((qFactorial v k)⁻¹) ^ 2 * ∏ j ∈ Finset.range k,
        ((v ^ ((m : ℤ) - 2 * j - 1) : Kˣ) : K) * (qInt v ((j : ℤ) + 1) * qInt v ((m : ℤ) - j)) =
      stringNorm v m k := by
  unfold stringNorm
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : qInt v ((k : ℤ) + 1) ≠ 0 := qInt_ne_zero_of_not_root hv (by omega)
    have h2 : qFactorial v k ≠ 0 := qFactorial_ne_zero_of_not_root hv k
    have ab := qInt_mul_qBinomial_succ v m k
    have e : ((v ^ (((k + 1 : ℕ) : ℤ) * ((m : ℤ) - (k + 1 : ℕ))) : Kˣ) : K) =
        ((v ^ ((k : ℤ) * ((m : ℤ) - k)) : Kˣ) : K) * ((v ^ ((m : ℤ) - 2 * k - 1) : Kˣ) : K) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      push_cast
      ring
    rw [Finset.prod_range_succ, qFactorial_succ, e]
    have ih' : ∏ j ∈ Finset.range k,
        ((v ^ ((m : ℤ) - 2 * j - 1) : Kˣ) : K) * (qInt v ((j : ℤ) + 1) * qInt v ((m : ℤ) - j)) =
        qFactorial v k ^ 2 * (((v ^ ((k : ℤ) * ((m : ℤ) - k)) : Kˣ) : K) * qBinomial v m k) := by
      rw [← ih]
      field_simp
    rw [ih']
    field_simp
    linear_combination (-1 : K) * ab

/-- A contravariant form along a string: if `(F a, b) = (a, v⁻¹ T E b)` for all `a`, `b`, then
for `y` killed by `E` of weight `m` and every `x`,
`(F^(k) x, F^(k) y) = v ^ (k (m - k)) [m choose k] (x, y)`. -/
theorem IsSl2.form_dividedPower (h : IsSl2 v E F T) (B : LinearMap.BilinForm K V)
    (hB : ∀ a b, B (F a) b = B a ((v : K)⁻¹ • T (E b)))
    {m : ℕ} {y : V} (hy : T y = ((v ^ (m : ℤ) : Kˣ) : K) • y) (hEy : E y = 0) (x : V) (k : ℕ) :
    B (dividedPowerInt v F k x) (dividedPowerInt v F k y) = stringNorm v m k * B x y := by
  simp only [dividedPowerInt_natCast, LinearMap.smul_apply, map_smul, smul_eq_mul]
  rw [h.form_pow_lower B hB hy hEy x k, ← inv_qFactorial_sq_mul_prod h.not_root m k]
  ring

/-- For a contravariant form, `(F ^ k x, F ^ k' y) = 0` when `k' < k` and `y` is a head of
strings. -/
theorem IsSl2.form_pow_lower_of_lt (h : IsSl2 v E F T) (B : LinearMap.BilinForm K V)
    (hB : ∀ a b, B (F a) b = B a ((v : K)⁻¹ • T (E b)))
    {n : ℕ} {y : V} (hy : y ∈ stringHead v E T n) (x : V) {k k' : ℕ}
    (hk : k' < k) : B ((F ^ k) x) ((F ^ k') y) = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = k' + (d + 1) := ⟨k - k' - 1, by omega⟩
  have hle : stringHead v E T n ≤
      LinearMap.ker ((B ((F ^ (k' + (d + 1))) x)).comp (F ^ k')) := by
    refine iSup_le fun m => iSup_le fun _ => ?_
    rintro y ⟨hy1, hy2⟩
    have hEy : E y = 0 := hy1
    have hTy : T y = ((v ^ (m : ℤ) : Kˣ) : K) • y := by
      rw [Module.End.mem_eigenspace_iff.mp hy2, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [LinearMap.mem_ker, LinearMap.comp_apply, pow_add, Module.End.mul_apply,
      h.form_pow_lower B hB hTy hEy _ k', pow_succ', Module.End.mul_apply, hB, hEy, map_zero,
      smul_zero, map_zero, mul_zero]
  exact LinearMap.mem_ker.mp (hle hy)

/-- A contravariant form pairs different places of strings to zero: `(F^(k) x, F^(k') y) = 0`
when `k' < k` and `y` is a head of strings. -/
theorem IsSl2.form_dividedPower_of_lt (h : IsSl2 v E F T) (B : LinearMap.BilinForm K V)
    (hB : ∀ a b, B (F a) b = B a ((v : K)⁻¹ • T (E b)))
    {n : ℕ} {y : V} (hy : y ∈ stringHead v E T n) (x : V) {k k' : ℕ}
    (hk : k' < k) : B (dividedPowerInt v F k x) (dividedPowerInt v F k' y) = 0 := by
  simp only [dividedPowerInt_natCast, LinearMap.smul_apply, map_smul, smul_eq_mul]
  rw [h.form_pow_lower_of_lt B hB hy x hk, mul_zero, mul_zero]

/-- A symmetric contravariant form pairs different places of strings to zero. -/
theorem IsSl2.form_dividedPower_of_ne (h : IsSl2 v E F T) (B : LinearMap.BilinForm K V)
    (hsymm : ∀ a b, B a b = B b a) (hB : ∀ a b, B (F a) b = B a ((v : K)⁻¹ • T (E b)))
    {n n' : ℕ} {x y : V} (hx : x ∈ stringHead v E T n) (hy : y ∈ stringHead v E T n')
    {k k' : ℕ} (hk : k ≠ k') :
    B (dividedPowerInt v F k x) (dividedPowerInt v F k' y) = 0 := by
  rcases Nat.lt_or_gt_of_ne hk with h1 | h1
  · rw [hsymm]
    exact h.form_dividedPower_of_lt B hB hx y h1
  · exact h.form_dividedPower_of_lt B hB hy x h1

/-- The pairing of one string vector `F^(k+1) a` with a string sum, for a symmetric contravariant
form: only the component at the place `k + 1` contributes. -/
theorem IsSl2.form_dividedPower_succ_stringSum (h : IsSl2 v E F T) (B : LinearMap.BilinForm K V)
    (hsymm : ∀ a b, B a b = B b a) (hB : ∀ a b, B (F a) b = B a ((v : K)⁻¹ • T (E b)))
    {k m : ℕ} {a : V} (ha : a ∈ stringHead v E T k)
    (hTa : T a = ((v ^ (m : ℤ) : Kˣ) : K) • a) (l : ⨁ n, stringHead v E T n) :
    B (dividedPowerInt v F ((k : ℤ) + 1) a) (stringSum v (stringHead v E T) F 0 l) =
      stringNorm v m (k + 1) * B a ((l (k + 1) : stringHead v E T (k + 1)) : V) := by
  classical
  rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
  induction l using DirectSum.induction_on with
  | zero => simp
  | of j b =>
    rw [stringSum_of, add_zero]
    rcases eq_or_ne j (k + 1) with rfl | hj
    · rw [DirectSum.of_eq_same, hsymm,
        h.form_dividedPower B hB hTa (raise_eq_zero_of_mem_stringHead ha) (b : V) (k + 1),
        hsymm]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj), ZeroMemClass.coe_zero, map_zero, mul_zero]
      exact h.form_dividedPower_of_ne B hsymm hB ha b.2 (Ne.symm hj)
  | add l₁ l₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, DirectSum.add_apply, Submodule.coe_add, map_add, mul_add]

/-- The pairing of one string vector `F^(k) a` with a string sum shifted by `-1`, for a
symmetric contravariant form: only the component at the place `k + 1` contributes. -/
theorem IsSl2.form_dividedPower_stringSum_neg_one (h : IsSl2 v E F T)
    (B : LinearMap.BilinForm K V)
    (hsymm : ∀ a b, B a b = B b a) (hB : ∀ a b, B (F a) b = B a ((v : K)⁻¹ • T (E b)))
    {k m : ℕ} {a : V} (ha : a ∈ stringHead v E T k)
    (hTa : T a = ((v ^ (m : ℤ) : Kˣ) : K) • a) (l : ⨁ n, stringHead v E T n) :
    B (dividedPowerInt v F (k : ℤ) a) (stringSum v (stringHead v E T) F (-1) l) =
      stringNorm v m k * B a ((l (k + 1) : stringHead v E T (k + 1)) : V) := by
  classical
  induction l using DirectSum.induction_on with
  | zero => simp
  | of j b =>
    rw [stringSum_of]
    rcases eq_or_ne j (k + 1) with rfl | hj
    · rw [DirectSum.of_eq_same, show ((k + 1 : ℕ) : ℤ) + -1 = (k : ℤ) by push_cast; ring, hsymm,
        h.form_dividedPower B hB hTa (raise_eq_zero_of_mem_stringHead ha) (b : V) k, hsymm]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj), ZeroMemClass.coe_zero, map_zero, mul_zero]
      rcases j with _ | j
      · rw [dividedPowerInt_of_neg v F (m := ((0 : ℕ) : ℤ) + -1) (by norm_num),
          LinearMap.zero_apply, map_zero]
      · rw [show ((j + 1 : ℕ) : ℤ) + -1 = (j : ℤ) by push_cast; ring]
        exact h.form_dividedPower_of_ne B hsymm hB ha b.2 (by omega)
  | add l₁ l₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, DirectSum.add_apply, Submodule.coe_add, map_add, mul_add]

/-- For a symmetric contravariant form on a module of quantum `sl₂`, the difference
`(f̃ x, y) - (x, ẽ y)` in terms of the string components `x_k` of a vector `x` of weight
`w + 2` and `y_k` of a vector `y`: it is
`∑ k, (c (m_k, k + 1) - c (m_k, k)) (x_k, y_(k+1))` with `m_k = w + 2 k + 2` and
`c (m, k) = v ^ (k (m - k)) [m choose k]`. -/
theorem IsSl2.form_lowerTilde_sub_form_raiseTilde (h : IsSl2 v E F T)
    (B : LinearMap.BilinForm K V) (hsymm : ∀ a b, B a b = B b a)
    (hB : ∀ a b, B (F a) b = B a ((v : K)⁻¹ • T (E b))) {w : ℤ}
    (lx ly : ⨁ n, stringHead v E T n)
    (hx : T (stringSum v (stringHead v E T) F 0 lx) =
      ((v ^ (w + 2) : Kˣ) : K) • stringSum v (stringHead v E T) F 0 lx)
    (N : ℕ) (hN : ∀ j, N ≤ j → lx j = 0) :
    B (lowerTilde v E F T (stringSum v (stringHead v E T) F 0 lx))
          (stringSum v (stringHead v E T) F 0 ly) -
        B (stringSum v (stringHead v E T) F 0 lx)
          (raiseTilde v E F T (stringSum v (stringHead v E T) F 0 ly)) =
      ∑ k ∈ Finset.range N,
        (stringNorm v (w + 2 * k + 2).toNat (k + 1) - stringNorm v (w + 2 * k + 2).toNat k) *
          B ((lx k : stringHead v E T k) : V) ((ly (k + 1) : stringHead v E T (k + 1)) : V) := by
  have e1 : lowerTilde v E F T (stringSum v (stringHead v E T) F 0 lx) =
      stringSum v (stringHead v E T) F 1 lx :=
    LinearMap.congr_fun (stringShift_comp_stringSum v _ F h.bijective 1) lx
  have e2 : raiseTilde v E F T (stringSum v (stringHead v E T) F 0 ly) =
      stringSum v (stringHead v E T) F (-1) ly :=
    LinearMap.congr_fun (stringShift_comp_stringSum v _ F h.bijective (-1)) ly
  rw [e1, e2, stringSum_eq_sum_range v _ F 1 lx N hN, stringSum_eq_sum_range v _ F 0 lx N hN,
    map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hTk := h.torus_component lx hx k
  rcases lt_or_ge (w + 2 * (k : ℤ) + 2) (k : ℤ) with hlt | hge
  · have h0 : ((lx k : stringHead v E T k) : V) = 0 :=
      eq_zero_of_mem_stringHead_of_weight_lt h.not_root (lx k).2 hTk (by omega)
    rw [h0]
    simp
  · have hnat : ((w + 2 * (k : ℤ) + 2).toNat : ℤ) = w + 2 + 2 * (k : ℤ) := by omega
    rw [← hnat] at hTk
    rw [add_zero, h.form_dividedPower_succ_stringSum B hsymm hB (lx k).2 hTk ly,
      h.form_dividedPower_stringSum_neg_one B hsymm hB (lx k).2 hTk ly, sub_mul]

end Sl2

section Norm

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- For `k ≤ m` the factor is `v ^ (k (m - k)) [m choose k]_v` with a natural exponent. -/
theorem stringNorm_eq_pow_mul {m k : ℕ} (hk : k ≤ m) :
    stringNorm v m k = (v : R) ^ (k * (m - k)) * qBinomial v m k := by
  unfold stringNorm
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]
  congr 3
  push_cast [Nat.cast_sub hk]
  ring

/-- The factor at the head of a string is `1`. -/
theorem stringNorm_zero_right (m : ℕ) : stringNorm v m 0 = 1 := by
  simp [stringNorm]

end Norm

/-- For `v` in `q A₀`, for instance `v = q ^ d` with `d ≥ 1`, and `k ≤ m`, the factor
`v ^ (k (m - k)) [m choose k]_v` lies in `1 + q A₀`. -/
theorem evalZero_stringNorm {v : (RatFunc ℚ)ˣ} (hv : (v : RatFunc ℚ) ∈ regularAtZero)
    (hv0 : evalZero (v : RatFunc ℚ) = 0) {m k : ℕ} (hk : k ≤ m) :
    evalZero (stringNorm v m k) = 1 := by
  rw [stringNorm_eq_pow_mul v hk]
  exact evalZero_pow_mul_qBinomial hv hv0 hk

section Adjoint

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- Kashiwara's operators are adjoint modulo `q` for a symmetric contravariant form: over `ℚ(q)`
with `v` in `q A₀` (for instance `v = q ^ d`, `d ≥ 1`), let `x` be a vector of weight `w + 2`
and `y` a vector of weight `w`, with
string components `x_k` and `y_k`.  If all the values `(x_k, y_(k+1))` are regular at `q = 0`,
then `(f̃ x, y) - (x, ẽ y)` lies in `q A₀`. -/
theorem IsSl2.form_lowerTilde_sub_form_raiseTilde_mem {v : (RatFunc ℚ)ˣ}
    (hv : (v : RatFunc ℚ) ∈ regularAtZero) (hv0 : evalZero (v : RatFunc ℚ) = 0)
    {E F T : Module.End (RatFunc ℚ) V}
    (h : IsSl2 v E F T) (B : LinearMap.BilinForm (RatFunc ℚ) V) (hsymm : ∀ a b, B a b = B b a)
    (hB : ∀ a b, B (F a) b = B a ((v : RatFunc ℚ)⁻¹ • T (E b))) {w : ℤ}
    (lx ly : ⨁ n, stringHead v E T n)
    (hx : T (stringSum v (stringHead v E T) F 0 lx) =
      ((v ^ (w + 2) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • stringSum v (stringHead v E T) F 0 lx)
    (hy : T (stringSum v (stringHead v E T) F 0 ly) =
      ((v ^ w : (RatFunc ℚ)ˣ) : RatFunc ℚ) • stringSum v (stringHead v E T) F 0 ly)
    (hA : ∀ k, B ((lx k : stringHead v E T k) : V) ((ly (k + 1) : stringHead v E T (k + 1)) : V) ∈
      regularAtZero) :
    ∃ a ∈ regularAtZero,
      B (lowerTilde v E F T (stringSum v (stringHead v E T) F 0 lx))
            (stringSum v (stringHead v E T) F 0 ly) -
          B (stringSum v (stringHead v E T) F 0 lx)
            (raiseTilde v E F T (stringSum v (stringHead v E T) F 0 ly)) =
        RatFunc.X * a := by
  classical
  have hN : ∀ j, lx.support.sup id + 1 ≤ j → lx j = 0 := by
    intro j hj
    by_contra hcon
    have h1 : j ∈ lx.support := DFinsupp.mem_support_iff.mpr hcon
    have h2 : id j ≤ lx.support.sup id := Finset.le_sup h1
    simp only [id] at h2
    omega
  rw [h.form_lowerTilde_sub_form_raiseTilde B hsymm hB lx ly hx _ hN]
  refine Finset.sum_induction _ (fun z => ∃ a ∈ regularAtZero, z = RatFunc.X * a) ?_ ?_ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, by ring⟩
  · exact ⟨0, zero_mem _, by simp⟩
  · intro k _
    have hTk := h.torus_component ly hy (k + 1)
    rcases lt_or_ge (w + 2 * (k : ℤ) + 2) ((k : ℤ) + 1) with hlt | hge
    · have h0 : ((ly (k + 1) : stringHead v E T (k + 1)) : V) = 0 :=
        eq_zero_of_mem_stringHead_of_weight_lt h.not_root (ly (k + 1)).2 hTk
          (by push_cast; omega)
      exact ⟨0, zero_mem _, by rw [h0]; simp⟩
    · have h1 := evalZero_stringNorm hv hv0
        (m := (w + 2 * (k : ℤ) + 2).toNat) (k := k + 1) (by omega)
      have h2 := evalZero_stringNorm hv hv0
        (m := (w + 2 * (k : ℤ) + 2).toNat) (k := k) (by omega)
      have m1 := mem_regularAtZero_of_evalZero_eq_one h1
      have m2 := mem_regularAtZero_of_evalZero_eq_one h2
      obtain ⟨a, ha, ea⟩ := (evalZero_eq_zero_iff (sub_mem m1 m2)).mp
        (by rw [evalZero_sub m1 m2, h1, h2, sub_self])
      refine ⟨a * B ((lx k : stringHead v E T k) : V)
        ((ly (k + 1) : stringHead v E T (k + 1)) : V), mul_mem ha (hA k), ?_⟩
      rw [ea]
      ring

end Adjoint

end Crystal
