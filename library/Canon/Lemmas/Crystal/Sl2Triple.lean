/-
Quantum `sl₂`-triples: integral weights, the decomposition into strings, and the strings read
from their lowest vectors.
-/
import Canon.Lemmas.Crystal.Sl2String
import Canon.Lemmas.QuantumGroup.Reducibility.RankOne

/-!
# Strings of a quantum `sl₂`-triple

Let `E`, `F`, `K`, `K'` be a quantum `sl₂`-triple of endomorphisms of a vector space `V`, with a
parameter `p` that is not a root of unity (`QuantumGroup.IsQuantumSl2Triple p E F K K'`: `K'` is
the inverse of `K`, `K E = p² E K`, `K F = p⁻² F K`, `E F - F E = (K - K') / (p - p⁻¹)`), and
suppose that `E` and `F` are locally nilpotent.  For every index `i`, the generators `E_i`,
`F_i`, `K_i`, `K_i⁻¹` of a quantum group act on an integrable module by such a triple, with
`p = q_i`.

* Weights are integral: every eigenvalue `c` of `K` satisfies `c ^ 2 = p ^ (2 m)` for an integer
  `m` (`IsQuantumSl2Triple.sq_eigenvalue`); if `p = w ^ d` and an eigenvalue of `K` is a power
  `w ^ a` of `w`, then `d` divides `a` (`IsQuantumSl2Triple.dvd_of_apply_eq_zpow_smul`).
* The decomposition into strings: if `V` is spanned by eigenvectors of `K` with eigenvalues
  `p ^ m`, every vector is in exactly one way a finite sum `∑ n, F^(n) u_n` with `u_n` in the
  span of the vectors killed by `E` of weight at least `n`
  (`IsQuantumSl2Triple.stringSum_bijective`).
* Strings from lowest weight vectors: the shift by `-d` along the strings `F^(n) u` of the
  vectors `u` killed by `E` sends `E^(n) w` to `E^(n+d) w` when `F w = 0`, `K' w = p ^ l • w`
  and `n ≤ l` (`IsQuantumSl2Triple.stringShift_neg_dividedPowerInt_apply`).  For Kashiwara's
  operators this says that `ẽ` and `f̃` are also given by `ẽ (E^(n) w) = E^(n+1) w` and
  `f̃ (E^(n) w) = E^(n-1) w` for `w` killed by `F`: the definition is symmetric under exchanging
  `E` and `F`.
-/

namespace Crystal

open QuantumGroup

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {v : Kˣ} {E F T : Module.End K V}

/-- On a vector `u` of weight `m` killed by `E`, the operator `E` lowers the divided power
`F^(j+1) u` to `[m - j] F^(j) u`. -/
theorem raise_dividedPowerInt_lower_succ (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    {m : ℤ} {u : V} (hu : T u = ((v ^ m : Kˣ) : K) • u) (hEu : E u = 0) (j : ℕ) :
    E (dividedPowerInt v F ((j : ℤ) + 1) u) = qInt v (m - j) • dividedPowerInt v F j u := by
  have e : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, dividedPowerInt_natCast, dividedPowerInt_natCast, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, raise_pow_lower_succ hTF hEF hu j, hEu, map_zero, zero_add,
    smul_smul, smul_smul, qFactorial_succ]
  congr 1
  have h1 : qInt v ((j : ℤ) + 1) ≠ 0 := qInt_ne_zero_of_not_root hv (by omega)
  have h2 : qFactorial v j ≠ 0 := qFactorial_ne_zero_of_not_root hv j
  field_simp

/-- On a vector `u` of weight `l ≥ a` killed by `E`, the divided power `E^(a)` maps the bottom
`F^(l) u` of the string of `u` to `F^(l-a) u`. -/
theorem dividedPowerInt_raise_lower (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    {l : ℕ} {u : V} (hu : T u = ((v ^ (l : ℤ) : Kˣ) : K) • u) (hEu : E u = 0) {a : ℕ}
    (ha : a ≤ l) :
    dividedPowerInt v E a (dividedPowerInt v F l u) = dividedPowerInt v F ((l - a : ℕ) : ℤ) u := by
  induction a with
  | zero => simp [dividedPowerInt_zero]
  | succ a ih =>
    have h1 : qInt v ((a : ℤ) + 1) ≠ 0 := qInt_ne_zero_of_not_root hv (by omega)
    have e1 : dividedPowerInt v E ((a + 1 : ℕ) : ℤ) =
        (qInt v ((a : ℤ) + 1))⁻¹ • (E * dividedPowerInt v E a) := by
      rw [dividedPowerInt_natCast, dividedPowerInt_natCast, qFactorial_succ, pow_succ',
        mul_smul_comm, smul_smul, mul_inv, mul_comm]
    have e2 : ((l - a : ℕ) : ℤ) = ((l - (a + 1) : ℕ) : ℤ) + 1 := by omega
    rw [e1, LinearMap.smul_apply, Module.End.mul_apply, ih (by omega), e2,
      raise_dividedPowerInt_lower_succ hv hTF hEF hu hEu, smul_smul]
    have e3 : (l : ℤ) - ((l - (a + 1) : ℕ) : ℤ) = (a : ℤ) + 1 := by omega
    rw [e3, inv_mul_cancel₀ h1, one_smul]

/-- A divided power `f^(m)` kills a vector that is killed by `f ^ N` for some `N ≤ m`. -/
theorem dividedPowerInt_apply_eq_zero_of_pow (v : Kˣ) (f : Module.End K V) {N : ℕ} {x : V}
    (hx : (f ^ N) x = 0) {m : ℤ} (hm : (N : ℤ) ≤ m) : dividedPowerInt v f m x = 0 := by
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg N) hm)
  obtain ⟨c, rfl⟩ : ∃ c, M = c + N := ⟨M - N, by omega⟩
  rw [dividedPowerInt_natCast, LinearMap.smul_apply, pow_add, Module.End.mul_apply, hx, map_zero,
    smul_zero]

end Crystal

namespace QuantumGroup

namespace IsQuantumSl2Triple

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable {p : kˣ} {E F K K' : Module.End k V}

/-- In a quantum `sl₂`-triple, `E` maps a vector of weight `m` to a vector of weight `m + 2`. -/
theorem K_apply_E_apply (h : IsQuantumSl2Triple p E F K K') (m : ℤ) (x : V)
    (hx : K x = ((p ^ m : kˣ) : k) • x) : K (E x) = ((p ^ (m + 2) : kˣ) : k) • E x := by
  have h1 := congrArg (fun f : Module.End k V => f x) h.K_mul_E
  simp only [Module.End.mul_apply, LinearMap.smul_apply] at h1
  rw [h1, hx, map_smul, smul_smul, ← Units.val_mul]
  congr 3
  group

/-- In a quantum `sl₂`-triple, `F` maps a vector of weight `m` to a vector of weight `m - 2`. -/
theorem K_apply_F_apply (h : IsQuantumSl2Triple p E F K K') (m : ℤ) (x : V)
    (hx : K x = ((p ^ m : kˣ) : k) • x) : K (F x) = ((p ^ (m - 2) : kˣ) : k) • F x := by
  have h1 := congrArg (fun f : Module.End k V => f x) h.K_mul_F
  simp only [Module.End.mul_apply, LinearMap.smul_apply] at h1
  rw [h1, hx, map_smul, smul_smul, ← Units.val_mul]
  congr 3
  group

/-- In a quantum `sl₂`-triple whose parameter is not a root of unity, the commutator of `E` and
`F` multiplies a vector of weight `m` by the quantum integer `[m]`. -/
theorem E_apply_F_apply_sub (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ m : ℤ, m ≠ 0 → p ^ m ≠ 1) (m : ℤ) (x : V) (hx : K x = ((p ^ m : kˣ) : k) • x) :
    E (F x) - F (E x) = qInt p m • x := by
  have h1 := congrArg (fun f : Module.End k V => f x) h.E_mul_F
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h1
  rw [h1, hx, h.K'_apply_of_K_apply hx, ← sub_smul, smul_smul]
  congr 1
  have h2 := sub_inv_mul_qInt p m
  have h3 : (p : k) - ((p⁻¹ : kˣ) : k) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]
    exact Crystal.sub_inv_ne_zero_of_not_root hp
  rw [inv_mul_eq_iff_eq_mul₀ h3, h2, zpow_neg, Units.val_inv_eq_inv_val]

/-- Moving `K` past a power of `E`: `K E^n = p^(2n) E^n K`. -/
theorem K_mul_E_pow (h : IsQuantumSl2Triple p E F K K') (n : ℕ) :
    K * E ^ n = (((p ^ 2) ^ n : kˣ) : k) • (E ^ n * K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h.K_mul_E, mul_smul_comm, smul_smul,
      ← Units.val_mul, ← pow_succ, mul_assoc]

/-- In a quantum `sl₂`-triple whose parameter `p` is not a root of unity, the eigenvalue `c` of
`K` on a non-zero eigenvector killed by `E` and by a power of `F` satisfies `c ^ 2 = p ^ (2 n)`
for a natural number `n`: it is `p ^ n` or `-p ^ n`. -/
theorem sq_eigenvalue_of_primitive (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ m : ℤ, m ≠ 0 → p ^ m ≠ 1) {x : V} {c : k} (hx : x ≠ 0) (hE : E x = 0)
    (hF : ∃ n : ℕ, (F ^ n) x = 0) (hK : K x = c • x) :
    ∃ n : ℕ, c ^ 2 = ((p ^ (2 * (n : ℤ)) : kˣ) : k) := by
  classical
  have hpN : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1 := fun n hn h1 =>
    hp n (by exact_mod_cast hn) (by rw [zpow_natCast]; exact h1)
  have hc : c ≠ 0 := by
    rintro rfl
    exact hx (h.eq_zero_of_K_apply (by simpa using hK))
  have hK' : K' x = c⁻¹ • x := h.K'_apply_of_K_apply hK
  obtain ⟨r, hr⟩ : ∃ r, Nat.find hF = r + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hx ?_
    have := Nat.find_spec hF
    rwa [h0, pow_zero, Module.End.one_apply] at this
  have hr1 : (F ^ (r + 1)) x = 0 := hr ▸ Nat.find_spec hF
  have hr0 : (F ^ r) x ≠ 0 := Nat.find_min hF (by omega)
  have key := congrArg (fun f : Module.End k V => f x) (h.E_mul_F_pow r)
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, hr1, hE, map_zero,
    sub_zero, smul_zero, hK, hK', map_smul, smul_smul, ← sub_smul] at key
  have h2 := (smul_eq_zero.1 key.symm).resolve_right hr0
  have h3 := (mul_eq_zero.1 h2).resolve_left (pow_sub_inv_pow_ne_zero hpN r)
  refine ⟨r, ?_⟩
  have hq0 : (p : k) ^ r ≠ 0 := pow_ne_zero _ p.ne_zero
  have e : ((p ^ (2 * (r : ℤ)) : kˣ) : k) = ((p : k) ^ r) ^ 2 := by
    rw [mul_comm, zpow_mul, zpow_natCast, zpow_ofNat, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
  rw [e]
  rw [inv_pow] at h3
  field_simp at h3
  linear_combination h3

/-- In a quantum `sl₂`-triple whose parameter `p` is not a root of unity and in which `E` and
`F` are locally nilpotent, every eigenvalue `c` of `K` satisfies `c ^ 2 = p ^ (2 m)` for an
integer `m`: it is `p ^ m` or `-p ^ m`. -/
theorem sq_eigenvalue (h : IsQuantumSl2Triple p E F K K') (hp : ∀ m : ℤ, m ≠ 0 → p ^ m ≠ 1)
    (hE : ∀ x : V, ∃ N : ℕ, (E ^ N) x = 0) (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0)
    {x : V} {c : k} (hx : x ≠ 0) (hK : K x = c • x) :
    ∃ m : ℤ, c ^ 2 = ((p ^ (2 * m) : kˣ) : k) := by
  classical
  have hEx := hE x
  obtain ⟨a, ha⟩ : ∃ a, Nat.find hEx = a + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hx ?_
    have := Nat.find_spec hEx
    rwa [h0, pow_zero, Module.End.one_apply] at this
  have ha1 : (E ^ (a + 1)) x = 0 := ha ▸ Nat.find_spec hEx
  have ha0 : (E ^ a) x ≠ 0 := Nat.find_min hEx (by omega)
  have hKu : K ((E ^ a) x) = ((((p ^ 2) ^ a : kˣ) : k) * c) • (E ^ a) x := by
    have h1 := congrArg (fun f : Module.End k V => f x) (h.K_mul_E_pow a)
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at h1
    rw [h1, hK, map_smul, smul_smul]
  obtain ⟨n, hn⟩ := h.sq_eigenvalue_of_primitive hp ha0
    (by rw [← Module.End.mul_apply, ← pow_succ', ha1]) (hF _) hKu
  refine ⟨(n : ℤ) - 2 * a, ?_⟩
  have e : ((p ^ (2 * ((n : ℤ) - 2 * a)) : kˣ) : k) =
      ((((p ^ 2) ^ a : kˣ) : k)⁻¹) ^ 2 * ((p ^ (2 * (n : ℤ)) : kˣ) : k) := by
    rw [← Units.val_inv_eq_inv_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast (p ^ 2) a, ← zpow_ofNat p 2, ← zpow_mul, ← zpow_neg, ← zpow_natCast _ 2,
      ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  have h0 : (((p ^ 2) ^ a : kˣ) : k) ≠ 0 := Units.ne_zero _
  rw [e, ← hn]
  field_simp

/-- Integrality of a weight of a quantum `sl₂`-triple with parameter `p = w ^ d`, where `w` is
not a root of unity and `d ≠ 0`: if `E` and `F` are locally nilpotent and `K` multiplies a
non-zero vector by `w ^ a`, then `d` divides `a`, so that the eigenvalue is a power of `p`. -/
theorem dvd_of_apply_eq_zpow_smul {w : kˣ} {d : ℕ} (hd : d ≠ 0)
    (h : IsQuantumSl2Triple (w ^ d) E F K K') (hw : ∀ m : ℤ, m ≠ 0 → w ^ m ≠ 1)
    (hE : ∀ x : V, ∃ N : ℕ, (E ^ N) x = 0) (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0)
    {x : V} (hx : x ≠ 0) {a : ℤ} (hK : K x = ((w ^ a : kˣ) : k) • x) : (d : ℤ) ∣ a := by
  have hp : ∀ m : ℤ, m ≠ 0 → (w ^ d) ^ m ≠ 1 := fun m hm h1 =>
    hw ((d : ℤ) * m) (mul_ne_zero (by exact_mod_cast hd) hm)
      (by rw [zpow_mul, zpow_natCast]; exact h1)
  obtain ⟨m, hm⟩ := h.sq_eigenvalue hp hE hF hx hK
  have h0 : (w ^ a) ^ 2 = (w ^ d) ^ (2 * m) :=
    Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hm)
  have h1 : w ^ (2 * a - 2 * ((d : ℤ) * m)) = 1 := by
    rw [zpow_sub, mul_comm 2 a, zpow_mul, zpow_ofNat, h0, ← zpow_natCast w d, ← zpow_mul,
      mul_left_comm, mul_inv_cancel]
  refine ⟨m, ?_⟩
  by_contra hne
  exact hw _ (by omega) h1

/-- The string decomposition for a quantum `sl₂`-triple. -/
theorem stringSum_bijective (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ m : ℤ, m ≠ 0 → p ^ m ≠ 1)
    (hE : ∀ x : V, ∃ N : ℕ, (E ^ N) x = 0) (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0)
    (hK : ⨆ m : ℤ, Module.End.eigenspace K ((p ^ m : kˣ) : k) = ⊤) :
    Function.Bijective (Crystal.stringSum p (Crystal.stringHead p E K) F 0) :=
  Crystal.stringSum_bijective hp h.K_apply_E_apply h.K_apply_F_apply (h.E_apply_F_apply_sub hp)
    hE hF hK

/-- In a quantum `sl₂`-triple with locally nilpotent `F`, a vector of negative weight killed by
`E` vanishes. -/
theorem eq_zero_of_E_apply_eq_zero_of_neg (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ m : ℤ, m ≠ 0 → p ^ m ≠ 1) (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0) {m : ℤ}
    (hm : m < 0) {u : V} (hK : K u = ((p ^ m : kˣ) : k) • u) (hE : E u = 0) : u = 0 :=
  Crystal.eq_zero_of_raise_eq_zero_of_neg hp h.K_apply_F_apply (h.E_apply_F_apply_sub hp) hF hm
    hK hE

/-- In a quantum `sl₂`-triple with locally nilpotent `F`, a vector of weight `l ≥ 0` killed by
`E` is killed by `F ^ (l + 1)`: its string has length at most `l`. -/
theorem F_pow_succ_apply_eq_zero (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ m : ℤ, m ≠ 0 → p ^ m ≠ 1) (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0) {l : ℕ} {u : V}
    (hK : K u = ((p ^ (l : ℤ) : kˣ) : k) • u) (hE : E u = 0) : (F ^ (l + 1)) u = 0 :=
  Crystal.lower_pow_succ_eq_zero hp h.K_apply_F_apply (h.E_apply_F_apply_sub hp) hF hK hE

open Crystal in
/-- The strings of a quantum `sl₂`-triple, read from their lowest vectors.  Let `w` be killed by
`F` with `K' w = p ^ l • w` (a lowest weight vector of weight `-l`) and let `n ≤ l`.  The shift
by `-d` along the strings of the highest weight vectors (the heads for `E`, `K`, with lowering
operator `F`) sends `E^(n) w` to `E^(n+d) w`. -/
theorem stringShift_neg_dividedPowerInt_apply (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ m : ℤ, m ≠ 0 → p ^ m ≠ 1)
    (hE : ∀ x : V, ∃ N : ℕ, (E ^ N) x = 0) (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0)
    (hK : ⨆ m : ℤ, Module.End.eigenspace K ((p ^ m : kˣ) : k) = ⊤) (d : ℤ) {n l : ℕ}
    (hnl : n ≤ l) {w : V} (hFw : F w = 0) (hKw : K' w = ((p ^ (l : ℤ) : kˣ) : k) • w) :
    stringShift p (stringHead p E K) F (-d) (dividedPowerInt p E n w) =
      dividedPowerInt p E (n + d) w := by
  have hs := h.swap
  have hbij := h.stringSum_bijective hp hE hF hK
  -- the top `u = E^(l) w` of the string of `w` is a highest weight vector of weight `l`
  have hEl : (E ^ (l + 1)) w = 0 := hs.F_pow_succ_apply_eq_zero hp hE hKw hFw
  have hEu : E (dividedPowerInt p E l w) = 0 := by
    rw [dividedPowerInt_natCast, LinearMap.smul_apply, map_smul, ← Module.End.mul_apply,
      ← pow_succ', hEl, smul_zero]
  have hKu : K (dividedPowerInt p E l w) = ((p ^ (l : ℤ) : kˣ) : k) • dividedPowerInt p E l w := by
    have h1 := weight_pow_lower hs.K_apply_F_apply hKw l
    have h2 := hs.K'_apply_of_K_apply h1
    rw [dividedPowerInt_natCast, LinearMap.smul_apply, map_smul, h2, smul_comm]
    congr 2
    rw [← Units.val_inv_eq_inv_val, ← zpow_neg]
    congr 2
    ring
  have hmem : ∀ j : ℕ, j ≤ l → dividedPowerInt p E l w ∈ stringHead p E K j := by
    intro j hj
    refine Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem hj ⟨hEu, ?_⟩)
    change _ ∈ Module.End.eigenspace K ((p : k) ^ l)
    rw [Module.End.mem_eigenspace_iff, hKu]
    simp
  -- `E^(a) w = F^(l-a) u` for `a ≤ l`
  have hstr : ∀ a : ℕ, a ≤ l → dividedPowerInt p E a w =
      dividedPowerInt p F ((l - a : ℕ) : ℤ) (dividedPowerInt p E l w) := by
    intro a ha
    have h1 := dividedPowerInt_raise_lower hp hs.K_apply_F_apply (hs.E_apply_F_apply_sub hp)
      hKw hFw (a := l - a) (Nat.sub_le l a)
    rw [h1, Nat.sub_sub_self ha]
  have hFl : (F ^ (l + 1)) (dividedPowerInt p E l w) = 0 :=
    h.F_pow_succ_apply_eq_zero hp hF hKu hEu
  rw [hstr n hnl,
    stringShift_apply p (stringHead p E K) F hbij (-d) (l - n) (hmem _ (Nat.sub_le l n))]
  rcases lt_or_ge ((n : ℤ) + d) 0 with h1 | h1
  · rw [dividedPowerInt_of_neg p E h1]
    exact dividedPowerInt_apply_eq_zero_of_pow p F hFl (by omega)
  · rcases le_or_gt ((n : ℤ) + d) l with h2 | h2
    · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h1
      rw [ha, hstr a (by omega)]
      congr 2
      omega
    · rw [dividedPowerInt_of_neg p F (by omega)]
      exact (dividedPowerInt_apply_eq_zero_of_pow p E hEl (by omega)).symm

end IsQuantumSl2Triple

end QuantumGroup
