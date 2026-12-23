/-
Kashiwara's operators on the integrable modules of a quantum group: the string decomposition,
values, weights, homomorphisms, and the strings read from lowest weight vectors.
-/
import Canon.Crystal.KashiwaraModule
import Canon.Lemmas.Crystal.Sl2Triple
import Canon.Lemmas.Crystal.StringLattice
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.TypeOne

/-!
# Kashiwara's operators on integrable modules

Let `V` be a module over the quantum group `U_q(𝔤) = QuantumGroup.Uq k q R`, write
`K_i = K (R.root i)` and `q_i = q ^ d i`, and let `ẽ_i = Uq.kashiwaraE q R V i`,
`f̃_i = Uq.kashiwaraF q R V i` be Kashiwara's operators on it.  The module is *integrable* when
it is the sum of its weight spaces at the integral weights (`QuantumGroup.IsTypeOne q R V`) and
every `E_i` and `F_i` is locally nilpotent on it.  The results below take these hypotheses
explicitly, for the index `i` concerned: `hV : IsTypeOne q R V`, `hnE : ∀ v, ∃ N, E_i ^ N • v = 0`,
`hnF : ∀ v, ∃ N, F_i ^ N • v = 0`, and `hq`: `q_i` is not a root of unity.

* For every `i` the generators `E_i`, `F_i`, `K_i`, `K_i⁻¹` act by a quantum `sl₂`-triple with
  parameter `q_i` (`Uq.isQuantumSl2Triple`); on an integrable module this is an integrable
  module of quantum `sl₂` (`Uq.isSl2`).
* **The string decomposition** (`Uq.stringSum_bijective`): on an integrable module every vector
  is in exactly one way a finite sum `∑ m, F_i^(m) u_m` with `u_m` a sum of vectors killed by
  `E_i` on which `K_i` acts as `q_i ^ l`, `l ≥ m`.  So `ẽ_i` and `f̃_i` never take the default
  value of their definition on an integrable module.
* Values: `f̃_i (F_i^(m) u) = F_i^(m+1) u` and `ẽ_i (F_i^(m) u) = F_i^(m-1) u` for `E_i u = 0`,
  `K_i u = q_i ^ l • u`, `m ≤ l` (`Uq.kashiwaraF_dividedF`, `Uq.kashiwaraE_dividedF`);
  `f̃_i ^ m u = F_i^(m) u` and `ẽ_i ^ m (f̃_i ^ m u) = u` for `m ≤ l` (`Uq.kashiwaraF_pow_apply`,
  `Uq.kashiwaraE_pow_kashiwaraF_pow_apply`); uniqueness (`Uq.eq_stringShift`).
* Homomorphisms of integrable modules commute with `ẽ_i` and `f̃_i` (`Uq.kashiwaraF_map`,
  `Uq.kashiwaraE_map`); the product of two integrable modules is integrable and the operators
  act on each factor (`IsTypeOne.prod`, `Uq.exists_pow_smul_eq_zero_prod`, `Uq.kashiwaraF_prod`,
  `Uq.kashiwaraE_prod`).
* Weights: `f̃_i` maps the weight `wt` to `wt - α_i` and `ẽ_i` maps it to `wt + α_i`, where `α_i`
  is the weight `R.pairing i` (`Uq.kashiwaraF_mem_weightSpace`, `Uq.kashiwaraE_mem_weightSpace`).
* Integrality of the weights: if `E_i` and `F_i` are locally nilpotent and `q` is not a root of
  unity, every weight `wt` of the module has `d i ∣ wt (root i)` (`Uq.dvd_weight_root`).
* **Strings from lowest weight vectors** (Kamnitzer–Tingley, Comment 6.3): on an integrable
  module `ẽ_i` and `f̃_i` move the strings `E_i^(n) w` of the vectors `w` killed by `F_i` one
  step up and one step down: `ẽ_i (E_i^(n) w) = E_i^(n+1) w` and
  `f̃_i (E_i^(n) w) = E_i^(n-1) w` for `F_i w = 0`, `K_i w = q_i ^ (-l) • w`, `n ≤ l`
  (`Uq.kashiwaraE_dividedPowerInt_E`, `Uq.kashiwaraF_dividedPowerInt_E`), and for every weight
  vector `w` killed by `F_i`: `ẽ_i (E_i^(n) w) = E_i^(n+1) w` for all `n`, and
  `f̃_i (E_i^(n) w) = E_i^(n-1) w` whenever `E_i^(n) w ≠ 0`
  (`Uq.kashiwaraE_dividedPowerInt_E_of_mem_weightSpace`,
  `Uq.kashiwaraF_dividedPowerInt_E_of_mem_weightSpace`).  Here `E_i^(n) = E_i ^ n / [n]_(q_i)!`
  is `Crystal.dividedPowerInt (q ^ d i) (Uq.toEnd q R V (E i)) n`.
-/

namespace Crystal

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Let `G` be an operator with `G f = c f G` for a unit `c` that maps each space `H n` of
heads of strings into itself.  When the string decomposition holds, `G` commutes with the shift
by `d` along the strings up to the scalar `c ^ d`. -/
theorem stringShift_semiconj (v : kˣ) (H : ℕ → Submodule k V) (f : Module.End k V)
    (hbij : Function.Bijective (stringSum v H f 0)) (G : Module.End k V) (c : kˣ)
    (hG : G * f = (c : k) • (f * G)) (hH : ∀ (n : ℕ) (u : V), u ∈ H n → G u ∈ H n) (d : ℤ)
    (x : V) : G (stringShift v H f d x) = ((c ^ d : kˣ) : k) • stringShift v H f d (G x) := by
  have hpow : ∀ n : ℕ, G * f ^ n = ((c ^ n : kˣ) : k) • (f ^ n * G) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hG, mul_smul_comm, smul_smul,
        ← Units.val_mul, ← pow_succ, mul_assoc]
  have hdiv : ∀ (m : ℤ) (u : V), G (dividedPowerInt v f m u) =
      ((c ^ m : kˣ) : k) • dividedPowerInt v f m (G u) := by
    intro m u
    by_cases hm : 0 ≤ m
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      have h1 := congrArg (fun g : Module.End k V => g u) (hpow n)
      simp only [Module.End.mul_apply, LinearMap.smul_apply] at h1
      rw [dividedPowerInt_natCast, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h1,
        zpow_natCast, smul_comm]
    · rw [dividedPowerInt_of_neg v f (not_le.mp hm), LinearMap.zero_apply, LinearMap.zero_apply,
        map_zero, smul_zero]
  refine string_induction v H f hbij.2
    (P := fun x => G (stringShift v H f d x) = ((c ^ d : kˣ) : k) • stringShift v H f d (G x))
    ?_ ?_ ?_ x
  · simp
  · intro x y hx hy
    rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
  · intro n u hu
    rw [stringShift_apply v H f hbij d n hu, hdiv, hdiv, map_smul,
      stringShift_apply v H f hbij d n (hH n u hu), smul_smul, ← Units.val_mul, ← zpow_add,
      add_comm]

end Crystal

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)
variable (V : Type*) [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

namespace Uq

/-! ### The action of the quantum group by endomorphisms -/

/-- The endomorphism of an element `u` sends `x` to `u • x`. -/
@[simp]
theorem toEnd_apply (u : Uq k q R) (x : V) : toEnd q R V u x = u • x :=
  rfl

/-- The unit acts by the identity. -/
theorem toEnd_one : toEnd q R V 1 = 1 :=
  LinearMap.ext fun x => one_smul _ x

/-- A product acts by the composite. -/
theorem toEnd_mul (u w : Uq k q R) : toEnd q R V (u * w) = toEnd q R V u * toEnd q R V w :=
  LinearMap.ext fun x => mul_smul u w x

/-- A power acts by the power. -/
theorem toEnd_pow (u : Uq k q R) (n : ℕ) : toEnd q R V (u ^ n) = toEnd q R V u ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, toEnd_one]
  | succ n ih => rw [pow_succ, pow_succ, toEnd_mul, ih]

/-- A difference acts by the difference. -/
theorem toEnd_sub (u w : Uq k q R) : toEnd q R V (u - w) = toEnd q R V u - toEnd q R V w :=
  LinearMap.ext fun x => sub_smul u w x

/-- A scalar multiple acts by the scalar multiple. -/
theorem toEnd_smul (c : k) (u : Uq k q R) : toEnd q R V (c • u) = c • toEnd q R V u :=
  LinearMap.ext fun x => smul_assoc c u x

/-- For every index `i`, the generators `E_i`, `F_i`, `K_i = K (root i)` and `K_i⁻¹ = K (-root i)`
act on a module over `U_q(𝔤)` by a quantum `sl₂`-triple with parameter `q_i = q ^ d i`. -/
theorem isQuantumSl2Triple (i : I) :
    IsQuantumSl2Triple (q ^ C.d i) (toEnd q R V (E k q R i)) (toEnd q R V (F k q R i))
      (toEnd q R V (K k q R (R.root i))) (toEnd q R V (K k q R (-R.root i))) where
  K_mul_K' := by rw [← toEnd_mul, K_mul_K_neg, toEnd_one]
  K'_mul_K := by rw [← toEnd_mul, K_neg_mul_K, toEnd_one]
  K_mul_E := by
    rw [← toEnd_mul, K_mul_E, toEnd_smul, toEnd_mul, R.pairing_root, C.cartan_diag, zpow_mul,
      zpow_natCast]
    rfl
  K_mul_F := by
    rw [← toEnd_mul, K_mul_F, toEnd_smul, toEnd_mul, R.pairing_root, C.cartan_diag, zpow_neg,
      zpow_mul, zpow_natCast]
    rfl
  E_mul_F := by
    rw [← toEnd_mul, ← toEnd_mul, ← toEnd_sub, E_mul_F_sub, toEnd_smul, toEnd_sub]

/-! ### Weight vectors and local nilpotency -/

variable {q R V}

/-- The powers of the endomorphism of `u` are the actions of the powers of `u`. -/
theorem toEnd_pow_apply (u : Uq k q R) (n : ℕ) (x : V) : (toEnd q R V u ^ n) x = u ^ n • x := by
  rw [← toEnd_pow, toEnd_apply]

/-- If `q` is not a root of unity, neither is `q_i = q ^ d i`. -/
theorem zpow_ne_one_of_not_root (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (i : I) :
    ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1 := fun m hm h1 =>
  hq ((C.d i : ℤ) * m) (mul_ne_zero (by exact_mod_cast (C.d_pos i).ne') hm)
    (by rw [zpow_mul, zpow_natCast]; exact h1)

/-- An element that is locally nilpotent on a module is locally nilpotent as an endomorphism. -/
theorem exists_toEnd_pow_apply_eq_zero {u : Uq k q R} (hu : ∀ v : V, ∃ N : ℕ, u ^ N • v = 0)
    (x : V) : ∃ N : ℕ, (toEnd q R V u ^ N) x = 0 :=
  (hu x).imp fun N hN => by rw [toEnd_pow_apply, hN]

/-- A module of type 1 is spanned by eigenvectors of `K_i = K (root i)` whose eigenvalues are
powers of `q_i = q ^ d i`. -/
theorem iSup_eigenspace_toEnd_K_root (hV : IsTypeOne q R V) (i : I) :
    ⨆ m : ℤ, Module.End.eigenspace (toEnd q R V (K k q R (R.root i)))
      (((q ^ C.d i) ^ m : kˣ) : k) = ⊤ := by
  rw [eq_top_iff, ← (isTypeOne_iff_iSup q R V).1 hV]
  refine iSup_le fun wt => iSup_le fun hwt => ?_
  obtain ⟨m, hm⟩ := hwt i
  intro x hx
  refine Submodule.mem_iSup_of_mem m ?_
  rw [Module.End.mem_eigenspace_iff, toEnd_apply, hx (R.root i), hm, zpow_mul, zpow_natCast]

variable (q R V)

/-! ### The string decomposition -/

/-- The divided powers of `F_i` on a module are those of the generic string construction. -/
theorem dividedF_eq (i : I) (m : ℤ) :
    dividedF q R V i m = Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R V (F k q R i)) m :=
  rfl

/-- The shift along the `i`-strings of a module is the one of the generic string
construction. -/
theorem stringShift_eq (i : I) (d : ℤ) :
    stringShift q R V i d = Crystal.stringShift (q ^ C.d i)
      (Crystal.stringHead (q ^ C.d i) (toEnd q R V (E k q R i))
        (toEnd q R V (K k q R (R.root i)))) (toEnd q R V (F k q R i)) d :=
  rfl

variable {q R V}

/-- **Integrable modules.**  Let `V` be a module of type 1 over `U_q(𝔤)` on which `E_i` and
`F_i` are locally nilpotent, and let `q_i = q ^ d i` be not a root of unity.  Then `E_i`, `F_i`,
`K_i` make `V` an integrable module of quantum `sl₂` at the parameter `q_i`. -/
theorem isSl2 (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0) :
    Crystal.IsSl2 (q ^ C.d i) (toEnd q R V (E k q R i)) (toEnd q R V (F k q R i))
      (toEnd q R V (K k q R (R.root i))) where
  not_root := hq
  weight_raise := (isQuantumSl2Triple q R V i).K_apply_E_apply
  weight_lower := (isQuantumSl2Triple q R V i).K_apply_F_apply
  comm := (isQuantumSl2Triple q R V i).E_apply_F_apply_sub hq
  nilpotent_raise := exists_toEnd_pow_apply_eq_zero hnE
  nilpotent_lower := exists_toEnd_pow_apply_eq_zero hnF
  span_weight := iSup_eigenspace_toEnd_K_root hV i

/-- **The string decomposition of an integrable module.**  Let `V` be a module of type 1 over
`U_q(𝔤)` on which `E_i` and `F_i` are locally nilpotent, and let `q_i = q ^ d i` be not a root
of unity.  Then every vector of `V` is in exactly one way a finite sum `∑ m, F_i^(m) u_m` in
which `u_m` is a sum of vectors killed by `E_i` on which `K_i` acts as `q_i ^ l` with `l ≥ m`.
Hence the operators `ẽ_i`, `f̃_i` of an integrable module never take the default value of their
definition. -/
theorem stringSum_bijective (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0) :
    Function.Bijective (stringSum q R V i 0) :=
  (isSl2 i hq hV hnE hnF).bijective

/-- A vector killed by `E_i` on which `K_i` acts as `q_i ^ l` is a head of the `i`-strings of
length at least `m`, for every `m ≤ l`. -/
theorem mem_stringHead (i : I) {m l : ℕ} (hml : m ≤ l) {u : V} (hE : E k q R i • u = 0)
    (hK : K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) :
    u ∈ stringHead q R V i m :=
  Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem hml
    ⟨hE, Module.End.mem_eigenspace_iff.mpr hK⟩)

/-- On an integrable module, the shift by `d` along the `i`-strings sends `F_i^(m) u`, for a
head `u` of strings of length at least `m`, to `F_i^(m+d) u`. -/
theorem stringShift_dividedF (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    (d : ℤ) (m : ℕ) {u : V} (hu : u ∈ stringHead q R V i m) :
    stringShift q R V i d (dividedF q R V i m u) = dividedF q R V i (m + d) u :=
  Crystal.stringShift_apply (q ^ C.d i) (stringHead q R V i) (toEnd q R V (F k q R i))
    (stringSum_bijective i hq hV hnE hnF) d m hu

/-- **The values of `f̃_i` along a string.**  On an integrable module, if `E_i u = 0` and
`K_i u = q_i ^ l • u`, then `f̃_i (F_i^(m) u) = F_i^(m+1) u` for `m ≤ l`. -/
theorem kashiwaraF_dividedF (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    {m l : ℕ} (hml : m ≤ l) {u : V} (hE : E k q R i • u = 0)
    (hK : K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) :
    kashiwaraF q R V i (dividedF q R V i m u) = dividedF q R V i (m + 1) u :=
  stringShift_dividedF i hq hV hnE hnF 1 m (mem_stringHead i hml hE hK)

/-- **The values of `ẽ_i` along a string.**  On an integrable module, if `E_i u = 0` and
`K_i u = q_i ^ l • u`, then `ẽ_i (F_i^(m) u) = F_i^(m-1) u` for `m ≤ l`; the right side is `0`
for `m = 0`. -/
theorem kashiwaraE_dividedF (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    {m l : ℕ} (hml : m ≤ l) {u : V} (hE : E k q R i • u = 0)
    (hK : K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) :
    kashiwaraE q R V i (dividedF q R V i m u) = dividedF q R V i (m - 1) u :=
  stringShift_dividedF i hq hV hnE hnF (-1) m (mem_stringHead i hml hE hK)

/-- On an integrable module `ẽ_i` kills the vectors killed by `E_i` on which `K_i` acts as
`q_i ^ l`, `l ≥ 0`. -/
theorem kashiwaraE_apply_of_E_smul_eq_zero (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0) {l : ℕ} {u : V} (hE : E k q R i • u = 0)
    (hK : K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) :
    kashiwaraE q R V i u = 0 := by
  have h := kashiwaraE_dividedF i hq hV hnE hnF (Nat.zero_le l) hE hK
  rw [dividedF_eq, dividedF_eq, Nat.cast_zero, Crystal.dividedPowerInt_zero, zero_sub,
    Crystal.dividedPowerInt_of_neg _ _ (by norm_num), Module.End.one_apply,
    LinearMap.zero_apply] at h
  exact h

/-- On an integrable module `f̃_i` sends a vector `u` killed by `E_i` on which `K_i` acts as
`q_i ^ l` to `F_i u`. -/
theorem kashiwaraF_apply_of_E_smul_eq_zero (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0) {l : ℕ} {u : V} (hE : E k q R i • u = 0)
    (hK : K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) :
    kashiwaraF q R V i u = F k q R i • u := by
  have h := kashiwaraF_dividedF i hq hV hnE hnF (Nat.zero_le l) hE hK
  rw [dividedF_eq, dividedF_eq, Nat.cast_zero, Crystal.dividedPowerInt_zero, zero_add,
    Crystal.dividedPowerInt_one, Module.End.one_apply] at h
  exact h

/-- On an integrable module `ẽ_i` undoes `f̃_i` along a string, before its end: if `E_i u = 0`
and `K_i u = q_i ^ l • u`, then `ẽ_i (f̃_i (F_i^(m) u)) = F_i^(m) u` for `m < l`. -/
theorem kashiwaraE_kashiwaraF_dividedF (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    {m l : ℕ} (hml : m < l) {u : V} (hE : E k q R i • u = 0)
    (hK : K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) :
    kashiwaraE q R V i (kashiwaraF q R V i (dividedF q R V i m u)) = dividedF q R V i m u := by
  have h := kashiwaraE_dividedF i hq hV hnE hnF (m := m + 1) hml hE hK
  rw [kashiwaraF_dividedF i hq hV hnE hnF hml.le hE hK]
  push_cast at h
  rw [h, add_sub_cancel_right]

/-- If `F_i` is locally nilpotent on a module, `E_i u = 0` and `K_i u = q_i ^ l • u`, then
`F_i ^ (l + 1) u = 0`: the string of `u` has length at most `l`. -/
theorem F_pow_succ_smul_eq_zero (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0) {l : ℕ} {u : V} (hE : E k q R i • u = 0)
    (hK : K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) :
    F k q R i ^ (l + 1) • u = 0 := by
  rw [← toEnd_pow_apply]
  refine (isQuantumSl2Triple q R V i).F_pow_succ_apply_eq_zero hq
    (exists_toEnd_pow_apply_eq_zero hnF) ?_ hE
  rw [toEnd_apply, hK, zpow_natCast, Units.val_pow_eq_pow_val (q ^ C.d i) l]

/-- **The string of a highest weight vector under `f̃_i`.**  On an integrable module, if
`E_i u = 0` and `K_i u = q_i ^ l • u`, then `f̃_i ^ m u = F_i^(m) u` for every `m`; this is `0`
for `m > l`. -/
theorem kashiwaraF_pow_apply (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0) {l : ℕ} {u : V} (hE : E k q R i • u = 0)
    (hK : K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) (m : ℕ) :
    (kashiwaraF q R V i ^ m) u = dividedF q R V i m u := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, dividedF_eq, Crystal.dividedPowerInt_zero]
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    rcases le_or_gt m l with hml | hml
    · rw [kashiwaraF_dividedF i hq hV hnE hnF hml hE hK, Nat.cast_succ]
    · have h0 : (toEnd q R V (F k q R i) ^ (l + 1)) u = 0 := by
        rw [toEnd_pow_apply]
        exact F_pow_succ_smul_eq_zero i hq hnF hE hK
      rw [dividedF_eq, dividedF_eq, Crystal.dividedPowerInt_apply_eq_zero_of_pow _ _ h0 (by omega),
        Crystal.dividedPowerInt_apply_eq_zero_of_pow _ _ h0 (by push_cast; omega), map_zero]

/-- On an integrable module, if `E_i u = 0` and `K_i u = q_i ^ l • u`, then `ẽ_i ^ m` undoes
`f̃_i ^ m` on `u` for `m ≤ l`: in particular `u` is recovered from the lowest vector
`f̃_i ^ l u = F_i^(l) u` of its string as `ẽ_i ^ l (f̃_i ^ l u)`. -/
theorem kashiwaraE_pow_kashiwaraF_pow_apply (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0) {l : ℕ} {u : V} (hE : E k q R i • u = 0)
    (hK : K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) {m : ℕ} (hml : m ≤ l) :
    (kashiwaraE q R V i ^ m) ((kashiwaraF q R V i ^ m) u) = u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, pow_succ', Module.End.mul_apply,
      kashiwaraF_pow_apply i hq hV hnE hnF hE hK m,
      kashiwaraE_kashiwaraF_dividedF i hq hV hnE hnF (by omega) hE hK,
      ← kashiwaraF_pow_apply i hq hV hnE hnF hE hK m, ih (by omega)]

/-- On an integrable module, the shift by `d` along the `i`-strings is the only linear operator
sending `F_i^(m) u` to `F_i^(m+d) u` for all `m` and all heads `u` of strings of length at
least `m`. -/
theorem eq_stringShift (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0) (d : ℤ) (T : Module.End k V)
    (hT : ∀ (m : ℕ) (u : V), u ∈ stringHead q R V i m →
      T (dividedF q R V i m u) = dividedF q R V i (m + d) u) :
    T = stringShift q R V i d :=
  Crystal.eq_stringShift (q ^ C.d i) (stringHead q R V i) (toEnd q R V (F k q R i))
    (stringSum_bijective i hq hV hnE hnF) d T hT

/-! ### Homomorphisms of modules -/

section map

variable {V' : Type*} [AddCommGroup V'] [Module k V'] [Module (Uq k q R) V']
  [IsScalarTower k (Uq k q R) V']

/-- **Kashiwara's operators commute with homomorphisms.**  A homomorphism of integrable modules
over `U_q(𝔤)` commutes with the shifts along the `i`-strings. -/
theorem stringShift_map (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    (hV' : IsTypeOne q R V')
    (hnE' : ∀ v : V', ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF' : ∀ v : V', ∃ N : ℕ, F k q R i ^ N • v = 0)
    (φ : V →ₗ[Uq k q R] V') (d : ℤ) (x : V) :
    stringShift q R V' i d (φ x) = φ (stringShift q R V i d x) :=
  ((isSl2 i hq hV hnE hnF).map_stringShift (isSl2 i hq hV' hnE' hnF') (φ.restrictScalars k)
    (fun x => map_smul φ _ x) (fun x => map_smul φ _ x) (fun x => map_smul φ _ x) d x).symm

/-- A homomorphism of integrable modules over `U_q(𝔤)` commutes with `f̃_i`. -/
theorem kashiwaraF_map (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    (hV' : IsTypeOne q R V')
    (hnE' : ∀ v : V', ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF' : ∀ v : V', ∃ N : ℕ, F k q R i ^ N • v = 0)
    (φ : V →ₗ[Uq k q R] V') (x : V) :
    kashiwaraF q R V' i (φ x) = φ (kashiwaraF q R V i x) :=
  stringShift_map i hq hV hnE hnF hV' hnE' hnF' φ 1 x

/-- A homomorphism of integrable modules over `U_q(𝔤)` commutes with `ẽ_i`. -/
theorem kashiwaraE_map (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    (hV' : IsTypeOne q R V')
    (hnE' : ∀ v : V', ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF' : ∀ v : V', ∃ N : ℕ, F k q R i ^ N • v = 0)
    (φ : V →ₗ[Uq k q R] V') (x : V) :
    kashiwaraE q R V' i (φ x) = φ (kashiwaraE q R V i x) :=
  stringShift_map i hq hV hnE hnF hV' hnE' hnF' φ (-1) x

/-- A homomorphism of modules over `U_q(𝔤)` maps vectors of weight `wt` to vectors of weight
`wt`. -/
theorem map_mem_weightSpace (φ : V →ₗ[Uq k q R] V') {wt : Λ →+ ℤ} {x : V}
    (hx : x ∈ weightSpace q R V wt) : φ x ∈ weightSpace q R V' wt := by
  intro μ
  rw [← map_smul, hx μ, LinearMap.map_smul_of_tower]

end map

/-! ### Weights -/

/-- The generators `K_μ` map the heads of the `i`-strings of a module to heads of `i`-strings. -/
theorem K_smul_mem_stringHead (i : I) (μ : Λ) (m : ℕ) {u : V} (hu : u ∈ stringHead q R V i m) :
    K k q R μ • u ∈ stringHead q R V i m := by
  have hle : stringHead q R V i m ≤ (stringHead q R V i m).comap (toEnd q R V (K k q R μ)) := by
    refine iSup_le fun l => iSup_le fun hl => ?_
    rintro x ⟨hEx, hKx⟩
    refine Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem hl ⟨?_, ?_⟩)
    · have h1 : E k q R i • K k q R μ • x = ((q ^ (-R.pairing i μ) : kˣ) : k) •
          K k q R μ • E k q R i • x := by
        rw [← mul_smul, ← mul_smul, K_mul_E, smul_assoc, smul_smul, ← Units.val_mul, ← zpow_add,
          neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      have h2 : E k q R i • x = 0 := hEx
      change E k q R i • K k q R μ • x = 0
      rw [h1, h2, smul_zero, smul_zero]
    · have h2 : K k q R (R.root i) • x = ((q ^ C.d i : kˣ) : k) ^ l • x :=
        Module.End.mem_eigenspace_iff.mp hKx
      refine Module.End.mem_eigenspace_iff.mpr ?_
      change K k q R (R.root i) • K k q R μ • x = _
      rw [← mul_smul, K_comm, mul_smul, h2, smul_comm]
      rfl
  exact hle hu

/-- On an integrable module, the shift by `d` along the `i`-strings maps the vectors of weight
`wt` to vectors of weight `wt - d • α_i`, where `α_i` is the weight `R.pairing i`. -/
theorem stringShift_mem_weightSpace (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    (d : ℤ) {wt : Λ →+ ℤ} {x : V} (hx : x ∈ weightSpace q R V wt) :
    stringShift q R V i d x ∈ weightSpace q R V (wt - d • R.pairing i) := by
  intro μ
  have h := Crystal.stringShift_semiconj (q ^ C.d i) (stringHead q R V i)
    (toEnd q R V (F k q R i)) (stringSum_bijective i hq hV hnE hnF) (toEnd q R V (K k q R μ))
    (q ^ (-R.pairing i μ)) (by rw [← toEnd_mul, K_mul_F, toEnd_smul, toEnd_mul])
    (fun n u hu => K_smul_mem_stringHead i μ n hu) d x
  have e : (q ^ (-R.pairing i μ)) ^ d * q ^ wt μ = q ^ ((wt - d • R.pairing i) μ) := by
    rw [← zpow_mul, ← zpow_add, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul]
    congr 1
    ring
  rw [toEnd_apply, toEnd_apply, hx μ, map_smul, smul_smul, ← Units.val_mul, e] at h
  exact h

/-- On an integrable module `f̃_i` maps the vectors of weight `wt` to vectors of weight
`wt - α_i`, where `α_i` is the weight `R.pairing i`. -/
theorem kashiwaraF_mem_weightSpace (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    {wt : Λ →+ ℤ} {x : V} (hx : x ∈ weightSpace q R V wt) :
    kashiwaraF q R V i x ∈ weightSpace q R V (wt - R.pairing i) := by
  have h := stringShift_mem_weightSpace i hq hV hnE hnF 1 hx
  rwa [one_smul] at h

/-- On an integrable module `ẽ_i` maps the vectors of weight `wt` to vectors of weight
`wt + α_i`, where `α_i` is the weight `R.pairing i`. -/
theorem kashiwaraE_mem_weightSpace (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    {wt : Λ →+ ℤ} {x : V} (hx : x ∈ weightSpace q R V wt) :
    kashiwaraE q R V i x ∈ weightSpace q R V (wt + R.pairing i) := by
  have h := stringShift_mem_weightSpace i hq hV hnE hnF (-1) hx
  rwa [neg_smul, one_smul, sub_neg_eq_add] at h

/-! ### Integrality of the weights -/

/-- The weights of a module on which `E_i` and `F_i` are locally nilpotent are integral at `i`:
if `q` is not a root of unity and `x` is a non-zero vector of weight `wt`, then `d i` divides
`wt (root i)`, that is `K_i` acts on `x` as a power of `q_i`. -/
theorem dvd_weight_root (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (i : I)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    {wt : Λ →+ ℤ} {x : V} (hx : x ∈ weightSpace q R V wt) (hx0 : x ≠ 0) :
    (C.d i : ℤ) ∣ wt (R.root i) :=
  (isQuantumSl2Triple q R V i).dvd_of_apply_eq_zpow_smul (C.d_pos i).ne' hq
    (exists_toEnd_pow_apply_eq_zero hnE) (exists_toEnd_pow_apply_eq_zero hnF) hx0
    (hx (R.root i))

/-! ### Strings from lowest weight vectors -/

/-- On an integrable module, let `w` be killed by `F_i` with `K_i w = q_i ^ (-l) • w` and let
`n ≤ l`.  The shift by `-d` along the `i`-strings sends `E_i^(n) w` to `E_i^(n+d) w`, where
`E_i^(n) = E_i ^ n / [n]_(q_i)!`. -/
theorem stringShift_neg_dividedPowerInt_E (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0) (d : ℤ) {n l : ℕ} (hnl : n ≤ l) {w : V}
    (hF : F k q R i • w = 0)
    (hK : K k q R (R.root i) • w = (((q ^ C.d i) ^ (-(l : ℤ)) : kˣ) : k) • w) :
    stringShift q R V i (-d) (Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R V (E k q R i)) n w) =
      Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R V (E k q R i)) (n + d) w := by
  have h := isQuantumSl2Triple q R V i
  refine h.stringShift_neg_dividedPowerInt_apply hq (exists_toEnd_pow_apply_eq_zero hnE)
    (exists_toEnd_pow_apply_eq_zero hnF) (iSup_eigenspace_toEnd_K_root hV i) d hnl hF ?_
  have h1 := h.K'_apply_of_K_apply (v := w) hK
  rw [h1, ← Units.val_inv_eq_inv_val, ← zpow_neg, neg_neg]

/-- **The values of `ẽ_i` on the string of a lowest weight vector** (Kamnitzer–Tingley,
Comment 6.3).  On an integrable module, if `F_i w = 0` and `K_i w = q_i ^ (-l) • w`, then
`ẽ_i (E_i^(n) w) = E_i^(n+1) w` for `n ≤ l`, where `E_i^(n) = E_i ^ n / [n]_(q_i)!`. -/
theorem kashiwaraE_dividedPowerInt_E (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    {n l : ℕ} (hnl : n ≤ l) {w : V} (hF : F k q R i • w = 0)
    (hK : K k q R (R.root i) • w = (((q ^ C.d i) ^ (-(l : ℤ)) : kˣ) : k) • w) :
    kashiwaraE q R V i (Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R V (E k q R i)) n w) =
      Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R V (E k q R i)) (n + 1) w :=
  stringShift_neg_dividedPowerInt_E i hq hV hnE hnF 1 hnl hF hK

/-- **The values of `f̃_i` on the string of a lowest weight vector** (Kamnitzer–Tingley,
Comment 6.3).  On an integrable module, if `F_i w = 0` and `K_i w = q_i ^ (-l) • w`, then
`f̃_i (E_i^(n) w) = E_i^(n-1) w` for `n ≤ l`; the right side is `0` for `n = 0`. -/
theorem kashiwaraF_dividedPowerInt_E (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    {n l : ℕ} (hnl : n ≤ l) {w : V} (hF : F k q R i • w = 0)
    (hK : K k q R (R.root i) • w = (((q ^ C.d i) ^ (-(l : ℤ)) : kˣ) : k) • w) :
    kashiwaraF q R V i (Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R V (E k q R i)) n w) =
      Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R V (E k q R i)) (n - 1) w := by
  have h := stringShift_neg_dividedPowerInt_E i hq hV hnE hnF (-1) hnl hF hK
  rw [neg_neg] at h
  exact h

/-- On a module on which `E_i` and `F_i` are locally nilpotent, a non-zero weight vector killed
by `F_i` has a weight `wt` with
`wt (root i) = -(d i * l)` for a natural number `l`: `K_i` acts on it as `q_i ^ (-l)`. -/
theorem exists_weight_root_eq_of_F_smul_eq_zero (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (i : I)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    {wt : Λ →+ ℤ} {w : V} (hw : w ∈ weightSpace q R V wt)
    (hw0 : w ≠ 0) (hF : F k q R i • w = 0) : ∃ l : ℕ, wt (R.root i) = -((C.d i : ℤ) * l) := by
  obtain ⟨m, hm⟩ := dvd_weight_root hq i hnE hnF hw hw0
  have h := isQuantumSl2Triple q R V i
  have hK : toEnd q R V (K k q R (R.root i)) w = (((q ^ C.d i) ^ m : kˣ) : k) • w := by
    rw [toEnd_apply, hw (R.root i), hm, zpow_mul, zpow_natCast]
  have hm0 : m ≤ 0 := by
    by_contra hcon
    refine hw0 (h.swap.eq_zero_of_E_apply_eq_zero_of_neg (zpow_ne_one_of_not_root hq i)
      (exists_toEnd_pow_apply_eq_zero hnE) (m := -m) (by omega) ?_ hF)
    rw [h.K'_apply_of_K_apply hK, ← Units.val_inv_eq_inv_val, ← zpow_neg]
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm0)
  exact ⟨l, by rw [hm, ← hl]; ring⟩

/-- If `E_i` is locally nilpotent on a module, `F_i w = 0` and `K_i w = q_i ^ (-l) • w`, then
`E_i ^ (l + 1) w = 0`: the string of `w` has length at most `l`. -/
theorem E_pow_succ_smul_eq_zero (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0) {l : ℕ} {w : V} (hF : F k q R i • w = 0)
    (hK : K k q R (R.root i) • w = (((q ^ C.d i) ^ (-(l : ℤ)) : kˣ) : k) • w) :
    E k q R i ^ (l + 1) • w = 0 := by
  have h := isQuantumSl2Triple q R V i
  rw [← toEnd_pow_apply]
  refine h.swap.F_pow_succ_apply_eq_zero hq (exists_toEnd_pow_apply_eq_zero hnE) ?_ hF
  have h1 := h.K'_apply_of_K_apply (v := w) hK
  rw [h1, ← Units.val_inv_eq_inv_val, ← zpow_neg, neg_neg]

/-- **Kamnitzer–Tingley, Comment 6.3, for `ẽ_i`.**  On an integrable module, for every weight
vector `w` killed by `F_i` and every `n`, `ẽ_i (E_i^(n) w) = E_i^(n+1) w`, where
`E_i^(n) = E_i ^ n / [n]_(q_i)!`. -/
theorem kashiwaraE_dividedPowerInt_E_of_mem_weightSpace (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1)
    (i : I) (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    {wt : Λ →+ ℤ} {w : V} (hw : w ∈ weightSpace q R V wt)
    (hF : F k q R i • w = 0) (n : ℕ) :
    kashiwaraE q R V i (Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R V (E k q R i)) n w) =
      Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R V (E k q R i)) (n + 1) w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  obtain ⟨l, hl⟩ := exists_weight_root_eq_of_F_smul_eq_zero hq i hnE hnF hw hw0 hF
  have hK : K k q R (R.root i) • w = (((q ^ C.d i) ^ (-(l : ℤ)) : kˣ) : k) • w := by
    rw [hw (R.root i), hl, ← zpow_natCast q (C.d i), ← zpow_mul, mul_neg]
  rcases le_or_gt n l with hnl | hnl
  · exact kashiwaraE_dividedPowerInt_E i (zpow_ne_one_of_not_root hq i) hV hnE hnF hnl hF hK
  · have hEl : (toEnd q R V (E k q R i) ^ (l + 1)) w = 0 := by
      rw [toEnd_pow_apply]
      exact E_pow_succ_smul_eq_zero i (zpow_ne_one_of_not_root hq i) hnE hF hK
    rw [Crystal.dividedPowerInt_apply_eq_zero_of_pow _ _ hEl (by omega),
      Crystal.dividedPowerInt_apply_eq_zero_of_pow _ _ hEl (by omega), map_zero]

/-- **Kamnitzer–Tingley, Comment 6.3, for `f̃_i`.**  On an integrable module, for every weight
vector `w` killed by `F_i` and every `n` with `E_i^(n) w ≠ 0`,
`f̃_i (E_i^(n) w) = E_i^(n-1) w`, where `E_i^(n) = E_i ^ n / [n]_(q_i)!`; the right side is `0`
for `n = 0`. -/
theorem kashiwaraF_dividedPowerInt_E_of_mem_weightSpace (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1)
    (i : I) (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    {wt : Λ →+ ℤ} {w : V} (hw : w ∈ weightSpace q R V wt)
    (hF : F k q R i • w = 0) (n : ℕ)
    (hn : Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R V (E k q R i)) n w ≠ 0) :
    kashiwaraF q R V i (Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R V (E k q R i)) n w) =
      Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R V (E k q R i)) (n - 1) w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hn (map_zero _)
  obtain ⟨l, hl⟩ := exists_weight_root_eq_of_F_smul_eq_zero hq i hnE hnF hw hw0 hF
  have hK : K k q R (R.root i) • w = (((q ^ C.d i) ^ (-(l : ℤ)) : kˣ) : k) • w := by
    rw [hw (R.root i), hl, ← zpow_natCast q (C.d i), ← zpow_mul, mul_neg]
  rcases le_or_gt n l with hnl | hnl
  · exact kashiwaraF_dividedPowerInt_E i (zpow_ne_one_of_not_root hq i) hV hnE hnF hnl hF hK
  · have hEl : (toEnd q R V (E k q R i) ^ (l + 1)) w = 0 := by
      rw [toEnd_pow_apply]
      exact E_pow_succ_smul_eq_zero i (zpow_ne_one_of_not_root hq i) hnE hF hK
    exact absurd (Crystal.dividedPowerInt_apply_eq_zero_of_pow _ _ hEl (by omega)) hn

end Uq

variable {q R V}

/-! ### Products of integrable modules -/

section prod

variable {V' : Type*} [AddCommGroup V'] [Module k V'] [Module (Uq k q R) V']
  [IsScalarTower k (Uq k q R) V']

/-- The product of two modules of type 1 is of type 1. -/
theorem IsTypeOne.prod (hV : IsTypeOne q R V) (hV' : IsTypeOne q R V') :
    IsTypeOne q R (V × V') := by
  have h1 : (⨆ (wt : Λ →+ ℤ) (_ : ∀ i, (C.d i : ℤ) ∣ wt (R.root i)), weightSpace q R V wt) = ⊤ :=
    (isTypeOne_iff_iSup q R V).1 hV
  have h2 : (⨆ (wt : Λ →+ ℤ) (_ : ∀ i, (C.d i : ℤ) ∣ wt (R.root i)), weightSpace q R V' wt) = ⊤ :=
    (isTypeOne_iff_iSup q R V').1 hV'
  refine (isTypeOne_iff_iSup q R (V × V')).2 ?_
  rw [eq_top_iff, ← LinearMap.sup_range_inl_inr (R := k) (M := V) (M₂ := V')]
  refine sup_le ?_ ?_
  · rw [LinearMap.range_eq_map, ← h1, Submodule.map_iSup]
    refine iSup_le fun wt => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hwt => le_trans ?_ (le_iSup₂ (f := fun (wt : Λ →+ ℤ)
      (_ : ∀ i, (C.d i : ℤ) ∣ wt (R.root i)) => weightSpace q R (V × V') wt) wt hwt)
    rintro _ ⟨x, hx, rfl⟩
    exact Uq.map_mem_weightSpace (LinearMap.inl (Uq k q R) V V') hx
  · rw [LinearMap.range_eq_map, ← h2, Submodule.map_iSup]
    refine iSup_le fun wt => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hwt => le_trans ?_ (le_iSup₂ (f := fun (wt : Λ →+ ℤ)
      (_ : ∀ i, (C.d i : ℤ) ∣ wt (R.root i)) => weightSpace q R (V × V') wt) wt hwt)
    rintro _ ⟨x, hx, rfl⟩
    exact Uq.map_mem_weightSpace (LinearMap.inr (Uq k q R) V V') hx

omit [Module k V] [IsScalarTower k (Uq k q R) V] [Module k V'] [IsScalarTower k (Uq k q R) V'] in
/-- An element of `U_q(𝔤)` that is locally nilpotent on two modules is locally nilpotent on
their product. -/
theorem Uq.exists_pow_smul_eq_zero_prod {u : Uq k q R} (hu : ∀ v : V, ∃ N : ℕ, u ^ N • v = 0)
    (hu' : ∀ v : V', ∃ N : ℕ, u ^ N • v = 0) (x : V × V') : ∃ N : ℕ, u ^ N • x = 0 := by
  obtain ⟨N, hN⟩ := hu x.1
  obtain ⟨M, hM⟩ := hu' x.2
  refine ⟨M + N, Prod.ext ?_ ?_⟩
  · rw [Prod.smul_fst, Prod.fst_zero, pow_add, mul_smul, hN, smul_zero]
  · rw [Prod.smul_snd, Prod.snd_zero, add_comm, pow_add, mul_smul, hM, smul_zero]

/-- On the product of two integrable modules the shifts along the `i`-strings act on each
factor. -/
theorem Uq.stringShift_prod (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0)
    (hV' : IsTypeOne q R V')
    (hnE' : ∀ v : V', ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF' : ∀ v : V', ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (d : ℤ) (x : V × V') :
    Uq.stringShift q R (V × V') i d x =
      (Uq.stringShift q R V i d x.1, Uq.stringShift q R V' i d x.2) := by
  have hP := hV.prod hV'
  have hPE := Uq.exists_pow_smul_eq_zero_prod hnE hnE'
  have hPF := Uq.exists_pow_smul_eq_zero_prod hnF hnF'
  have h1 := Uq.stringShift_map i hq hP hPE hPF hV hnE hnF (LinearMap.fst (Uq k q R) V V') d x
  have h2 := Uq.stringShift_map i hq hP hPE hPF hV' hnE' hnF' (LinearMap.snd (Uq k q R) V V') d x
  exact Prod.ext h1.symm h2.symm

/-- On the product of two integrable modules `f̃_i` acts on each factor. -/
theorem Uq.kashiwaraF_prod (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0)
    (hV' : IsTypeOne q R V')
    (hnE' : ∀ v : V', ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF' : ∀ v : V', ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (x : V × V') :
    Uq.kashiwaraF q R (V × V') i x =
      (Uq.kashiwaraF q R V i x.1, Uq.kashiwaraF q R V' i x.2) :=
  Uq.stringShift_prod i hq hV hnE hnF hV' hnE' hnF' 1 x

/-- On the product of two integrable modules `ẽ_i` acts on each factor. -/
theorem Uq.kashiwaraE_prod (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0)
    (hV' : IsTypeOne q R V')
    (hnE' : ∀ v : V', ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF' : ∀ v : V', ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (x : V × V') :
    Uq.kashiwaraE q R (V × V') i x =
      (Uq.kashiwaraE q R V i x.1, Uq.kashiwaraE q R V' i x.2) :=
  Uq.stringShift_prod i hq hV hnE hnF hV' hnE' hnF' (-1) x

end prod

end QuantumGroup
