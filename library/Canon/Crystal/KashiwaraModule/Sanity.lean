/-
Tests for Kashiwara's operators on the modules of a quantum group.
-/
import Canon.Crystal.KashiwaraModule
import Canon.Lemmas.Crystal.KashiwaraModule
import Canon.Lemmas.Crystal.UqString
import Canon.Lemmas.Crystal.UqRootOfUnity
import Canon.Lemmas.Crystal.IntegrableUq
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.Crystal.ExtremalWord
import Canon.Lemmas.Crystal.ExtremalLongest

/-!
# Tests for Kashiwara's operators on the modules of a quantum group

The first part is about every integrable module `V` over `U_q(𝔤) = Uq k q R`: a module of type 1
(the sum of its weight spaces at the integral weights) on which `E_i` and `F_i` are locally
nilpotent, with `q_i = q ^ d i` not a root of unity.  There `f̃_i = Uq.kashiwaraF q R V i` and
`ẽ_i = Uq.kashiwaraE q R V i` have the values of the sources on the strings of the vectors killed
by `E_i` and on the strings of the vectors killed by `F_i`, they are the only operators with
these values, and they commute with the homomorphisms of modules.  Its last test leaves this
domain: where a quantum factorial `[m]_(q_i)!` vanishes, `q_i` is a root of unity, the divided
power `F_i^(m)` of the definition is zero and both operators are zero on every module.

The second part is about the module `V(λ) = IntegrableModule.RootForm C n` with `⟨h_i, λ⟩ = n i` and
highest weight vector `v_λ = vector C n`, a module over the quantum group of the root lattice
datum at `q = RatFunc.X`.  The generators act by `E_i = opE C n i`, `K_i = opK C n i` and
`F_i = opF C n i`, the action of `θ_i`, and `θ_i^(m)` is the divided power at `q_i = q ^ d i`.

The last tests follow Kamnitzer and Tingley, Lemma 6.10, for a Cartan datum of finite type: along
a reduced word `[i_k, …, i_1]` the vectors `F_{i_k}^(N_k) ⋯ F_{i_1}^(N_1) v_λ`
(`IntegrableModule.RootForm.extremalVector`), with `N_r = ⟨h_{i_r}, s_{i_(r-1)} ⋯ s_{i_1} λ⟩`, are
`f̃_{i_k} ^ N_k ⋯ f̃_{i_1} ^ N_1 v_λ` (`kashiwaraVector`), and the operators `ẽ_i` climb back to
`v_λ` (`kashiwaraClimb`); for a reduced word of the longest element this vector is the lowest
weight vector, and for quantum `sl₃` both formulas of the lemma are written out.
-/

namespace QuantumGroup

namespace KashiwaraModuleSanity

section Generic

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- The string decomposition on which both operators rest, for every integrable module: every
vector is in exactly one way a finite sum `∑ m, F_i^(m) u_m` with `u_m` a head of strings of
length at least `m`; the operator `f̃_i` sends it to `∑ m, F_i^(m+1) u_m` and `ẽ_i` sends it to
`∑ m, F_i^(m-1) u_m`.  So the default value of the definition is never used on an integrable
module. -/
theorem uq_string_decomposition (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) :
    Function.Bijective (Uq.stringSum q R V i 0) ∧
      Uq.kashiwaraF q R V i ∘ₗ Uq.stringSum q R V i 0 = Uq.stringSum q R V i 1 ∧
      Uq.kashiwaraE q R V i ∘ₗ Uq.stringSum q R V i 0 = Uq.stringSum q R V i (-1) :=
  ⟨Uq.stringSum_bijective i hq hV hnE hnF,
    Crystal.stringShift_comp_stringSum _ _ _ (Uq.stringSum_bijective i hq hV hnE hnF) 1,
    Crystal.stringShift_comp_stringSum _ _ _ (Uq.stringSum_bijective i hq hV hnE hnF) (-1)⟩

/-- The values of the source on the strings of an integrable module: if `E_i u = 0` and
`K_i u = q_i ^ l • u`, then `f̃_i (F_i^(m) u) = F_i^(m+1) u` and `ẽ_i (F_i^(m) u) = F_i^(m-1) u`
for `m ≤ l`, where `F_i^(m) = F_i ^ m / [m]_(q_i)!` and `F_i^(-1) = 0`. -/
theorem uq_kashiwara_string (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) {m l : ℕ} (hml : m ≤ l) {u : V}
    (hE : Uq.E k q R i • u = 0)
    (hK : Uq.K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) :
    Uq.kashiwaraF q R V i (Uq.dividedF q R V i m u) = Uq.dividedF q R V i (m + 1) u ∧
      Uq.kashiwaraE q R V i (Uq.dividedF q R V i m u) = Uq.dividedF q R V i (m - 1) u :=
  ⟨Uq.kashiwaraF_dividedF i hq hV hnE hnF hml hE hK,
    Uq.kashiwaraE_dividedF i hq hV hnE hnF hml hE hK⟩

/-- On the head of a string of an integrable module, `ẽ_i u = 0` and `f̃_i u = F_i u`. -/
theorem uq_kashiwara_head (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) {l : ℕ} {u : V}
    (hE : Uq.E k q R i • u = 0)
    (hK : Uq.K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) :
    Uq.kashiwaraE q R V i u = 0 ∧ Uq.kashiwaraF q R V i u = Uq.F k q R i • u :=
  ⟨Uq.kashiwaraE_apply_of_E_smul_eq_zero i hq hV hnE hnF hE hK,
    Uq.kashiwaraF_apply_of_E_smul_eq_zero i hq hV hnE hnF hE hK⟩

/-- Along the string of a head `u` with `K_i u = q_i ^ l • u`, the powers of `f̃_i` are the
divided powers of `F_i`, and `ẽ_i ^ m` undoes `f̃_i ^ m` for `m ≤ l`: the head is recovered from
the lowest vector `f̃_i ^ l u` of its string. -/
theorem uq_kashiwaraE_pow_kashiwaraF_pow (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) {l : ℕ} {u : V}
    (hE : Uq.E k q R i • u = 0)
    (hK : Uq.K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) {m : ℕ} (hml : m ≤ l) :
    (Uq.kashiwaraF q R V i ^ m) u = Uq.dividedF q R V i m u ∧
      (Uq.kashiwaraE q R V i ^ m) ((Uq.kashiwaraF q R V i ^ m) u) = u :=
  ⟨Uq.kashiwaraF_pow_apply i hq hV hnE hnF hE hK m,
    Uq.kashiwaraE_pow_kashiwaraF_pow_apply i hq hV hnE hnF hE hK hml⟩

/-- On an integrable module `f̃_i` is the only linear operator with the values
`f̃_i (F_i^(m) u) = F_i^(m+1) u` on the strings, and `ẽ_i` the only one with the values
`ẽ_i (F_i^(m) u) = F_i^(m-1) u`. -/
theorem uq_kashiwara_unique (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (T : Module.End k V) :
    ((∀ (m : ℕ) (u : V), u ∈ Uq.stringHead q R V i m →
        T (Uq.dividedF q R V i m u) = Uq.dividedF q R V i (m + 1) u) →
      T = Uq.kashiwaraF q R V i) ∧
    ((∀ (m : ℕ) (u : V), u ∈ Uq.stringHead q R V i m →
        T (Uq.dividedF q R V i m u) = Uq.dividedF q R V i (m + -1) u) →
      T = Uq.kashiwaraE q R V i) :=
  ⟨fun hT => Uq.eq_stringShift i hq hV hnE hnF 1 T hT,
    fun hT => Uq.eq_stringShift i hq hV hnE hnF (-1) T hT⟩

/-- The description from the lowest weight vectors (Kamnitzer–Tingley, Comment 6.3): on an
integrable module, for a weight vector `w` with `F_i w = 0`, `ẽ_i (E_i^(n) w) = E_i^(n+1) w` for
every `n`, and `f̃_i (E_i^(n) w) = E_i^(n-1) w` whenever `E_i^(n) w ≠ 0`; here
`E_i^(n) = E_i ^ n / [n]_(q_i)!` and `E_i^(-1) = 0`. -/
theorem uq_kashiwara_lowest (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (i : I)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) {wt : Λ →+ ℤ} {w : V}
    (hw : w ∈ weightSpace q R V wt) (hF : Uq.F k q R i • w = 0) (n : ℕ) :
    Uq.kashiwaraE q R V i
        (Crystal.dividedPowerInt (q ^ C.d i) (Uq.toEnd q R V (Uq.E k q R i)) n w) =
      Crystal.dividedPowerInt (q ^ C.d i) (Uq.toEnd q R V (Uq.E k q R i)) (n + 1) w ∧
    (Crystal.dividedPowerInt (q ^ C.d i) (Uq.toEnd q R V (Uq.E k q R i)) n w ≠ 0 →
      Uq.kashiwaraF q R V i
          (Crystal.dividedPowerInt (q ^ C.d i) (Uq.toEnd q R V (Uq.E k q R i)) n w) =
        Crystal.dividedPowerInt (q ^ C.d i) (Uq.toEnd q R V (Uq.E k q R i)) (n - 1) w) :=
  ⟨Uq.kashiwaraE_dividedPowerInt_E_of_mem_weightSpace hq i hV hnE hnF hw hF n,
    Uq.kashiwaraF_dividedPowerInt_E_of_mem_weightSpace hq i hV hnE hnF hw hF n⟩

/-- On an integrable module `f̃_i` lowers the weight by the simple root `α_i` and `ẽ_i` raises
it by `α_i`; the weight `α_i` is `R.pairing i`. -/
theorem uq_kashiwara_weight (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) {wt : Λ →+ ℤ} {x : V}
    (hx : x ∈ weightSpace q R V wt) :
    Uq.kashiwaraF q R V i x ∈ weightSpace q R V (wt - R.pairing i) ∧
      Uq.kashiwaraE q R V i x ∈ weightSpace q R V (wt + R.pairing i) :=
  ⟨Uq.kashiwaraF_mem_weightSpace i hq hV hnE hnF hx,
    Uq.kashiwaraE_mem_weightSpace i hq hV hnE hnF hx⟩

section

variable {V' : Type*} [AddCommGroup V'] [Module k V'] [Module (Uq k q R) V']
  [IsScalarTower k (Uq k q R) V']

/-- Kashiwara's operators are natural: a homomorphism of integrable modules over `U_q(𝔤)`
commutes with `f̃_i` and with `ẽ_i`. -/
theorem uq_kashiwara_map (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (hV' : IsTypeOne q R V')
    (hnE' : ∀ v : V', ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF' : ∀ v : V', ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (φ : V →ₗ[Uq k q R] V') (x : V) :
    Uq.kashiwaraF q R V' i (φ x) = φ (Uq.kashiwaraF q R V i x) ∧
      Uq.kashiwaraE q R V' i (φ x) = φ (Uq.kashiwaraE q R V i x) :=
  ⟨Uq.kashiwaraF_map i hq hV hnE hnF hV' hnE' hnF' φ x,
    Uq.kashiwaraE_map i hq hV hnE hnF hV' hnE' hnF' φ x⟩

/-- An integrable module that is not a highest weight module: on the product of two integrable
modules, which is integrable, `f̃_i` and `ẽ_i` act on each factor. -/
theorem uq_kashiwara_prod (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (hV' : IsTypeOne q R V')
    (hnE' : ∀ v : V', ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF' : ∀ v : V', ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (x : V × V') :
    IsTypeOne q R (V × V') ∧
      Uq.kashiwaraF q R (V × V') i x =
        (Uq.kashiwaraF q R V i x.1, Uq.kashiwaraF q R V' i x.2) ∧
      Uq.kashiwaraE q R (V × V') i x =
        (Uq.kashiwaraE q R V i x.1, Uq.kashiwaraE q R V' i x.2) :=
  ⟨hV.prod hV', Uq.kashiwaraF_prod i hq hV hnE hnF hV' hnE' hnF' x,
    Uq.kashiwaraE_prod i hq hV hnE hnF hV' hnE' hnF' x⟩

end

/-- Outside the domain of the sources: if a quantum factorial `[m]_(q_i)!` vanishes, then `q_i`
is a root of unity and the divided power `F_i^(m)` of the definition is zero; the string
decomposition is then bijective only for the zero module, and `f̃_i` and `ẽ_i` are zero on every
module. -/
theorem uq_kashiwara_eq_zero_of_qFactorial_eq_zero (i : I) {m : ℕ}
    (h : qFactorial (q ^ C.d i) m = 0) :
    (∃ N : ℕ, 0 < N ∧ ((q ^ C.d i : kˣ) : k) ^ N = 1) ∧ Uq.dividedF q R V i m = 0 ∧
      Uq.kashiwaraF q R V i = 0 ∧ Uq.kashiwaraE q R V i = 0 :=
  ⟨exists_pow_eq_one_of_qFactorial_eq_zero _ h, Uq.dividedF_eq_zero_of_qFactorial_eq_zero i h,
    Uq.stringShift_eq_zero_of_qFactorial_eq_zero i h 1,
    Uq.stringShift_eq_zero_of_qFactorial_eq_zero i h (-1)⟩

end Generic

section Integrable

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-- The tests of the first part apply to `V(λ)`, which is integrable: it is the sum of its weight
spaces at the integral weights, `E_i` and `F_i` act on it locally nilpotently, and
`q_i = q ^ d i` is not a root of unity at `q = RatFunc.X`.  So the string decomposition of the
definition is bijective on `V(λ)`, and there `f̃_i` and `ẽ_i` are the shifts by `1` and `-1`. -/
theorem integrableModule_string_decomposition (i : I) :
    Function.Bijective (Uq.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i 0) ∧
      Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
          (IntegrableModule.RootForm C n) i ∘ₗ
        Uq.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i 0 =
        Uq.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i 1 ∧
      Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
          (IntegrableModule.RootForm C n) i ∘ₗ
        Uq.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i 0 =
        Uq.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i (-1) :=
  uq_string_decomposition i (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i)
    (IntegrableModule.RootForm.isTypeOne C n) (IntegrableModule.RootForm.exists_E_pow_smul_eq_zero C n i)
    (IntegrableModule.RootForm.exists_F_pow_smul_eq_zero C n i)

/-- On `V(λ)` the operators `f̃_i` and `ẽ_i` are the only linear operators with the values of
the source on the strings: the uniqueness of the first part at the integrable module `V(λ)`. -/
theorem integrableModule_kashiwara_unique (i : I)
    (T : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n)) :
    ((∀ (l : ℕ) (u : IntegrableModule.RootForm C n),
        u ∈ Uq.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i l →
        T (Uq.dividedF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i l u) =
          Uq.dividedF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i (l + 1) u) →
      T = Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i) ∧
    ((∀ (l : ℕ) (u : IntegrableModule.RootForm C n),
        u ∈ Uq.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i l →
        T (Uq.dividedF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i l u) =
          Uq.dividedF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i (l + -1) u) →
      T = Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i) :=
  uq_kashiwara_unique i (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i)
    (IntegrableModule.RootForm.isTypeOne C n) (IntegrableModule.RootForm.exists_E_pow_smul_eq_zero C n i)
    (IntegrableModule.RootForm.exists_F_pow_smul_eq_zero C n i) T

/-- On `V(λ)`, for every weight `wt` of the torus, `f̃_i` maps the weight space of `wt` into
that of `wt - α_i` and `ẽ_i` maps it into that of `wt + α_i`. -/
theorem integrableModule_kashiwara_weight (i : I) (wt : (I →₀ ℤ) →+ ℤ)
    (x : IntegrableModule.RootForm C n)
    (hx : x ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) wt) :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
          (IntegrableModule.RootForm C n) i x ∈
        weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (IntegrableModule.RootForm C n)
          (wt - (RootDatum.rootLattice C).pairing i) ∧
      Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
          (IntegrableModule.RootForm C n) i x ∈
        weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (IntegrableModule.RootForm C n)
          (wt + (RootDatum.rootLattice C).pairing i) :=
  uq_kashiwara_weight i (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i)
    (IntegrableModule.RootForm.isTypeOne C n) (IntegrableModule.RootForm.exists_E_pow_smul_eq_zero C n i)
    (IntegrableModule.RootForm.exists_F_pow_smul_eq_zero C n i) hx

/-- Kashiwara's operators are natural on the modules `V(λ)`: a homomorphism `V(λ) → V(μ)` of
modules over the quantum group commutes with `f̃_i` and with `ẽ_i`. -/
theorem integrableModule_kashiwara_map (i : I)
    (φ : IntegrableModule.RootForm C n →ₗ[Uq (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)]
      IntegrableModule.RootForm C m) (x : IntegrableModule.RootForm C n) :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
          (IntegrableModule.RootForm C m) i (φ x) =
        φ (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i x) ∧
      Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
          (IntegrableModule.RootForm C m) i (φ x) =
        φ (Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i x) :=
  uq_kashiwara_map i (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i)
    (IntegrableModule.RootForm.isTypeOne C n) (IntegrableModule.RootForm.exists_E_pow_smul_eq_zero C n i)
    (IntegrableModule.RootForm.exists_F_pow_smul_eq_zero C n i) (IntegrableModule.RootForm.isTypeOne C m)
    (IntegrableModule.RootForm.exists_E_pow_smul_eq_zero C m i)
    (IntegrableModule.RootForm.exists_F_pow_smul_eq_zero C m i) φ x

/-- An integrable module that is not a highest weight module: the product `V(λ) × V(μ)` is the
sum of its weight spaces at the integral weights, and on it `f̃_i` and `ẽ_i` act on each
factor. -/
theorem integrableModule_prod_kashiwara (i : I)
    (x : IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) :
    IsTypeOne (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) ∧
      Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
          (IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) i x =
        (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i x.1,
          Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) (IntegrableModule.RootForm C m) i x.2) ∧
      Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
          (IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) i x =
        (Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i x.1,
          Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) (IntegrableModule.RootForm C m) i x.2) :=
  ⟨IntegrableModule.RootForm.isTypeOne_prod C n m, IntegrableModule.RootForm.kashiwaraF_prod C n m i x,
    IntegrableModule.RootForm.kashiwaraE_prod C n m i x⟩

/-- On the product `V(λ) × V(μ)` the pair `(v_λ, v_μ)` of highest weight vectors is killed by
`ẽ_i`, and `f̃_i` sends it to `(θ_i • v_λ, θ_i • v_μ)`; the vectors `(v_λ, 0)` and `(0, v_μ)` are
killed by every `ẽ_i` as well, so the vectors killed by all `ẽ_i` do not form a line. -/
theorem integrableModule_prod_kashiwara_vector (i : I) :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) i
        (IntegrableModule.RootForm.vector C n, IntegrableModule.RootForm.vector C m) = 0 ∧
      Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
          (IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) i
          (IntegrableModule.RootForm.vector C n, IntegrableModule.RootForm.vector C m) =
        (LusztigAlgebraB.theta C i • IntegrableModule.RootForm.vector C n,
          LusztigAlgebraB.theta C i • IntegrableModule.RootForm.vector C m) ∧
      Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) i (IntegrableModule.RootForm.vector C n, 0) = 0 ∧
      Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) i (0, IntegrableModule.RootForm.vector C m) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IntegrableModule.RootForm.kashiwaraE_prod, IntegrableModule.RootForm.kashiwaraE_vector,
      IntegrableModule.RootForm.kashiwaraE_vector, Prod.mk_zero_zero]
  · rw [IntegrableModule.RootForm.kashiwaraF_prod, IntegrableModule.RootForm.kashiwaraF_vector,
      IntegrableModule.RootForm.kashiwaraF_vector]
  · rw [IntegrableModule.RootForm.kashiwaraE_prod, IntegrableModule.RootForm.kashiwaraE_vector, map_zero,
      Prod.mk_zero_zero]
  · rw [IntegrableModule.RootForm.kashiwaraE_prod, IntegrableModule.RootForm.kashiwaraE_vector, map_zero,
      Prod.mk_zero_zero]

end Integrable

open IntegrableModule.RootForm
open IntegrableModule (counit opE opE_vector opF opK rep rep_E theta_pow_smul_vector_ne_zero)

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The string decomposition on which both operators rest: every vector of `V(λ)` is in exactly
one way a finite sum `∑ m, F_i^(m) u_m` with `u_m` a head of strings of length at least `m`; the
operator `f̃_i` sends it to `∑ m, F_i^(m+1) u_m` and `ẽ_i` sends it to `∑ m, F_i^(m-1) u_m`.  So
the default value of the definition is never used. -/
theorem string_decomposition (i : I) :
    Function.Bijective (stringSum C n i 0) ∧
      Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
          (IntegrableModule.RootForm C n) i ∘ₗ stringSum C n i 0 = stringSum C n i 1 ∧
      Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
          (IntegrableModule.RootForm C n) i ∘ₗ stringSum C n i 0 = stringSum C n i (-1) :=
  ⟨stringSum_zero_bijective C n i, kashiwaraF_comp_stringSum C n i,
    kashiwaraE_comp_stringSum C n i⟩

/-- `f̃_i (θ_i^(m) • u) = θ_i^(m+1) • u` when `E_i u = 0` and `K_i u = q_i ^ l • u` with
`m ≤ l`. -/
theorem kashiwaraF_string (i : I) (m l : ℕ) (hml : m ≤ l) (u : IntegrableModule.RootForm C n)
    (hE : opE C n i u = 0)
    (hK : opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u) :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) m • u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) (m + 1) • u :=
  kashiwaraF_dividedPower_smul C n i hml hE hK

/-- `ẽ_i (θ_i^(m+1) • u) = θ_i^(m) • u` when `E_i u = 0` and `K_i u = q_i ^ l • u` with
`m + 1 ≤ l`. -/
theorem kashiwaraE_string_succ (i : I) (m l : ℕ) (hml : m + 1 ≤ l) (u : IntegrableModule.RootForm C n)
    (hE : opE C n i u = 0)
    (hK : opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u) :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) (m + 1) • u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) m • u :=
  kashiwaraE_dividedPower_succ_smul C n i hml hE hK

/-- `ẽ_i u = 0` when `E_i u = 0` and `K_i u = q_i ^ l • u`: the term with `m = 0` is left
out. -/
theorem kashiwaraE_string_zero (i : I) (l : ℕ) (u : IntegrableModule.RootForm C n)
    (hE : opE C n i u = 0)
    (hK : opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u) :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i u = 0 :=
  kashiwaraE_apply_of_opE_eq_zero C n i hE hK

/-- `f̃_i u = θ_i • u` when `E_i u = 0` and `K_i u = q_i ^ l • u`. -/
theorem kashiwaraF_string_zero (i : I) (l : ℕ) (u : IntegrableModule.RootForm C n)
    (hE : opE C n i u = 0)
    (hK : opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u) :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i u = LusztigAlgebraB.theta C i • u :=
  kashiwaraF_apply_of_opE_eq_zero C n i hE hK

/-- `f̃_i` is the only linear operator with the values `f̃_i (θ_i^(m) • u) = θ_i^(m+1) • u` on
the strings. -/
theorem kashiwaraF_unique (i : I) (T : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n))
    (hT : ∀ (m l : ℕ) (u : IntegrableModule.RootForm C n), m ≤ l → opE C n i u = 0 →
      opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u →
      T (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) m • u) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) (m + 1) • u) :
    T = Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i :=
  eq_kashiwaraF C n i T hT

/-- `ẽ_i` is the only linear operator with the values `ẽ_i u = 0` and
`ẽ_i (θ_i^(m+1) • u) = θ_i^(m) • u` on the strings. -/
theorem kashiwaraE_unique (i : I) (T : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n))
    (hT0 : ∀ (l : ℕ) (u : IntegrableModule.RootForm C n), opE C n i u = 0 →
      opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u → T u = 0)
    (hT : ∀ (m l : ℕ) (u : IntegrableModule.RootForm C n), m + 1 ≤ l → opE C n i u = 0 →
      opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u →
      T (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) (m + 1) • u) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) m • u) :
    T = Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i :=
  eq_kashiwaraE C n i T hT0 hT

/-- The generator `E_i = opE C n i` entering the definition satisfies the relations of the
quantum group: `E_i v_λ = 0`; `E_i θ_j = θ_j E_i` for `j ≠ i`; and
`E_i θ_i - θ_i E_i = [⟨h_i, μ⟩]_(q_i)` on the vectors of weight `μ = λ - ν`, where
`⟨h_i, μ⟩ = n i - ∑ j, ν j * a i j`.  With it `f̃_i` follows the recipe of the source:
`f̃_i (θ_i^(m) • u) = θ_i^(m+1) • u` for `u` of weight `μ` with `E_i u = 0` and `m ≤ ⟨h_i, μ⟩`. -/
theorem opE_relations_and_kashiwaraF_string (i : I) :
    opE C n i (vector C n) = 0 ∧
      (∀ (j : I) (x : IntegrableModule.RootForm C n), j ≠ i →
        opE C n i (LusztigAlgebraB.theta C j • x) = LusztigAlgebraB.theta C j • opE C n i x) ∧
      (∀ (ν : I →₀ ℕ) (x : IntegrableModule.RootForm C n), x ∈ IntegrableModule.RootForm.weightSpace C n ν →
        opE C n i (LusztigAlgebraB.theta C i • x) - LusztigAlgebraB.theta C i • opE C n i x =
          qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            ((n i : ℤ) - ν.sum fun j k => (k : ℤ) * C.cartan i j) • x) ∧
      ∀ (ν : I →₀ ℕ) (m : ℕ) (u : IntegrableModule.RootForm C n), u ∈ IntegrableModule.RootForm.weightSpace C n ν →
        opE C n i u = 0 → (m : ℤ) ≤ (n i : ℤ) - ν.sum (fun j k => (k : ℤ) * C.cartan i j) →
        Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i
            (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (LusztigAlgebraB.theta C i) m • u) =
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (LusztigAlgebraB.theta C i) (m + 1) • u :=
  ⟨opE_vector C n i, fun _ x h => opE_theta_smul_of_ne C n h x,
    fun _ _ hx => opE_theta_smul_sub_of_mem_weightSpace C n i hx,
    fun _ _ _ hu hE hm => kashiwaraF_dividedPower_smul_of_mem_weightSpace C n i hu hE hm⟩

/-- The generator `K_i = opK C n i` entering the definition acts on the vectors of weight
`μ = λ - ν` as `q_i ^ ⟨h_i, μ⟩`, where `⟨h_i, μ⟩ = n i - ∑ j, ν j * a i j`.  With it `ẽ_i` follows
the recipe of the source: `ẽ_i u = 0` and `ẽ_i (θ_i^(m+1) • u) = θ_i^(m) • u` for `u` of weight
`μ` with `E_i u = 0` and `m + 1 ≤ ⟨h_i, μ⟩`. -/
theorem opK_weight_and_kashiwaraE_string (i : I) (ν : I →₀ ℕ) (u : IntegrableModule.RootForm C n)
    (hu : u ∈ IntegrableModule.RootForm.weightSpace C n ν) :
    opK C n i u =
        (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
          ((n i : ℤ) - ν.sum fun j k => (k : ℤ) * C.cartan i j) : (RatFunc ℚ)ˣ) :
            RatFunc ℚ) • u ∧
      (opE C n i u = 0 → Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i u = 0 ∧
        ∀ m : ℕ, (m : ℤ) + 1 ≤ (n i : ℤ) - ν.sum (fun j k => (k : ℤ) * C.cartan i j) →
          Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i
              (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
                (LusztigAlgebraB.theta C i) (m + 1) • u) =
            dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (LusztigAlgebraB.theta C i) m • u) :=
  ⟨opK_eq_val_zpow_of_mem_weightSpace C n i hu, fun hE =>
    ⟨kashiwaraE_apply_of_mem_weightSpace C n i hu hE,
      fun _ hm => kashiwaraE_dividedPower_succ_smul_of_mem_weightSpace C n i hu hE hm⟩⟩

/-- The recipe for `f̃_i` does not depend on how the action of `E_i` is constructed.  Let `E` be
any linear operator on `V(λ)` with `E v_λ = 0`, `E θ_j = θ_j E` for `j ≠ i` and
`E θ_i - θ_i E = [⟨h_i, μ⟩]_(q_i)` on the vectors of weight `μ = λ - ν`, where
`⟨h_i, μ⟩ = n i - ∑ j, ν j * a i j`.  If `u` has weight `μ`, `E u = 0` and `m ≤ ⟨h_i, μ⟩`, then
`f̃_i (θ_i^(m) • u) = θ_i^(m+1) • u`. -/
theorem kashiwaraF_string_of_relations (i : I)
    (E : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n)) (hv : E (vector C n) = 0)
    (hne : ∀ (j : I) (x : IntegrableModule.RootForm C n), j ≠ i →
      E (LusztigAlgebraB.theta C j • x) = LusztigAlgebraB.theta C j • E x)
    (hi : ∀ (ν : I →₀ ℕ) (x : IntegrableModule.RootForm C n), x ∈ IntegrableModule.RootForm.weightSpace C n ν →
      E (LusztigAlgebraB.theta C i • x) - LusztigAlgebraB.theta C i • E x =
        qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          ((n i : ℤ) - ν.sum fun j k => (k : ℤ) * C.cartan i j) • x)
    (ν : I →₀ ℕ) (m : ℕ) (u : IntegrableModule.RootForm C n)
    (hu : u ∈ IntegrableModule.RootForm.weightSpace C n ν) (hE : E u = 0)
    (hm : (m : ℤ) ≤ (n i : ℤ) - ν.sum fun j k => (k : ℤ) * C.cartan i j) :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) m • u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) (m + 1) • u := by
  rw [eq_opE C n i E hv hne hi] at hE
  exact kashiwaraF_dividedPower_smul_of_mem_weightSpace C n i hu hE hm

/-- The recipe for `ẽ_i` does not depend on how the action of `E_i` is constructed.  Let `E` be
any linear operator on `V(λ)` with `E v_λ = 0`, `E θ_j = θ_j E` for `j ≠ i` and
`E θ_i - θ_i E = [⟨h_i, μ⟩]_(q_i)` on the vectors of weight `μ = λ - ν`, where
`⟨h_i, μ⟩ = n i - ∑ j, ν j * a i j`.  If `u` has weight `μ` and `E u = 0`, then `ẽ_i u = 0`, and
`ẽ_i (θ_i^(m+1) • u) = θ_i^(m) • u` for `m + 1 ≤ ⟨h_i, μ⟩`. -/
theorem kashiwaraE_string_of_relations (i : I)
    (E : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n)) (hv : E (vector C n) = 0)
    (hne : ∀ (j : I) (x : IntegrableModule.RootForm C n), j ≠ i →
      E (LusztigAlgebraB.theta C j • x) = LusztigAlgebraB.theta C j • E x)
    (hi : ∀ (ν : I →₀ ℕ) (x : IntegrableModule.RootForm C n), x ∈ IntegrableModule.RootForm.weightSpace C n ν →
      E (LusztigAlgebraB.theta C i • x) - LusztigAlgebraB.theta C i • E x =
        qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          ((n i : ℤ) - ν.sum fun j k => (k : ℤ) * C.cartan i j) • x)
    (ν : I →₀ ℕ) (u : IntegrableModule.RootForm C n) (hu : u ∈ IntegrableModule.RootForm.weightSpace C n ν)
    (hE : E u = 0) :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i u = 0 ∧
      ∀ m : ℕ, (m : ℤ) + 1 ≤ (n i : ℤ) - ν.sum (fun j k => (k : ℤ) * C.cartan i j) →
        Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i
            (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (LusztigAlgebraB.theta C i) (m + 1) • u) =
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (LusztigAlgebraB.theta C i) m • u := by
  rw [eq_opE C n i E hv hne hi] at hE
  exact ⟨kashiwaraE_apply_of_mem_weightSpace C n i hu hE,
    fun _ hm => kashiwaraE_dividedPower_succ_smul_of_mem_weightSpace C n i hu hE hm⟩

/-- `ẽ_i v_λ = 0`. -/
theorem kashiwaraE_vector (i : I) : Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ)
    RatFunc.X_ne_zero) (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i (vector C n) = 0 :=
  IntegrableModule.RootForm.kashiwaraE_vector C n i

/-- `f̃_i v_λ = θ_i • v_λ`. -/
theorem kashiwaraF_vector (i : I) :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i (vector C n) = LusztigAlgebraB.theta C i • vector C n :=
  IntegrableModule.RootForm.kashiwaraF_vector C n i

/-- `f̃_i ^ k v_λ = θ_i^(k) • v_λ`: the string through the highest weight vector consists of
the divided powers. -/
theorem kashiwaraF_pow_vector (i : I) (k : ℕ) :
    (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i ^ k) (vector C n) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) k • vector C n :=
  IntegrableModule.RootForm.kashiwaraF_pow_vector C n i k

/-- `f̃_i ^ 2 v_λ = θ_i ^ 2 / (q_i + q_i⁻¹) • v_λ`, which is not `θ_i ^ 2 • v_λ`. -/
theorem kashiwaraF_pow_two_vector (i : I) :
    (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i ^ 2) (vector C n) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i + ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        LusztigAlgebraB.theta C i ^ 2 • vector C n :=
  IntegrableModule.RootForm.kashiwaraF_pow_two_vector C n i

/-- The string through `v_λ` stops after `n i = ⟨h_i, λ⟩` steps: `f̃_i ^ (n i + 1) v_λ = 0`. -/
theorem kashiwaraF_pow_vector_eq_zero (i : I) :
    (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i ^ (n i + 1)) (vector C n) = 0 :=
  IntegrableModule.RootForm.kashiwaraF_pow_vector_eq_zero C n i

/-- The string through `v_λ` has length `n i = ⟨h_i, λ⟩`: `f̃_i ^ k v_λ ≠ 0` for `k ≤ n i`. -/
theorem kashiwaraF_pow_vector_ne_zero (i : I) (k : ℕ) (hk : k ≤ n i) :
    (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i ^ k) (vector C n) ≠ 0 :=
  IntegrableModule.RootForm.kashiwaraF_pow_vector_ne_zero C n i hk

/-- `ẽ_i` undoes `f̃_i` along the string through `v_λ`: `ẽ_i f̃_i ^ (k+1) v_λ = f̃_i ^ k v_λ` for
`k < n i`. -/
theorem kashiwaraE_kashiwaraF_pow_vector (i : I) (k : ℕ) (hk : k < n i) :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i ((Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ)
        RatFunc.X_ne_zero) (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i ^ (k + 1))
        (vector C n)) =
      (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i ^ k) (vector C n) :=
  IntegrableModule.RootForm.kashiwaraE_kashiwaraF_pow_vector C n i hk

/-- `f̃_i (θ_j • v_λ) = θ_i θ_j • v_λ` for `j ≠ i`. -/
theorem kashiwaraF_theta_smul_vector_of_ne (i j : I) (h : j ≠ i) :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i (LusztigAlgebraB.theta C j • vector C n) =
      (LusztigAlgebraB.theta C i * LusztigAlgebraB.theta C j) • vector C n :=
  IntegrableModule.RootForm.kashiwaraF_theta_smul_vector_of_ne C n h

/-- `ẽ_i (θ_j • v_λ) = 0` for `j ≠ i`. -/
theorem kashiwaraE_theta_smul_vector_of_ne (i j : I) (h : j ≠ i) :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i (LusztigAlgebraB.theta C j • vector C n) = 0 :=
  IntegrableModule.RootForm.kashiwaraE_theta_smul_vector_of_ne C n h

/-- `f̃_i (f̃_j v_λ) = θ_i θ_j • v_λ` for `j ≠ i`. -/
theorem kashiwaraF_kashiwaraF_vector_of_ne (i j : I) (h : j ≠ i) :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ)
        RatFunc.X_ne_zero) (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) j (vector C n)) =
      (LusztigAlgebraB.theta C i * LusztigAlgebraB.theta C j) • vector C n :=
  IntegrableModule.RootForm.kashiwaraF_kashiwaraF_vector_of_ne C n h

/-- `ẽ_i (θ_i θ_j • v_λ) = θ_j • v_λ` for `j ≠ i` when `n i ≥ 1`. -/
theorem kashiwaraE_theta_mul_theta_smul_vector (i j : I) (h : j ≠ i) (hi : 1 ≤ n i) :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i ((LusztigAlgebraB.theta C i * LusztigAlgebraB.theta C j) • vector C
        n) =
      LusztigAlgebraB.theta C j • vector C n :=
  IntegrableModule.RootForm.kashiwaraE_theta_mul_theta_smul_vector C n h (Nat.le_add_right_of_le hi)

/-- `ẽ_i (θ_j θ_i • v_λ) = (q_i + q_i⁻¹)⁻¹ • θ_j • v_λ` for `j ≠ i` with `n i = 1` and
`a i j = -1`: here the string decomposition is not the monomial itself. -/
theorem kashiwaraE_theta_mul_theta_smul_vector_swap (i j : I) (h : j ≠ i) (hn : n i = 1)
    (ha : C.cartan i j = -1) :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i ((LusztigAlgebraB.theta C j * LusztigAlgebraB.theta C i) • vector C
        n) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i + ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        LusztigAlgebraB.theta C j • vector C n :=
  IntegrableModule.RootForm.kashiwaraE_theta_mul_theta_smul_vector' C n h hn ha

/-- `f̃_i` is not the generator `F_i` when `n i ≥ 2`. -/
theorem kashiwaraF_ne_opF (i : I) (hn : 2 ≤ n i) : Uq.kashiwaraF
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
    (IntegrableModule.RootForm C n) i ≠ opF C n i :=
  IntegrableModule.RootForm.kashiwaraF_ne_opF C n i hn

/-- `ẽ_i` is not the generator `E_i` when `n i ≥ 2`. -/
theorem kashiwaraE_ne_opE (i : I) (hn : 2 ≤ n i) : Uq.kashiwaraE
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
    (IntegrableModule.RootForm C n) i ≠ opE C n i :=
  IntegrableModule.RootForm.kashiwaraE_ne_opE C n i hn

/-- `f̃_i` maps the vectors of weight `λ - ν` to vectors of weight `λ - ν - α_i`. -/
theorem kashiwaraF_weight (i : I) (ν : I →₀ ℕ) (x : IntegrableModule.RootForm C n)
    (hx : x ∈ IntegrableModule.RootForm.weightSpace C n ν) :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i x ∈ IntegrableModule.RootForm.weightSpace C n (ν + Finsupp.single i 1) :=
  kashiwaraF_mem_weightSpace C n i hx

/-- `ẽ_i` maps the vectors of weight `λ - ν - α_i` to vectors of weight `λ - ν`. -/
theorem kashiwaraE_weight (i : I) (ν : I →₀ ℕ) (x : IntegrableModule.RootForm C n)
    (hx : x ∈ IntegrableModule.RootForm.weightSpace C n (ν + Finsupp.single i 1)) :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i x ∈ IntegrableModule.RootForm.weightSpace C n ν :=
  kashiwaraE_mem_weightSpace C n i hx

/-- `ẽ_i` kills the vectors of weight `λ - ν` when `α_i` does not occur in `ν`. -/
theorem kashiwaraE_weight_zero (i : I) (ν : I →₀ ℕ) (x : IntegrableModule.RootForm C n)
    (hx : x ∈ IntegrableModule.RootForm.weightSpace C n ν) (hν : ν i = 0) : Uq.kashiwaraE
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i x = 0 :=
  kashiwaraE_eq_zero_of_mem_weightSpace C n i hx hν

/-- The coefficient of `v_λ` in `f̃_i x` is zero. -/
theorem counit_kashiwaraF_eq_zero (i : I) (x : IntegrableModule.RootForm C n) :
    counit C n (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i x) = 0 :=
  counit_kashiwaraF C n i x

/-- In rank one (type `A₁`, the quantum group of `𝔰𝔩₂`) with `⟨h, λ⟩ = 2`, the module of
dimension three: `f̃ ^ 2 v_λ = θ ^ 2 / (q + q⁻¹) • v_λ`. -/
theorem typeA_one_kashiwaraF_pow_two_vector :
    (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1))
        (IntegrableModule.RootForm (CartanDatum.typeA 1) (fun _ => 2)) 0 ^ 2)
        (vector (CartanDatum.typeA 1) (fun _ => 2)) =
      ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹)⁻¹ •
        LusztigAlgebraB.theta (CartanDatum.typeA 1) 0 ^ 2 •
          vector (CartanDatum.typeA 1) (fun _ => 2) := by
  have h := IntegrableModule.RootForm.kashiwaraF_pow_two_vector (CartanDatum.typeA 1) (fun _ => 2) 0
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rwa [hd, pow_one] at h

/-- In rank one with `⟨h, λ⟩ = 2`: `f̃ ^ 2 v_λ ≠ 0` and `f̃ ^ 3 v_λ = 0`. -/
theorem typeA_one_kashiwaraF_pow_vector :
    (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1))
        (IntegrableModule.RootForm (CartanDatum.typeA 1) (fun _ => 2)) 0 ^ 2)
        (vector (CartanDatum.typeA 1) (fun _ => 2)) ≠ 0 ∧
      (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1))
          (IntegrableModule.RootForm (CartanDatum.typeA 1) (fun _ => 2)) 0 ^ 3)
        (vector (CartanDatum.typeA 1) (fun _ => 2)) = 0 :=
  ⟨IntegrableModule.RootForm.kashiwaraF_pow_vector_ne_zero (CartanDatum.typeA 1) (fun _ => 2) 0 le_rfl,
    IntegrableModule.RootForm.kashiwaraF_pow_vector_eq_zero (CartanDatum.typeA 1) (fun _ => 2) 0⟩

/-- In type `A₂` (the quantum group of `𝔰𝔩₃`) with `λ = ω_0 + ω_1`, the adjoint
representation: `f̃_0 (f̃_1 v_λ) = θ_0 θ_1 • v_λ`, which is not zero. -/
theorem typeA_two_kashiwaraF_kashiwaraF_vector :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 2))
        (IntegrableModule.RootForm (CartanDatum.typeA 2) (fun _ => 1)) 0
        (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 2))
            (IntegrableModule.RootForm (CartanDatum.typeA 2) (fun _ => 1)) 1
          (vector (CartanDatum.typeA 2) (fun _ => 1))) =
      (LusztigAlgebraB.theta (CartanDatum.typeA 2) 0 *
          LusztigAlgebraB.theta (CartanDatum.typeA 2) 1) •
        vector (CartanDatum.typeA 2) (fun _ => 1) ∧
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 2))
        (IntegrableModule.RootForm (CartanDatum.typeA 2) (fun _ => 1)) 0
        (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 2))
            (IntegrableModule.RootForm (CartanDatum.typeA 2) (fun _ => 1)) 1
          (vector (CartanDatum.typeA 2) (fun _ => 1))) ≠ 0 := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have h := IntegrableModule.RootForm.kashiwaraF_kashiwaraF_vector_of_ne (CartanDatum.typeA 2)
    (fun _ => 1) h01
  refine ⟨h, ?_⟩
  rw [h]
  exact theta_mul_theta_smul_vector_ne_zero (CartanDatum.typeA 2) (fun _ => 1) h01 le_rfl
    (Nat.le_add_right 1 _)

/-- In type `A₂` with `λ = ω_0 + ω_1`: `f̃_0 (f̃_0 v_λ) = 0`. -/
theorem typeA_two_kashiwaraF_kashiwaraF_vector_eq_zero :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 2))
        (IntegrableModule.RootForm (CartanDatum.typeA 2) (fun _ => 1)) 0
        (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 2))
            (IntegrableModule.RootForm (CartanDatum.typeA 2) (fun _ => 1)) 0
          (vector (CartanDatum.typeA 2) (fun _ => 1))) = 0 := by
  have h := IntegrableModule.RootForm.kashiwaraF_pow_vector_eq_zero (CartanDatum.typeA 2) (fun _ => 1) 0
  rwa [pow_succ, pow_one, Module.End.mul_apply] at h

/-- In type `A₂` with `λ = ω_0 + ω_1`: `ẽ_1 (f̃_0 (f̃_1 v_λ)) = (q + q⁻¹)⁻¹ • f̃_0 v_λ`.  It is not
zero, although its coefficient vanishes at `q = 0`. -/
theorem typeA_two_kashiwaraE_kashiwaraF_kashiwaraF_vector :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 2))
        (IntegrableModule.RootForm (CartanDatum.typeA 2) (fun _ => 1)) 1
        (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 2))
            (IntegrableModule.RootForm (CartanDatum.typeA 2) (fun _ => 1)) 0
          (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice (CartanDatum.typeA 2))
              (IntegrableModule.RootForm (CartanDatum.typeA 2) (fun _ => 1)) 1
            (vector (CartanDatum.typeA 2) (fun _ => 1)))) =
      ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹)⁻¹ •
        Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 2))
            (IntegrableModule.RootForm (CartanDatum.typeA 2) (fun _ => 1)) 0
          (vector (CartanDatum.typeA 2) (fun _ => 1)) := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have h10 : (0 : Fin 2) ≠ 1 := by decide
  have h := IntegrableModule.RootForm.kashiwaraE_theta_mul_theta_smul_vector' (CartanDatum.typeA 2)
    (fun _ => 1) h10 rfl (by decide)
  have hd : (CartanDatum.typeA 2).d 1 = 1 := rfl
  rw [hd, pow_one] at h
  rw [IntegrableModule.RootForm.kashiwaraF_kashiwaraF_vector_of_ne (CartanDatum.typeA 2) (fun _ => 1) h01,
    IntegrableModule.RootForm.kashiwaraF_vector, h]

/-- In type `B₂`, where `q_1 = q ^ 2`, with `⟨h_1, λ⟩ = 2`:
`f̃_1 ^ 2 v_λ = θ_1 ^ 2 / (q ^ 2 + q ^ (-2)) • v_λ`.  The divided powers are taken at `q_1`, not
at `q`: this vector is not `θ_1 ^ 2 / (q + q⁻¹) • v_λ`. -/
theorem typeB2_kashiwaraF_pow_two_vector :
    (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice CartanDatum.typeB2)
        (IntegrableModule.RootForm CartanDatum.typeB2 (fun _ => 2)) 1 ^ 2)
        (vector CartanDatum.typeB2 (fun _ => 2)) =
        ((RatFunc.X : RatFunc ℚ) ^ 2 + ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹)⁻¹ •
          LusztigAlgebraB.theta CartanDatum.typeB2 1 ^ 2 •
            vector CartanDatum.typeB2 (fun _ => 2) ∧
      (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice CartanDatum.typeB2)
          (IntegrableModule.RootForm CartanDatum.typeB2 (fun _ => 2)) 1 ^ 2)
          (vector CartanDatum.typeB2 (fun _ => 2)) ≠
        ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹)⁻¹ •
          LusztigAlgebraB.theta CartanDatum.typeB2 1 ^ 2 •
            vector CartanDatum.typeB2 (fun _ => 2) := by
  have h := IntegrableModule.RootForm.kashiwaraF_pow_two_vector CartanDatum.typeB2 (fun _ => 2) 1
  have hd : CartanDatum.typeB2.d 1 = 2 := rfl
  rw [hd] at h
  refine ⟨h, fun h0 => ?_⟩
  rw [h] at h0
  have h1 : (((RatFunc.X : RatFunc ℚ) ^ 2 + ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹)⁻¹ -
      ((RatFunc.X : RatFunc ℚ) + (RatFunc.X : RatFunc ℚ)⁻¹)⁻¹) •
      LusztigAlgebraB.theta CartanDatum.typeB2 1 ^ 2 • vector CartanDatum.typeB2 (fun _ => 2) =
      0 := by
    rw [sub_smul, h0, sub_self]
  rcases smul_eq_zero.mp h1 with h2 | h2
  · have h3 := X_pow_add_inv_ne (m := 1) (n := 2) (by norm_num)
    rw [pow_one] at h3
    exact h3 (inv_injective (sub_eq_zero.mp h2)).symm
  · exact theta_pow_smul_vector_ne_zero CartanDatum.typeB2 (fun _ => 2) 1 (k := 2) le_rfl h2

/-! ### The lowest weight vector

Kamnitzer and Tingley, Lemma 6.10: in finite type the lowest weight vector is reached from the
highest weight vector by Kashiwara's operators along a reduced word of the longest element. -/

/-- The vector `f̃_{i_k} ^ N_k ⋯ f̃_{i_1} ^ N_1 v_λ` of the word `[i_k, …, i_1]`, where
`N_r = ⟨h_{i_r}, s_{i_(r-1)} ⋯ s_{i_1} λ⟩` is the number of Proposition 5.7 of Kamnitzer and
Tingley (`IntegrableModule.RootForm.extremalWeight`; a negative number is read as `0`, which does
not occur along a reduced word of a Cartan datum of finite type). -/
noncomputable def kashiwaraVector : List I → IntegrableModule.RootForm C n
  | [] => vector C n
  | i :: l =>
    (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
      (IntegrableModule.RootForm C n) i ^ (IntegrableModule.RootForm.extremalWeight C n l i).toNat)
      (kashiwaraVector l)

/-- The operator `ẽ_{i_1} ^ N_1 ⋯ ẽ_{i_k} ^ N_k` of the word `[i_k, …, i_1]`, with the numbers
`N_r = ⟨h_{i_r}, s_{i_(r-1)} ⋯ s_{i_1} λ⟩` of `kashiwaraVector`: the operators `ẽ` of the
letters in the opposite order, `ẽ_{i_k} ^ N_k` acting first. -/
noncomputable def kashiwaraClimb : List I → Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n)
  | [] => 1
  | i :: l =>
    kashiwaraClimb l *
      Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) i ^ (IntegrableModule.RootForm.extremalWeight C n l i).toNat

section Extremal

variable [Fintype I] [DecidableEq I]

/-- Kamnitzer–Tingley, Lemma 6.10 (11), in finite type, one step along a reduced word: if
`[j, i_k, …, i_1]` is reduced and `x = F_{i_k}^(N_k) ⋯ F_{i_1}^(N_1) v_λ` is the vector of
`[i_k, …, i_1]`, then `f̃_j ^ N x` is the vector `F_j^(N) x` of `[j, i_k, …, i_1]`, where
`N = ⟨h_j, s_{i_k} ⋯ s_{i_1} λ⟩`, and `ẽ_j ^ N` brings it back to `x`.  So the vector of a
reduced word is `f̃_{i_k} ^ N_k ⋯ f̃_{i_1} ^ N_1 v_λ`. -/
theorem kashiwara_pow_extremalVector (hC : C.IsFiniteType) {l : List I} {j : I}
    (hl : C.IsReducedWord (j :: l)) :
    (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) j ^ (IntegrableModule.RootForm.extremalWeight C n l j).toNat)
        (IntegrableModule.RootForm.extremalVector C n l) =
      IntegrableModule.RootForm.extremalVector C n (j :: l) ∧
    (Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) j ^ (IntegrableModule.RootForm.extremalWeight C n l j).toNat)
        (IntegrableModule.RootForm.extremalVector C n (j :: l)) =
      IntegrableModule.RootForm.extremalVector C n l := by
  obtain ⟨ν, hmem, hwt, -⟩ := IntegrableModule.RootForm.prod_braidOp_extremalVector C n hC
    (CartanDatum.IsReducedWord.of_append_right (u := [j]) C hl)
  obtain ⟨hE, hN, -⟩ := IntegrableModule.RootForm.extremalVector_cons C n hC hl
  have hE' : opE C n j (IntegrableModule.RootForm.extremalVector C n l) = 0 := by
    change rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ _ = _ at hE
    rwa [rep_E] at hE
  have hx : IntegrableModule.RootForm.extremalVector C n (j :: l) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
        (LusztigAlgebraB.theta C j) (IntegrableModule.RootForm.extremalWeight C n l j).toNat •
        IntegrableModule.RootForm.extremalVector C n l := by
    change dividedPowerB _ (Uq.F _ _ _ j) _ • _ = _
    rw [dividedPower_F_smul, dividedPower_opF_apply]
  refine ⟨?_, ?_⟩
  · have h := kashiwaraF_pow_dividedPower_smul C n j
      (IntegrableModule.RootForm.extremalWeight C n l j).toNat 0 hmem hE'
    rw [dividedPower_zero, one_smul, add_zero] at h
    rw [hx]
    exact h
  · rw [hx]
    refine kashiwaraE_pow_dividedPower_smul C n j hmem hE' _ ?_
    rw [Int.toNat_of_nonneg hN, hwt j]

/-- Kamnitzer–Tingley, Lemma 6.10 (11), along every reduced word of a Cartan datum of finite
type: the monomial in the operators `f̃_i` is the monomial in the divided powers of the `F_i`,
`f̃_{i_k} ^ N_k ⋯ f̃_{i_1} ^ N_1 v_λ = F_{i_k}^(N_k) ⋯ F_{i_1}^(N_1) v_λ`. -/
theorem kashiwaraVector_eq_extremalVector (hC : C.IsFiniteType) {l : List I}
    (hl : C.IsReducedWord l) :
    kashiwaraVector C n l = IntegrableModule.RootForm.extremalVector C n l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hl' := CartanDatum.IsReducedWord.of_append_right (u := [i]) C hl
    rw [← (kashiwara_pow_extremalVector C n hC hl).1, ← ih hl']
    rfl

/-- Kamnitzer–Tingley, Lemma 6.10 (11), in finite type: for a reduced word `[i_m, …, i_1]` of
the longest element of the Weyl group the vector `f̃_{i_m} ^ N_m ⋯ f̃_{i_1} ^ N_1 v_λ` is the
lowest weight vector `F_{i_m}^(N_m) ⋯ F_{i_1}^(N_1) v_λ` of `V(λ)`: it is not zero and every
`F_j` kills it. -/
theorem kashiwaraVector_of_isLongestWord (hC : C.IsFiniteType) {l : List I}
    (hl : C.IsLongestWord l) (j : I) :
    kashiwaraVector C n l = IntegrableModule.RootForm.extremalVector C n l ∧
      kashiwaraVector C n l ≠ 0 ∧
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) j • kashiwaraVector C n l = 0 := by
  have h := kashiwaraVector_eq_extremalVector C n hC hl.1
  have h2 := IntegrableModule.RootForm.extremalVector_of_isLongestWord C n hC hl j
  rw [h]
  exact ⟨rfl, h2.1, h2.2.1⟩

/-- Kamnitzer–Tingley, Lemma 6.10 (12), in finite type: along a reduced word `[i_k, …, i_1]`
the operators `ẽ` climb back to the highest weight vector,
`ẽ_{i_1} ^ N_1 ⋯ ẽ_{i_k} ^ N_k (f̃_{i_k} ^ N_k ⋯ f̃_{i_1} ^ N_1 v_λ) = v_λ`.  For the reduced
words of the longest element of the Weyl group the vector is the lowest weight vector
(`kashiwaraVector_of_isLongestWord`) and these are the equations (12) of the source, which writes
the word through the diagram automorphism of the longest element. -/
theorem kashiwaraClimb_kashiwaraVector (hC : C.IsFiniteType) {l : List I}
    (hl : C.IsReducedWord l) :
    kashiwaraClimb C n l (kashiwaraVector C n l) = vector C n := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hl' := CartanDatum.IsReducedWord.of_append_right (u := [i]) C hl
    change kashiwaraClimb C n l
      ((Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i ^
          (IntegrableModule.RootForm.extremalWeight C n l i).toNat)
        (kashiwaraVector C n (i :: l))) = vector C n
    rw [kashiwaraVector_eq_extremalVector C n hC hl, (kashiwara_pow_extremalVector C n hC hl).2,
      ← kashiwaraVector_eq_extremalVector C n hC hl']
    exact ih hl'

end Extremal

/-- Quantum `sl₃`, Kamnitzer–Tingley, Lemma 6.10 (11), for the reduced word `s_1 s_2 s_1` of the
longest element (letters `0, 1, 0`): with `⟨h_1, λ⟩ = n 0` and `⟨h_2, λ⟩ = n 1`,
`f̃_1 ^ (n 1) f̃_2 ^ (n 0 + n 1) f̃_1 ^ (n 0) v_λ = F_1^(n 1) F_2^(n 0 + n 1) F_1^(n 0) v_λ`,
the lowest weight vector. -/
theorem typeA_two_kashiwaraF_pow_vector (n : Fin 2 → ℕ) :
    (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 2))
        (IntegrableModule.RootForm (CartanDatum.typeA 2) n) 0 ^ n 1)
      ((Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 2))
        (IntegrableModule.RootForm (CartanDatum.typeA 2) n) 1 ^ (n 0 + n 1))
        ((Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 2))
        (IntegrableModule.RootForm (CartanDatum.typeA 2) n) 0 ^ n 0)
          (vector (CartanDatum.typeA 2) n))) =
      dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 0)
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 2)) 0) (n 1) •
        dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 1)
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 2)) 1) (n 0 + n 1) •
        dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 0)
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 2)) 0) (n 0) •
        vector (CartanDatum.typeA 2) n := by
  obtain ⟨h1, h2, h3⟩ := IntegrableModule.RootForm.extremalWeight_typeA_two n
  have hr := CartanDatum.isLongestWord_typeA_two.1
  have hr2 := CartanDatum.IsReducedWord.of_append_right (u := [0]) (CartanDatum.typeA 2) hr
  have hr1 := CartanDatum.IsReducedWord.of_append_right (u := [1]) (CartanDatum.typeA 2) hr2
  have e1 := (kashiwara_pow_extremalVector (CartanDatum.typeA 2) n
    Sl3Vector.isFiniteType_typeA_two hr1).1
  have e2 := (kashiwara_pow_extremalVector (CartanDatum.typeA 2) n
    Sl3Vector.isFiniteType_typeA_two hr2).1
  have e3 := (kashiwara_pow_extremalVector (CartanDatum.typeA 2) n
    Sl3Vector.isFiniteType_typeA_two hr).1
  rw [h1, Int.toNat_natCast] at e1
  rw [h2, Int.toNat_natCast] at e2
  rw [h3, Int.toNat_natCast] at e3
  rw [← IntegrableModule.RootForm.extremalVector_typeA_two, ← e3, ← e2, ← e1]
  rfl

/-- Quantum `sl₃`, Kamnitzer–Tingley, Lemma 6.10 (12): the operators `ẽ_i` climb from the lowest
weight vector `F_1^(n 1) F_2^(n 0 + n 1) F_1^(n 0) v_λ` back to the highest weight vector along
the word with the two letters exchanged:
`ẽ_2 ^ (n 1) ẽ_1 ^ (n 0 + n 1) ẽ_2 ^ (n 0) v^low = v_λ`. -/
theorem typeA_two_kashiwaraE_pow_lowest (n : Fin 2 → ℕ) :
    (Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 2))
        (IntegrableModule.RootForm (CartanDatum.typeA 2) n) 1 ^ n 1)
      ((Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 2))
        (IntegrableModule.RootForm (CartanDatum.typeA 2) n) 0 ^ (n 0 + n 1))
        ((Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 2))
        (IntegrableModule.RootForm (CartanDatum.typeA 2) n) 1 ^ n 0)
          (dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 0)
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 2)) 0) (n 1) •
        dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 1)
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 2)) 1) (n 0 + n 1) •
        dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 0)
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 2)) 0) (n 0) •
        vector (CartanDatum.typeA 2) n))) =
      vector (CartanDatum.typeA 2) n := by
  have h01 : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have h10 : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  have h11 : (CartanDatum.typeA 2).cartan 1 1 = 2 := by decide
  have h1 : IntegrableModule.RootForm.extremalWeight (CartanDatum.typeA 2) n [] 1 = n 1 := rfl
  have h2 : IntegrableModule.RootForm.extremalWeight (CartanDatum.typeA 2) n [1] 0 =
      (n 0 + n 1 : ℕ) := by
    simp only [IntegrableModule.RootForm.extremalWeight, h01]
    push_cast
    ring
  have h3 : IntegrableModule.RootForm.extremalWeight (CartanDatum.typeA 2) n [0, 1] 1 = n 0 := by
    simp only [IntegrableModule.RootForm.extremalWeight, h01, h10, h11]
    ring
  have hr := CartanDatum.isLongestWord_typeA_two'.1
  have hr2 := CartanDatum.IsReducedWord.of_append_right (u := [1]) (CartanDatum.typeA 2) hr
  have hr1 := CartanDatum.IsReducedWord.of_append_right (u := [0]) (CartanDatum.typeA 2) hr2
  have e1 := (kashiwara_pow_extremalVector (CartanDatum.typeA 2) n
    Sl3Vector.isFiniteType_typeA_two hr1).2
  have e2 := (kashiwara_pow_extremalVector (CartanDatum.typeA 2) n
    Sl3Vector.isFiniteType_typeA_two hr2).2
  have e3 := (kashiwara_pow_extremalVector (CartanDatum.typeA 2) n
    Sl3Vector.isFiniteType_typeA_two hr).2
  rw [h1, Int.toNat_natCast] at e1
  rw [h2, Int.toNat_natCast] at e2
  rw [h3, Int.toNat_natCast] at e3
  rw [← IntegrableModule.RootForm.extremalVector_typeA_two,
    IntegrableModule.RootForm.extremalVector_eq_of_isLongestWord (CartanDatum.typeA 2) n
      Sl3Vector.isFiniteType_typeA_two CartanDatum.isLongestWord_typeA_two
      CartanDatum.isLongestWord_typeA_two', e3, e2, e1]
  rfl

end KashiwaraModuleSanity

end QuantumGroup
