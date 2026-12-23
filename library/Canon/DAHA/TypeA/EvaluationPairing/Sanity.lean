import Canon.DAHA.TypeA.EvaluationPairing
import Canon.DAHA.RankOne.Operators
import Canon.DAHA.TypeA.Presentation.Sanity
import Canon.Lemmas.DAHA.RankOne.CrossedProductMap
import Canon.Lemmas.DAHA.RankOne.Embedding
import Canon.Lemmas.DAHA.TypeA.BoxMacdonald
import Canon.Lemmas.DAHA.TypeA.DeltaSum
import Canon.Lemmas.DAHA.TypeA.EvaluationSymmetry
import Canon.Lemmas.DAHA.TypeA.MacdonaldYInverse
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Rectangle
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.ThreeClasses
import Canon.Lemmas.DAHA.TypeA.SigmaWord
import Canon.Lemmas.DAHA.TypeA.Stable.Representation
import Canon.Lemmas.DAHA.TypeA.Stable.SymmetricWords
import Canon.Lemmas.EllipticHall.FixedPoint.PrincipalValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Fixed
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Lagrange

/-!
# Tests for the evaluation pairing

Symmetric means invariant under all permutations of the variables, and the part with exponents
`≥ 0` is the algebra of symmetric polynomials. The spectral point of `μ` is `t^(ρ_N) q^μ`: it gives
the eigenvalues of `f(Y_1, …, Y_N)` on `P_μ` for symmetric `f`, and at the empty partition the
evaluation `ε_N`, with its values at power sums and Macdonald polynomials. For `q` no root of unity
the spectral points separate Laurent polynomials. Times `t^(-(N-1)/2)` it is the point `q^μ t^ρ` of
Aganagic and Shakirov, with their coordinates for `N = 2`.

The pairing is `{f, g} = (f(Y⁻¹) g)(t^(-ρ))`. It is symmetric, `{1, g}` is the value of `g`, and
`{H f, g} = {f, φ(H) g}` for the anti-involution `φ` that exchanges `X_j` and `Y_j⁻¹`. With a
Macdonald polynomial `{f, P_μ} = f(q^μ t^ρ) P_μ(t^(-ρ))`, and `{1, P_μ}` is Macdonald's product over
the boxes. In one variable `{X^a, X^b} = q^(a b)`.

The pairing is non-degenerate on the space of the torus. The kernel is zero for independent `q` and
`t`; for `q` of order `M` in one variable the class of `X^M` is that of `1`, and over a finite field
`F` the space has `|F|^M` points. The elements that commute with the `T_i` act on the quotient. At a
root of unity with `t = q^β` it is finite-dimensional, for `t = q` of dimension the number of
partitions in the rectangle. The spherical algebra is the corner `e H e` for an idempotent `e`
absorbing every `T_i`, which exists in two variables for `t ≠ -1`. At `t = 1` in two variables it
contains that of rank one, `DAHA.RankOne.sphericalAlgebra`, at trivial parameters.
-/

noncomputable section

namespace DAHA.TypeA.EvaluationPairingSanity

variable {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}

/-- Symmetric means fixed by every exchange of neighbours. -/
theorem mem_symmetricLaurent (f : Laurent K n) :
    f ∈ symmetricLaurent K n ↔ ∀ i, simpleSwap i f = f := by
  simp only [symmetricLaurent, Algebra.mem_iInf, AlgHom.mem_equalizer]
  rfl

/-- The sum of the variables is symmetric and `X_1` alone is not. -/
theorem symmetricLaurent_values :
    variableSum K n ∈ symmetricLaurent K n ∧
      (mon ![1, 0] : Laurent K 1) ∉ symmetricLaurent K 1 ∧
      (mon ![-1, -1] : Laurent K 1) ∈ symmetricLaurent K 1 := by
  refine ⟨(mem_symmetricLaurent _).2 fun i => simpleSwap_variableSum i, fun h => ?_,
    (mem_symmetricLaurent _).2 fun i => ?_⟩
  · have h' := (mem_symmetricLaurent _).1 h 0
    rw [simpleSwap_mon] at h'
    have h'' := congrFun (AddMonoidAlgebra.single_left_injective one_ne_zero h') 0
    simp [swapExponent] at h''
  · obtain rfl := Subsingleton.elim i 0
    rw [simpleSwap_mon]
    congr 1
    funext j
    fin_cases j <;> simp [swapExponent]

/-- The exchange of neighbours permutes coefficients. -/
theorem coeff_simpleSwap (i : Fin n) (f : Laurent K n) (a : Exponent n) :
    (simpleSwap i f).coeff a = f.coeff (a ∘ Equiv.swap i.castSucc i.succ) := by
  simp [simpleSwap, swapExponent, AddMonoidAlgebra.domCongr]

/-- Symmetric means invariant under every permutation of the variables, not only of neighbours. -/
theorem mem_symmetricLaurent_iff_perm (f : Laurent K n) :
    f ∈ symmetricLaurent K n ↔
      ∀ (σ : Equiv.Perm (Fin (n + 1))) (a : Exponent n), f.coeff (a ∘ σ) = f.coeff a := by
  rw [mem_symmetricLaurent]
  refine ⟨fun h σ => ?_, fun h i => AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)⟩
  · have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hσ using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro a
      rw [← coeff_simpleSwap, h i]
    | one => simp
    | mul x y _ _ hx hy =>
      intro a
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hy, hx]
  · rw [coeff_simpleSwap, h]

/-- In three variables neither `X_3` nor `X_1 X_2` is symmetric, though both are fixed by the first
exchange. -/
theorem symmetricLaurent_three :
    (mon ![0, 0, 1] : Laurent K 2) ∉ symmetricLaurent K 2 ∧
      (mon ![1, 1, 0] : Laurent K 2) ∉ symmetricLaurent K 2 := by
  constructor <;> intro h <;>
    · have h' := (mem_symmetricLaurent _).1 h 1
      rw [simpleSwap_mon] at h'
      have h'' := congrFun (AddMonoidAlgebra.single_left_injective one_ne_zero h') 2
      simp [swapExponent] at h''

/-- The power sums, of any integer degree, are symmetric. -/
theorem powerSum_mem_symmetricLaurent (m : ℤ) :
    (∑ j : Fin (n + 1), mon (m • eps j) : Laurent K n) ∈ symmetricLaurent K n := by
  refine (mem_symmetricLaurent _).2 fun i => ?_
  rw [map_sum]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    (Equiv.sum_comp (Equiv.swap i.castSucc i.succ) fun j => (mon (m • eps j) : Laurent K n))
  rw [simpleSwap_mon]
  congr 1
  funext k
  simp [swapExponent, eps, Pi.single_apply, Equiv.swap_apply_eq_iff]

/-- A symmetric Laurent polynomial with exponents `≥ 0` is a symmetric polynomial in the variables,
and conversely. -/
theorem symmetricLaurent_nonneg (f : Laurent K n) :
    (f ∈ symmetricLaurent K n ∧ ∀ a, f.coeff a ≠ 0 → 0 ≤ a) ↔
      ∃ p : MvPolynomial (Fin (n + 1)) K, p.IsSymmetric ∧
        MvPolynomial.aeval (fun j => (mon (eps j) : Laurent K n)) p = f := by
  have hmon : ∀ (d : Fin (n + 1) →₀ ℕ) (c : K),
      MvPolynomial.aeval (fun j => (mon (eps j) : Laurent K n)) (MvPolynomial.monomial d c) =
        AddMonoidAlgebra.single (fun j => (d j : ℤ)) c := by
    intro d c
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp only [mon, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.prod_single,
      Finset.prod_const_one]
    rw [AddMonoidAlgebra.coe_algebraMap]
    simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    congr 1
    funext k
    simp [eps, Finset.sum_apply, Pi.single_apply]
  have hcoeff : ∀ (p : MvPolynomial (Fin (n + 1)) K) (d : Fin (n + 1) →₀ ℕ),
      (MvPolynomial.aeval (fun j => (mon (eps j) : Laurent K n)) p).coeff (fun j => (d j : ℤ)) =
        p.coeff d := by
    intro p d
    induction p using MvPolynomial.induction_on' with
    | monomial e c =>
      rw [hmon, AddMonoidAlgebra.coeff_single, MvPolynomial.coeff_monomial, Finsupp.single_apply]
      simp [funext_iff, Finsupp.ext_iff]
    | add p q hp hq => simp [hp, hq]
  constructor
  · rintro ⟨hf, hpos⟩
    refine ⟨∑ a ∈ f.coeff.support, MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun j => (a j).toNat) (f.coeff a), ?_, ?_⟩
    swap
    · rw [map_sum]
      refine (Finset.sum_congr rfl fun a ha => ?_).trans (AddMonoidAlgebra.sum_coeff_single f)
      rw [hmon]
      congr 1
      funext j
      simpa using hpos a (Finsupp.mem_support_iff.1 ha) j
    · set p := ∑ a ∈ f.coeff.support, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun j => (a j).toNat) (f.coeff a) with hp
      have hpc : ∀ d : Fin (n + 1) →₀ ℕ, p.coeff d = f.coeff fun j => (d j : ℤ) := by
        intro d
        rw [← hcoeff, hp, map_sum]
        congr 2
        refine (Finset.sum_congr rfl fun a ha => ?_).trans (AddMonoidAlgebra.sum_coeff_single f)
        rw [hmon]
        congr 1
        funext j
        simpa using hpos a (Finsupp.mem_support_iff.1 ha) j
      intro σ
      ext d
      obtain ⟨d, rfl⟩ : ∃ e, e.mapDomain σ = d :=
        ⟨d.mapDomain σ.symm, by rw [← Finsupp.mapDomain_comp]; simp⟩
      rw [MvPolynomial.coeff_rename_mapDomain _ σ.injective, hpc, hpc,
        ← (mem_symmetricLaurent_iff_perm f).1 hf σ.symm]
      congr 1
      funext j
      simp
  · rintro ⟨p, hp, rfl⟩
    have hz : ∀ a, (MvPolynomial.aeval (fun j => (mon (eps j) : Laurent K n)) p).coeff a ≠ 0 →
        0 ≤ a := by
      intro a ha
      by_contra hneg
      apply ha
      clear hp ha
      induction p using MvPolynomial.induction_on' with
      | monomial e c =>
        rw [hmon, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
        rintro rfl
        exact hneg fun j => Int.natCast_nonneg _
      | add p q hp hq => simp [hp, hq]
    refine ⟨(mem_symmetricLaurent_iff_perm _).2 fun σ a => ?_, hz⟩
    by_cases ha : 0 ≤ a
    · obtain ⟨d, rfl⟩ : ∃ d : Fin (n + 1) →₀ ℕ, (fun j => (d j : ℤ)) = a :=
        ⟨Finsupp.equivFunOnFinite.symm fun j => (a j).toNat, funext fun j => by simpa using ha j⟩
      have h2 : ((fun j => (d j : ℤ)) ∘ σ) = fun j => ((d.mapDomain σ.symm) j : ℤ) := by
        funext j
        simp [Finsupp.mapDomain_equiv_apply]
      rw [h2, hcoeff, hcoeff]
      conv_lhs => rw [← hp σ.symm]
      rw [MvPolynomial.coeff_rename_mapDomain _ σ.symm.injective]
    · have hσa : ¬ 0 ≤ a ∘ σ := fun h => ha fun j => by simpa using h (σ.symm j)
      rw [not_not.1 fun h => ha (hz a h), not_not.1 fun h => hσa (hz _ h)]

/-- The coordinates of a spectral point: the `j`-th is `q^(μ_j) t^(N - j)`. -/
theorem evalSpectrum_var (q t : Kˣ) (μ : YoungDiagram) (j : Fin (n + 1)) :
    evalSpectrum n q t μ (mon (eps j)) = (q : K) ^ μ.rowLen j * (t : K) ^ (n - j : ℕ) := by
  simp

/-- Scaling the variables and scaling them back. -/
theorem degreeScale_inv_degreeScale (e : Kˣ) (f : Laurent K n) :
    degreeScale e⁻¹ (degreeScale e f) = f :=
  degreeScale_inv_of_coeff (coeff_degreeScale e f)

/-- On a homogeneous polynomial of degree `d` the point with coordinates `c` times as large gives
`c^d` times the value. -/
theorem evalSpectrum_homogeneous (q t : Kˣ) (μ : YoungDiagram) (c : Kˣ) {f : Laurent K n} {d : ℕ}
    (hf : ∀ a, f.coeff a ≠ 0 → ∑ j, a j = d) :
    evalSpectrum n q t μ (degreeScale c f) = (c : K) ^ d * evalSpectrum n q t μ f := by
  rw [show degreeScale c f = (c : K) ^ d • f from AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_),
    map_smul, smul_eq_mul]
  rw [coeff_degreeScale, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases ha : f.coeff a = 0
  · simp [ha]
  · simp [hf a ha]

/-- The unit `t^(-(N-1)/2)` times a coordinate of the spectral point. -/
theorem centred_coord (r v : Kˣ) (μ : YoungDiagram) (j : Fin (n + 1)) :
    (v ^ n)⁻¹ * ((r ^ 2) ^ μ.rowLen j * (v ^ 2) ^ (n - j : ℕ)) =
      r ^ (2 * (μ.rowLen j : ℤ)) * v ^ ((n : ℤ) - 2 * (j : ℤ)) := by
  have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.isLt
  rw [mul_left_comm, ← pow_mul, ← pow_mul, ← zpow_natCast v n, ← zpow_neg, ← zpow_natCast r,
    ← zpow_natCast v (2 * _), ← zpow_add]
  congr 2
  push_cast [Nat.cast_sub hj]
  ring

/-- Aganagic and Shakirov's point `q^μ t^ρ`, for `q = r²` and `t = v²`: its coordinates, the `j`-th
being `q^(μ_j) t^((N + 1) / 2 - j)`, are `t^(-(N-1)/2)` times those of the spectral point. -/
theorem evalSpectrum_centred_var (μ : YoungDiagram) (j : Fin (n + 1)) :
    evalSpectrum n (r ^ 2) (v ^ 2) μ (degreeScale (v ^ n)⁻¹ (mon (eps j))) =
      ((r ^ (2 * (μ.rowLen j : ℤ)) * v ^ ((n : ℤ) - 2 * (j : ℤ)) : Kˣ) : K) := by
  rw [degreeScale_mon_eps, map_smul, evalSpectrum_mon_eps, smul_eq_mul, ← Units.val_mul,
    centred_coord]

/-- The value of a monomial at Aganagic and Shakirov's point. -/
theorem evalSpectrum_centred_mon (μ : YoungDiagram) (a : Exponent n) :
    evalSpectrum n (r ^ 2) (v ^ 2) μ (degreeScale (v ^ n)⁻¹ (mon a)) =
      ((r ^ (∑ j : Fin (n + 1), 2 * (μ.rowLen j : ℤ) * a j) *
        v ^ (∑ j : Fin (n + 1), ((n : ℤ) - 2 * (j : ℤ)) * a j) : Kˣ) : K) := by
  have hz : ∀ (u : Kˣ) (f : Fin (n + 1) → ℤ), u ^ ∑ j, f j = ∏ j, u ^ f j := fun u f =>
    map_sum (zmultiplesHom (Additive Kˣ) (.ofMul u)) f Finset.univ
  rw [show degreeScale (v ^ n)⁻¹ (mon a : Laurent K n) =
      (((v ^ n)⁻¹ ^ ∑ j, a j : Kˣ) : K) • mon a by
    simp [degreeScale, degreeScaleHom, mon, AddMonoidAlgebra.smul_single], map_smul, evalSpectrum,
    mon, AddMonoidAlgebra.lift_single, one_smul, hz, hz, hz, ← Finset.prod_mul_distrib, smul_eq_mul]
  refine (Units.val_mul _ _).symm.trans (congrArg Units.val ?_)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_mul r, zpow_mul v, ← mul_zpow, ← centred_coord]
  exact (mul_zpow _ _ _).symm

/-- For `N = 2` and the row `(k)` the point is `(q^k t, 1)`. -/
theorem evalSpectrum_two (q t : Kˣ) (μ : YoungDiagram) (a b : ℤ) :
    evalSpectrum 1 q t μ (mon ![a, b]) =
      ((q ^ (μ.rowLen 0 * a + μ.rowLen 1 * b) * t ^ a : Kˣ) : K) := by
  simp [evalSpectrum, mon, Fin.prod_univ_two, zpow_add, mul_zpow, zpow_mul, mul_right_comm]

/-- For `N = 2` and the row `(k)` Aganagic and Shakirov's point is `(t^(1/2) q^k, t^(-1/2))`, as
they print it. -/
theorem evalSpectrum_centred_two (μ : YoungDiagram) (a b : ℤ) :
    evalSpectrum 1 (r ^ 2) (v ^ 2) μ (degreeScale v⁻¹ (mon ![a, b])) =
      ((r ^ (2 * (μ.rowLen 0 : ℤ) * a + 2 * (μ.rowLen 1 : ℤ) * b) * v ^ (a - b) : Kˣ) : K) := by
  rw [← pow_one v⁻¹, inv_pow, evalSpectrum_centred_mon]
  simp [Fin.sum_univ_two, sub_eq_add_neg]

/-- In one variable the spectral point of `(k)` is `q^k`. -/
theorem evalSpectrum_one (q t : Kˣ) (μ : YoungDiagram) (a : ℤ) :
    evalSpectrum 0 q t μ (mon ![a]) = ((q ^ (μ.rowLen 0 * a) : Kˣ) : K) := by
  simp [evalSpectrum, mon, zpow_mul]

/-- **The spectrum**: Gorsky–Neguț's `δ_1 = Y_1 + ⋯ + Y_N` multiplies `P_μ` by the sum of the
coordinates of the spectral point. -/
theorem evalSpectrum_eigenvalue {q : Kˣ} {μ : YoungDiagram} {P : Laurent K n}
    (hP : IsMacdonaldPolynomial q v μ P) :
    macdonaldOperator n q v P = evalSpectrum n q (v ^ 2) μ (variableSum K n) • P := by
  rw [hP.eigen, macdonaldEigenvalue, variableSum, map_sum]
  refine congrArg (· • P) (Finset.sum_congr rfl fun j _ => ?_)
  rw [evalSpectrum_mon_eps, pow_mul]

/-- The empty partition has the point `t^ρ` of Aganagic and Shakirov, the coordinates of `t^(-ρ)` in
reverse order, so both agree on symmetric polynomials. -/
theorem evalSpectrum_centred_bot (q : Kˣ) (f : symmetricLaurent K n) :
    evalSpectrum n q (v ^ 2) ⊥ (degreeScale (v ^ n)⁻¹ (f : Laurent K n)) =
      evalRho v (f : Laurent K n) := by
  have h0 : ∀ j, (⊥ : YoungDiagram).rowLen j = 0 := fun j => by
    by_contra h
    exact YoungDiagram.notMem_bot (j, 0) (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
  refine algHom_apply_eq_of_symmetric
    (χ' := (evalSpectrum n q (v ^ 2) ⊥).comp (degreeScale (v ^ n)⁻¹).toAlgHom)
    ((mem_symmetricLaurent _).1 f.2) Fin.revPerm fun j => ?_
  have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.isLt
  show evalSpectrum n q (v ^ 2) ⊥ (degreeScale (v ^ n)⁻¹ (mon (eps j))) = _
  rw [degreeScale_mon_eps, map_smul, evalSpectrum_mon_eps, h0, mon, evalRho_single, one_mul,
    pow_zero, one_mul, rhoScalar, smul_eq_mul, ← Units.val_mul]
  refine congrArg Units.val ?_
  simp only [eps, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Fin.revPerm_apply, Fin.val_rev]
  rw [← zpow_natCast v n, ← zpow_neg, ← pow_mul, ← zpow_natCast v, ← zpow_add]
  congr 1
  omega

/-- Multiplying all variables by a scalar keeps symmetric Laurent polynomials symmetric. -/
theorem degreeScale_mem_symmetricLaurent (e : Kˣ) {f : Laurent K n}
    (hf : f ∈ symmetricLaurent K n) : degreeScale e f ∈ symmetricLaurent K n := by
  refine (mem_symmetricLaurent _).2 fun i => ?_
  refine (AlgHom.congr_fun (φ₁ := (simpleSwap i).toAlgHom.comp (degreeScale e).toAlgHom)
    (φ₂ := (degreeScale e).toAlgHom.comp (simpleSwap i).toAlgHom)
    (laurent_algHom_ext fun j => ?_) f).trans
      (congrArg (degreeScale e) ((mem_symmetricLaurent _).1 hf i))
  have h : ∀ j : Fin (n + 1), degreeScale e (mon (eps j) : Laurent K n) = (e : K) • mon (eps j) :=
    fun j => by simp [degreeScale, degreeScaleHom, mon, eps, AddMonoidAlgebra.smul_single]
  show simpleSwap i (degreeScale e (mon (eps j))) = degreeScale e (simpleSwap i (mon (eps j)))
  rw [simpleSwap_mon, swapExponent_eps, h, h, map_smul, simpleSwap_mon, swapExponent_eps]

/-- The empty partition has the point `(t^(N-1), …, t, 1)` of Gorsky–Neguț's evaluation `ε_N`, which
is `t^((N-1)/2)` times `t^(-ρ)` in reverse order. -/
theorem evalSpectrum_bot (q : Kˣ) (f : symmetricLaurent K n) :
    evalSpectrum n q (v ^ 2) ⊥ f = evalRho v (degreeScale (v ^ n) (f : Laurent K n)) := by
  rw [← evalSpectrum_centred_bot q ⟨_, degreeScale_mem_symmetricLaurent (v ^ n) f.2⟩,
    degreeScale_inv_degreeScale]

/-- **Gorsky–Neguț's value of a power sum**: `ε_N(p_m) = (1 - t^(mN)) / (1 - t^m)`. -/
theorem evalSpectrum_bot_powerSum (q t : Kˣ) (m : ℕ) :
    evalSpectrum n q t ⊥ (∑ j : Fin (n + 1), mon ((m : ℤ) • eps j)) * (1 - (t : K) ^ m) =
      1 - (t : K) ^ (m * (n + 1)) := by
  have h0 : ∀ j, (⊥ : YoungDiagram).rowLen j = 0 := fun j => by
    by_contra h
    exact YoungDiagram.notMem_bot (j, 0) (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
  have key : ∀ j : Fin (n + 1),
      evalSpectrum n q t ⊥ (mon ((m : ℤ) • eps j)) = ((t : K) ^ m) ^ (n - (j : ℕ)) := fun j => by
    rw [show (mon ((m : ℤ) • eps j) : Laurent K n) = mon (eps j) ^ m by
      simp [mon, AddMonoidAlgebra.single_pow], map_pow, evalSpectrum_var, h0, pow_zero, one_mul,
      pow_right_comm]
  rw [map_sum, Finset.sum_congr rfl fun j _ => key j,
    Fin.sum_univ_eq_sum_range fun j => ((t : K) ^ m) ^ (n - j),
    show ∀ f : ℕ → K, ∑ j ∈ Finset.range (n + 1), f (n - j) = ∑ j ∈ Finset.range (n + 1), f j from
      fun f => by simpa using Finset.sum_range_reflect f (n + 1),
    geom_sum_mul_neg, ← pow_mul]

/-- **The spectral points separate Laurent polynomials** when `q` is no root of unity. -/
theorem eq_zero_of_evalSpectrum {q t : Kˣ} (hq : ∀ k : ℤ, k ≠ 0 → q ^ k ≠ 1) {f : Laurent K n}
    (hf : ∀ μ : YoungDiagram, μ.colLen 0 ≤ n + 1 → evalSpectrum n q t μ f = 0) : f = 0 := by
  classical
  let S : AddSubmonoid (ℕ → ℕ) :=
    { carrier := {a | Antitone a}
      add_mem' := fun ha hb => ha.add hb
      zero_mem' := antitone_const }
  let χ : Exponent n → Multiplicative S →* K := fun a =>
    { toFun := fun m => ((∏ j : Fin (n + 1), (q ^ m.toAdd.1 j) ^ a j : Kˣ) : K)
      map_one' := by simp
      map_mul' := fun m m' => by simp [pow_add, mul_zpow, Finset.prod_mul_distrib] }
  have hχ : Function.Injective χ := by
    intro a b hab
    have h : ∀ m : S, ∏ i : Fin (n + 1), (q ^ m.1 i) ^ a i = ∏ i : Fin (n + 1), (q ^ m.1 i) ^ b i :=
      fun m => Units.ext (DFunLike.congr_fun hab (Multiplicative.ofAdd m))
    funext j
    have h1 := h ⟨fun i => if i < j then 1 else 0, fun i i' hi => by
      dsimp only
      split_ifs <;> omega⟩
    have h2 := h ⟨fun i => (if i < j then 1 else 0) + (if i = j then 1 else 0), fun i i' hi => by
      dsimp only
      split_ifs <;> omega⟩
    simp only [pow_add, mul_zpow, Finset.prod_mul_distrib, h1] at h2
    have h3 := mul_left_cancel h2
    rw [Finset.prod_eq_single j (fun i _ hi => by simp [Fin.val_inj, hi]) (by simp),
      Finset.prod_eq_single j (fun i _ hi => by simp [Fin.val_inj, hi]) (by simp)] at h3
    simp only [if_true, pow_one] at h3
    by_contra hne
    exact hq (a j - b j) (sub_ne_zero.2 hne) (by rw [zpow_sub, h3, mul_inv_cancel])
  have hli := (linearIndependent_monoidHom (Multiplicative S) K).comp χ hχ
  rw [linearIndependent_iff'] at hli
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  by_contra ha
  have h0 := hli f.coeff.support (fun a => f.coeff a *
    ((∏ j : Fin (n + 1), (t ^ (n - j : ℕ)) ^ a j : Kˣ) : K)) (funext fun m => ?_) a
    (Finsupp.mem_support_iff.2 ha)
  · exact ha ((mul_eq_zero.1 h0).resolve_right (Units.ne_zero _))
  · let μ := YoungDiagram.ofRows (n + 1) m.toAdd.1 m.toAdd.2
    have hμ : ∀ j, μ.rowLen j = if j < n + 1 then m.toAdd.1 j else 0 :=
      YoungDiagram.rowLen_ofRows _ _ _
    have h := hf μ (by
      by_contra h
      have h' := YoungDiagram.mem_iff_lt_rowLen.1
        ((YoungDiagram.mem_iff_lt_colLen (μ := μ)).2 (not_le.1 h))
      simp [hμ] at h')
    rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum] at h
    rw [Finset.sum_apply]
    refine (Finset.sum_congr rfl fun b _ => ?_).trans h
    simp only [evalSpectrum, AddMonoidAlgebra.lift_single, smul_eq_mul, hμ, Fin.is_lt, if_true]
    refine (mul_assoc _ _ _).trans (congrArg _ ((mul_comm _ _).trans ((Units.val_mul _ _).symm.trans
      (congrArg Units.val ?_))))
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [← mul_zpow]; rfl

/-- `{f, g}` is the value of `f(Y⁻¹) g`. -/
theorem evaluationPairing_eq (f g : Laurent K n) :
    evaluationPairing n r v f g =
      evaluation n (r ^ 2) v (yLaurent (invertVars f) * scaledOfLaurent g) := by
  rw [evaluation_mul_ofLaurent]
  refine congrArg (fun H => evalRho v (polynomialRep n (r ^ 2) v H g)) ?_
  refine Eq.trans ?_ (scalarTauWord_sigma_ofLaurent (c := r) (q := r ^ 2) (e := (1 : Kˣ))
    (v := v) (show r * r * 1 = r ^ 2 by rw [mul_one, pow_two]) f)
  rfl

/-- The first argument acts through `Y_1⁻¹` for the first variable. -/
theorem evaluationPairing_var (g : Laurent K n) :
    evaluationPairing n r v (mon (eps 0)) g =
      evalRho v (polynomialRep n (r ^ 2) v
        (((y 0)⁻¹ : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v) g) := by
  rw [evaluationPairing_eq, evaluation_mul_ofLaurent,
    algHom_invertVars_mon_eps _ (yLaurent_mon_eps (0 : Fin (n + 1)))]
  rfl

/-- The constant pairs to the value. -/
theorem evaluationPairing_one_left (g : Laurent K n) :
    evaluationPairing n r v 1 g = evalRho v g := by
  simp only [evaluationPairing_eq, evaluation_mul_ofLaurent, map_one, Module.End.one_apply]

/-- The pairing is symmetric, as the evaluation is invariant under `X_b ↦ Y_b⁻¹`. -/
theorem evaluationPairing_comm (f g : Laurent K n) :
    evaluationPairing n r v f g = evaluationPairing n r v g f := by
  rw [evaluationPairing_eq, evaluationPairing_eq,
    ← evaluation_reverseHom_all (yLaurent (invertVars f) * scaledOfLaurent g), map_mul,
    MulOpposite.unop_mul, reverseHom_ofLaurent, reverseHom_yLaurent, invertVars_invertVars]

/-- **The pairing corresponds to the anti-involution `φ`** with `φ(X_j) = Y_j⁻¹`, `φ(Y_j) = X_j⁻¹`
and `φ(T_i) = T_i`: `{H f, g} = {f, φ(H) g}`. -/
theorem exists_adjoint (n : ℕ) (r v : Kˣ) :
    ∃ φ : Algebra n (r ^ 2) v →ₗ[K] Algebra n (r ^ 2) v,
      (∀ H H', φ (H * H') = φ H' * φ H) ∧ (∀ H, φ (φ H) = H) ∧
      (∀ i, φ (tUnit i : (Algebra n (r ^ 2) v)ˣ) = (tUnit i : (Algebra n (r ^ 2) v)ˣ)) ∧
      (∀ j : Fin (n + 1), φ (x j : (Algebra n (r ^ 2) v)ˣ) = ((y j)⁻¹ : (Algebra n (r ^ 2) v)ˣ) ∧
        φ (y j : (Algebra n (r ^ 2) v)ˣ) = ((x j)⁻¹ : (Algebra n (r ^ 2) v)ˣ)) ∧
      ∀ (H : Algebra n (r ^ 2) v) (f g : Laurent K n),
        evaluationPairing n r v (polynomialRep n (r ^ 2) v H f) g =
          evaluationPairing n r v f (polynomialRep n (r ^ 2) v (φ H) g) := by
  let φ : Algebra n (r ^ 2) v →ₐ[K] (Algebra n (r ^ 2) v)ᵐᵒᵖ := reverseHom
  have hX : ∀ f, (φ (ofLaurent f)).unop = yLaurent (invertVars f) := reverseHom_ofLaurent
  have hY : ∀ f, (φ (yLaurent f)).unop = ofLaurent (invertVars f) := reverseHom_yLaurent
  have hT : ∀ i, (φ (tUnit i : (Algebra n (r ^ 2) v)ˣ)).unop =
      (tUnit i : (Algebra n (r ^ 2) v)ˣ) := fun i =>
    congrArg (fun b : (Algebra n (r ^ 2) v)ᵐᵒᵖˣ => b.val.unop) (reverseHom_apply.2.2 i)
  have hxy : ∀ j : Fin (n + 1),
      (φ (x j : (Algebra n (r ^ 2) v)ˣ)).unop = ((y j)⁻¹ : (Algebra n (r ^ 2) v)ˣ) ∧
        (φ (y j : (Algebra n (r ^ 2) v)ˣ)).unop = ((x j)⁻¹ : (Algebra n (r ^ 2) v)ˣ) := fun j =>
    ⟨by rw [← ofLaurent_mon_eps, ← algHom_invertVars_mon_eps _ (yLaurent_mon_eps j)]; exact hX _,
      by rw [← yLaurent_mon_eps, ← algHom_invertVars_mon_eps _ (ofLaurent_mon_eps j)]; exact hY _⟩
  refine ⟨(MulOpposite.opLinearEquiv K).symm.toLinearMap ∘ₗ φ.toLinearMap, fun H H' => ?_,
    fun H => ?_, hT, hxy, fun H f g => ?_⟩
  · exact congrArg MulOpposite.unop (map_mul φ H H')
  · let ψ := (AlgHom.opComm φ).comp φ
    let Ψ := Units.map (ψ : Algebra n (r ^ 2) v →* Algebra n (r ^ 2) v)
    have ht : ∀ i, Ψ (tUnit i) = tUnit i := fun i => Units.ext (by
      show (φ (φ _).unop).unop = _
      rw [hT, hT])
    have hx : Ψ (x (0 : Fin (n + 1))) = x (0 : Fin (n + 1)) := Units.ext (by
      rw [← ofLaurent_mon_eps]
      exact (congrArg (fun z => (φ (φ z).unop).unop) (ofLaurent_mon_eps 0).symm).trans
        ((congrArg (fun z => (φ z).unop) (hX _)).trans ((hY _).trans (by
          rw [invertVars_invertVars]))))
    have hy : Ψ (y (0 : Fin (n + 1))) = y (0 : Fin (n + 1)) := Units.ext (by
      rw [← yLaurent_mon_eps]
      exact (congrArg (fun z => (φ (φ z).unop).unop) (yLaurent_mon_eps 0).symm).trans
        ((congrArg (fun z => (φ z).unop) (hY _)).trans ((hX _).trans (by
          rw [invertVars_invertVars]))))
    have hd : Ψ (Words.down tUnit n) = Words.down tUnit n := by
      rw [Words.map_down, show ⇑Ψ ∘ tUnit = tUnit from funext ht]
    rw [Fin.val_zero, x, Words.lift_zero] at hx
    refine AlgHom.congr_fun (hom_ext_units (f := ψ) (g := AlgHom.id K _) hx ?_ ht) H
    change Ψ (piUnit * Words.down tUnit n) = piUnit * Words.down tUnit n at hy
    rw [map_mul, hd] at hy
    exact mul_right_cancel hy
  · show _ = evaluationPairing n r v f (polynomialRep n (r ^ 2) v (φ H).unop g)
    have hE : ∀ (a b : Laurent K n) (H : Algebra n (r ^ 2) v),
        evaluationPairing n r v a (polynomialRep n (r ^ 2) v H b) =
          evaluation n (r ^ 2) v (yLaurent (invertVars a) * H * ofLaurent b) := fun a b H => by
      rw [evaluationPairing_eq, evaluation_mul_ofLaurent, evaluation_mul_ofLaurent, map_mul]
      rfl
    rw [evaluationPairing_comm, hE, hE, ← evaluation_reverseHom_all]
    congr 1
    show (φ _).unop = _
    rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, hX, hY, invertVars_invertVars,
      mul_assoc]

/-- The value at `t^(-ρ)` of `H(1)` is `{H(1), 1}`. -/
theorem evaluationPairing_one_right (H : Algebra n (r ^ 2) v) :
    evaluationPairing n r v (polynomialRep n (r ^ 2) v H 1) 1 = evaluation n (r ^ 2) v H := by
  rw [evaluationPairing_comm, evaluationPairing_one_left]
  rfl

/-- The eigenvalues of symmetric functions of Cherednik's `Y_j⁻¹`: `f(Y⁻¹) P_μ = f(q^μ t^ρ) P_μ`, at
the centred point. -/
theorem polynomialRep_yInv_macdonald (hgen : IndependentParameters (r ^ 2) v) {μ : YoungDiagram}
    {P : Laurent K n} (hP : IsMacdonaldPolynomial (r ^ 2) v μ P) (f : symmetricLaurent K n) :
    polynomialRep n (r ^ 2) v (yLaurent (invertVars (f : Laurent K n))) P =
      evalSpectrum n (r ^ 2) (v ^ 2) μ (degreeScale (v ^ n)⁻¹ (f : Laurent K n)) • P := by
  rw [← polynomialRep_sigma_macdonald hgen hP f]
  exact congrArg (fun H => polynomialRep n (r ^ 2) v H P)
    (scalarTauWord_sigma_ofLaurent (e := 1) (by rw [mul_one, pow_two]) _).symm

/-- **Gorsky–Neguț's eigenvalues** `f(Y) P_μ = f(t^(ρ_N) q^μ) P_μ` of a symmetric `f`.  Their `Y_j`
is `t^((N-1)/2)` times the inverse of Cherednik's. -/
theorem polynomialRep_y_macdonald (hgen : IndependentParameters (r ^ 2) v) {μ : YoungDiagram}
    {P : Laurent K n} (hP : IsMacdonaldPolynomial (r ^ 2) v μ P) (f : symmetricLaurent K n) :
    polynomialRep n (r ^ 2) v (yLaurent (invertVars (degreeScale (v ^ n) (f : Laurent K n)))) P =
      evalSpectrum n (r ^ 2) (v ^ 2) μ f • P := by
  rw [polynomialRep_yInv_macdonald hgen hP ⟨_, degreeScale_mem_symmetricLaurent (v ^ n) f.2⟩,
    degreeScale_inv_degreeScale]

/-- `{f, P_μ} = f(q^μ t^ρ) P_μ(t^(-ρ))` for the Macdonald polynomial of `μ` and symmetric `f`. -/
theorem evaluationPairing_macdonald (hgen : IndependentParameters (r ^ 2) v) {μ : YoungDiagram}
    {P : Laurent K n} (hP : IsMacdonaldPolynomial (r ^ 2) v μ P) (f : symmetricLaurent K n) :
    evaluationPairing n r v f P =
      evalSpectrum n (r ^ 2) (v ^ 2) μ (degreeScale (v ^ n)⁻¹ (f : Laurent K n)) * evalRho v P := by
  rw [evaluationPairing_eq, evaluation_mul_ofLaurent, ← smul_eq_mul, ← map_smul,
    ← polynomialRep_yInv_macdonald hgen hP f]

/-- **Macdonald's duality**: `P_λ(t^(ρ_N) q^μ) P_μ(t^(ρ_N))` is symmetric in the two partitions. -/
theorem evalSpectrum_macdonald_symm (hgen : IndependentParameters (r ^ 2) v) {μ ν : YoungDiagram}
    {P Q : Laurent K n} (hP : IsMacdonaldPolynomial (r ^ 2) v μ P)
    (hQ : IsMacdonaldPolynomial (r ^ 2) v ν Q) :
    evalSpectrum n (r ^ 2) (v ^ 2) μ Q * evalSpectrum n (r ^ 2) (v ^ 2) ⊥ P =
      evalSpectrum n (r ^ 2) (v ^ 2) ν P * evalSpectrum n (r ^ 2) (v ^ 2) ⊥ Q := by
  have hPs := (mem_symmetricLaurent P).2 hP.symmetric
  have hQs := (mem_symmetricLaurent Q).2 hQ.symmetric
  have h := evaluationPairing_comm (r := r) (v := v) Q P
  rw [evaluationPairing_macdonald hgen hP ⟨Q, hQs⟩, evaluationPairing_macdonald hgen hQ ⟨P, hPs⟩,
    ← evalSpectrum_centred_bot (r ^ 2) ⟨P, hPs⟩, ← evalSpectrum_centred_bot (r ^ 2) ⟨Q, hQs⟩] at h
  simp only [evalSpectrum_homogeneous _ _ _ (v ^ n)⁻¹ fun _ => hP.sum_eq_card,
    evalSpectrum_homogeneous _ _ _ (v ^ n)⁻¹ fun _ => hQ.sum_eq_card] at h
  have hc : ((((v ^ n)⁻¹ : Kˣ) : K) ^ ν.card * ((v ^ n)⁻¹ : Kˣ) ^ μ.card) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (pow_ne_zero _ (Units.ne_zero _))
  exact mul_left_cancel₀ hc (by linear_combination h)

/-- **Macdonald's evaluation formula**: over the boxes `(i, j)` of `μ`, with arm `a`
and leg `l`, `{1, P_μ} = t^(-(N-1)|μ|/2) ∏ (t^i - q^j t^N) / (1 - q^a t^(l+1))`. -/
theorem evaluationPairing_one_macdonald (hgen : IndependentParameters (r ^ 2) v) {μ : YoungDiagram}
    {P : Laurent K n} (hP : IsMacdonaldPolynomial (r ^ 2) v μ P) :
    (v : K) ^ (n * μ.card) * evaluationPairing n r v 1 P =
      ∏ b ∈ μ.cells, (((v : K) ^ 2) ^ b.1 - ((r : K) ^ 2) ^ b.2 * ((v : K) ^ 2) ^ (n + 1)) /
        (1 - ((r : K) ^ 2) ^ (μ.rowLen b.1 - b.2 - 1) * ((v : K) ^ 2) ^ (μ.colLen b.2 - b.1)) := by
  obtain ⟨D, -, hval⟩ := exists_integral_macdonaldData hgen
  rw [evaluationPairing_one_left, hP.unique hgen (D.isMacdonald μ n hP.length_le),
    D.evalRho_poly hP.length_le, hval, EllipticHall.FixedPoint.boxQuotient_eq, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Finset.prod_div_distrib, div_eq_inv_mul, ← mul_assoc,
    ← Units.val_pow_eq_pow_val v, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
  simp

/-- **Gorsky–Neguț's value** `ε_N(P_μ) = ∏ (t^i - q^j t^N) / (1 - q^a t^(l+1))` at the point of the
empty partition. -/
theorem evalSpectrum_bot_macdonald (hgen : IndependentParameters (r ^ 2) v) {μ : YoungDiagram}
    {P : Laurent K n} (hP : IsMacdonaldPolynomial (r ^ 2) v μ P) :
    evalSpectrum n (r ^ 2) (v ^ 2) ⊥ P =
      ∏ b ∈ μ.cells, (((v : K) ^ 2) ^ b.1 - ((r : K) ^ 2) ^ b.2 * ((v : K) ^ 2) ^ (n + 1)) /
        (1 - ((r : K) ^ 2) ^ (μ.rowLen b.1 - b.2 - 1) * ((v : K) ^ 2) ^ (μ.colLen b.2 - b.1)) := by
  rw [← evaluationPairing_one_macdonald hgen hP, evaluationPairing_one_left,
    ← evalSpectrum_centred_bot (r ^ 2) ⟨P, (mem_symmetricLaurent P).2 hP.symmetric⟩,
    evalSpectrum_homogeneous _ _ _ (v ^ n)⁻¹ fun _ => hP.sum_eq_card]
  simp [pow_mul]

/-- Gorsky–Neguț's value `ε_N(p_k) = (1 - t^(kN)) / (1 - t^k)` as the pairing of the power sum with
`1`, up to the scalar `t^((N-1)k/2)` between the two points. -/
theorem evaluationPairing_powerSum (k : ℕ) :
    evaluationPairing n r v (∑ j : Fin (n + 1), mon ((k : ℤ) • eps j)) 1 * (v : K) ^ (n * k) *
      (1 - ((v : K) ^ 2) ^ k) = 1 - ((v : K) ^ 2) ^ (k * (n + 1)) := by
  have hs := powerSum_mem_symmetricLaurent (K := K) (n := n) k
  have hd : ∀ a, (∑ j : Fin (n + 1), mon ((k : ℤ) • eps j) : Laurent K n).coeff a ≠ 0 →
      ∑ j, a j = k := fun a ha => by
    classical
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at ha
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    rw [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hj
    obtain rfl := (ite_ne_right_iff.1 hj).1
    simp [eps, ← Finset.mul_sum]
  rw [evaluationPairing_comm, evaluationPairing_one_left,
    ← evalSpectrum_centred_bot (r ^ 2) ⟨_, hs⟩,
    evalSpectrum_homogeneous _ _ _ (v ^ n)⁻¹ hd, ← Units.val_pow_eq_pow_val v 2,
    ← evalSpectrum_bot_powerSum (r ^ 2) (v ^ 2) k, mul_right_comm (_ ^ k)]
  simp only [pow_mul, ← mul_pow, ← Units.val_pow_eq_pow_val v n, Units.inv_mul, one_pow, one_mul]

/-- In one variable `{X^a, X^b} = q^(a b)`. -/
theorem evaluationPairing_one_variable (a b : ℤ) :
    evaluationPairing 0 r v (mon ![a]) (mon ![b]) = ((r ^ (2 * a * b) : Kˣ) : K) := by
  have key : ∀ a : ℤ, polynomialRep 0 (r ^ 2) v
      (yLaurent (invertVars (mon ![a] : Laurent K 0))) (mon ![b]) =
        ((r ^ (2 * a * b) : Kˣ) : K) • mon ![b] := by
    obtain ⟨-, hp, -⟩ := polynomialRep_units 0 (r ^ 2) 1 v
    have hy : ∀ j : Fin 1, (yLaurent (mon (eps j)) : Algebra 0 (r ^ 2) v) =
        (piUnit : (Algebra 0 (r ^ 2) v)ˣ) := fun j => by
      rw [yLaurent_mon_eps, Subsingleton.elim j 0]
      simp [y, Words.down]
    intro a
    have hsh : ∀ m : ℤ, ((shiftUnit (r ^ 2) 1 : (Module.End K (Laurent K 0))ˣ) ^ m).val
        (mon ![b]) = ((r ^ (-(2 * m * b)) : Kˣ) : K) • mon ![b] := by
      have h1 : (shiftUnit (r ^ 2) 1 : (Module.End K (Laurent K 0))ˣ).val (mon ![b]) =
          ((r ^ (-(2 * b)) : Kˣ) : K) • mon ![b] := by
        rw [shiftUnit_apply, shift_mon, show rotate 0 ![b] = ![b] from
          funext fun j => by fin_cases j; rfl]
        congr 2
        rw [← zpow_natCast r 2]
        simp [shiftScalar]
        group
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [zpow_add, zpow_one, Units.val_mul, Module.End.mul_apply, h1, map_smul, ih, smul_smul,
          ← Units.val_mul, ← zpow_add]
        congr 3; ring
      | pred m ih =>
        have h2 := congrArg ((shiftUnit (r ^ 2) 1 : (Module.End K (Laurent K 0))ˣ)⁻¹).val h1
        rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, map_smul] at h2
        have h3 : ((shiftUnit (r ^ 2) 1 : (Module.End K (Laurent K 0))ˣ)⁻¹).val (mon ![b]) =
            ((r ^ (2 * b) : Kˣ) : K) • mon ![b] := by
          conv_rhs => rw [h2, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
            Units.val_one, one_smul]
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, Module.End.mul_apply, h3,
          map_smul, ih, smul_smul, ← Units.val_mul, ← zpow_add]
        congr 3; ring
    have hpow : (yLaurent (invertVars (mon ![a] : Laurent K 0)) : Algebra 0 (r ^ 2) v) =
        (((piUnit : (Algebra 0 (r ^ 2) v)ˣ) ^ (-a) : (Algebra 0 (r ^ 2) v)ˣ) :
          Algebra 0 (r ^ 2) v) := by
      have hu : ∀ m : ℤ, (yLaurent (mon ![m] : Laurent K 0) : Algebra 0 (r ^ 2) v) =
          (((piUnit : (Algebra 0 (r ^ 2) v)ˣ) ^ m : (Algebra 0 (r ^ 2) v)ˣ) :
            Algebra 0 (r ^ 2) v) := by
        have e1 : (yLaurent (mon ![(1 : ℤ)] : Laurent K 0) : Algebra 0 (r ^ 2) v) =
            (piUnit : (Algebra 0 (r ^ 2) v)ˣ) := by
          rw [show (![(1 : ℤ)] : Exponent 0) = eps 0 from funext fun j => by
            fin_cases j; simp [eps]]
          exact hy 0
        have e2 : (yLaurent (mon ![(-1 : ℤ)] : Laurent K 0) : Algebra 0 (r ^ 2) v) =
            ((piUnit : (Algebra 0 (r ^ 2) v)ˣ)⁻¹ : (Algebra 0 (r ^ 2) v)ˣ).val := by
          refine left_inv_eq_right_inv (a := ((piUnit : (Algebra 0 (r ^ 2) v)ˣ) :
            Algebra 0 (r ^ 2) v)) ?_ (Units.mul_inv _)
          rw [← e1, ← map_mul, mon_mul, show (![(-1 : ℤ)] : Exponent 0) + ![1] = 0 from
            funext fun j => by fin_cases j; simp, mon_zero, map_one]
        intro m
        induction m using Int.induction_on with
        | zero => simp [show (![(0 : ℤ)] : Exponent 0) = 0 from
            funext fun j => by fin_cases j; rfl, mon_zero]
        | succ m ih =>
          rw [zpow_add, zpow_one, Units.val_mul, ← ih, ← e1, ← map_mul, mon_mul]
          congr 2; funext j; fin_cases j; simp
        | pred m ih =>
          rw [sub_eq_add_neg (-(m : ℤ)), zpow_add, zpow_neg_one, Units.val_mul, ← ih, ← e2,
            ← map_mul, mon_mul]
          congr 2; funext j; fin_cases j; simp
      rw [invertVars_mon, show (-![a] : Exponent 0) = ![-a] from
        funext fun j => by fin_cases j; simp, hu]
    rw [hpow]
    refine Eq.trans ?_ ((hsh (-a)).trans (by congr 3; ring))
    rw [← hp, ← map_zpow]
    rfl
  rw [evaluationPairing_eq, evaluation_mul_ofLaurent, key, map_smul]
  simp [evalRho, mon, rhoScalar]

/-- The kernel consists of the symmetric polynomials that pair to zero with all, on either side. -/
theorem mem_evaluationKernel (g : symmetricLaurent K n) :
    g ∈ evaluationKernel n r v ↔ ∀ f : symmetricLaurent K n,
      evaluationPairing n r v g f = 0 ∧ evaluationPairing n r v f g = 0 := by
  simp [evaluationKernel, symmetricPairing, LinearMap.ext_iff, forall_and]

/-- `1` is not in the kernel: the space of the torus is not zero. -/
theorem one_notMem_kernel : (1 : symmetricLaurent K n) ∉ evaluationKernel n r v := fun h => by
  have := ((mem_evaluationKernel _).1 h 1).1
  simp [evaluationPairing_one_left] at this

/-- **The pairing is non-degenerate on the space of the torus**, and the class of `1` pairs to the
value at `t^(-ρ)`, Gorsky–Neguț's `ε_N`. -/
theorem exists_torusForm (n : ℕ) (r v : Kˣ) :
    ∃ B : TorusSpace n r v →ₗ[K] TorusSpace n r v →ₗ[K] K, B.Nondegenerate ∧
      (∀ f g : symmetricLaurent K n,
        B (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) = evaluationPairing n r v f g) ∧
      ∀ f : symmetricLaurent K n,
        B (Submodule.Quotient.mk 1) (Submodule.Quotient.mk f) = evalRho v (f : Laurent K n) := by
  let A : TorusSpace n r v →ₗ[K] symmetricLaurent K n →ₗ[K] K :=
    (evaluationKernel n r v).liftQ (symmetricPairing n r v) inf_le_left
  let B : TorusSpace n r v →ₗ[K] TorusSpace n r v →ₗ[K] K :=
    ((evaluationKernel n r v).liftQ A.flip fun g hg => LinearMap.ext fun x => by
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact ((mem_evaluationKernel g).1 hg f).2).flip
  have hB : ∀ f g : symmetricLaurent K n,
      B (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) = evaluationPairing n r v f g :=
    fun _ _ => rfl
  refine ⟨B, ⟨fun x hx => ?_, fun x hx => ?_⟩, hB, fun f => ?_⟩
  · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero, mem_evaluationKernel]
    intro g
    have h := (hB f g).symm.trans (hx _)
    exact ⟨h, evaluationPairing_comm (f : Laurent K n) g ▸ h⟩
  · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero, mem_evaluationKernel]
    intro g
    have h := (hB g f).symm.trans (hx _)
    exact ⟨evaluationPairing_comm (g : Laurent K n) f ▸ h, h⟩
  · rw [hB, OneMemClass.coe_one, evaluationPairing_one_left]

/-- For independent `q` and `t` the kernel is zero. -/
theorem evaluationKernel_eq_bot (hgen : IndependentParameters (r ^ 2) v) :
    evaluationKernel n r v = ⊥ := by
  obtain ⟨D, -, hval⟩ := exists_integral_macdonaldData hgen
  refine (Submodule.eq_bot_iff _).2 fun f hf => Subtype.ext ((map_eq_zero_iff _
    (degreeScale (v ^ n)⁻¹).injective).1 (eq_zero_of_evalSpectrum (t := v ^ 2)
      (fun k hk h => hk (hgen.eq_zero (b := 0) (by rw [h, zpow_zero, one_mul])).1) fun μ hμ => ?_))
  have hP := D.isMacdonald μ n hμ
  have h := ((mem_evaluationKernel f).1 hf ⟨_, (mem_symmetricLaurent _).2 hP.symmetric⟩).1
  refine (mul_eq_zero.1 ((evaluationPairing_macdonald hgen hP f).symm.trans h)).resolve_right ?_
  rw [D.evalRho_poly hμ, hval, Polynomial.eval_mul, Polynomial.eval_C]
  exact mul_ne_zero (Units.ne_zero _)
    (mul_ne_zero (inv_ne_zero (boxNorm_ne_zero hgen μ)) (boxValue_eval_ne_zero hgen μ hμ))

/-- In one variable the class of `X` differs from that of `1` when `q ≠ 1`, and when `q^M = 1`
the class of `X^M` is that of `1`. -/
theorem torusSpace_one_variable (M : ℕ) (hM : r ^ (2 * M) = 1) (hq : r ^ 2 ≠ 1)
    (f : symmetricLaurent K 0) (hf : (f : Laurent K 0) = mon ![(M : ℤ)])
    (g : symmetricLaurent K 0) (hg : (g : Laurent K 0) = mon ![1]) :
    (Submodule.Quotient.mk f : TorusSpace 0 r v) = Submodule.Quotient.mk 1 ∧
      (Submodule.Quotient.mk g : TorusSpace 0 r v) ≠ Submodule.Quotient.mk 1 := by
  have h1 : (1 : Laurent K 0) = mon ![0] := by
    rw [show (![(0 : ℤ)] : Exponent 0) = 0 from funext fun j => by fin_cases j; rfl, mon_zero]
  constructor
  · rw [Submodule.Quotient.eq, mem_evaluationKernel]
    intro h
    induction (h : Laurent K 0) using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add, LinearMap.add_apply, ha.1, ha.2, hb.1, hb.2, add_zero]
      exact ⟨rfl, rfl⟩
    | single a c =>
      have ha : a = ![a 0] := funext fun j => by fin_cases j; rfl
      rw [show (AddMonoidAlgebra.single a c : Laurent K 0) = c • mon ![a 0] by
        rw [← ha]; simp [mon, AddMonoidAlgebra.smul_single]]
      have hz : r ^ (2 * (M : ℤ) * a 0) = 1 := by
        rw [show (2 * (M : ℤ)) = ((2 * M : ℕ) : ℤ) by push_cast; ring, zpow_mul, zpow_natCast,
          hM, one_zpow]
      constructor <;>
        simp only [AddSubgroupClass.coe_sub, hf, OneMemClass.coe_one, h1, map_sub, map_smul,
          LinearMap.sub_apply, LinearMap.smul_apply, evaluationPairing_one_variable]
      · rw [hz]; simp
      · rw [show 2 * a 0 * (M : ℤ) = 2 * (M : ℤ) * a 0 by ring, hz]; simp
  · rw [Ne, Submodule.Quotient.eq, mem_evaluationKernel]
    intro h
    have := (h g).1
    simp only [AddSubgroupClass.coe_sub, hg, OneMemClass.coe_one, h1, map_sub, LinearMap.sub_apply,
      evaluationPairing_one_variable] at this
    apply hq
    simp [sub_eq_zero] at this
    exact Units.ext (by simpa using this)

/-- In one variable the space of the torus is that of the functions on the powers of `q`, so its
dimension is the order of `q`. -/
theorem natCard_torusSpace [Finite K] (r v : Kˣ) :
    Nat.card (TorusSpace 0 r v) = Nat.card K ^ orderOf (r ^ 2) := by
  set M := orderOf (r ^ 2) with hM
  have hmem (f : Laurent K 0) : f ∈ symmetricLaurent K 0 := by
    simp [symmetricLaurent, Algebra.mem_iInf]
  have hsingle (a : Exponent 0) (c : K) :
      (AddMonoidAlgebra.single a c : Laurent K 0) = c • mon ![a 0] := by
    rw [show ![a 0] = a from funext fun j => by fin_cases j; rfl]
    simp [mon, AddMonoidAlgebra.smul_single]
  have hmod (a : ℤ) (f : Laurent K 0) : evaluationPairing 0 r v (mon ![a]) f =
      evaluationPairing 0 r v (mon ![a % M]) f := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add u w hu hw => rw [map_add, map_add, hu, hw]
    | single b d =>
      rw [hsingle, map_smul, map_smul, evaluationPairing_one_variable,
        evaluationPairing_one_variable]
      congr 2
      rw [zpow_mul, zpow_mul, zpow_mul _ _ (b 0), zpow_mul _ _ (a % M), zpow_ofNat, hM,
        zpow_mod_orderOf]
  let φ : symmetricLaurent K 0 →ₗ[K] Fin M → K := LinearMap.pi fun i =>
    evaluationPairing 0 r v (mon ![(i : ℤ)]) ∘ₗ (symmetricLaurent K 0).val.toLinearMap
  have hker : evaluationKernel 0 r v = LinearMap.ker φ := by
    ext f
    refine ⟨fun h => funext fun i => ((mem_evaluationKernel f).1 h ⟨_, hmem _⟩).2, fun h => ?_⟩
    have key (g : Laurent K 0) : evaluationPairing 0 r v g f = 0 := by
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add u w hu hw => rw [map_add, LinearMap.add_apply, hu, hw, add_zero]
      | single a c =>
        have h0 : 0 < (M : ℤ) := by exact_mod_cast orderOf_pos _
        obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (a 0) h0.ne')
        have hiM : i < M := by exact_mod_cast hi ▸ Int.emod_lt_of_pos (a 0) h0
        rw [hsingle, map_smul, LinearMap.smul_apply, hmod, hi]
        exact smul_eq_zero_of_right c (congrFun h ⟨i, hiM⟩)
    exact (mem_evaluationKernel f).2 fun g =>
      ⟨evaluationPairing_comm (g : Laurent K 0) f ▸ key g, key g⟩
  have hs : Function.Surjective φ := by
    intro w
    let V := Matrix.vandermonde fun i : Fin M => (((r ^ 2) ^ (i : ℕ) : Kˣ) : K)
    have hV : IsUnit V.det := (Matrix.det_vandermonde_ne_zero_iff.2 fun i j h =>
      Fin.ext (pow_injOn_Iio_orderOf i.2 j.2 (Units.ext h))).isUnit
    refine ⟨⟨∑ j, V⁻¹.mulVec w j • mon ![(j : ℤ)], hmem _⟩, funext fun i => ?_⟩
    calc evaluationPairing 0 r v (mon ![(i : ℤ)]) (∑ j, V⁻¹.mulVec w j • mon ![(j : ℤ)])
        = V.mulVec (V⁻¹.mulVec w) i := by
          rw [map_sum, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, evaluationPairing_one_variable, smul_eq_mul, mul_comm]
          refine congrArg (· * V⁻¹.mulVec w j) ?_
          change _ = (((r ^ 2) ^ (i : ℕ) : Kˣ) : K) ^ (j : ℕ)
          rw [← Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, ← mul_assoc]
          exact_mod_cast congrArg Units.val (zpow_natCast r (2 * i * j))
      _ = w i := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV, Matrix.one_mulVec]
  rw [Nat.card_congr ((Submodule.quotEquivOfEq _ _ hker).trans
    (φ.quotKerEquivOfSurjective hs)).toEquiv, Nat.card_fun, Nat.card_fin]

/-- In two variables the kernel and the pairing see degree one: `{X_1+X_2, X_1+X_2}`. -/
theorem evaluationPairing_box (r v : Kˣ) :
    evaluationPairing 1 r v (variableSum K 1) (variableSum K 1) =
      ((r : K) ^ 2 * (v : K) + (↑v⁻¹ : K)) * ((v : K) + (↑v⁻¹ : K)) := by
  rw [evaluationPairing_eq, evaluation_mul_ofLaurent]
  conv_lhs => arg 2; arg 1; rw [variableSum, map_sum, map_sum]
  rw [Fin.sum_univ_two, algHom_invertVars_mon_eps _ (yLaurent_mon_eps (0 : Fin 2)),
    algHom_invertVars_mon_eps _ (yLaurent_mon_eps (1 : Fin 2)), map_add, LinearMap.add_apply]
  rw [show (((0 : Fin 2) : ℕ)) = 0 from rfl, show (((1 : Fin 2) : ℕ)) = 1 from rfl,
    polynomialRep_yInv_variableSum _ _ (by omega), polynomialRep_yInv_variableSum _ _ (by omega)]
  simp [evalRho, mon, rhoScalar, variableSum, eps, Fin.sum_univ_two]
  field_simp
  ring

/-- An element induces at most one endomorphism. -/
theorem actsOnTorusSpace_unique {H : Algebra n (r ^ 2) v}
    {A A' : Module.End K (TorusSpace n r v)}
    (h : ActsOnTorusSpace H A) (h' : ActsOnTorusSpace H A') : A = A' := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
  obtain ⟨g, hg, hA⟩ := h f
  obtain ⟨g', hg', hA'⟩ := h' f
  show A _ = A' _
  simp only [Submodule.mkQ_apply] at hA hA' ⊢
  rw [hA, hA', Subtype.ext (hg.trans hg'.symm)]

/-- Scalars induce scalars, and an element times another induces the product. -/
theorem actsOnTorusSpace_scalar_mul (c : K) {H H' : Algebra n (r ^ 2) v}
    {A A' : Module.End K (TorusSpace n r v)}
    (h : ActsOnTorusSpace H A) (h' : ActsOnTorusSpace H' A') :
    ActsOnTorusSpace (algebraMap K _ c) (c • (1 : Module.End K (TorusSpace n r v))) ∧
      ActsOnTorusSpace (H * H') (A * A') := by
  refine ⟨fun f => ⟨c • f, by simp, by simp [Submodule.Quotient.mk_smul]⟩, fun f => ?_⟩
  obtain ⟨g, hg, hA'⟩ := h' f
  obtain ⟨g', hg', hA⟩ := h g
  exact ⟨g', by rw [hg', hg, map_mul, Module.End.mul_apply],
    by rw [Module.End.mul_apply, hA', hA]⟩

/-- **The kernel is a submodule**: for all parameters the elements that commute with the `T_i`,
among them the spherical algebra, act on the space of the torus. -/
theorem exists_actsOnTorusSpace_of_commute {H : Algebra n (r ^ 2) v}
    (hH : ∀ i < n, Commute H (tUnit i : (Algebra n (r ^ 2) v)ˣ).val) :
    ∃ A, ActsOnTorusSpace H A := by
  obtain ⟨φ, hmul, -, hT, -, hφ⟩ := exists_adjoint n r v
  have hH' : ∀ i < n, Commute (φ H) (tUnit i : (Algebra n (r ^ 2) v)ˣ).val := fun i hi => by
    have h := congrArg φ (hH i hi).eq
    rw [hmul, hmul, hT] at h
    exact h.symm
  have hs : ∀ {H : Algebra n (r ^ 2) v},
      (∀ i < n, Commute H (tUnit i : (Algebra n (r ^ 2) v)ˣ).val) →
      ∀ f : symmetricLaurent K n, polynomialRep n (r ^ 2) v H f ∈ symmetricLaurent K n :=
    fun h f => (mem_symmetricLaurent _).2
      (simpleSwap_polynomialRep h ((mem_symmetricLaurent _).1 f.2))
  let G : symmetricLaurent K n →ₗ[K] symmetricLaurent K n :=
    LinearMap.codRestrict (Subalgebra.toSubmodule (symmetricLaurent K n))
      (polynomialRep n (r ^ 2) v H ∘ₗ (symmetricLaurent K n).val.toLinearMap) (hs hH)
  have hG : evaluationKernel n r v ≤ (evaluationKernel n r v).comap G := fun f hf => by
    rw [Submodule.mem_comap, mem_evaluationKernel]
    intro g
    have h : evaluationPairing n r v (G f) g = 0 :=
      (hφ H f g).trans ((mem_evaluationKernel f).1 hf ⟨_, hs hH' g⟩).1
    exact ⟨h, evaluationPairing_comm (G f : Laurent K n) g ▸ h⟩
  exact ⟨(evaluationKernel n r v).mapQ _ G hG, fun f => ⟨G f, rfl, rfl⟩⟩

/-- A symmetric `f` acts by multiplication with `f`. -/
theorem exists_actsOnTorusSpace_ofLaurent (r v : Kˣ) (f : symmetricLaurent K n) :
    ∃ A, ActsOnTorusSpace (ofLaurent (f : Laurent K n) : Algebra n (r ^ 2) v) A ∧
      ∀ g : symmetricLaurent K n, A (Submodule.Quotient.mk g) = Submodule.Quotient.mk (f * g) := by
  obtain ⟨A, hA⟩ := exists_actsOnTorusSpace_of_commute (r := r) (v := v) fun i _ =>
    (commute_tUnit_ofLaurent ((mem_symmetricLaurent _).1 f.2) i).symm
  refine ⟨A, hA, fun g => ?_⟩
  obtain ⟨g', hg', h⟩ := hA g
  exact h.trans (congrArg _ (Subtype.ext (hg'.trans (polynomialRep_ofLaurent _ _))))

/-- `f(Y)` multiplies the class of the constant polynomial by `f(t^ρ)`. -/
theorem actsOnTorusSpace_y_one (f : Laurent K n) {A : Module.End K (TorusSpace n r v)}
    (h : ActsOnTorusSpace (yLaurent f : Algebra n (r ^ 2) v) A) :
    A (Submodule.Quotient.mk 1) = evalRho v⁻¹ f • Submodule.Quotient.mk 1 := by
  obtain ⟨g, hg, hA⟩ := h 1
  rw [hA, ← Submodule.Quotient.mk_smul]
  congr 1
  refine Subtype.ext (hg.trans ?_)
  refine polynomialRep_yLaurent_of_eigen (z := fun j => v ^ ((n : ℤ) - 2 * j))
    (fun j => polynomialRep_y_one (by omega)) (evalRho v⁻¹) (fun j => ?_) f
  simp [mon, rhoScalar, eps, Pi.single_apply]

/-- **Gorsky–Neguț's action of the symmetric functions of the `Y_j`**: `f(Y⁻¹)` multiplies the class
of the Macdonald polynomial of `μ` by `f(q^μ t^ρ)`, at the centred point. -/
theorem actsOnTorusSpace_yInv_macdonald (hgen : IndependentParameters (r ^ 2) v) {μ : YoungDiagram}
    {P : symmetricLaurent K n} (hP : IsMacdonaldPolynomial (r ^ 2) v μ (P : Laurent K n))
    (f : symmetricLaurent K n) {A : Module.End K (TorusSpace n r v)}
    (h : ActsOnTorusSpace (yLaurent (invertVars (f : Laurent K n))) A) :
    A (Submodule.Quotient.mk P) =
      evalSpectrum n (r ^ 2) (v ^ 2) μ (degreeScale (v ^ n)⁻¹ (f : Laurent K n)) •
        Submodule.Quotient.mk P := by
  obtain ⟨g, hg, hA⟩ := h P
  rw [hA, ← Submodule.Quotient.mk_smul]
  exact congrArg _ (Subtype.ext (hg.trans (polynomialRep_yInv_macdonald hgen hP f)))

/-- `X_1` induces nothing in two variables: it does not keep symmetric polynomials symmetric. -/
theorem not_actsOnTorusSpace_x (A : Module.End K (TorusSpace 1 r v)) :
    ¬ ActsOnTorusSpace ((xUnit : (Algebra 1 (r ^ 2) v)ˣ) : Algebra 1 (r ^ 2) v) A := by
  intro h
  obtain ⟨g, hg, -⟩ := h 1
  obtain ⟨hx, -, -⟩ := polynomialRep_units 1 (r ^ 2) 1 v
  have hX : polynomialRep 1 (r ^ 2) v ((xUnit : (Algebra 1 (r ^ 2) v)ˣ) :
      Algebra 1 (r ^ 2) v) (1 : Laurent K 1) = mon ![1, 0] := by
    refine (LinearMap.congr_fun (congrArg Units.val hx) 1).trans ?_
    rw [monUnit_apply, mul_one, show eps (0 : Fin 2) = ![1, 0] from
      funext fun j => by fin_cases j <;> simp [eps]]
  rw [show ((1 : symmetricLaurent K 1) : Laurent K 1) = 1 from rfl, hX] at hg
  exact (symmetricLaurent_values (K := K) (n := 0)).2.1 (hg ▸ g.2)

section RootsOfUnity

variable {n M β : ℕ} {r v : ℂˣ} (hβ : 0 < β) (hM : β * (n + 1) < M)
  (hq : IsPrimitiveRoot (r ^ 2) M) (ht : v ^ 2 = (r ^ 2) ^ β)

include hβ hM hq ht

/-- The eigenvectors at the admissible points. -/
theorem exists_eigenvectors [NeZero M] :
    ∃ P : (Fin (n + 1) → ZMod M) → Laurent ℂ n,
      ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (P p) := by
  classical
  have hne : ∀ i : Fin 2, algebraMap (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ)) (MvPolynomial.X i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero i)
  choose! P hP using fun (p : Fin (n + 1) → ZMod M) (hp : IsAdmissiblePoint β p) =>
    exists_isPointEigenvector
      (independentParameters_variables (r := Units.mk0 _ (hne 0)) (v := Units.mk0 _ (hne 1))
        rfl rfl) hβ hq ht hM hp
  exact ⟨P, hP⟩

/-- At a root of unity with `t = q^β` the space of the torus is finite-dimensional in every rank. -/
theorem finiteDimensional_torusSpace_root : FiniteDimensional ℂ (TorusSpace n r v) := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨P, hP⟩ := exists_eigenvectors hβ hM hq ht
  exact finiteDimensional_torusSpace hβ hM hq ht hP

/-- The spherical algebra acts on the space of the torus, and so does the image of every symmetric
`f(X)` under every word: multiplication by `f`, the operator of `f(Y⁻¹)`, and so on. -/
theorem exists_actsOnTorusSpace_root (H : Algebra n (r ^ 2) v)
    (hH : H ∈ sphericalAlgebra n r v ∨ ∃ (f : symmetricLaurent ℂ n) (g : FreeGroup (Fin 2)),
      H = tauWord n r v g (ofLaurent (f : Laurent ℂ n))) :
    ∃ A, ActsOnTorusSpace H A := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨P, hP⟩ := exists_eigenvectors hβ hM hq ht
  refine exists_actsOnTorusSpace hβ hM hq ht hP ?_
  rcases hH with h | ⟨f, g, rfl⟩
  · exact mem_finiteHeckeCentralizer_of_spherical h
  · exact tauWord_mem_finiteHeckeCentralizer g (ofLaurent_mem_finiteHeckeCentralizer f.2)

end RootsOfUnity

/-- For `t = q` the dimension is the number of partitions in the `k × N` rectangle. -/
theorem finrank_torusSpace_rectangle {n k : ℕ} {r v : ℂˣ} (hk : 0 < k)
    (hq : IsPrimitiveRoot (r ^ 2) (k + 1 * (n + 1))) (ht : v ^ 2 = r ^ 2) (B : Finset YoungDiagram)
    (hB : ∀ μ, μ ∈ B ↔ μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 ≤ k) :
    Module.finrank ℂ (TorusSpace n r v) = B.card := by
  have : NeZero (k + 1 * (n + 1)) := ⟨by omega⟩
  have ht' : v ^ 2 = (r ^ 2) ^ 1 := by rw [pow_one]; exact ht
  obtain ⟨P, hP⟩ := exists_eigenvectors (n := n) Nat.one_pos (by omega) hq ht'
  obtain ⟨σ, hσ, hbij⟩ := rectangle_points_bijective hk hB
  obtain ⟨e, -⟩ := exists_torusEquiv (n := n) Nat.one_pos (by omega) hq ht' hP
  rw [e.finrank_eq, Module.finrank_pi, ← Fintype.card_of_bijective hbij, Fintype.card_coe]

/-- For two variables and `q = t` a primitive cube root of unity the space has dimension `3`, and
multiplication by `X_1 + X_2` acts on it by an endomorphism that is no scalar. -/
theorem exists_torusSpace_three :
    ∃ r : ℂˣ, IsPrimitiveRoot (r : ℂ) 3 ∧ Module.finrank ℂ (TorusSpace 1 r r) = 3 ∧
      ∃ A, ActsOnTorusSpace (ofLaurent (variableSum ℂ 1) : Algebra 1 (r ^ 2) r) A ∧
        ∀ c : ℂ, A ≠ c • 1 := by
  obtain ⟨r, hr, ⟨b⟩⟩ := exists_basis_three (Function.Embedding.refl (Fin 3))
  have hs : variableSum ℂ 1 ∈ symmetricLaurent ℂ 1 := symmetricLaurent_values.1
  obtain ⟨A, hA⟩ := exists_actsOnTorusSpace_root (n := 1) (v := r) Nat.one_pos (by norm_num)
    ((IsPrimitiveRoot.coe_units_iff.1 hr).pow_of_coprime 2 (by norm_num)) (pow_one _).symm
    (ofLaurent (variableSum ℂ 1)) (Or.inr ⟨⟨_, hs⟩, 1, by rw [map_one]; rfl⟩)
  refine ⟨r, hr, by simp [Module.finrank_eq_card_basis b], A, hA, fun c hc => ?_⟩
  obtain ⟨g, hg, hAg⟩ := hA 1
  rw [hc, LinearMap.smul_apply, Module.End.one_apply, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq, mem_evaluationKernel] at hAg
  rw [polynomialRep_ofLaurent, OneMemClass.coe_one, mul_one] at hg
  have h1 := (hAg 1).2
  have h2 := (hAg ⟨_, hs⟩).2
  simp only [AddSubgroupClass.coe_sub, SetLike.val_smul, OneMemClass.coe_one, hg, map_sub,
    map_smul, smul_eq_mul, evaluationPairing_one_left, map_one] at h1 h2
  have e1 : evaluationPairing 1 r r (variableSum ℂ 1) (1 : Laurent ℂ 1) =
      evalRho r (variableSum ℂ 1) := by
    rw [evaluationPairing_comm, evaluationPairing_one_left]
  rw [e1, evaluationPairing_box] at h2
  have hs' : evalRho r (variableSum ℂ 1) = (r : ℂ) + (↑r⁻¹ : ℂ) := by
    simp [evalRho, mon, rhoScalar, variableSum, eps, Fin.sum_univ_two]
    ring
  rw [hs'] at h1 h2
  have h3 : (r : ℂ) ^ 3 = 1 := hr.pow_eq_one
  have hi : (↑r⁻¹ : ℂ) = (r : ℂ) ^ 2 := by
    rw [Units.val_inv_eq_inv_val, inv_eq_of_mul_eq_one_right]
    rw [← pow_succ']; exact h3
  have hne : (r : ℂ) ≠ 1 := hr.ne_one (by norm_num)
  have hsum : (r : ℂ) ^ 2 + r + 1 = 0 := by
    have : ((r : ℂ) - 1) * ((r : ℂ) ^ 2 + r + 1) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  rw [hi] at h1 h2
  grind

/-- `f(X)` and `f(Y)` of a symmetric `f` carry the spherical algebra into itself from either
side. -/
theorem mul_mem_sphericalAlgebra {f : Laurent K n} (hf : f ∈ symmetricLaurent K n)
    {H : Algebra n (r ^ 2) v} (hH : H ∈ sphericalAlgebra n r v) :
    scaledOfLaurent f * H ∈ sphericalAlgebra n r v ∧
      H * scaledOfLaurent f ∈ sphericalAlgebra n r v ∧
        yLaurent f * H ∈ sphericalAlgebra n r v := by
  rw [mem_symmetricLaurent] at hf
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [← mul_assoc, (commute_tUnit_ofLaurent hf i).eq, mul_assoc, (hH i).1, mul_smul_comm,
      mul_assoc, (hH i).2, mul_smul_comm]
    exact ⟨rfl, rfl⟩
  · rw [← mul_assoc, (hH i).1, smul_mul_assoc, mul_assoc, ← (commute_tUnit_ofLaurent hf i).eq,
      ← mul_assoc, (hH i).2, smul_mul_assoc]
    exact ⟨rfl, rfl⟩
  · rw [← mul_assoc, (commute_tUnit_yLaurent hf i).eq, mul_assoc, (hH i).1, mul_smul_comm,
      mul_assoc, (hH i).2, mul_smul_comm]
    exact ⟨rfl, rfl⟩

/-- **The spherical algebra is `e H e`, with unit `e`**, for a non-zero idempotent `e` of the
finite Hecke algebra with `T_i e = e T_i = t^(1/2) e`. -/
theorem sphericalAlgebra_corner {e : Algebra n (r ^ 2) v} (he : e * e = e) (he0 : e ≠ 0)
    (hl : ∀ i : Fin n,
      ((tUnit (i : ℕ) : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v) * e = (v : K) • e)
    (hr : ∀ i : Fin n,
      e * ((tUnit (i : ℕ) : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v) = (v : K) • e)
    (hT : e ∈ Algebra.adjoin K (Set.range fun i : Fin n =>
      ((tUnit (i : ℕ) : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v)))
    (H : Algebra n (r ^ 2) v) :
    (H ∈ sphericalAlgebra n r v ↔ ∃ z, H = e * z * e) ∧
      (H ∈ sphericalAlgebra n r v → e * H = H ∧ H * e = H) := by
  obtain ⟨c, hc⟩ : ∃ c : K, ∀ x ∈ sphericalAlgebra n r v, e * x = c • x ∧ x * e = c • x := by
    clear he he0 hl hr
    induction hT using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨v, fun x hx => hx i⟩
    | algebraMap c =>
      exact ⟨c, fun x _ => ⟨(Algebra.smul_def c x).symm,
        (Algebra.commutes c x).symm.trans (Algebra.smul_def c x).symm⟩⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨⟨c, hc⟩, c', hc'⟩ := hy, hy'
      exact ⟨c + c', fun x hx => ⟨by rw [add_mul, (hc x hx).1, (hc' x hx).1, add_smul],
        by rw [mul_add, (hc x hx).2, (hc' x hx).2, add_smul]⟩⟩
    | mul y y' _ _ hy hy' =>
      obtain ⟨⟨c, hc⟩, c', hc'⟩ := hy, hy'
      exact ⟨c * c', fun x hx => ⟨by
        rw [mul_assoc, (hc' x hx).1, mul_smul_comm, (hc x hx).1, smul_smul, mul_comm],
        by rw [← mul_assoc, (hc x hx).2, smul_mul_assoc, (hc' x hx).2, smul_smul]⟩⟩
  have h1 : c = 1 := by
    have h := (hc e fun i => ⟨hl i, hr i⟩).1
    rw [he] at h
    exact (smul_left_injective K he0 (h.symm.trans (one_smul K e).symm))
  simp only [h1, one_smul] at hc
  refine ⟨⟨fun hH => ⟨H, by rw [(hc H hH).1, (hc H hH).2]⟩, ?_⟩, hc H⟩
  rintro ⟨z, rfl⟩ i
  exact ⟨by rw [← mul_assoc, ← mul_assoc, hl i, smul_mul_assoc, smul_mul_assoc],
    by rw [mul_assoc, hr i, mul_smul_comm]⟩

/-- The image of `T_1` in two variables. -/
theorem polynomialRep_tUnit_zero (g : Laurent K 1) :
    polynomialRep 1 (r ^ 2) v (tUnit 0 : (Algebra 1 (r ^ 2) v)ˣ) g =
      demazureLusztig v (0 : Fin 1) g := by
  obtain ⟨-, -, ht⟩ := polynomialRep_units 1 (r ^ 2) 1 v
  exact (LinearMap.congr_fun (congrArg Units.val (ht 0)) g).trans
    (heckeUnit_apply v Nat.one_pos g)

/-- In two variables the idempotent `(1 + t^(1/2) T) / (1 + t)` exists for `t ≠ -1`. -/
theorem exists_symmetrizer_two (hv : (v : K) ^ 2 + 1 ≠ 0) :
    ∃ e : Algebra 1 (r ^ 2) v, e * e = e ∧
      (∀ i : Fin 1,
        ((tUnit (i : ℕ) : (Algebra 1 (r ^ 2) v)ˣ) : Algebra 1 (r ^ 2) v) * e = (v : K) • e) ∧
      (∀ i : Fin 1,
        e * ((tUnit (i : ℕ) : (Algebra 1 (r ^ 2) v)ˣ) : Algebra 1 (r ^ 2) v) = (v : K) • e) ∧
      e ∈ Algebra.adjoin K (Set.range fun i : Fin 1 =>
        ((tUnit (i : ℕ) : (Algebra 1 (r ^ 2) v)ˣ) : Algebra 1 (r ^ 2) v)) ∧
      polynomialRep 1 (r ^ 2) v e (1 : Laurent K 1) = 1 := by
  have h2 := PresentationSanity.tUnit_quadratic (n := 1) (r ^ 2) 1 v 0 Nat.one_pos
  have hgen : ((tUnit 0 : (Algebra 1 (r ^ 2) v)ˣ) : Algebra 1 (r ^ 2) v) ∈
      Algebra.adjoin K (Set.range fun i : Fin 1 =>
        ((tUnit (i : ℕ) : (Algebra 1 (r ^ 2) v)ˣ) : Algebra 1 (r ^ 2) v)) :=
    Algebra.subset_adjoin ⟨0, rfl⟩
  have hone : polynomialRep 1 (r ^ 2) v
      ((tUnit 0 : (Algebra 1 (r ^ 2) v)ˣ) : Algebra 1 (r ^ 2) v) 1 = (v : K) • 1 := by
    rw [polynomialRep_tUnit_zero, demazureLusztig_apply_one]
  simp only [Fin.forall_fin_one, Fin.val_zero]
  generalize ((tUnit 0 : (Algebra 1 (r ^ 2) v)ˣ) : Algebra 1 (r ^ 2) v) = T at h2 hgen hone ⊢
  rw [← Algebra.smul_def] at h2
  refine ⟨((v : K) ^ 2 + 1)⁻¹ • (1 + (v : K) • T), ?_, ?_, ?_,
    Subalgebra.smul_mem _ (add_mem (one_mem _) (Subalgebra.smul_mem _ hgen _)) _, ?_⟩
  case refine_4 =>
    simp only [map_smul, map_add, map_one, LinearMap.smul_apply, LinearMap.add_apply,
      Module.End.one_apply, hone]
    match_scalars
    field_simp
    ring
  all_goals
    simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul, h2]
    match_scalars <;> field_simp <;> ring

/-- In two variables the spherical algebra has an element that fixes `1`. -/
theorem exists_mem_sphericalAlgebra_two (hv : (v : K) ^ 2 + 1 ≠ 0) :
    ∃ H ∈ sphericalAlgebra 1 r v, polynomialRep 1 (r ^ 2) v H (1 : Laurent K 1) = 1 := by
  obtain ⟨e, -, hl, hr, -, he⟩ := exists_symmetrizer_two (r := r) hv
  exact ⟨e, fun i => ⟨hl i, hr i⟩, he⟩

/-- The unit of the whole algebra is not spherical. -/
theorem one_notMem_sphericalAlgebra : (1 : Algebra 1 (r ^ 2) v) ∉ sphericalAlgebra 1 r v := by
  intro h
  have h1 := congrArg (fun H => polynomialRep 1 (r ^ 2) v H (mon (eps 0))) (h (0 : Fin 1)).1
  simp only [mul_one, Fin.val_zero, map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply,
    polynomialRep_tUnit_zero] at h1
  have h3 := demazureLusztig_smul_eps (K := K) v (0 : Fin 1)
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h3
  rw [map_smul, h1, smul_smul] at h3
  have := congrArg (fun p : Laurent K 1 => p.coeff (eps 1)) h3
  have hne : (Pi.single 0 1 : Exponent 1) ≠ Pi.single 1 1 := fun e => by
    simpa using congrFun e 0
  simp [mon, eps, Finsupp.single_eq_of_ne hne.symm] at this

/-- At `t = 1` in two variables the spherical algebra contains that of rank one at trivial
parameters: with `q = r²` the algebra map from `A_q ⋊ ℤ/2` that sends `X` to `X_1 X_2⁻¹`, `Y` to
`Y_1 Y_2⁻¹` and `s` to `T` carries `DAHA.RankOne.sphericalAlgebra` into it. -/
theorem exists_map_rankOne_sphericalAlgebra [_root_.Algebra ℚ K] (r : Kˣ) :
    ∃ φ : RankOne.CrossedProduct K (r ^ 2) →ₐ[K] Algebra 1 (r ^ 2) (1 : Kˣ),
      φ (RankOne.X _) = ↑(x 0 * (x 1)⁻¹ : (Algebra 1 (r ^ 2) (1 : Kˣ))ˣ) ∧
        φ (RankOne.Y _) = ↑(y 0 * (y 1)⁻¹ : (Algebra 1 (r ^ 2) (1 : Kˣ))ˣ) ∧
        φ (RankOne.s _) = ↑(tUnit 0 : (Algebra 1 (r ^ 2) (1 : Kˣ))ˣ) ∧
        ∀ a, RankOne.toDifferenceAlgebra (r ^ 2) a ∈ RankOne.sphericalAlgebra (r ^ 2) 1 1 →
          φ a ∈ sphericalAlgebra 1 r 1 := by
  have R := rels (K := K) (n := 1) (q := r ^ 2) (e := 1) (v := 1)
  have hT : (tUnit 0 * tUnit 0 : (Algebra 1 (r ^ 2) (1 : Kˣ))ˣ) = 1 := Units.ext (by
    have h := mk_rel (n := 1) (q := r ^ 2) (e := 1) (v := (1 : Kˣ)) (.quadratic 0 one_pos)
    simp only [map_mul, map_sub, map_add, AlgHom.commutes, map_zero, ← val_tUnit] at h
    simpa using (hecke_inv h).1)
  have h1 : (piUnit * xUnit : (Algebra 1 (r ^ 2) (1 : Kˣ))ˣ) =
      tUnit 0 * xUnit * tUnit 0 * piUnit := by
    simpa [scalar] using R.p_x one_pos
  have h2 : (piUnit * (tUnit 0 * xUnit * tUnit 0) : (Algebra 1 (r ^ 2) (1 : Kˣ))ˣ) =
      (scalar _ (r ^ 2))⁻¹ * xUnit * piUnit := by
    simpa [Words.lift, Words.down, Words.up, scalar] using R.p_last
  obtain ⟨hWV, hW, hV⟩ := RankOne.involution_relations (fun g => scalar_central (r ^ 2) g) hT h1 h2
  obtain ⟨φ, hX, hY, hs⟩ := RankOne.CrossedProduct.exists_algHom (r ^ 2) _ _ (tUnit 0) (by
    have h := congrArg Units.val hWV
    rw [zpow_two, Algebra.smul_def, Units.val_mul (r ^ 2), map_mul]
    exact h) hT hW hV
  refine ⟨φ, hX.trans ?_, hY.trans ?_, hs, fun a ha i => ?_⟩
  · simp [x, Words.lift, Words.down, Words.up]
  · have hTi : (tUnit 0 : (Algebra 1 (r ^ 2) (1 : Kˣ))ˣ)⁻¹ = tUnit 0 :=
      inv_eq_of_mul_eq_one_right hT
    have hy : (y 1 : (Algebra 1 (r ^ 2) (1 : Kˣ))ˣ) = tUnit 0 * piUnit := by
      simp [y, Words.down, hTi, mul_assoc, hT]
    rw [hy]
    simp [y, Words.down]
  · obtain rfl := Subsingleton.elim i 0
    obtain ⟨b, -, hb⟩ := ha
    have he : RankOne.s (r ^ 2) * RankOne.symmetrizer (r ^ 2) = RankOne.symmetrizer (r ^ 2) ∧
        RankOne.symmetrizer (r ^ 2) * RankOne.s (r ^ 2) = RankOne.symmetrizer (r ^ 2) := by
      constructor <;> simp [RankOne.symmetrizer, mul_add, add_mul, RankOne.s_mul_s, add_comm]
    have h : RankOne.s (r ^ 2) * a = a ∧ a * RankOne.s (r ^ 2) = a := by
      constructor <;> refine RankOne.injective_toDifferenceAlgebra (r ^ 2) ?_
      · rw [map_mul, hb, ← mul_assoc, ← mul_assoc, ← map_mul, he.1]
      · rw [map_mul, hb, mul_assoc, ← map_mul, he.2]
    rw [Units.val_one, one_smul]
    exact ⟨(congrArg (· * φ a) hs).symm.trans ((map_mul φ _ _).symm.trans (congrArg φ h.1)),
      (congrArg (φ a * ·) hs).symm.trans ((map_mul φ _ _).symm.trans (congrArg φ h.2))⟩

end DAHA.TypeA.EvaluationPairingSanity

namespace Supplements.EvaluationPairingSanity

open DAHA.TypeA DAHA.TypeA.EvaluationPairingSanity

variable {K : Type*} [Field K] {r v : Kˣ}

/-- In one variable pairing with `X ^ b` is evaluation at `q ^ b`. -/
theorem evaluationPairing_aeval (p : Polynomial K) (b : ℤ) :
    evaluationPairing 0 r v (Polynomial.aeval (mon ![1]) p) (mon ![b]) =
      p.eval (((r ^ 2) ^ b : Kˣ) : K) := by
  have hX : ∀ a : ℕ, (mon ![1] : Laurent K 0) ^ a = mon ![(a : ℤ)] := fun a => by
    rw [mon, AddMonoidAlgebra.single_pow, one_pow, mon]
    congr 1
    funext j
    fin_cases j
    simp
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add]
  | monomial a c =>
    have h : ((r ^ 2) ^ b) ^ a = r ^ (2 * (a : ℤ) * b) := by
      rw [← zpow_natCast r, ← zpow_mul, ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]
      congr 1
      ring
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, map_smul, LinearMap.smul_apply, hX,
      evaluationPairing_one_variable, Polynomial.eval_monomial, ← Units.val_pow_eq_pow_val, h,
      smul_eq_mul]

/-- In one variable the space of the torus has one dimension for each power of `q`, whatever `t`:
over a finite field it has `|K| ^ M` elements, for `q` of order `M`. -/
theorem natCard_torusSpace_one_variable [Finite K] (r v : Kˣ) :
    Nat.card (TorusSpace 0 r v) = Nat.card K ^ orderOf (r ^ 2) := by
  have hM : (0 : ℤ) < orderOf (r ^ 2) := Int.natCast_pos.2 (orderOf_pos _)
  have hmem : ∀ f : Laurent K 0, f ∈ symmetricLaurent K 0 := fun f =>
    (mem_symmetricLaurent f).2 fun i => i.elim0
  have hsingle : ∀ (a : Exponent 0) (c : K), AddMonoidAlgebra.single a c = c • mon ![a 0] :=
    fun a c => by
      rw [mon, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      exact congrArg (AddMonoidAlgebra.single · c) (funext fun j => by fin_cases j; rfl)
  have hper : ∀ (f : Laurent K 0) (b : ℤ), evaluationPairing 0 r v f (mon ![b]) =
      evaluationPairing 0 r v f (mon ![b % orderOf (r ^ 2)]) := fun f b => by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hf, hg]
    | single a c =>
      have h : ∀ b : ℤ, r ^ (2 * a 0 * b) = ((r ^ 2) ^ b) ^ a 0 := fun b => by
        rw [← zpow_natCast r, ← zpow_mul, ← zpow_mul, Nat.cast_ofNat]
        congr 1
        ring
      rw [hsingle, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        evaluationPairing_one_variable, evaluationPairing_one_variable, h, h, zpow_mod_orderOf]
  let Φ : symmetricLaurent K 0 →ₗ[K] Fin (orderOf (r ^ 2)) → K :=
    LinearMap.pi fun b => ((evaluationPairing 0 r v).flip (mon ![(b : ℤ)])).comp
      (symmetricLaurent K 0).val.toLinearMap
  have hΦ : ∀ f b, Φ f b = evaluationPairing 0 r v f (mon ![(b : ℤ)]) := fun _ _ => rfl
  have hker : evaluationKernel 0 r v = LinearMap.ker Φ := by
    ext f
    rw [mem_evaluationKernel, LinearMap.mem_ker]
    refine ⟨fun h => funext fun b => (h ⟨_, hmem _⟩).1, fun h => ?_⟩
    suffices hg : ∀ g : Laurent K 0, evaluationPairing 0 r v f g = 0 from
      fun g => ⟨hg g, (evaluationPairing_comm _ _).trans (hg g)⟩
    intro g
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
    | single a c =>
      have h0 := congrFun h ⟨(a 0 % orderOf (r ^ 2)).toNat, by
        have := Int.emod_lt_of_pos (a 0) hM
        have := Int.emod_nonneg (a 0) hM.ne'
        omega⟩
      rw [hΦ, Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne'), ← hper] at h0
      rw [hsingle, map_smul, h0, Pi.zero_apply, smul_zero]
  have hs : Function.Surjective Φ := fun c => by
    let x : Fin (orderOf (r ^ 2)) → K := fun b => (((r ^ 2) ^ (b : ℕ) : Kˣ) : K)
    have hx : Set.InjOn x (Finset.univ : Finset (Fin (orderOf (r ^ 2)))) := fun a _ b _ h =>
      Fin.ext (pow_injOn_Iio_orderOf a.2 b.2 (Units.ext h))
    refine ⟨⟨Polynomial.aeval (mon ![1]) (Lagrange.interpolate Finset.univ x c), hmem _⟩,
      funext fun b => ?_⟩
    rw [hΦ, evaluationPairing_aeval, zpow_natCast]
    exact Lagrange.eval_interpolate_at_node c hx (Finset.mem_univ b)
  rw [Nat.card_congr ((Submodule.quotEquivOfEq _ _ hker).trans
    (Φ.quotKerEquivOfSurjective hs)).toEquiv, Nat.card_fun, Nat.card_fin]

end Supplements.EvaluationPairingSanity

end
