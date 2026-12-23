import Canon.Lemmas.ComplementaryLemmas.FormalGroup.HazewinkelSum
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.PolynomialData
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.Integrality

/-!
# The functional equations of Hazewinkel's universal logarithm

Hazewinkel's Lemma (11.2.4): for every prime `p`, the series `h_U(X)` satisfies a functional
equation `h_U(X) - Σ_{i ≥ 1} p⁻¹ U_{pⁱ} h_U^{(pⁱ)}(X^{pⁱ}) ∈ ℤ_(p)[U][[X]]`. Hence the formal group
law `H_U` with logarithm `h_U` exists over `ℤ[U]` (Theorem (11.1.5), the first part).
-/

noncomputable section

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

open MvFormalGroup

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (p : ℕ) [Fact p.Prime] {m : ℕ} (χ : HazewinkelChoice)

/-- Functional equation ingredients over `ℤ_(p)[V] ⊂ ℚ[V]`: `σ(V) = V ^ p` and the ideal `(p)`. -/
abbrev localPolynomialData (I : Type*) :
    FunctionalEquationData (MvPolynomial I (localInt p)) (MvPolynomial I ℚ) :=
  mvPolynomialData (localData p) I

/-- The iterates of `σ` over `ℚ[V]`: `σⁱ(V) = V ^ (pⁱ)`. -/
theorem localPolynomialData_σ_pow (I : Type*) (i : ℕ) (f : MvPolynomial I ℚ) :
    ((localPolynomialData p I).σ ^ i) f = MvPolynomial.expand (p ^ i) f := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, RingHom.coe_mul, Function.comp_apply, ih]
    change MvPolynomial.expand (p ^ i) (MvPolynomial.map (RingHom.id ℚ) (MvPolynomial.expand p f)) =
      _
    rw [MvPolynomial.map_id, pow_succ, MvPolynomial.expand_mul]

variable {p}

/-- Base change of Hazewinkel's `U(i, n)`. -/
theorem map_hazewinkelU {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (i : Fin m)
    (n : Fin m →₀ ℕ) : MvPolynomial.map φ (hazewinkelU R m i n) = hazewinkelU R' m i n := by
  rw [hazewinkelU, hazewinkelU]
  split_ifs
  · exact MvPolynomial.map_X φ _
  · exact map_one _
  · exact map_zero _

/-- Base change of Hazewinkel's monomials `U_{q₁} U_{q₂}^{(q₁)} ⋯`. -/
theorem map_hazewinkelMonomial {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (l : List ℕ) (d : Fin m →₀ ℕ) (i : Fin m) :
    MvPolynomial.map φ (hazewinkelMonomial R m l d i) = hazewinkelMonomial R' m l d i := by
  induction l generalizing i with
  | nil => exact map_hazewinkelU φ i d
  | cons q l ih =>
    rw [hazewinkelMonomial, hazewinkelMonomial, Matrix.mulVec, Matrix.mulVec, dotProduct,
      dotProduct, map_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, hazewinkelUMatrix, hazewinkelUMatrix, Matrix.of_apply, Matrix.of_apply,
      map_hazewinkelU, MvPolynomial.map_expand, ih]

/-- Hazewinkel's monomials have integral coefficients. -/
theorem hazewinkelMonomial_mem (l : List ℕ) (d : Fin m →₀ ℕ) (i : Fin m) :
    hazewinkelMonomial ℚ m l d i ∈ (algebraMap (MvPolynomial (HazewinkelIndex m) (localInt p))
      (MvPolynomial (HazewinkelIndex m) ℚ)).range :=
  ⟨hazewinkelMonomial (localInt p) m l d i, map_hazewinkelMonomial _ l d i⟩

/-- `ℤ_(p)`-multiples of polynomials over `ℤ_(p)` are polynomials over `ℤ_(p)`. -/
theorem smul_mem_range {I : Type*} {r : ℚ} (hr : r ∈ localInt p) {f : MvPolynomial I ℚ}
    (hf : f ∈ (algebraMap (MvPolynomial I (localInt p)) (MvPolynomial I ℚ)).range) :
    r • f ∈ (algebraMap (MvPolynomial I (localInt p)) (MvPolynomial I ℚ)).range := by
  rw [mem_range_algebraMap_iff] at hf ⊢
  intro n
  obtain ⟨a, ha⟩ := hf n
  exact ⟨⟨r, hr⟩ * a, by rw [map_mul, ha, MvPolynomial.coeff_smul, smul_eq_mul]; rfl⟩

variable (p) in
/-- The matrices `p⁻¹ U_{pⁱ}` of the functional equation. -/
def hazewinkelType (m : ℕ) (i : ℕ+) :
    Matrix (Fin m) (Fin m) (MvPolynomial (HazewinkelIndex m) ℚ) :=
  (p : ℚ)⁻¹ • hazewinkelUMatrix ℚ m (p ^ (i : ℕ))

/-- The coefficients of `h_U` as sums over decompositions. -/
theorem hazewinkelLogCoeff_apply (n : Fin m →₀ ℕ) (j : Fin m) :
    hazewinkelLogCoeff m χ n j =
      ∑ᶠ x ∈ decompositions n, χ.seqCoeff x.1 • hazewinkelMonomial ℚ m x.1 x.2 j := by
  have := (Pi.evalAddMonoidHom
    (fun _ : Fin m ↦ MvPolynomial (HazewinkelIndex m) ℚ) j).map_finsum_mem
    (fun x : List ℕ × (Fin m →₀ ℕ) ↦ χ.seqCoeff x.1 • hazewinkelMonomial ℚ m x.1 x.2)
    (finite_decompositions n)
  exact this

omit [Fact p.Prime] in
/-- The term `p⁻¹ U_q (a_n)^{(q)}` of the functional equation, as a sum over decompositions. -/
theorem sum_hazewinkelType_mul_expand (i : ℕ) (n : Fin m →₀ ℕ) (j : Fin m) :
    ∑ k, hazewinkelType p m i.succPNat j k *
        MvPolynomial.expand (p ^ (i + 1)) (hazewinkelLogCoeff m χ n k) =
      ∑ᶠ x ∈ decompositions n, ((p : ℚ)⁻¹ * χ.seqCoeff x.1) •
        hazewinkelMonomial ℚ m (p ^ (i + 1) :: x.1) x.2 j := by
  let L : (Fin m → MvPolynomial (HazewinkelIndex m) ℚ) →+ MvPolynomial (HazewinkelIndex m) ℚ :=
    { toFun := fun v ↦ ∑ k, hazewinkelType p m i.succPNat j k *
        MvPolynomial.expand (p ^ (i + 1)) (v k)
      map_zero' := by simp
      map_add' := fun v w ↦ by simp only [Pi.add_apply, map_add, mul_add, sum_add_distrib] }
  have h := L.map_finsum_mem
    (fun x : List ℕ × (Fin m →₀ ℕ) ↦ χ.seqCoeff x.1 • hazewinkelMonomial ℚ m x.1 x.2)
    (finite_decompositions n)
  refine h.trans (finsum_mem_congr rfl fun x _ ↦ ?_)
  change ∑ k, hazewinkelType p m i.succPNat j k *
    MvPolynomial.expand (p ^ (i + 1)) (χ.seqCoeff x.1 • hazewinkelMonomial ℚ m x.1 x.2 k) = _
  rw [hazewinkelMonomial, Matrix.mulVec, dotProduct, smul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, hazewinkelType, Matrix.smul_apply, Nat.succPNat_coe, Nat.succ_eq_add_one,
    smul_mul_smul_comm]

/-- `a_0 = 0`. -/
theorem hazewinkelLogCoeff_zero (j : Fin m) : hazewinkelLogCoeff m χ 0 j = 0 := by
  rw [hazewinkelLogCoeff_apply]
  refine finsum_mem_of_eqOn_zero fun x hx ↦ absurd ?_ hx.2.1.1
  have h1 := one_le_prod fun q hq ↦ (hx.1 q hq).two_le
  exact (smul_eq_zero.1 hx.2.2).resolve_left (by omega)

/-- Hazewinkel's Lemma (11.2.4), on coefficients: `a_n - Σ_{i ≥ 1} p⁻¹ U_{pⁱ} a_{n / pⁱ}^{(pⁱ)}`
lies in `ℤ_(p)[U]`. -/
theorem hazewinkelLogCoeff_sub_mem (n : Fin m →₀ ℕ) (j : Fin m) :
    hazewinkelLogCoeff m χ n j - ∑ i ∈ (range n.degree).filter fun i ↦ ∀ l, p ^ (i + 1) ∣ n l,
        ∑ k, hazewinkelType p m i.succPNat j k * MvPolynomial.expand (p ^ (i + 1))
          (hazewinkelLogCoeff m χ (quot (p ^ (i + 1)) n) k) ∈
      (algebraMap (MvPolynomial (HazewinkelIndex m) (localInt p))
        (MvPolynomial (HazewinkelIndex m) ℚ)).range := by
  have hp : p.Prime := Fact.out
  simp only [sum_hazewinkelType_mul_expand]
  rw [hazewinkelLogCoeff_apply, finsum_decompositions hp, add_sub_assoc, ← sum_sub_distrib]
  refine add_mem ?_ (sum_mem fun i _ ↦ ?_)
  · refine finsum_mem_induction (· ∈ (algebraMap (MvPolynomial (HazewinkelIndex m) (localInt p))
      (MvPolynomial (HazewinkelIndex m) ℚ)).range) (zero_mem _) (fun _ _ ↦ add_mem)
      fun x hx ↦ smul_mem_range ?_ (hazewinkelMonomial_mem _ _ _)
    rcases x with ⟨_ | ⟨q, l⟩, d⟩
    · exact one_mem _
    · exact seqCoeff_cons_mem χ hx.1.1 (hx.2 q l rfl)
  · rw [← finsum_mem_sub_distrib _ _ (finite_decompositions _)]
    refine finsum_mem_induction (· ∈ (algebraMap (MvPolynomial (HazewinkelIndex m) (localInt p))
      (MvPolynomial (HazewinkelIndex m) ℚ)).range) (zero_mem _) (fun _ _ ↦ add_mem)
      fun x hx ↦ ?_
    rw [← sub_smul]
    refine smul_mem_range (seqCoeff_cons_sub_mem χ (fun y hy ↦ ?_) (hp.pow_minFac i.succ_ne_zero))
      (hazewinkelMonomial_mem _ _ _)
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hp.isPrimePow.pow i.succ_ne_zero
    · exact hx.1 y hy

/-- A functional equation over `ℚ[V]` at `p`, from its form on coefficients. -/
theorem isOfType_of_coeff {I : Type*} {S : ℕ+ → Matrix (Fin m) (Fin m) (MvPolynomial I ℚ)}
    {f : Fin m → MvPowerSeries (Fin m) (MvPolynomial I ℚ)} (h0 : ∀ j, constantCoeff (f j) = 0)
    (h : ∀ n j, coeff n (f j) - ∑ i ∈ (range n.degree).filter fun i ↦ ∀ l, p ^ (i + 1) ∣ n l,
        ∑ k, S i.succPNat j k *
          MvPolynomial.expand (p ^ (i + 1)) (coeff (quot (p ^ (i + 1)) n) (f k)) ∈
      (algebraMap (MvPolynomial I (localInt p)) (MvPolynomial I ℚ)).range) :
    IsOfType (localPolynomialData p I) S f := by
  refine ⟨h0, fun j n ↦ ?_⟩
  rw [coeff_remainder]
  simp only [localPolynomialData_σ_pow]
  exact h n j

/-- Hazewinkel's Lemma (11.2.4): `h_U(X)` satisfies a functional equation at every prime `p`. -/
theorem isOfType_hazewinkelLog :
    IsOfType (localPolynomialData p (HazewinkelIndex m)) (hazewinkelType p m)
      (hazewinkelLog m χ) :=
  isOfType_of_coeff (fun j ↦ hazewinkelLogCoeff_zero χ j) fun n j ↦
    hazewinkelLogCoeff_sub_mem χ n j

/-- The matrices `p⁻¹ U`, for `U` over `ℤ_(p)[V]`, multiply the ideal `(p)` into `ℤ_(p)[V]`. -/
theorem inv_smul_mul_mem {I : Type*} {u : MvPolynomial I ℚ}
    (hu : u ∈ (algebraMap (MvPolynomial I (localInt p)) (MvPolynomial I ℚ)).range)
    {a : MvPolynomial I (localInt p)} (ha : a ∈ (localPolynomialData p I).𝔞) :
    (p : ℚ)⁻¹ • u * algebraMap (MvPolynomial I (localInt p)) (MvPolynomial I ℚ) a ∈
      (algebraMap (MvPolynomial I (localInt p)) (MvPolynomial I ℚ)).range := by
  rw [smul_mul_assoc, ← mul_smul_comm]
  refine mul_mem hu (mem_range_algebraMap_iff.2 fun n ↦ ?_)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (MvPolynomial.mem_map_C_iff.1 ha n)
  refine ⟨c, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [MvPolynomial.coeff_smul, algebraMap_mvPolynomial, MvPolynomial.coeff_map, ← hc, map_mul,
    map_natCast, smul_eq_mul]
  field_simp

/-- The matrices of Hazewinkel's functional equation multiply the ideal `(p)` into `ℤ_(p)[U]`. -/
theorem hazewinkelType_mul_mem (i : ℕ+) (j k : Fin m) :
    ∀ a ∈ (localPolynomialData p (HazewinkelIndex m)).𝔞, hazewinkelType p m i j k *
      algebraMap (MvPolynomial (HazewinkelIndex m) (localInt p))
        (MvPolynomial (HazewinkelIndex m) ℚ) a ∈
      (algebraMap (MvPolynomial (HazewinkelIndex m) (localInt p))
        (MvPolynomial (HazewinkelIndex m) ℚ)).range :=
  fun _ ha ↦ inv_smul_mul_mem ⟨hazewinkelU _ m _ _, map_hazewinkelU _ _ _⟩ ha

/-- A polynomial over `ℚ` which lies in `ℤ_(p)[V]` for every prime `p` lies in `ℤ[V]`. -/
theorem mem_range_map_intCast {I : Type*} {f : MvPolynomial I ℚ}
    (h : ∀ (p : ℕ) [Fact p.Prime],
      f ∈ (algebraMap (MvPolynomial I (localInt p)) (MvPolynomial I ℚ)).range) :
    f ∈ (MvPolynomial.map (σ := I) (Int.castRingHom ℚ)).range := by
  rw [← MvPolynomial.support_sum_monomial_coeff f]
  refine sum_mem fun n _ ↦ ?_
  obtain ⟨a, ha⟩ := exists_intCast_eq_of_forall_mem (x := MvPolynomial.coeff n f) fun p _ ↦ by
    obtain ⟨c, hc⟩ := mem_range_algebraMap_iff.1 (h p) n
    rw [← hc]
    exact c.2
  exact ⟨MvPolynomial.monomial n a, by rw [MvPolynomial.map_monomial, eq_intCast, ha]⟩

/-- A multi-index of degree `1` is some `e(k)`. -/
theorem exists_eq_single_one {n : Fin m →₀ ℕ} (hn : n.degree = 1) :
    ∃ k, n = Finsupp.single k 1 := by
  have : n ∈ Set.range fun k : Fin m ↦ Finsupp.single k 1 := by
    rw [Finsupp.range_single_one]
    exact hn
  obtain ⟨k, hk⟩ := this
  exact ⟨k, hk.symm⟩

/-- The only decomposition of `e(k)` is the one with `t = 0`. -/
theorem decompositions_single_one (k : Fin m) :
    decompositions (Finsupp.single k 1) = {([], Finsupp.single k 1)} := by
  ext ⟨l, d⟩
  rw [Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hl, -, he⟩
    dsimp only at hl he
    rcases l with _ | ⟨q, l⟩
    · exact ⟨rfl, by rwa [List.prod_nil, one_smul] at he⟩
    · have h1 := congrArg Finsupp.degree he
      rw [map_nsmul, Finsupp.degree_single, smul_eq_mul, List.prod_cons, mul_assoc] at h1
      have h2 := Nat.eq_one_of_mul_eq_one_right h1
      have h3 := (hl q List.mem_cons_self).two_le
      omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun q hq ↦ absurd hq List.not_mem_nil, ⟨Finsupp.single_ne_zero.2 one_ne_zero,
      fun i q hq h ↦ ?_⟩, by rw [List.prod_nil, one_smul]⟩
    have := congrArg Finsupp.degree h
    rw [Finsupp.degree_single, Finsupp.degree_single] at this
    exact hq.one_lt.ne this

/-- `U(i, e(k)) = δ_{ik}`. -/
theorem hazewinkelU_single_one (R : Type*) [CommRing R] (i k : Fin m) :
    hazewinkelU R m i (Finsupp.single k 1) = if i = k then 1 else 0 := by
  rw [hazewinkelU, dif_neg (by rw [Finsupp.degree_single]; norm_num)]
  refine if_congr ?_ rfl rfl
  rw [Finsupp.single_left_inj one_ne_zero, eq_comm]

/-- `a_{e(k)} = e(k)`. -/
theorem hazewinkelLogCoeff_single_one (k j : Fin m) :
    hazewinkelLogCoeff m χ (Finsupp.single k 1) j = if j = k then 1 else 0 := by
  rw [hazewinkelLogCoeff_apply, decompositions_single_one, finsum_mem_singleton,
    HazewinkelChoice.seqCoeff, one_smul, hazewinkelMonomial, hazewinkelUVec, hazewinkelU_single_one]

/-- `h_U(X) ≡ X` modulo degree `2`. -/
theorem modEqDegree_hazewinkelLog (j : Fin m) : ModEqDegree 2 (hazewinkelLog m χ j) (X j) := by
  intro n hn
  change hazewinkelLogCoeff m χ n j = _
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [hazewinkelLogCoeff_zero, coeff_zero_X]
  obtain ⟨k, rfl⟩ := exists_eq_single_one (n := n) (by
    have := Nat.pos_of_ne_zero fun h ↦ hn0 ((Finsupp.degree_eq_zero_iff n).1 h)
    omega)
  rw [hazewinkelLogCoeff_single_one, coeff_X]
  refine if_congr ?_ rfl rfl
  rw [Finsupp.single_left_inj one_ne_zero, eq_comm]

/-- Hazewinkel's Theorem (11.1.5), existence: there is a commutative formal group law `H_U` over
`ℤ[U]` with logarithm `h_U` over `ℚ[U]`. -/
theorem exists_hazewinkelUniversal (m : ℕ) (χ : HazewinkelChoice) :
    ∃ F : MvFormalGroup (MvPolynomial (HazewinkelIndex m) ℤ) m, F.IsComm ∧ ∀ i,
      (hazewinkelLog m χ i).subst
          (fun j ↦ (F.toFun j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
        (hazewinkelLog m χ i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) _)) +
          (hazewinkelLog m χ i).subst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) _)) := by
  obtain ⟨F, hF, -, h⟩ := exists_mvFormalGroup_of_lawOfLog
    (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
    (modEqDegree_hazewinkelLog χ) fun i e ↦ mem_range_map_intCast fun p _ ↦
      (isOfType_hazewinkelLog (p := p) χ).coeff_lawOfLog_mem hazewinkelType_mul_mem
        (modEqDegree_hazewinkelLog χ) i e
  exact ⟨F, hF, h⟩

/-- `H_U` has the logarithm `h_U`: Hazewinkel's `H_U(X, Y) = h_U⁻¹(h_U(X) + h_U(Y))`. -/
theorem hazewinkelUniversal_spec (m : ℕ) (χ : HazewinkelChoice) (i : Fin m) :
    (hazewinkelLog m χ i).subst (fun j ↦
        ((hazewinkelUniversal m χ).toFun j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
      (hazewinkelLog m χ i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) _)) +
        (hazewinkelLog m χ i).subst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) _)) := by
  obtain ⟨F, -, hF⟩ := exists_hazewinkelUniversal m χ
  exact Classical.epsilon_spec (p := fun F : MvFormalGroup _ m ↦ ∀ i,
    (hazewinkelLog m χ i).subst (fun j ↦ (F.toFun j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
      (hazewinkelLog m χ i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) _)) +
        (hazewinkelLog m χ i).subst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) _)))
    ⟨F, hF⟩ i

end ComplementaryLemmas.FunctionalEquation
