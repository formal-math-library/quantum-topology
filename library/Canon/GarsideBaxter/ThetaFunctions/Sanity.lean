import Canon.GarsideBaxter.ThetaFunctions
import Canon.Lemmas.Cluster.Scattering.Mutation.PositiveChamber
import Canon.Lemmas.Cluster.Scattering.PrincipalData
import Canon.Lemmas.Cluster.UpperAlgebraExamples
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Disconnected
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.FirstDegree
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.OneExchangeable
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.DisconnectedTheta
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TwoExchangeable.Theta
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for theta functions with frozen indices

With one exchangeable index `c` all theta functions are computed: one monomial at non-negative
height at `c`, the binomial coefficients of `(1 + X) ^ n` at height `-n`.  This gives `A⁻¹ (1 + t)`
for one variable, `A₀⁻¹ (1 + t₀ A₁)` for the seed of type `A₂` with the second index frozen, and
`X₁ (1 + X₀)` and its square on the Poisson variety of the latter.  With any indices, an exponent
that is non-negative on the exchangeable ones has no theta function but its monomial.  With two
exchangeable indices, joined by an arrow or not, the expansions of two, three and four terms are
computed.
-/

namespace GarsideBaxter.ThetaFunctionsSanity

open Cluster Cluster.UpperAlgebraExamples

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A point with linearly independent coordinates is general. -/
theorem isGenericOn_zero_of_li {ι : Type*} [Fintype ι] {Q : ι → ℝ} (h : LinearIndependent ℚ Q) :
    IsGenericOn 0 Q := by
  refine isGenericOn_zero fun c hc h0 => hc ?_
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff] at h
  refine funext (h c ?_)
  simpa [intPairing, dotProduct, zsmul_eq_mul] using h0

omit [DecidableEq J] in
/-- The positive chamber has a general point. -/
theorem exists_point (ex : Finset J) :
    ∃ Q ∈ interior (positiveChamber (ex.map Function.Embedding.inl) : Set (J ⊕ J → ℝ)),
      LinearIndependent ℚ Q := by
  refine exists_linearIndependent_mem_nhds (y := fun _ => (1 : ℝ)) (interior_mem_nhds.2 ?_)
  refine Filter.mem_of_superset (set_pi_mem_nhds (Set.toFinite Set.univ)
    fun _ _ => Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)) fun x hx j _ => ?_
  exact le_of_lt (hx j trivial)

omit [Fintype J] [DecidableEq J] in
/-- At a general point of the positive chamber the coordinate of an exchangeable index is
positive. -/
theorem pos_of_mem {ex : Finset J} {c : J} (hc : c ∈ ex) {Q : J ⊕ J → ℝ}
    (hQ : Q ∈ interior (positiveChamber (ex.map Function.Embedding.inl)))
    (hli : LinearIndependent ℚ Q) : 0 < Q (.inl c) :=
  lt_of_le_of_ne (interior_subset hQ _ (Finset.mem_map_of_mem Function.Embedding.inl hc))
    (Ne.symm (hli.ne_zero _))

/-- The exponent of the wall of the exchangeable index `c`. -/
def wallMonomial (ε : Matrix J J ℤ) (c : J) : J ⊕ J → ℤ :=
  Sum.elim (ε c) (Pi.single c 1)

/-- The column of an exchangeable index in the matrix with principal coefficients is the monomial
of its wall. -/
theorem column_eq_wallMonomial {ex : Finset J} (ε : Matrix J J ℤ) (c : J)
    (e : (ex.map Function.Embedding.inl : Finset (J ⊕ J))) (he : (e : J ⊕ J) = .inl c) :
    (fun i => principalCoefficientMatrix (Matrix.of fun i (j : ex) => ε j.1 i) (fun _ => 1) i e) =
      wallMonomial ε c := by
  obtain ⟨e, he'⟩ := e
  subst he
  funext i
  rcases i with i | i
  · simp [principalCoefficientMatrix, wallMonomial]
  · simp [principalCoefficientMatrix, wallMonomial, Pi.single_apply,
      OneExchangeable.multiplierLcm_const_one]
    by_cases hi : i = c <;> simp [hi]

/-- The expected theta function with one exchangeable index `c`. -/
noncomputable def expected (ε : Matrix J J ℤ) (c : J) (p : J ⊕ J → ℤ) : (J ⊕ J → ℤ) →₀ ℚ :=
  Finsupp.single p 1 +
    if p (.inl c) = -1 then Finsupp.single (p + wallMonomial ε c) 1 else 0

/-- The diagram with the initial wall exists and every cluster diagram has the expected theta
function. -/
theorem single_index (ε : Matrix J J ℤ) (c : J) (h : ε c c = 0) :
    let B := principalCoefficientMatrix
      (Matrix.of fun i (j : ({c} : Finset J)) => ε j.1 i) fun _ => 1
    (∃ 𝔇 : ScatteringDiagram B ℚ, 𝔇.IsClusterDiagram fun _ => 1) ∧
      ∀ 𝔇 : ScatteringDiagram B ℚ, 𝔇.IsClusterDiagram (fun _ => 1) →
        ∀ Q ∈ interior (positiveChamber (({c} : Finset J).map Function.Embedding.inl)),
          LinearIndependent ℚ Q → ∀ p : J ⊕ J → ℤ, -1 ≤ p (.inl c) →
            ∀ a, 𝔇.multiplierTheta (fun _ => 1) Q p a = expected ε c p a := by
  intro B
  let e : (({c} : Finset J).map Function.Embedding.inl : Finset (J ⊕ J)) :=
    ⟨.inl c, Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_singleton_self c)⟩
  have he : ∀ j, j = e := fun j => by
    obtain ⟨i, hi, hij⟩ := Finset.mem_map.1 j.2
    obtain rfl := Finset.mem_singleton.1 hi
    exact Subtype.ext hij.symm
  have hinj : Function.Injective B.mulVec := principalCoefficientMatrix_mulVec_injective _ _
  refine ⟨?_, fun 𝔇 h𝔇 Q hQ hli p hp a => ?_⟩
  · obtain ⟨𝔇, -, -, -, -, -, h𝔇⟩ := OneExchangeable.exists_isClusterDiagram (B := B) he h hinj
    exact ⟨𝔇, h𝔇⟩
  have hpos : 0 < Q (.inl c) := pos_of_mem (Finset.mem_singleton_self c) hQ hli
  have hp' : p e = -1 ∨ 0 ≤ p e ∧ 0 < Q e := by
    change p (.inl c) = -1 ∨ 0 ≤ p (.inl c) ∧ 0 < Q (.inl c)
    rcases eq_or_lt_of_le hp with h1 | h1
    exacts [.inl h1.symm, .inr ⟨by omega, hpos⟩]
  have hcol : (fun i => B i e) = wallMonomial ε c := column_eq_wallMonomial ε c e rfl
  rw [OneExchangeable.multiplierTheta_eq he h𝔇 hinj (isGenericOn_zero_of_li hli) hp' a, hcol]
  change (if a = p then (1 : ℚ) else 0) +
    (if p (.inl c) = -1 ∧ 0 < Q (.inl c) ∧ a = p + wallMonomial ε c then 1 else 0) = _
  simp only [expected, hpos, true_and]
  by_cases h1 : p (.inl c) = -1 <;> simp [h1, Finsupp.single_apply, eq_comm]

/-- Property: with one exchangeable index `c` the theta function of height at least `-1` is the
monomial, and one more at height `-1`, and nothing else is the theta function. -/
theorem isThetaFunction_singleton_iff (ε : Matrix J J ℤ) (c : J) (h : ∀ j, ε c j = -ε j c)
    {p : J ⊕ J → ℤ} (hp : -1 ≤ p (.inl c)) (θ : (J ⊕ J → ℤ) →₀ ℚ) :
    IsThetaFunction ε {c} p θ ↔ θ = expected ε c p := by
  obtain ⟨hex, hval⟩ := single_index ε c (by have := h c; omega)
  refine ⟨fun hθ => ?_, fun hθ => ⟨by simpa using h, hex, fun 𝔇 h𝔇 Q hQ hli a => ?_⟩⟩
  · obtain ⟨𝔇, h𝔇⟩ := hex
    obtain ⟨Q, hQ, hli⟩ := exists_point ({c} : Finset J)
    exact Finsupp.ext fun a =>
      (hθ.2.2 𝔇 h𝔇 Q hQ hli a).symm.trans (hval 𝔇 h𝔇 Q hQ hli p hp a)
  · rw [hθ]
    exact hval 𝔇 h𝔇 Q hQ hli p hp a

/-- Property: with one exchangeable index `c`, at height `-n` at `c` the theta function has the
binomial coefficients of `(1 + X) ^ n`, `X` the monomial of the wall: a line bends by the power
`n` of the wall function. -/
theorem isThetaFunction_singleton_neg_iff (ε : Matrix J J ℤ) (c : J) (h : ∀ j, ε c j = -ε j c)
    {p : J ⊕ J → ℤ} (hp : p (.inl c) < 0) (θ : (J ⊕ J → ℤ) →₀ ℚ) :
    IsThetaFunction ε {c} p θ ↔ θ = ∑ j ∈ Finset.range ((p (.inl c)).natAbs + 1),
      Finsupp.single (p + (j : ℤ) • wallMonomial ε c) ((p (.inl c)).natAbs.choose j : ℚ) := by
  classical
  obtain ⟨hex, -⟩ := single_index ε c (by have := h c; omega)
  let e : (({c} : Finset J).map Function.Embedding.inl : Finset (J ⊕ J)) :=
    ⟨.inl c, Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_singleton_self c)⟩
  have he : ∀ j, j = e := fun j => by
    obtain ⟨i, hi, hij⟩ := Finset.mem_map.1 j.2
    obtain rfl := Finset.mem_singleton.1 hi
    exact Subtype.ext hij.symm
  have hval : ∀ 𝔇 : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : ({c} : Finset J)) => ε j.1 i) fun _ => 1) ℚ,
      𝔇.IsClusterDiagram (fun _ => 1) →
        ∀ Q ∈ interior (positiveChamber (({c} : Finset J).map Function.Embedding.inl)),
          LinearIndependent ℚ Q → ∀ a, 𝔇.multiplierTheta (fun _ => 1) Q p a =
            (∑ j ∈ Finset.range ((p (.inl c)).natAbs + 1), Finsupp.single
              (p + (j : ℤ) • wallMonomial ε c) ((p (.inl c)).natAbs.choose j : ℚ) :
                (J ⊕ J → ℤ) →₀ ℚ) a := by
    intro 𝔇 h𝔇 Q hQ hli a
    rw [OneExchangeable.multiplierTheta_eq_choose he h𝔇
      (principalCoefficientMatrix_mulVec_injective _ _) (isGenericOn_zero_of_li hli)
      (show p e < 0 from hp) (pos_of_mem (Finset.mem_singleton_self c) hQ hli) a,
      column_eq_wallMonomial ε c e rfl]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    exact Finset.sum_congr rfl fun j _ => if_congr eq_comm rfl rfl
  refine ⟨fun hθ => ?_, fun hθ => ⟨by simpa using h, hex, fun 𝔇 h𝔇 Q hQ hli a => hθ ▸ hval 𝔇 h𝔇 Q hQ hli a⟩⟩
  obtain ⟨𝔇, h𝔇⟩ := hex
  obtain ⟨Q, hQ, hli⟩ := exists_point ({c} : Finset J)
  exact Finsupp.ext fun a => (hθ.2.2 𝔇 h𝔇 Q hQ hli a).symm.trans (hval 𝔇 h𝔇 Q hQ hli a)

/-- Property: whatever the other exchangeable indices, one wall away from `p`, in the direction of
the monomial of the exchangeable `c`, the coefficient is the negative part of the height at `c`. -/
theorem apply_add_wallMonomial {ε : Matrix J J ℤ} {ex : Finset J} {p : J ⊕ J → ℤ}
    {θ : (J ⊕ J → ℤ) →₀ ℚ} (h : IsThetaFunction ε ex p θ) {c : J} (hc : c ∈ ex) :
    θ (p + wallMonomial ε c) = ((-p (.inl c)).toNat : ℚ) := by
  obtain ⟨-, ⟨𝔇, h𝔇⟩, hall⟩ := h
  obtain ⟨Q, hQ, hli⟩ := exists_point ex
  rw [← hall 𝔇 h𝔇 Q hQ hli, ← column_eq_wallMonomial ε c
    ⟨.inl c, Finset.mem_map_of_mem Function.Embedding.inl hc⟩ rfl]
  exact FirstDegree.multiplierTheta_add_column h𝔇 (principalCoefficientMatrix_mulVec_injective _ _)
    _ (isGenericOn_zero_of_li hli) (pos_of_mem hc hQ hli) p

/-- In the positive chamber an exponent that is non-negative at the exchangeable indices has
only its monomial, in every cluster diagram. -/
theorem multiplierTheta_of_nonneg {ε : Matrix J J ℤ} {ex : Finset J} {p : J ⊕ J → ℤ}
    (hp : ∀ i ∈ ex, 0 ≤ p (.inl i))
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => ε j.1 i) fun _ => 1) ℚ}
    (h𝔇 : 𝔇.IsClusterDiagram fun _ => 1) {Q : J ⊕ J → ℝ}
    (hQ : Q ∈ interior (positiveChamber (ex.map Function.Embedding.inl)))
    (hli : LinearIndependent ℚ Q) (a : J ⊕ J → ℤ) :
    𝔇.multiplierTheta (fun _ => 1) Q p a = Finsupp.single p (1 : ℚ) a := by
  classical
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [ScatteringDiagram.multiplierTheta, Finsupp.single_apply, eq_comm]
  have hinj := wallExponent_principal_injective (Matrix.of fun i (j : ex) => ε j.1 i) fun _ => 1
  have hgen := isGenericOn_zero_of_li hli
  rw [ScatteringDiagram.multiplierTheta_eq_quantumTheta_rescale h𝔇.1
    (OneExchangeable.isMultiplierExponent_const_one p)]
  by_cases ha : ∃ ν, a = p + wallExponent
      (principalCoefficientMatrix (Matrix.of fun i (j : ex) => ε j.1 i) fun _ => 1) ν
  · obtain ⟨ν, rfl⟩ := ha
    rw [ScatteringDiagram.quantumTheta_eq_lineSum hinj hgen hp0,
      ScatteringDiagram.lineSum_eq_coeff_thetaTransport h𝔇.skew
        (h𝔇.isConsistentFamily_rescale h𝔇.skew) hgen (hgen.isArrivalPoint _) hgen
        (hgen.isBehind_self _ _),
      (h𝔇.isConsistentFamily_rescale h𝔇.skew).coeff_thetaTransport_of_pos h𝔇.skew hgen hgen
        (fun i hi => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
          exact pos_of_mem hj hQ hli)
        (fun i hi => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
          exact hp j hj)]
    rw [Finsupp.single_apply]
    refine if_congr ⟨fun e => by rw [e, wallExponent_zero, add_zero],
      fun e => hinj ?_⟩ rfl rfl
    rw [wallExponent_zero]
    simpa using e.symm
  · push Not at ha
    rw [ScatteringDiagram.quantumTheta_eq_zero hp0 ha, Finsupp.single_eq_of_ne]
    exact fun e => ha 0 (by rw [e, wallExponent_zero, add_zero])

/-- Property (global monomials): whatever the exchangeable indices, an exponent that is
non-negative at all of them has no theta function but its monomial. -/
theorem eq_single_of_nonneg {ε : Matrix J J ℤ} {ex : Finset J} {p : J ⊕ J → ℤ}
    (hp : ∀ i ∈ ex, 0 ≤ p (.inl i)) {θ : (J ⊕ J → ℤ) →₀ ℚ} (h : IsThetaFunction ε ex p θ) :
    θ = Finsupp.single p 1 := by
  obtain ⟨-, ⟨𝔇, h𝔇⟩, hall⟩ := h
  obtain ⟨Q, hQ, hli⟩ := exists_point ex
  exact Finsupp.ext fun a =>
    (hall 𝔇 h𝔇 Q hQ hli a).symm.trans (multiplierTheta_of_nonneg hp h𝔇 hQ hli a)

/-- Property (global monomials): with no arrow between exchangeable indices, of any number, the
monomial of such an exponent is its theta function. -/
theorem isThetaFunction_single_of_nonneg {ε : Matrix J J ℤ} {ex : Finset J}
    (hs : ∀ i ∈ ex, ∀ j, ε i j = -ε j i) (h0 : ∀ i ∈ ex, ∀ j ∈ ex, ε i j = 0) {p : J ⊕ J → ℤ} (hp : ∀ i ∈ ex, 0 ≤ p (.inl i)) :
    IsThetaFunction ε ex p (Finsupp.single p 1) := by
  refine ⟨hs, Disconnected.exists_isClusterDiagram (fun i j => ?_)
    (principalCoefficientMatrix_mulVec_injective _ _),
    fun 𝔇 h𝔇 Q hQ hli a => multiplierTheta_of_nonneg hp h𝔇 hQ hli a⟩
  obtain ⟨x, hx⟩ := i
  obtain ⟨y, hy⟩ := j
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hy
  simp [principalCoefficientMatrix, h0 j hj i hi]

/-- Property: a seed with a theta function is skew-symmetric on every pair of indices one of
which is exchangeable, so its exchangeable part is a skew-symmetric matrix. -/
theorem skew_of_isThetaFunction {ε : Matrix J J ℤ} {ex : Finset J} {p : J ⊕ J → ℤ}
    {θ : (J ⊕ J → ℤ) →₀ ℚ} (h : IsThetaFunction ε ex p θ) {i j : J} (hij : i ∈ ex ∨ j ∈ ex) :
    ε i j = -ε j i := by
  obtain hi | hj := hij
  · exact h.1 i hi j
  · have := h.1 j hj i
    omega

/-- Property: the theta function of the exponent `0` is `1`, whatever the frozen indices. -/
theorem isThetaFunction_zero {ε : Matrix J J ℤ} {ex : Finset J} {θ : (J ⊕ J → ℤ) →₀ ℚ}
    (h : IsThetaFunction ε ex 0 θ) : θ = Finsupp.single 0 1 := by
  obtain ⟨-, ⟨𝔇, h𝔇⟩, hall⟩ := h
  obtain ⟨Q, hQ, hli⟩ := exists_point ex
  refine Finsupp.ext fun a => (hall 𝔇 h𝔇 Q hQ hli a).symm.trans ?_
  simp [ScatteringDiagram.multiplierTheta, Finsupp.single_apply, eq_comm]

/-- Property: with all indices exchangeable it is `multiplierTheta` of every cluster diagram with
principal coefficients. -/
theorem multiplierTheta_eq_of_isThetaFunction {ε : Matrix J J ℤ} {p : J ⊕ J → ℤ}
    {θ : (J ⊕ J → ℤ) →₀ ℚ} (h : IsThetaFunction ε Finset.univ p θ)
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : (Finset.univ : Finset J)) => ε j.1 i) fun _ => 1) ℚ}
    (h𝔇 : 𝔇.IsClusterDiagram fun _ => 1) {Q : J ⊕ J → ℝ}
    (hQ : ∀ i, 0 < Q (.inl i)) (hli : LinearIndependent ℚ Q) (a : J ⊕ J → ℤ) :
    𝔇.multiplierTheta (fun _ => 1) Q p a = θ a := by
  refine h.2.2 𝔇 h𝔇 Q (mem_interior.2 ⟨{x | ∀ i, 0 < x (.inl i)}, fun x hx j hj => ?_, ?_, hQ⟩) hli a
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
    exact (hx i).le
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply _)

omit [DecidableEq J] in
/-- Property: the lift of exponents is additive. -/
theorem principalLift_add (ε : Matrix J J ℤ) (m n : J → ℤ) :
    principalLift ε (m + n) = principalLift ε m + principalLift ε n := by
  funext i
  rcases i with i | i
  · simp [principalLift, mul_add, Finset.sum_add_distrib]
  · simp [principalLift]

/-- Property: a variable `X c` lifts to the monomial of the wall of `c`. -/
theorem principalLift_single (ε : Matrix J J ℤ) (c : J) :
    principalLift ε (Pi.single c 1) = wallMonomial ε c := by
  funext i
  rcases i with i | i
  · simp [principalLift, wallMonomial, Pi.single_apply]
  · simp [principalLift, wallMonomial]

/-- Property: an exponent has at most one theta function. -/
theorem isThetaFunction_unique {ε : Matrix J J ℤ} {ex : Finset J} {p : J ⊕ J → ℤ}
    {θ θ' : (J ⊕ J → ℤ) →₀ ℚ} (h : IsThetaFunction ε ex p θ) (h' : IsThetaFunction ε ex p θ') :
    θ = θ' := by
  obtain ⟨𝔇, h𝔇⟩ := h.2.1
  obtain ⟨Q, hQ, hli⟩ := exists_point ex
  exact Finsupp.ext fun a => (h.2.2 𝔇 h𝔇 Q hQ hli a).symm.trans (h'.2.2 𝔇 h𝔇 Q hQ hli a)

/-- Property: a label has at most one theta function on the Poisson variety. -/
theorem isXThetaFunction_unique {ε : Matrix J J ℤ} {ex : Finset J} {l : J → ℤ}
    {θ θ' : (J → ℤ) →₀ ℚ} (h : IsXThetaFunction ε ex l θ) (h' : IsXThetaFunction ε ex l θ') :
    θ = θ' :=
  Finsupp.mapDomain_injective (f := principalLift ε)
    (fun _ _ e => funext fun j => congrFun e (Sum.inr j)) (isThetaFunction_unique h h')

/-! ### Examples -/

/-- With one variable the theta function of `A⁻¹` is `A⁻¹ (1 + t)`. -/
theorem theta_line : IsThetaFunction (J := Fin 1) 0 Finset.univ (Sum.elim ![-1] ![0])
    (Finsupp.single (Sum.elim ![-1] ![0]) 1 + Finsupp.single (Sum.elim ![-1] ![1]) 1) := by
  have h := (isThetaFunction_singleton_iff (0 : Matrix (Fin 1) (Fin 1) ℤ) 0
    (by decide)
    (p := Sum.elim ![-1] ![0]) (by decide) _).2 rfl
  have e : expected (0 : Matrix (Fin 1) (Fin 1) ℤ) 0 (Sum.elim ![-1] ![0]) =
      Finsupp.single (Sum.elim ![-1] ![0]) 1 + Finsupp.single (Sum.elim ![-1] ![1]) 1 := by
    rw [expected, if_pos (by decide)]
    congr 2
    decide
  rwa [e, show ({0} : Finset (Fin 1)) = Finset.univ by decide] at h

/-- With the second index frozen the theta function of `A₀⁻¹` is `A₀⁻¹ (1 + t₀ A₁)`. -/
theorem theta_typeATwo : IsThetaFunction typeATwo {0} (Sum.elim ![-1, 0] ![0, 0])
    (Finsupp.single (Sum.elim ![-1, 0] ![0, 0]) 1 +
      Finsupp.single (Sum.elim ![-1, 1] ![1, 0]) 1) := by
  have h := (isThetaFunction_singleton_iff typeATwo 0 (by decide)
    (p := Sum.elim ![-1, 0] ![0, 0]) (by decide) _).2 rfl
  have e : expected typeATwo 0 (Sum.elim ![-1, 0] ![0, 0]) =
      Finsupp.single (Sum.elim ![-1, 0] ![0, 0]) 1 +
        Finsupp.single (Sum.elim ![-1, 1] ![1, 0]) 1 := by
    rw [expected, if_pos (by decide)]
    congr 2
    decide
  rwa [e] at h

/-- The frozen variable has no binomial: the theta function of `A₁⁻¹` is `A₁⁻¹`. -/
theorem theta_frozen : IsThetaFunction typeATwo {0} (Sum.elim ![0, -1] ![0, 0])
    (Finsupp.single (Sum.elim ![0, -1] ![0, 0]) 1) := by
  have h := (isThetaFunction_singleton_iff typeATwo 0 (by decide)
    (p := Sum.elim ![0, -1] ![0, 0]) (by decide) _).2 rfl
  rwa [expected, if_neg (by decide), add_zero] at h

/-- `A₀⁻¹` is not its own theta function. -/
theorem not_theta_typeATwo : ¬ IsThetaFunction typeATwo {0} (Sum.elim ![-1, 0] ![0, 0])
    (Finsupp.single (Sum.elim ![-1, 0] ![0, 0]) 1) := by
  intro h
  have h' := (isThetaFunction_singleton_iff typeATwo 0 (by decide) (by decide) _).1 h
  have := congrArg (· (Sum.elim ![-1, 1] ![1, 0])) h'
  simp +decide [expected, Finsupp.single_apply] at this

/-- A loop at an exchangeable index is no seed, so has no theta function. -/
theorem not_theta_loop : ¬ IsThetaFunction (J := Fin 1) (fun _ _ => 1) Finset.univ 0
    (Finsupp.single 0 1) := fun h =>
  absurd (skew_of_isThetaFunction h (i := 0) (j := 0) (.inl (Finset.mem_univ 0))) (by decide)

/-- An arrow from the exchangeable index to the frozen one without its reverse is no seed. -/
theorem not_theta_asymmetric (p : Fin 2 ⊕ Fin 2 → ℤ) (θ : (Fin 2 ⊕ Fin 2 → ℤ) →₀ ℚ) :
    ¬ IsThetaFunction !![0, 1; 0, 0] {0} p θ := fun h =>
  absurd (skew_of_isThetaFunction h (i := 0) (j := 1) (.inl (Finset.mem_singleton_self 0)))
    (by decide)

/-- The entry of a pair of frozen indices is free: the theta function of `A₀⁻¹` is still
`A₀⁻¹ (1 + t₀ A₁)`. -/
theorem theta_frozen_entry : IsThetaFunction !![0, 1; -1, 7] {0} (Sum.elim ![-1, 0] ![0, 0])
    (Finsupp.single (Sum.elim ![-1, 0] ![0, 0]) 1 +
      Finsupp.single (Sum.elim ![-1, 1] ![1, 0]) 1) := by
  have h := (isThetaFunction_singleton_iff !![0, 1; -1, 7] 0 (by decide)
    (p := Sum.elim ![-1, 0] ![0, 0]) (by decide) _).2 rfl
  have e : expected !![0, 1; -1, 7] 0 (Sum.elim ![-1, 0] ![0, 0]) =
      Finsupp.single (Sum.elim ![-1, 0] ![0, 0]) 1 +
        Finsupp.single (Sum.elim ![-1, 1] ![1, 0]) 1 := by
    rw [expected, if_pos (by decide)]
    congr 2
    decide
  rwa [e] at h

/-- On the Poisson variety the theta function of `X₁` is `X₁ (1 + X₀)`. -/
theorem xTheta_typeATwo : IsXThetaFunction typeATwo {0} ![0, 1]
    (Finsupp.single ![0, 1] 1 + Finsupp.single ![1, 1] 1) := by
  rw [IsXThetaFunction, isThetaFunction_singleton_iff typeATwo 0 (by decide) (by decide),
    Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single, expected,
    if_pos (by decide)]
  congr 2
  decide

/-- The entry of a pair of frozen indices does not change it: it is still `X₁ (1 + X₀)`. -/
theorem xTheta_frozen_entry : IsXThetaFunction !![0, 1; -1, 7] {0} ![0, 1]
    (Finsupp.single ![0, 1] 1 + Finsupp.single ![1, 1] 1) := by
  rw [IsXThetaFunction, isThetaFunction_singleton_iff !![0, 1; -1, 7] 0 (by decide) (by decide),
    Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single, expected,
    if_pos (by decide)]
  congr 2
  decide

/-- The theta function of `X₁⁻¹` is `X₁⁻¹`. -/
theorem xTheta_typeATwo_neg : IsXThetaFunction typeATwo {0} ![0, -1]
    (Finsupp.single ![0, -1] 1) := by
  rw [IsXThetaFunction, isThetaFunction_singleton_iff typeATwo 0 (by decide) (by decide),
    Finsupp.mapDomain_single, expected, if_neg (by decide), add_zero]

/-- The theta function of `X₁²` is `(X₁ (1 + X₀))²`. -/
theorem xTheta_square : IsXThetaFunction typeATwo {0} ![0, 2]
    (Finsupp.single ![0, 2] 1 + Finsupp.single ![1, 2] 2 + Finsupp.single ![2, 2] 1) := by
  rw [IsXThetaFunction, isThetaFunction_singleton_neg_iff typeATwo 0 (by decide) (by decide)]
  have hn : (principalLift typeATwo ![0, 2] (.inl 0)).natAbs = 2 := by decide
  have h1 : principalLift typeATwo ![0, 2] + wallMonomial typeATwo 0 =
      principalLift typeATwo ![1, 2] := by decide
  have h2 : principalLift typeATwo ![0, 2] + (2 : ℤ) • wallMonomial typeATwo 0 =
      principalLift typeATwo ![2, 2] := by decide
  rw [hn]
  simp [Finset.sum_range_succ, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ← h1, ← h2]

/-- `X₁` is not its own theta function on the Poisson variety. -/
theorem not_xTheta_typeATwo :
    ¬ IsXThetaFunction typeATwo {0} ![0, 1] (Finsupp.single ![0, 1] 1) := by
  intro h
  have := congrArg (· ![1, 1]) (isXThetaFunction_unique h xTheta_typeATwo)
  simp +decide at this

/-- A loop at an exchangeable index is no seed, so its Poisson variety has no theta function. -/
theorem not_xTheta_loop (l : Fin 1 → ℤ) (θ : (Fin 1 → ℤ) →₀ ℚ) :
    ¬ IsXThetaFunction (J := Fin 1) (fun _ _ => 1) Finset.univ l θ := fun h =>
  absurd (skew_of_isThetaFunction h (i := 0) (j := 0) (.inl (Finset.mem_univ 0))) (by decide)

/-- The quiver with arrows from each of `0` and `1` to `2`. -/
def twoToOne : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 0, 0, 1; -1, -1, 0]

/-- The matrix of the quiver with arrows from `0` and `1` to `2` is skew-symmetric. -/
theorem twoToOne_skew : ∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ j, twoToOne i j = -twoToOne j i :=
  fun i _ j => by fin_cases i <;> fin_cases j <;> rfl

/-- The matrix of type `A₂` is skew-symmetric. -/
theorem typeATwo_skew : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j,
    typeATwo i j = -typeATwo j i :=
  fun i _ j => by fin_cases i <;> fin_cases j <;> rfl

/-- With two exchangeable indices and one frozen, `A₀ A₁² A₂⁻¹` is its own theta function. -/
theorem theta_two_exchangeable :
    IsThetaFunction twoToOne {0, 1} (Sum.elim ![1, 2, -1] 0)
      (Finsupp.single (Sum.elim ![1, 2, -1] 0) 1) :=
  isThetaFunction_single_of_nonneg twoToOne_skew (by simp [twoToOne]) (by simp)

/-- With two exchangeable indices and one frozen the theta function of `(A₀ A₁)⁻¹` is
`(A₀ A₁)⁻¹ (1 + t₀ A₂) (1 + t₁ A₂)`. -/
theorem theta_two_negative :
    IsThetaFunction twoToOne {0, 1} (Sum.elim ![-1, -1, 0] 0)
      (Finsupp.single (Sum.elim ![-1, -1, 0] 0) 1 +
        Finsupp.single (Sum.elim ![-1, -1, 1] ![1, 0, 0]) 1 +
        Finsupp.single (Sum.elim ![-1, -1, 1] ![0, 1, 0]) 1 +
        Finsupp.single (Sum.elim ![-1, -1, 2] ![1, 1, 0]) 1) := by
  classical
  let B := principalCoefficientMatrix
    (Matrix.of fun i (j : ({0, 1} : Finset (Fin 3))) => twoToOne j.1 i) fun _ => 1
  have h0 : ∀ i j, B (i : (({0, 1} : Finset (Fin 3)).map Function.Embedding.inl :
      Finset (Fin 3 ⊕ Fin 3))) j = 0 := by
    decide +kernel
  have hinj : Function.Injective B.mulVec := principalCoefficientMatrix_mulVec_injective _ _
  refine ⟨twoToOne_skew, Disconnected.exists_isClusterDiagram h0 hinj, fun 𝔇 h Q hQ hli a => ?_⟩
  let e : Fin 2 → (({0, 1} : Finset (Fin 3)).map Function.Embedding.inl :
      Finset (Fin 3 ⊕ Fin 3)) := ![⟨.inl 0, by simp⟩, ⟨.inl 1, by simp⟩]
  have huniv : Finset.univ = ({e 0, e 1} : Finset _) := by decide +kernel
  have hne : e 0 ≠ e 1 := by decide +kernel
  have hpos : ∀ i ∈ ({0, 1} : Finset (Fin 3)).map Function.Embedding.inl, 0 < Q i := fun i hi => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hi
    exact pos_of_mem hc hQ hli
  set p : Fin 3 ⊕ Fin 3 → ℤ := Sum.elim ![-1, -1, 0] 0 with hp
  by_cases ha : ∃ ν, a = p + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := ha
    rw [Disconnected.multiplierTheta_add_wallExponent h0 hinj h (isGenericOn_zero_of_li hli)
      hpos p ν, huniv, Finset.prod_pair hne]
    have hw : wallExponent B ν =
        Sum.elim ![0, 0, (ν (e 0) : ℤ) + ν (e 1)] ![(ν (e 0) : ℤ), ν (e 1), 0] := by
      funext i
      rw [wallExponent, Matrix.mulVec, dotProduct, huniv, Finset.sum_pair hne]
      fin_cases i <;> simp [B, e, principalCoefficientMatrix, twoToOne,
        OneExchangeable.multiplierLcm_const_one]
    rw [hw]
    have hk : ∀ k : ℕ, k = 0 ∨ k = 1 ∨ 2 ≤ k := fun k => by omega
    have hc : ∀ k : ℕ, 2 ≤ k → Nat.choose 1 k = 0 := fun k hk => Nat.choose_eq_zero_of_lt hk
    have he0 : (-p (e 0 : Fin 3 ⊕ Fin 3)).toNat = 1 := by simp [hp, e]
    have he1 : (-p (e 1 : Fin 3 ⊕ Fin 3)).toNat = 1 := by simp [hp, e]
    rw [he0, he1]
    simp only [hp, Finsupp.add_apply, Finsupp.single_apply, funext_iff, Sum.forall,
      Fin.forall_fin_succ, IsEmpty.forall_iff, Pi.add_apply, Sum.elim_inl, Sum.elim_inr]
    generalize ν (e 0) = m, ν (e 1) = n
    rcases hk m with rfl | rfl | h1 <;> rcases hk n with rfl | rfl | h2
    all_goals
      try rw [hc m h1]
      try rw [hc n h2]
      simp
      try ((repeat' split_ifs) <;> first | omega | norm_num)
  · push Not at ha
    rw [ScatteringDiagram.multiplierTheta_eq_quantumTheta_rescale h.1
      (OneExchangeable.isMultiplierExponent_const_one p),
      ScatteringDiagram.quantumTheta_eq_zero (by decide +kernel) ha]
    refine (Finsupp.notMem_support_iff.1 fun hmem => ?_).symm
    have key : ∀ b ∈ ({Sum.elim ![-1, -1, 0] 0, Sum.elim ![-1, -1, 1] ![1, 0, 0],
        Sum.elim ![-1, -1, 1] ![0, 1, 0], Sum.elim ![-1, -1, 2] ![1, 1, 0]} :
        Finset (Fin 3 ⊕ Fin 3 → ℤ)), ∃ ν, b = p + wallExponent B ν := by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      refine ⟨⟨0, ?_⟩, ⟨Finsupp.single (e 0) 1, ?_⟩, ⟨Finsupp.single (e 1) 1, ?_⟩,
        ⟨Finsupp.single (e 0) 1 + Finsupp.single (e 1) 1, ?_⟩⟩ <;>
        funext i <;> rw [Pi.add_apply, wallExponent, Matrix.mulVec, dotProduct, huniv,
          Finset.sum_pair hne] <;>
        fin_cases i <;> simp [B, e, hp, principalCoefficientMatrix, twoToOne,
          OneExchangeable.multiplierLcm_const_one]
    obtain ⟨ν, hν⟩ := key a (by
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      push Not at hc
      simp [hp, Ne.symm hc.1, Ne.symm hc.2.1, Ne.symm hc.2.2.1, Ne.symm hc.2.2.2] at hmem)
    exact ha ν hν

/-- The arrow of `A₂` between two exchangeable indices is that of a diagram of three walls. -/
theorem isArrow_typeATwo : TwoExchangeable.IsArrow
    (principalCoefficientMatrix (Matrix.of fun i (j : (Finset.univ : Finset (Fin 2))) =>
      typeATwo j.1 i) fun _ => 1)
    ⟨.inl 0, Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_univ 0)⟩
    ⟨.inl 1, Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_univ 1)⟩ where
  cover j := by
    obtain ⟨x, hx⟩ := j
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
    fin_cases i <;> simp
  ne := fun h => absurd (Sum.inl.inj (congrArg Subtype.val h)) (by decide)
  skew i j := by
    obtain ⟨x, hx⟩ := i
    obtain ⟨y, hy⟩ := j
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hy
    fin_cases i <;> fin_cases j <;> simp [principalCoefficientMatrix, typeATwo]
  apply_eq_one := by simp [principalCoefficientMatrix, typeATwo]
  injective := principalCoefficientMatrix_mulVec_injective _ _

/-- With both indices of `A₂` exchangeable, `A₀ A₁²` is its own theta function. -/
theorem theta_typeATwo_monomial : IsThetaFunction typeATwo Finset.univ (Sum.elim ![1, 2] 0)
    (Finsupp.single (Sum.elim ![1, 2] 0) 1) :=
  ⟨typeATwo_skew, TwoExchangeable.exists_isClusterDiagram isArrow_typeATwo, fun _ h𝔇 _ hQ hli a =>
    multiplierTheta_of_nonneg (fun i _ => by fin_cases i <;> simp) h𝔇 hQ hli a⟩

/-- With both indices of `A₂` exchangeable the theta function of `A₁⁻¹` is the cluster variable
`(A₀ + t₁ + t₀ t₁ A₁) / (A₀ A₁)`, with three terms. -/
theorem theta_typeATwo_full : IsThetaFunction typeATwo Finset.univ (Sum.elim ![0, -1] ![0, 0])
    (Finsupp.single (Sum.elim ![0, -1] ![0, 0]) 1 + Finsupp.single (Sum.elim ![-1, -1] ![0, 1]) 1 +
      Finsupp.single (Sum.elim ![-1, 0] ![1, 1]) 1) := by
  refine ⟨typeATwo_skew, TwoExchangeable.exists_isClusterDiagram isArrow_typeATwo,
    fun 𝔇 h𝔇 Q hQ hli a => ?_⟩
  have hpos := fun i => pos_of_mem (Finset.mem_univ (i : Fin 2)) hQ hli
  rw [TwoExchangeable.multiplierTheta_of_neg_right isArrow_typeATwo h𝔇
    (isGenericOn_zero_of_li hli) (hpos 0) (hpos 1) (by simp) (by simp) a]
  have hcol : ∀ (c : Fin 2) (i : Fin 2 ⊕ Fin 2), principalCoefficientMatrix
      (Matrix.of fun i (j : (Finset.univ : Finset (Fin 2))) => typeATwo j.1 i) (fun _ => 1) i
      ⟨.inl c, Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_univ c)⟩ =
      wallMonomial typeATwo c i :=
    fun c i => congrFun (column_eq_wallMonomial typeATwo c _ rfl) i
  simp only [hcol]
  rw [show ((Sum.elim ![0, -1] ![0, 0] : Fin 2 ⊕ Fin 2 → ℤ) + fun i => wallMonomial typeATwo 1 i) =
      Sum.elim ![-1, -1] ![0, 1] by decide,
    show ((Sum.elim ![0, -1] ![0, 0] : Fin 2 ⊕ Fin 2 → ℤ) +
      fun i => wallMonomial typeATwo 0 i + wallMonomial typeATwo 1 i) =
      Sum.elim ![-1, 0] ![1, 1] by decide]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  by_cases h1 : a = Sum.elim ![0, -1] ![0, 0]
  · subst h1; simp +decide
  by_cases h2 : a = Sum.elim ![-1, -1] ![0, 1]
  · subst h2; simp +decide
  by_cases h3 : a = Sum.elim ![-1, 0] ![1, 1]
  · subst h3; simp +decide
  simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]

/-- That of `A₀⁻¹` is `(1 + t₀ A₁) / A₀`: it does not bend at the hyperplane of the other index,
unlike that of `A₁⁻¹`. -/
theorem theta_typeATwo_full_left : IsThetaFunction typeATwo Finset.univ
    (Sum.elim ![-1, 0] ![0, 0])
    (Finsupp.single (Sum.elim ![-1, 0] ![0, 0]) 1 +
      Finsupp.single (Sum.elim ![-1, 1] ![1, 0]) 1) := by
  refine ⟨typeATwo_skew, TwoExchangeable.exists_isClusterDiagram isArrow_typeATwo,
    fun 𝔇 h𝔇 Q hQ hli a => ?_⟩
  have hpos := fun i => pos_of_mem (Finset.mem_univ (i : Fin 2)) hQ hli
  rw [TwoExchangeable.multiplierTheta_of_neg_left isArrow_typeATwo h𝔇
    (isGenericOn_zero_of_li hli) (hpos 0) (hpos 1) (by simp) (by simp) a,
    column_eq_wallMonomial typeATwo 0 _ rfl,
    show (Sum.elim ![-1, 0] ![0, 0] : Fin 2 ⊕ Fin 2 → ℤ) + wallMonomial typeATwo 0 =
      Sum.elim ![-1, 1] ![1, 0] by decide]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  by_cases h1 : a = Sum.elim ![-1, 0] ![0, 0]
  · subst h1; simp +decide
  by_cases h2 : a = Sum.elim ![-1, 1] ![1, 0]
  · subst h2; simp +decide
  simp [h1, h2, Ne.symm h1, Ne.symm h2]

end GarsideBaxter.ThetaFunctionsSanity
