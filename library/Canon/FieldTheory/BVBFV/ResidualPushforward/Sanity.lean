import Canon.FieldTheory.BVBFV.ResidualPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.VectorField
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.FieldTheory.BVBFV.IntervalPropagator
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Exponential
import Canon.Lemmas.FieldTheory.BVBFV.FibrelessPushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.UniqueIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Closed
import Canon.FieldTheory.BVBFV.FeynmanData.Sanity
import Canon.Models.BVBFV.IntervalGluing
import Canon.FieldTheory.BVBFV.BoundaryGluing.Sanity

/-!
# Tests for the reduction of the residual fields of a glued state

The pairing in residual coordinates is the residual pairing on dual bases and has the sign of the
BV Laplacian, and compatible identifications keep it.  A Gaussian average has the moments of Wick's
rule and agrees with the numerical one.  On two intervals, the first free and the second with two
`A`-ends, the seam pairs the two constants, and integrating out these odd coordinates takes the
exponent of the seam times the quadratic exponent to one, whatever the choices.
-/

noncomputable section

namespace BVBFV.ResidualPushforwardSanity

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

/-! ### The pairing in residual coordinates -/

section Pairing

variable {n : ℕ} {ι ρ : Type} [DecidableEq ι] [DecidableEq ρ] [Fintype ι] [Fintype ρ]
  (deg : ρ → ℕ)

/-- A conjugate pair of coordinates pairs to its sign, other coordinates to zero. -/
theorem coordinatePairing_unit (i : ι) (r : ρ) (y : Bool × ι × ρ) :
    coordinatePairing n deg (Pi.single (false, i, r) 1) (Pi.single y 1) =
      if y = (true, i, r) then koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (deg r : ℤ))) else 0 := by
  obtain ⟨b, i', r'⟩ := y
  rw [coordinatePairing, Finset.sum_eq_single i, Finset.sum_eq_single r]
  · cases b <;> simp [Pi.single_apply, eq_comm]
  · intro r'' _ h
    simp [h]
  · simp
  · intro i'' _ h
    refine Finset.sum_eq_zero fun r'' _ => ?_
    simp [h]
  · simp

omit [DecidableEq ι] [DecidableEq ρ] in
/-- The pairing is symmetrical. -/
theorem coordinatePairing_comm (v w : Bool × ι × ρ → ℝ) :
    coordinatePairing n deg v w = coordinatePairing n deg w v :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The pairing of any two coordinates. -/
theorem coordinatePairing_single (x y : Bool × ι × ρ) :
    coordinatePairing n deg (Pi.single x 1) (Pi.single y 1) =
      if x = (!y.1, y.2) then koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (deg y.2.2 : ℤ))) else 0 := by
  obtain ⟨k, i, r⟩ := x
  obtain ⟨k', i', r'⟩ := y
  cases k
  · rw [coordinatePairing_unit]
    cases k'
    · simp
    · by_cases h : i' = i ∧ r' = r
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · rw [if_neg (by simpa using h), if_neg (by simpa [eq_comm] using h)]
  · cases k'
    · rw [coordinatePairing_comm, coordinatePairing_unit]
      simp
    · simp [coordinatePairing]

/-- The pairing is nondegenerate. -/
theorem coordinatePairing_nondegenerate (v : Bool × ι × ρ → ℝ)
    (h : ∀ w, coordinatePairing n deg v w = 0) : v = 0 := by
  funext ⟨b, i, r⟩
  have h' := h (Pi.single (!b, i, r) 1)
  rw [coordinatePairing, Finset.sum_eq_single i, Finset.sum_eq_single r] at h'
  · have hs := mul_eq_zero.1 h'
    refine hs.elim (fun hk => ?_) (fun hv => ?_)
    · exact absurd hk fun hk => by
        simpa [hk] using koszulSign_mul_self (R := ℝ) 1 (1 + (n : ℤ) * (1 - (deg r : ℤ)))
    · cases b <;> simpa using hv
  · intro r' _ hr
    simp [hr]
  · simp
  · intro i' _ hi
    refine Finset.sum_eq_zero fun r' _ => ?_
    simp [hi]
  · simp

/-- For segments the sign is minus one, for surfaces it is one on functions and minus one on
one-forms. -/
theorem coordinatePairing_values :
    coordinatePairing 0 (fun _ : Unit => 0) (Pi.single (false, (), ()) 1)
        (Pi.single (true, (), ()) 1) = -1 ∧
      coordinatePairing 1 (fun _ : Unit => 0) (Pi.single (true, (), ()) 1)
        (Pi.single (false, (), ()) 1) = 1 ∧
      coordinatePairing 1 (fun _ : Unit => 1) (Pi.single (false, (), ()) 1)
        (Pi.single (true, (), ()) 1) = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [coordinatePairing, koszulSign, Int.negOnePow_even _ (show Even (2 : ℤ) from even_two)]

end Pairing

section Link

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P}

open Classical in
/-- **The coordinates of dual bases are conjugate for the residual pairing.** -/
theorem coordinatePairing_basis (c : ResidualBases gf) {b} (hb : IsResidualPairing P b)
    (p : Fin (n + 2)) (i j : Fin (c.rank p)) :
    b _ _ (residualB P _ (c.basisB p i)) (residualA P _ (c.basisA p j)) =
      coordinatePairing (ι := Unit) n c.gaugeData.deg (Pi.single (false, (), ⟨p, i⟩) 1)
        (Pi.single (true, (), ⟨p, j⟩) 1) := by
  have h := hb.2.2.2.2 (p : ℕ) (n + 1 - p) (gf.repA _ (c.basisA p j))
    (gf.repB _ (c.basisB p i))
  rw [gf.classA_repA, gf.classB_repB, c.duality] at h
  refine h.trans (Eq.trans ?_ (coordinatePairing_unit (n := n) c.gaugeData.deg () ⟨p, i⟩ _).symm)
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, mul_one, if_pos rfl, koszulSign, one_mul]
    rw [← Int.cast_negOnePow_natCast ℝ (1 + n * (1 + (p : ℕ)))]
    congr 2
    exact (Int.negOnePow_eq_iff _ _).2 ⟨(n : ℤ) * (p : ℕ), by
      show ((1 + n * (1 + (p : ℕ)) : ℕ) : ℤ) - (1 + n * (1 - ((p : ℕ) : ℤ))) = _
      push_cast
      ring⟩
  · rw [if_neg hij, mul_zero, if_neg]
    exact fun h => hij (eq_of_heq (Sigma.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} [Fintype ι]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
open Classical in
/-- **The BV Laplacian contracts with this pairing.** -/
theorem residualLaplacian_eq (G : GaugeData n M N) [Fintype G.Res]
    (F : List (G.variables ι).Point → StateRing) (l : List (G.variables ι).Point) :
    residualLaplacian G F l = ∑ i : ι, ∑ r : G.Res,
      coordinatePairing n G.deg (Pi.single (false, i, r) 1) (Pi.single (true, i, r) 1) •
        F (residualPoint G false i r :: residualPoint G true i r :: l) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr (by congr! ) fun r _ => ?_
  rw [coordinatePairing_unit, if_pos rfl, koszulSign, koszulSign, Algebra.smul_def, map_intCast]

end Link

section Identification

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf) {ι : Type} [Fintype ι]

open Classical in
/-- **The matrix of a compatible identification keeps the pairing.** -/
theorem coordinatePairing_identification
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g} (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) (x x' : Bool × ι × c.gaugeData.Res) :
    coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg)
        (identificationMatrix c₁ c₂ c ι Φ x) (identificationMatrix c₁ c₂ c ι Φ x') =
      coordinatePairing n c.gaugeData.deg (Pi.single x 1) (Pi.single x' 1) := by
  have h := QuantisationTheory.BVBFV.GluedState.coordinatePairing_identificationMatrix (c₁ := c₁)
    (c₂ := c₂) (c := c) G hb₁ hb₂ hb hΦ (!x'.1, x'.2) x
  rw [Bool.not_not] at h
  rw [coordinatePairing_single]
  exact h

end Identification

/-! ### Gaussian averages -/

theorem coeff_constantCoefficient (c : ℂ) (e : ℤ) (K : ℕ) :
    PowerSeries.coeff K (constantCoefficient c e) = if K = 0 then hbarMonomial c e else 0 :=
  PowerSeries.coeff_C K _

theorem constantCoefficient_mul (c c' : ℂ) (e e' : ℤ) :
    constantCoefficient c e * constantCoefficient c' e' =
      constantCoefficient (c * c') (e + e') := by
  simp only [constantCoefficient, hbarMonomial, ← map_mul]
  rw [mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add]

theorem smul_constantCoefficient (a : ℝ) (c : ℂ) (e : ℤ) :
    a • constantCoefficient c e = constantCoefficient (a * c) e := by
  have h : algebraMap ℝ StateRing a = constantCoefficient a 0 := by
    simp [constantCoefficient, hbarMonomial, PowerSeries.algebraMap_apply,
      LaurentPolynomial.algebraMap_apply]
  rw [Algebra.smul_def, h, constantCoefficient_mul, zero_add]

theorem sum_constantCoefficient {α : Type*} (s : Finset α) (c : α → ℂ) (e : ℤ) :
    ∑ a ∈ s, constantCoefficient (c a) e = constantCoefficient (∑ a ∈ s, c a) e := by
  simp [constantCoefficient, hbarMonomial, Finset.sum_mul]

variable {m : ℕ} (de : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ) (W : GradedSpace.{0})

theorem seriesContraction_zero :
    seriesContraction de q W 0 = 0 := by
  funext l
  simp [seriesContraction]

theorem iterate_seriesContraction_zero (j : ℕ) : (seriesContraction de q W)^[j] 0 = 0 :=
  Function.iterate_fixed (seriesContraction_zero de q W) j

theorem iterate_seriesContraction_smul (a : StateRing)
    (g : List (W.prod (lineSpace de)).Point → StateRing) (j : ℕ) :
    (seriesContraction de q W)^[j] (a • g) = a • (seriesContraction de q W)^[j] g := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext z
    simp only [seriesContraction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_smul_comm]

theorem iterate_seriesContraction_add
    (g g' : List (W.prod (lineSpace de)).Point → StateRing) (j : ℕ) :
    (seriesContraction de q W)^[j] (g + g') =
      (seriesContraction de q W)^[j] g + (seriesContraction de q W)^[j] g' := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    funext l
    simp only [seriesContraction, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Averages add. -/
theorem isSeriesExpectation_add {g g' : List (W.prod (lineSpace de)).Point → StateRing}
    {Ψ Ψ' : List W.Point → StateRing} (h : IsSeriesExpectation de q W g Ψ)
    (h' : IsSeriesExpectation de q W g' Ψ') :
    IsSeriesExpectation de q W (g + g') (Ψ + Ψ') := by
  intro l K
  obtain ⟨hf, hv⟩ := h l K
  obtain ⟨hf', hv'⟩ := h' l K
  simp only [iterate_seriesContraction_add, Pi.add_apply, map_add]
  refine ⟨(hf.union hf').subset fun j hj => ?_, ?_⟩
  · by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hj (by rw [hn.1, hn.2, add_zero])
  · simp only [mul_add]
    rw [hv, hv', finsum_add_distrib (hf.subset fun j hj => right_ne_zero_of_mul hj)
      (hf'.subset fun j hj => right_ne_zero_of_mul hj)]

/-- The average of a formal functional is a formal functional. -/
theorem isSeriesExpectation_mem {g : List (W.prod (lineSpace de)).Point → StateRing}
    {Ψ₀ : List W.Point → StateRing} (hg : g ∈ formalFunctionals (W.prod (lineSpace de)) StateRing)
    (h : IsSeriesExpectation de q W g Ψ₀) : Ψ₀ ∈ formalFunctionals W StateRing :=
  QuantisationTheory.BVBFV.mem_of_isSeriesExpectation hg h

/-- A vertex raises the order of the average by one. -/
theorem isSeriesExpectation_X {g : List (W.prod (lineSpace de)).Point → StateRing}
    {Ψ₀ : List W.Point → StateRing} (h : IsSeriesExpectation de q W g Ψ₀) :
    IsSeriesExpectation de q W ((PowerSeries.X : StateRing) • g)
      ((PowerSeries.X : StateRing) • Ψ₀) := by
  intro l K
  simp only [iterate_seriesContraction_smul, Pi.smul_apply, smul_eq_mul]
  rcases K with _ | K
  · simp
  · simpa using h l K

theorem seriesContraction_one : seriesContraction de q W one = 0 := by
  funext l
  simp [seriesContraction, one]

theorem iterate_seriesContraction_one {j : ℕ} (hj : j ≠ 0) :
    (seriesContraction de q W)^[j] one = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [Function.iterate_succ_apply, seriesContraction_one, iterate_seriesContraction_zero]

/-- **The average of the constant one is one.** -/
theorem isSeriesExpectation_one : IsSeriesExpectation de q W one one := by
  refine fun l K => ⟨(Set.finite_singleton 0).subset fun j hj => ?_, ?_⟩
  · by_contra h
    exact hj (by simp [iterate_seriesContraction_one de q W h])
  · rw [finsum_eq_single _ 0 fun j hj => by simp [iterate_seriesContraction_one de q W hj]]
    simp [one, hbarMonomial]

/-- An average is unique. -/
theorem isSeriesExpectation_unique {g : List (W.prod (lineSpace de)).Point → StateRing}
    {Ψ Ψ' : List W.Point → StateRing} (h : IsSeriesExpectation de q W g Ψ)
    (h' : IsSeriesExpectation de q W g Ψ') : Ψ = Ψ' :=
  funext fun l => PowerSeries.ext fun K => (h l K).2.trans (h' l K).2.symm

/-- Zero is not the average of one. -/
theorem not_isSeriesExpectation_zero : ¬ IsSeriesExpectation de q W one 0 := fun h => by
  have := isSeriesExpectation_unique de q W h (isSeriesExpectation_one de q W)
  simpa [one] using congrFun this []

/-- With values of the constant series it is the numerical average, the power of `ħ` counting
the contractions. -/
theorem gaussianExpectation_eq {g₀ : List (W.prod (lineSpace de)).Point → ℂ}
    {Ψ₀ : List W.Point → StateRing}
    (h : IsSeriesExpectation de q W (fun l => constantCoefficient (g₀ l) 0) Ψ₀) (ħ : ℝ)
    (l : List W.Point) :
    gaussianExpectation de q ħ W g₀ l =
      ∑' j : ℕ, (PowerSeries.coeff 0 (Ψ₀ l)).coeff (j : ℤ) * (ħ : ℂ) ^ j := by
  have hC : ∀ (j : ℕ) (k : List (W.prod (lineSpace de)).Point),
      (seriesContraction de q W)^[j] (fun l => constantCoefficient (g₀ l) 0) k =
        constantCoefficient ((contraction de q W)^[j] g₀ k) 0 := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro k
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [seriesContraction, contraction, ih, smul_constantCoefficient,
        sum_constantCoefficient]
  obtain ⟨hfin, hval⟩ := h l 0
  refine tsum_congr fun j => ?_
  rw [hval, finsum_eq_sum_of_support_subset _ (s := insert j hfin.toFinset) fun i hi => ?_]
  · rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single j]
    · simp [wickTerm, hC, coeff_constantCoefficient, hbarMonomial,
        ← LaurentPolynomial.single_eq_C_mul_T]
      ring
    · intro i _ hij
      simp [hC, coeff_constantCoefficient, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T]
      exact fun h => absurd (show i = j by omega) hij
    · simp
  · rw [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Or.inr fun h0 => hi (by simp only [h0, mul_zero])

/-- The two odd lines of degrees one and minus one. -/
abbrev oddLines : Fin 2 → ℤ := ![1, -1]

/-- Their pairing. -/
abbrev oddMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

theorem seriesQuadratic_of_length_ne (l : List (W.prod (lineSpace de)).Point) (h : l.length ≠ 2) :
    seriesQuadratic de q W l = 0 := by
  match l with
  | [] | [_] | _ :: _ :: _ :: _ => simp [seriesQuadratic]
  | [_, _] => simp at h

theorem length_mismatch (j : ℕ) (g : List (W.prod (lineSpace de)).Point → StateRing)
    {k : ℕ} (hg : ∀ l, l.length ≠ k → g l = 0) (l : List (W.prod (lineSpace de)).Point)
    (h : l.length + 2 * j ≠ k) : (seriesContraction de q W)^[j] g l = 0 := by
  induction j generalizing l with
  | zero => exact hg l (by simpa using h)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    rw [ih _ (by simp only [List.length_cons]; omega), smul_zero]

/-- **On two odd lines the quadratic exponent averages to one**, without a power of `ħ`. -/
theorem isSeriesExpectation_odd :
    IsSeriesExpectation oddLines oddMatrix W (seriesQuadratic oddLines oddMatrix W) one := by
  have hinv : oddMatrix⁻¹ = !![0, -1; 1, 0] := Matrix.inv_eq_right_inv (by
    ext r s; fin_cases r <;> fin_cases s <;> simp [oddMatrix, Matrix.mul_apply, Fin.sum_univ_two])
  have hlen := seriesQuadratic_of_length_ne oddLines oddMatrix W
  intro l K
  have hzero : ∀ j, j ≠ 1 ∨ l ≠ [] → PowerSeries.coeff K
      ((seriesContraction oddLines oddMatrix W)^[j] (seriesQuadratic oddLines oddMatrix W)
        (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) = 0 := by
    intro j hj
    by_cases h2 : l.length + 2 * j = 2
    · obtain ⟨rfl, hl⟩ : j = 0 ∧ l.length = 2 := by
        rcases hj with hj | hj
        · omega
        · have := List.length_pos_iff.2 hj; omega
      match l, hl with
      | [_, _], _ => simp [seriesQuadratic]
    · rw [length_mismatch oddLines oddMatrix W j _ hlen _ (by simpa using h2), map_zero]
  refine ⟨(Set.finite_singleton 1).subset fun j hj => not_not.1 fun h => hj (hzero j (Or.inl h)),
    ?_⟩
  rw [finsum_eq_single _ 1 fun j hj => by rw [hzero j (Or.inl hj), mul_zero]]
  rcases eq_or_ne l [] with rfl | hl
  · simp only [Function.iterate_one, seriesContraction, List.map_nil, Fin.sum_univ_two, hinv]
    simp [seriesQuadratic, coeff_constantCoefficient]
    rcases eq_or_ne K 0 with rfl | hK
    · simp [one, hbarMonomial]
      rw [show -(LaurentPolynomial.C Complex.I * LaurentPolynomial.T (-1)) +
          -(LaurentPolynomial.C Complex.I * LaurentPolynomial.T (-1)) =
            LaurentPolynomial.C (-2 * Complex.I) * LaurentPolynomial.T (-1) by
          rw [map_mul, map_neg, map_ofNat]; ring,
        mul_mul_mul_comm, ← LaurentPolynomial.T_add, ← map_mul,
        show Complex.I / 2 * (-2 * Complex.I) = 1 by ring_nf; simp]
      simp
    · simp [one, hK]
  · rw [hzero 1 (Or.inr hl), mul_zero]
    simp [one, hl]

/-- One even line. -/
abbrev evenLine : Fin 1 → ℤ := ![0]

/-- Its square. -/
abbrev unitMatrix : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- The `k`th power of the coordinate over `k!`, with a coefficient depending only on `k`. -/
def linePowers (a : ℕ → ℂ) : List (W.prod (lineSpace evenLine)).Point → StateRing := fun l =>
  if l.all (fun x => x.1.isRight) then constantCoefficient (a l.length) 0 else 0

theorem iterate_linePowers (a : ℕ → ℂ) (j : ℕ) (l : List (W.prod (lineSpace evenLine)).Point) :
    (seriesContraction evenLine unitMatrix W)^[j] (linePowers W a) l =
      linePowers W (fun k => a (k + 2 * j)) l := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp [seriesContraction, ih, linePowers,
      show ∀ k, k + 2 * (j + 1) = k + 1 + 1 + 2 * j by omega]
    exact if_congr (and_iff_right rfl) rfl rfl

/-- **The fourth moment:** the average of `t ^ 4 / 4!` is `(iħ) ^ 2 / 8`. -/
theorem isSeriesExpectation_fourth {Ψ₀ : List W.Point → StateRing}
    (h : IsSeriesExpectation evenLine unitMatrix W
      (linePowers W fun k => if k = 4 then 1 else 0) Ψ₀) :
    PowerSeries.coeff 0 (Ψ₀ []) = hbarMonomial (-1 / 8) 2 := by
  rw [(h [] 0).2, finsum_eq_single _ 2 fun j hj => by
    rw [iterate_linePowers]
    simp [linePowers, coeff_constantCoefficient, hbarMonomial, show 2 * j ≠ 4 by omega]]
  rw [iterate_linePowers]
  simp [linePowers, coeff_constantCoefficient, hbarMonomial]
  norm_num [Nat.factorial, div_pow, Complex.I_sq]

/-- **Non-example:** the exponential of the coordinate has no average as a formal sum. -/
theorem not_isSeriesExpectation_infinite (Ψ₀ : List W.Point → StateRing) :
    ¬ IsSeriesExpectation evenLine unitMatrix W (linePowers W fun _ => 1) Ψ₀ := fun h => by
  refine Set.infinite_univ ((h [] 0).1.subset fun j _ => ?_)
  rw [Set.mem_ofPred_eq, iterate_linePowers]
  simp [linePowers, coeff_constantCoefficient, hbarMonomial]

/-- The exponential of the coordinate times the vertex variable. -/
def source : List (W.prod (lineSpace evenLine)).Point → StateRing := fun l =>
  if l.all (fun x => x.1.isRight) then PowerSeries.X ^ l.length else 0

theorem iterate_source (j : ℕ) (l : List (W.prod (lineSpace evenLine)).Point) :
    (seriesContraction evenLine unitMatrix W)^[j] (source W) l =
      if l.all (fun x => x.1.isRight) then PowerSeries.X ^ (l.length + 2 * j) else 0 := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp [seriesContraction, ih, show ∀ k, k + 2 * (j + 1) = k + 1 + 1 + 2 * j by omega]
    exact if_congr (and_iff_right rfl) rfl rfl

/-- **The exponential of a source** `X t`, with the vertex variable `X`, averages to
`exp (iħ X ^ 2 / 2)`: infinitely many contractions contribute, one at each even order. -/
theorem isSeriesExpectation_source :
    IsSeriesExpectation evenLine unitMatrix W (source W) (fun l => if l = [] then
      PowerSeries.mk fun K => if Even K then
        hbarMonomial ((Complex.I / 2) ^ (K / 2) / ((K / 2).factorial : ℂ)) (K / 2 : ℕ) else 0
      else 0) := by
  intro l K
  simp only [iterate_source]
  rcases l with _ | ⟨x, l⟩
  · have h : ∀ j : ℕ, j ≠ K / 2 → PowerSeries.coeff K
        ((PowerSeries.X : StateRing) ^ (2 * j)) = 0 := fun j hj => by
      rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
    simp only [List.map_nil, List.all_nil, if_true, List.length_nil, zero_add,
      PowerSeries.coeff_mk]
    refine ⟨(Set.finite_singleton (K / 2)).subset fun j hj => not_not.1 fun h' => hj (h j h'), ?_⟩
    rw [finsum_eq_single _ (K / 2) fun j hj => by rw [h j hj, mul_zero], PowerSeries.coeff_X_pow]
    rcases Nat.even_or_odd K with hK | hK
    · rw [if_pos hK, if_pos (Nat.two_mul_div_two_of_even hK).symm, mul_one]
    · rw [if_neg (Nat.not_even_iff_odd.2 hK), if_neg (by have := Nat.odd_iff.1 hK; omega), mul_zero]
  · simp

/-! ### Fibre integrals -/

section Fibre

theorem sum_splits {R : Type} [CommRing R] {W : GradedSpace.{0}} :
    ∀ (l : List W.Point) (φ : List W.Point × List W.Point × R → R),
      (∀ s ∈ splits R l, s.2.1.length < l.length → φ s = 0) →
      ((splits R l).map φ).sum = φ ([], l, 1) := by
  intro l
  induction l with
  | nil => intro φ _; simp [splits]
  | cons x l ih =>
    intro φ hφ
    rw [splits, sum_map_flatMap_pair]
    have hlen := fun s (hs : s ∈ splits R l) => (length_and_degree_of_mem_splits hs).1
    rw [List.sum_eq_zero, zero_add, ih]
    · simp [GradedSpace.listDegree, koszulSign_zero_right]
    · intro s hs h
      exact hφ _ (List.mem_flatMap.2 ⟨s, hs, by simp⟩) (Nat.succ_lt_succ h)
    · intro z hz
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz
      refine hφ _ (List.mem_flatMap.2 ⟨s, hs, by simp⟩) ?_
      have := hlen s hs
      simp only [List.length_cons]
      omega

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf) {ι : Type} [Fintype ι]

/-- The integral of zero is zero, whatever the choices. -/
theorem pushforward_zero {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (h : IsResidualPushforward G c₁ c₂ c 0 Ψ₀) : Ψ₀ = 0 := by
  obtain ⟨b₁, b₂, b, Φ, -, -, -, -, m, de, e, f, q, g, -, -, -, -, -, -, -, -, heq, hexp⟩ := h
  have hg : ∀ k : ℕ, ∀ l, l.length = k → g l = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro l hl
      have h0 : mul (exp (seriesQuadratic de q _)) g l = 0 := by
        rw [← congrFun heq l]
        exact List.sum_eq_zero fun z hz => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz; rfl
      rw [mul, sum_splits l _ fun s _ hs => by
        rw [ih _ (hl ▸ hs) _ rfl, mul_zero, mul_zero], exp_nil, one_mul, one_mul] at h0
      exact h0
  rw [show g = 0 from funext fun l => hg _ l rfl] at hexp
  funext l
  refine PowerSeries.ext fun K => ?_
  rw [(hexp l K).2]
  simp [iterate_seriesContraction_zero]

/-- The integral is linear in constant factors. -/
theorem pushforward_smul {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (h : IsResidualPushforward G c₁ c₂ c F Ψ₀) (a : ℂ) (k : ℤ) :
    IsResidualPushforward G c₁ c₂ c (constantCoefficient a k • F)
      (constantCoefficient a k • Ψ₀) := by
  obtain ⟨b₁, b₂, b, Φ, h₁, h₂, h₀, hΦ, m, de, e, f, q, g, hd, ho, hi, hs, hq, hdet, hg, hg₀,
    heq, hexp⟩ := h
  refine ⟨b₁, b₂, b, Φ, h₁, h₂, h₀, hΦ, m, de, e, f, q, constantCoefficient a k • g, hd, ho, hi,
    hs, hq, hdet, Submodule.smul_mem _ _ hg, fun r s => ?_, by rw [comap_smul, heq, mul_smul'],
    fun l K => ?_⟩
  · exact (PowerSeries.coeff_C_mul ..).trans (by rw [hg₀, mul_zero])
  obtain ⟨hfin, hval⟩ := hexp l K
  have key : ∀ (j : ℕ) z, PowerSeries.coeff K
      ((seriesContraction de q _)^[j] (constantCoefficient a k • g) z) =
        hbarMonomial a k * PowerSeries.coeff K ((seriesContraction de q _)^[j] g z) := fun j z => by
    rw [iterate_seriesContraction_smul]
    exact PowerSeries.coeff_C_mul ..
  refine ⟨hfin.subset fun j hne h0 => hne ((key j _).trans ?_), ?_⟩
  · rw [h0, mul_zero]
  refine (PowerSeries.coeff_C_mul ..).trans ?_
  rw [hval, mul_finsum]
  exact finsum_congr fun j => (mul_left_comm _ _ _).trans (congrArg _ (key j _).symm)

/-- **Non-example:** the constant one has no integral over coordinates that the glued manifold
lacks, as no quadratic exponent is there to integrate against. -/
theorem not_isResidualPushforward_one (hc : IsEmpty c.gaugeData.Res)
    (y : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res))
    (Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing) :
    ¬ IsResidualPushforward G c₁ c₂ c one Ψ₀ := by
  classical
  rintro ⟨b₁, b₂, b, Φ, -, -, -, -, m, de, e, f, q, g, -, -, -, hs, -, hdet, -, hg₀, heq, -⟩
  have hg : g [] = 1 := by
    have h := congrFun heq []
    rwa [comap_nil, mul_nil, exp_nil, one_mul, eq_comm] at h
  have hq : q = 0 := by
    ext r s
    have h := congrArg (PowerSeries.coeff 0)
      (congrFun heq [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩])
    rw [show (comap (reductionMap G c₁ c₂ c ι de e (identificationMatrix c₁ c₂ c ι Φ)) one
      [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩] : StateRing) = 0 from
        List.sum_eq_zero fun z hz => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
          simp [one, length_of_mem_choices _ _ hk]] at h
    have hc₀ : PowerSeries.constantCoeff (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0 := by
      simpa using hg₀ r s
    simp [mul, splits, exp, pow, one, Finset.sum_range_succ, seriesQuadratic, hg,
      constantCoefficient, hbarMonomial] at h
    rw [hc₀, mul_zero, add_zero] at h
    simpa [(LaurentPolynomial.isUnit_T (R := ℂ) (-1)).ne_zero] using h.symm
  obtain rfl : m = 0 := by
    rcases m with _ | m
    · rfl
    · exact absurd (by rw [hq]; exact Matrix.det_zero) hdet
  have hv : (Pi.single y 1 : Bool × ι × _ → ℝ) ∈ (⊥ : Submodule ℝ _) := by
    have hbot : Submodule.span ℝ (Set.range (identificationMatrix c₁ c₂ c ι Φ) ∪ Set.range e ∪
        Set.range f) = ⊥ := Submodule.span_eq_bot.2 fun v hv => by
      rcases hv with (⟨x, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩
      · exact hc.elim x.2.2
      · exact r.elim0
      · exact r.elim0
    rw [← hbot, hs]
    exact Submodule.mem_top
  simpa using congrFun ((Submodule.mem_bot ℝ).1 hv) y

end Fibre

/-- The quadratic exponent of a graded symmetric matrix is a formal function. -/
theorem seriesQuadratic_mem (hq : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r) :
    seriesQuadratic de q W ∈ formalFunctionals (W.prod (lineSpace de)) StateRing := by
  have h : seriesQuadratic de q W = fun l =>
      constantCoefficient (lineQuadratic de q Complex.I W l) (-1) := by
    funext l
    rcases l with _ | ⟨⟨i | r, x⟩, _ | ⟨⟨j | s, y⟩, _ | ⟨z, l⟩⟩⟩ <;>
      simp [seriesQuadratic, lineQuadratic, constantCoefficient, hbarMonomial]
  obtain ⟨h₁, h₂, h₃⟩ := lineQuadratic_mem (W := W) hq Complex.I
  rw [h]
  refine ⟨fun pre post i v v' => ?_, fun pre post i a v => ?_, fun pre post x y => ?_⟩
  · dsimp only
    rw [h₁]
    simp [constantCoefficient, hbarMonomial, add_mul]
  · dsimp only
    rw [h₂, smul_constantCoefficient, Complex.real_smul]
  · dsimp only
    rw [h₃]
    simp [constantCoefficient, hbarMonomial, koszulSign, mul_assoc]

/-! ### Two intervals: the seam pairs the constants -/

section Mixed

open Set Manifold IntervalModel IntervalForms IntervalPropagator FeynmanDataSanity
  BoundaryGluingSanity

/-- The polarisation of the glued interval: the right end in the `A`-representation. -/
abbrev rightEnd : Set Ends := gluedPart ∅ univ

theorem inl_notMem_rightEnd (u : EuclideanSpace ℝ (Fin 0)) : (Sum.inl u : Ends) ∉ rightEnd :=
  fun h => h.elim (fun ⟨_, h, _⟩ => h) fun ⟨_, _, h⟩ => nomatch h

theorem inr_mem_rightEnd (u : EuclideanSpace ℝ (Fin 0)) : (Sum.inr u : Ends) ∈ rightEnd :=
  Or.inr ⟨Sum.inr u, mem_univ _, rfl⟩

/-- The glued interval has no classes. -/
theorem subsingleton_right (k : ℕ) :
    Subsingleton ((interval rightEnd).cohomologyA k) ∧
      Subsingleton ((interval rightEnd).cohomologyB k) := by
  have h0 : (rightEnd : Set Ends).Nonempty := ⟨_, inr_mem_rightEnd 0⟩
  have h1 : (rightEnd : Set Ends) ≠ univ := fun h => inl_notMem_rightEnd 0 (h ▸ mem_univ _)
  have h3 : (rightEnd : Set Ends)ᶜ ≠ univ := fun h => h0.ne_empty (compl_univ_iff.1 h)
  rcases k with _ | _ | k
  · exact ⟨subsingleton_cohomology_zero h0, subsingleton_cohomology_zero (nonempty_compl.2 h1)⟩
  · exact ⟨subsingleton_cohomology_one h1, subsingleton_cohomology_one h3⟩
  · exact ⟨subsingleton_cohomology_of_two_le (Nat.le_add_left 2 k),
      subsingleton_cohomology_of_two_le (Nat.le_add_left 2 k)⟩

/-- The gauge fixing of the glued interval: the propagator `H (x - y) - 1`. -/
def rightGauge : GaugeFixing (interval rightEnd) where
  repA _ := 0
  classA_repA p x := @Subsingleton.elim _ (subsingleton_right p).1 _ _
  repB _ := 0
  classB_repB p x := @Subsingleton.elim _ (subsingleton_right p).2 _ _
  propagator := IntervalPropagator.kernel rightEnd 0 0 (-1)
  isPropagator := by
    refine isPropagator_kernel 0 0 (-1) _ _ (fun z hz y hy => ?_) (fun z hz x hx => ?_) ?_
    · rcases z with z | z
      · exact absurd hz (inl_notMem_rightEnd z)
      · have h1 : (y : ℝ) < 1 := lt_of_le_of_ne y.2.2 fun h => hy (Subtype.ext h.symm)
        simp [stepAffine, endMap, h1]
    · rcases z with z | z
      · have h1 : (0 : ℝ) < (x : ℝ) := lt_of_le_of_ne x.2.1 fun h => hx (Subtype.ext h.symm)
        simp [stepAffine, endMap, h1]
      · exact absurd (inr_mem_rightEnd z) hz
    · have hA := fun p : Fin (0 + 2) => (subsingleton_right (p : ℕ)).1
      have hB := fun p : Fin (0 + 2) => (subsingleton_right (0 + 1 - (p : ℕ))).2
      refine ⟨fun _ => 0, fun p => Basis.empty _, fun p => Basis.empty _,
        fun p i => i.elim0, fun x w _ => ?_⟩
      simp

/-- The glued interval has no residual coordinates. -/
def rightBases : ResidualBases rightGauge where
  rank _ := 0
  basisA p := have := (subsingleton_right (p : ℕ)).1; Basis.empty _
  basisB p := have := (subsingleton_right (0 + 1 - (p : ℕ))).2; Basis.empty _
  duality _ i := i.elim0

/-- The coordinates of the interval with two `A`-ends: one, of form degree one. -/
def univBases : ResidualBases gaugeA where
  rank := ![0, 1]
  basisA
    | ⟨0, _⟩ =>
      have : Subsingleton ((interval univ).cohomologyA 0) :=
        subsingleton_cohomology_zero univ_nonempty
      (Basis.empty _ : Basis (Fin 0) ℝ ((interval univ).cohomologyA 0))
    | ⟨1, _⟩ => lineBasis _ bijective_classDt_univ
  basisB
    | ⟨0, _⟩ =>
      have : Subsingleton ((interval univ).cohomologyB 1) :=
        subsingleton_cohomology_one (compl_ne_univ.2 (univ_nonempty (α := Ends)))
      (Basis.empty _ : Basis (Fin 0) ℝ ((interval univ).cohomologyB 1))
    | ⟨1, _⟩ => lineBasis _ bijective_classOne_compl
  duality := fun p => match p with
    | ⟨0, _⟩ => fun i => i.elim0
    | ⟨1, _⟩ => fun i j => by
      refine Eq.trans ?_ (if_pos (@Subsingleton.elim (Fin 1) _ i j)).symm
      show (interval univ).wedgeIntegral
        (lineRep _ bijective_classOne_compl (lineBasis _ bijective_classOne_compl i)).1.1
        (lineRep _ bijective_classDt_univ (lineBasis _ bijective_classDt_univ j)).1.1 = 1
      refine Eq.trans (congrArg₂ (fun u v => (interval univ).wedgeIntegral u v)
        (congrArg (fun u => u.1.1) (lineRep_lineBasis _ bijective_classOne_compl i))
        (congrArg (fun u => u.1.1) (lineRep_lineBasis _ bijective_classDt_univ j))) ?_
      exact (wedgeIntegral_ofFun_one univ dt).trans integral_dt

/-- The free interval glued to the one with two `A`-ends. -/
abbrev mixed : BoundaryGluing IntervalModel.free (interval univ) (interval rightEnd) :=
  halves ∅ univ (notMem_empty _) (mem_univ _)

/-- The residual coordinates of both pieces. -/
abbrev PairRes : Type := intervalBases.gaugeData.Res ⊕ univBases.gaugeData.Res

/-- Their form degrees. -/
abbrev pairDeg : PairRes → ℕ := Sum.elim intervalBases.gaugeData.deg univBases.gaugeData.deg

/-- The constant of the first piece. -/
abbrev y₀ : Bool × Unit × PairRes := (true, (), Sum.inl ⟨(0 : Fin 2), (0 : Fin 1)⟩)

/-- Its conjugate. -/
abbrev y₀' : Bool × Unit × PairRes := (false, (), Sum.inl ⟨(0 : Fin 2), (0 : Fin 1)⟩)

/-- The constant of the second piece. -/
abbrev y₁ : Bool × Unit × PairRes := (false, (), Sum.inr ⟨(1 : Fin 2), (0 : Fin 1)⟩)

/-- Its conjugate. -/
abbrev y₁' : Bool × Unit × PairRes := (true, (), Sum.inr ⟨(1 : Fin 2), (0 : Fin 1)⟩)

/-- There are four coordinates. -/
theorem coord_cases (y : Bool × Unit × PairRes) : y = y₀ ∨ y = y₀' ∨ y = y₁ ∨ y = y₁' := by
  rcases y with ⟨b, ⟨⟩, ⟨p, i⟩ | ⟨p, i⟩⟩ <;> fin_cases p
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    cases b <;> simp
  · exact (show Fin 0 from i).elim0
  · exact (show Fin 0 from i).elim0
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    cases b <;> simp

theorem degree_values : coordinateDegree pairDeg y₀ = 1 ∧ coordinateDegree pairDeg y₀' = -2 ∧
    coordinateDegree pairDeg y₁ = -1 ∧ coordinateDegree pairDeg y₁' = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

open Classical in
/-- The seam pairs these two. -/
def seamLines : Fin 2 → Bool × Unit × PairRes → ℝ := ![Pi.single y₀ 1, Pi.single y₁ 1]

open Classical in
/-- Their conjugates. -/
def conjugateLines : Fin 2 → Bool × Unit × PairRes → ℝ :=
  ![Pi.single y₀' (-1), Pi.single y₁' (-1)]

theorem pairing_eval (v w : Bool × Unit × PairRes → ℝ) :
    coordinatePairing 0 pairDeg v w =
      -(v y₀' * w y₀ + v y₀ * w y₀') - (v y₁ * w y₁' + v y₁' * w y₁) := by
  have h₁ : ∀ r : intervalBases.gaugeData.Res, r = ⟨(0 : Fin 2), (0 : Fin 1)⟩ := fun r => by
    rcases coord_cases (true, (), Sum.inl r) with h | h | h | h
    all_goals first | exact Sum.inl.inj (Prod.mk.inj (Prod.mk.inj h).2).2 | simp at h
  have h₂ : ∀ r : univBases.gaugeData.Res, r = ⟨(1 : Fin 2), (0 : Fin 1)⟩ := fun r => by
    rcases coord_cases (true, (), Sum.inr r) with h | h | h | h
    all_goals first | exact Sum.inr.inj (Prod.mk.inj (Prod.mk.inj h).2).2 | simp at h
  rw [coordinatePairing, Fintype.sum_unique, Fintype.sum_sum_type,
    Fintype.sum_eq_single _ fun r hr => absurd (h₁ r) hr,
    Fintype.sum_eq_single _ fun r hr => absurd (h₂ r) hr]
  simp [koszulSign]
  ring

/-- The variables after the reduction and the two lines. -/
abbrev ReducedSpace : GradedSpace :=
  (rightBases.gaugeData.variables Unit).prod (lineSpace oddLines)

open Classical in
/-- The line of a coordinate. -/
def lineOf (y : Bool × Unit × PairRes) : Fin 2 := if y = y₀ then 0 else 1

/-- A variable of the pieces as one of the lines or of the boundary. -/
def back : (gluedVariables intervalBases univBases mixed Unit).Point → ReducedSpace.Point
  | ⟨Sum.inl y, v⟩ => ⟨Sum.inr (lineOf y), v⟩
  | ⟨Sum.inr a, α⟩ => ⟨Sum.inl (Sum.inr a), α⟩

/-- The variables that the seam does not set to zero. -/
def Kept : (gluedVariables intervalBases univBases mixed Unit).Point → Prop
  | ⟨Sum.inl y, _⟩ => y = y₀ ∨ y = y₁
  | ⟨Sum.inr _, _⟩ => True

/-- The exponent of the seam times one plus a vertex with the quadratic exponent. -/
abbrev reducedWeight : List ReducedSpace.Point → StateRing :=
  mul (exp (seriesQuadratic oddLines oddMatrix _))
    (one + (PowerSeries.X : StateRing) • seriesQuadratic oddLines oddMatrix _)

theorem seriesQuadratic_mem_odd :
    seriesQuadratic oddLines oddMatrix (rightBases.gaugeData.variables Unit) ∈
      formalFunctionals ReducedSpace StateRing :=
  seriesQuadratic_mem _ _ _ fun r s => by fin_cases r <;> fin_cases s <;> simp [koszulSign]

open Classical in
/-- The same on the variables of both pieces, zero on the conjugate coordinates. -/
def seamWeight : List (gluedVariables intervalBases univBases mixed Unit).Point → StateRing :=
  fun l => if ∀ x ∈ l, Kept x then reducedWeight (l.map back) else 0

open Classical in
theorem seamWeight_mem : seamWeight ∈
    formalFunctionals (gluedVariables intervalBases univBases mixed Unit) StateRing := by
  obtain ⟨h₁, h₂, h₃⟩ : reducedWeight ∈ formalFunctionals ReducedSpace StateRing :=
    mul_mem (exp_mem seriesQuadratic_mem_odd)
      (Submodule.add_mem _ one_mem (Submodule.smul_mem _ _ seriesQuadratic_mem_odd))
  have key : ∀ pre post z, seamWeight (pre ++ z :: post) =
      if (∀ x ∈ pre, Kept x) ∧ Kept z ∧ ∀ x ∈ post, Kept x then
        reducedWeight (pre.map back ++ back z :: post.map back) else 0 := fun pre post z =>
    if_congr (List.forall_mem_append.trans (and_congr_right' List.forall_mem_cons))
      (congrArg _ (by simp)) rfl
  refine ⟨fun pre post i v v' => ?_, fun pre post i a v => ?_, fun pre post x y => ?_⟩
  · have hv : ∀ w, Kept ⟨i, w⟩ ↔ Kept ⟨i, v⟩ := fun w => by cases i <;> rfl
    simp only [key, hv (v + v'), hv v']
    split_ifs
    · rcases i with y | a
      · exact h₁ _ _ (Sum.inr (lineOf y)) v v'
      · exact h₁ _ _ (Sum.inl (Sum.inr a)) v v'
    · exact (add_zero _).symm
  · have hv : Kept ⟨i, a • v⟩ ↔ Kept ⟨i, v⟩ := by cases i <;> rfl
    simp only [key, hv]
    split_ifs
    · rcases i with y | b
      · exact h₂ _ _ (Sum.inr (lineOf y)) a v
      · exact h₂ _ _ (Sum.inl (Sum.inr b)) a v
    · exact (smul_zero _).symm
  · have hd : ∀ x, Kept x → ReducedSpace.degree (back x).1 =
        (gluedVariables intervalBases univBases mixed Unit).degree x.1 := by
      rintro ⟨y | a, v⟩ h
      · obtain ⟨d₀, d₀', d₁, d₁'⟩ := degree_values
        rcases h with rfl | rfl
        · exact (congrArg oddLines (if_pos rfl)).trans d₀.symm
        · exact (congrArg oddLines (show lineOf y₁ = 1 from if_neg (by simp))).trans d₁.symm
      · rfl
    simp only [key, List.forall_mem_cons, List.map_cons]
    by_cases h : (∀ z ∈ pre, Kept z) ∧ Kept x ∧ Kept y ∧ ∀ z ∈ post, Kept z
    · rw [if_pos h, if_pos ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩, h₃, hd x h.2.1, hd y h.2.2.1]
    · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2⟩, mul_zero]

open Classical in
theorem exists_line (r : Fin 2) : ∃ y, (Finset.univ.filter fun y =>
    coordinateDegree pairDeg y = oddLines r) = {y} ∧ (y = y₀ ∨ y = y₁) ∧
      seamLines r y = 1 ∧ lineOf y = r := by
  obtain ⟨d₀, d₀', d₁, d₁'⟩ := degree_values
  fin_cases r
  · refine ⟨y₀, ?_, Or.inl rfl, by simp [seamLines], if_pos rfl⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases coord_cases y with rfl | rfl | rfl | rfl
    all_goals first
      | exact iff_of_true (by first | exact d₀ | exact d₁) rfl
      | exact iff_of_false (by first
          | (rw [d₀']; decide) | (rw [d₁]; decide) | (rw [d₁']; decide)) (by simp)
  · refine ⟨y₁, ?_, Or.inr rfl, by simp [seamLines], if_neg (by simp)⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases coord_cases y with rfl | rfl | rfl | rfl
    all_goals first
      | exact iff_of_true (by first | exact d₀ | exact d₁) rfl
      | exact iff_of_false (by first
          | (rw [d₀]; decide) | (rw [d₀']; decide) | (rw [d₁']; decide)) (by simp)

open Classical in
theorem reduction_apply (M : Bool × Unit × rightBases.gaugeData.Res → Bool × Unit × PairRes → ℝ)
    (x : ReducedSpace.Point) :
    ∃ z, (reductionMap mixed intervalBases univBases rightBases Unit oddLines seamLines M).apply x =
      [z] ∧ Kept z ∧ back z = x := by
  obtain ⟨(r | a) | r, v⟩ := x
  · exact (r.2.2.2 : Fin 0).elim0
  · exact ⟨⟨Sum.inr a, v⟩, rfl, trivial, rfl⟩
  · obtain ⟨k, hk, hkept, he, hb⟩ := exists_line r
    refine ⟨⟨Sum.inl k, v⟩, ?_, hkept, ?_⟩
    · show List.map _ (List.map _ (Finset.univ.filter fun y =>
        coordinateDegree pairDeg y = oddLines r).toList) = _
      rw [hk, Finset.toList_singleton]
      simp [he]
      rfl
    · exact congrArg (fun i : Fin 2 => (⟨Sum.inr i, v⟩ : ReducedSpace.Point)) hb

theorem comap_seamWeight
    (M : Bool × Unit × rightBases.gaugeData.Res → Bool × Unit × PairRes → ℝ) :
    comap (reductionMap mixed intervalBases univBases rightBases Unit oddLines seamLines M)
      seamWeight = reducedWeight := by
  funext l
  have h : ∀ l, ∃ k, (reductionMap mixed intervalBases univBases rightBases Unit oddLines seamLines
      M).choices l = [k] ∧ (∀ z ∈ k, Kept z) ∧ k.map back = l := by
    intro l
    induction l with
    | nil => exact ⟨[], rfl, by simp, rfl⟩
    | cons x l ih =>
      obtain ⟨k, hk, hkept, hb⟩ := ih
      obtain ⟨z, hz, hz', hzb⟩ := reduction_apply M x
      exact ⟨z :: k, by simp [GradedMap.choices, hz, hk], List.forall_mem_cons.2 ⟨hz', hkept⟩,
        by simp [hzb, hb]⟩
  obtain ⟨k, hk, hkept, hb⟩ := h l
  simp [comap, hk, seamWeight, if_pos hkept, hb]

/-- Nothing of the glued interval is identified with residual fields of the pieces. -/
theorem isCompatibleIdentification_mixed
    (b₁ : ∀ g h, ResidualFields IntervalModel.free g →ₗ[ℝ]
      ResidualFields IntervalModel.free h →ₗ[ℝ] ℝ)
    (b₂ : ∀ g h, ResidualFields (interval univ) g →ₗ[ℝ] ResidualFields (interval univ) h →ₗ[ℝ] ℝ)
    (b : ∀ g h, ResidualFields (interval rightEnd) g →ₗ[ℝ]
      ResidualFields (interval rightEnd) h →ₗ[ℝ] ℝ) :
    IsCompatibleIdentification mixed b₁ b₂ b fun _ => 0 := by
  have hA := fun k => (subsingleton_right k).1
  have hB := fun k => (subsingleton_right k).2
  have hz : ∀ g (v : ResidualFields (interval rightEnd) g), v = 0 := fun g v =>
    Prod.ext (funext fun k => @Subsingleton.elim _ (hA _) _ _)
      (funext fun k => @Subsingleton.elim _ (hB _) _ _)
  refine ⟨fun g h v w => by rw [hz g v]; simp, fun _ _ _ => ⟨rfl, rfl⟩,
    fun _ _ _ => ⟨rfl, rfl⟩, fun p α α₁ hα => ⟨?_, fun _ => ?_⟩,
    fun q β β₂ hβ => ⟨?_, fun _ => ?_⟩⟩
  · rcases p with _ | p
    · have h0 : α = 0 := closed_eq_of_class_eq _ _ (@Subsingleton.elim _ (hA 0) _ _)
      rw [h0] at hα
      rw [show α₁ = 0 from Subtype.ext (Subtype.ext (hα.trans (Manifold.pullback_zero _))),
        map_zero]
      rfl
    · exact (@Subsingleton.elim _ (subsingleton_cohomologyA_succ p) _ _)
  · refine ⟨0, 0, Manifold.pullback_zero _, (Manifold.pullback_zero _).symm, ?_, ?_⟩
    · rw [map_zero]; rfl
    · exact @Subsingleton.elim _ (hA p) _ _
  · rcases q with _ | q
    · have h0 : β = 0 := closed_eq_of_class_eq _ _ (@Subsingleton.elim _ (hB 0) _ _)
      rw [h0] at hβ
      rw [show β₂ = 0 from Subtype.ext (Subtype.ext (hβ.trans (Manifold.pullback_zero _))),
        map_zero]
      rfl
    · rcases q with _ | q
      · exact @Subsingleton.elim _
          (subsingleton_cohomology_one (compl_ne_univ.2 (univ_nonempty (α := Ends)))) _ _
      · exact @Subsingleton.elim _
          (subsingleton_cohomology_of_two_le (Nat.le_add_left 2 q)) _ _
  · refine ⟨0, 0, Manifold.pullback_zero _, (Manifold.pullback_zero _).symm, ?_, ?_⟩
    · rw [map_zero]; rfl
    · exact @Subsingleton.elim _ (hB q) _ _

open Classical in
/-- **Example:** on the free interval glued to the one with two `A`-ends the two odd coordinates
paired by the seam are integrated out, and the exponent of the seam times one plus a vertex with the
quadratic exponent gives one plus the vertex. -/
theorem isResidualPushforward_mixed :
    IsResidualPushforward mixed intervalBases univBases rightBases (ι := Unit) seamWeight
      (one + (PowerSeries.X : StateRing) • one) := by
  obtain ⟨d₀, d₀', d₁, d₁'⟩ := degree_values
  refine ⟨_, _, _, _, isResidualPairing_residualPairing _, isResidualPairing_residualPairing _,
    isResidualPairing_residualPairing _, isCompatibleIdentification_mixed _ _ _, 2, oddLines,
    seamLines, conjugateLines, oddMatrix,
    one + (PowerSeries.X : StateRing) • seriesQuadratic oddLines oddMatrix _, ?_⟩
  refine ⟨fun r y => ?_, fun r x => (x.2.2.2 : Fin 0).elim0, fun r s => ?_, ?_, ?_, ?_,
    Submodule.add_mem _ one_mem (Submodule.smul_mem _ _ seriesQuadratic_mem_odd), fun r s => ?_,
    comap_seamWeight _, isSeriesExpectation_add _ _ _ (isSeriesExpectation_one _ _ _)
      (isSeriesExpectation_X _ _ _ (isSeriesExpectation_odd _))⟩
  · fin_cases r <;> rcases coord_cases y with rfl | rfl | rfl | rfl <;>
      simp [seamLines, conjugateLines, d₀, d₀', d₁, d₁']
  · rw [pairing_eval, pairing_eval]
    fin_cases r <;> fin_cases s <;> simp [seamLines, conjugateLines]
  · rw [eq_top_iff, ← (Pi.basisFun ℝ (Bool × Unit × PairRes)).span_eq, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    rw [Pi.basisFun_apply]
    rcases coord_cases y with rfl | rfl | rfl | rfl
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))
    · rw [← neg_neg (Pi.single _ _), ← Pi.single_neg]
      exact Submodule.neg_mem _ (Submodule.subset_span (Or.inr ⟨0, rfl⟩))
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨1, rfl⟩))
    · rw [← neg_neg (Pi.single _ _), ← Pi.single_neg]
      exact Submodule.neg_mem _ (Submodule.subset_span (Or.inr ⟨1, rfl⟩))
  · intro r s
    fin_cases r <;> fin_cases s <;> simp [koszulSign]
  · simp [Matrix.det_fin_two]
  · simp [one]

/-- **The fibre integral over the seam coordinates is unique**, in any number of components, for
functionals whose constant does not vanish at order zero: the degrees leave one isotropic subspace
to integrate over. -/
theorem isResidualPushforward_mixed_unique {ι : Type} [Fintype ι]
    {F : List (gluedVariables intervalBases univBases mixed ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (gluedVariables intervalBases univBases mixed ι) StateRing)
    (hF₀ : PowerSeries.coeff 0 (F []) ≠ 0)
    {Ψ Ψ' : List (rightBases.gaugeData.variables ι).Point → StateRing}
    (h : IsResidualPushforward mixed intervalBases univBases rightBases F Ψ)
    (h' : IsResidualPushforward mixed intervalBases univBases rightBases F Ψ') : Ψ = Ψ' := by
  have h₁ : ∀ r : intervalBases.gaugeData.Res, r = ⟨(0 : Fin 2), (0 : Fin 1)⟩ := fun r => by
    rcases coord_cases (true, (), Sum.inl r) with h | h | h | h
    all_goals first | exact Sum.inl.inj (Prod.mk.inj (Prod.mk.inj h).2).2 | simp at h
  have h₂ : ∀ r : univBases.gaugeData.Res, r = ⟨(1 : Fin 2), (0 : Fin 1)⟩ := fun r => by
    rcases coord_cases (true, (), Sum.inr r) with h | h | h | h
    all_goals first | exact Sum.inr.inj (Prod.mk.inj (Prod.mk.inj h).2).2 | simp at h
  have h₃ : IsEmpty rightBases.gaugeData.Res := ⟨fun r => (r.2 : Fin 0).elim0⟩
  refine QuantisationTheory.BVBFV.GluedState.isResidualPushforward_unique
    (fun r => by rw [h₁ r]; rfl) (fun r => by rw [h₂ r]; rfl) (fun r => h₃.elim r) ?_
    (M := fun x => h₃.elim x.2.2) (fun _ _ _ _ => funext fun x => h₃.elim x.2.2) hF hF₀ h h'
  rw [Fintype.card_eq_one_iff.2 ⟨_, h₁⟩, Fintype.card_eq_one_iff.2 ⟨_, h₂⟩,
    Fintype.card_eq_zero_iff.2 h₃]

/-- The weight has no other fibre integral. -/
theorem isResidualPushforward_mixed_iff
    {Ψ : List (rightBases.gaugeData.variables Unit).Point → StateRing} :
    IsResidualPushforward mixed intervalBases univBases rightBases (ι := Unit) seamWeight Ψ ↔
      Ψ = one + (PowerSeries.X : StateRing) • one := by
  refine ⟨fun h => isResidualPushforward_mixed_unique seamWeight_mem ?_ h
    isResidualPushforward_mixed, fun h => h ▸ isResidualPushforward_mixed⟩
  simp [seamWeight, mul_nil, exp_nil, one, seriesQuadratic]

/-- Without a weight nothing is left. -/
theorem not_isResidualPushforward_zero :
    ¬ IsResidualPushforward mixed intervalBases univBases rightBases (ι := Unit) 0 one :=
  fun h => by
  simpa [one] using congrFun (pushforward_zero _ _ _ _ h) []

/-- The constant one has no integral over the two seam coordinates: there is no exponent. -/
theorem not_isResidualPushforward_mixed_one
    (Ψ₀ : List (rightBases.gaugeData.variables Unit).Point → StateRing) :
    ¬ IsResidualPushforward mixed intervalBases univBases rightBases (ι := Unit) one Ψ₀ :=
  not_isResidualPushforward_one _ _ _ _ ⟨fun r => (r.2 : Fin 0).elim0⟩ y₀ Ψ₀

end Mixed

/-! ### A cut interval: residual fields that survive -/

section Free

open Set Manifold IntervalModel IntervalForms IntervalPropagator FeynmanDataSanity

/-- The interval with one `A`-end has no residual coordinates. -/
def leftBases : ResidualBases mixedGauge where
  rank _ := 0
  basisA p := have := (subsingleton_left (p : ℕ)).1; Basis.empty _
  basisB p := have := (subsingleton_left (0 + 1 - (p : ℕ))).2; Basis.empty _
  duality _ i := i.elim0

variable {G : BoundaryGluing free (interval leftEnd) free}
  {b₁ b : ∀ g h, ResidualFields free g →ₗ[ℝ] ResidualFields free h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields (interval leftEnd) g →ₗ[ℝ]
    ResidualFields (interval leftEnd) h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields free g →ₗ[ℝ] PairResidual free (interval leftEnd) g}

theorem basisA_zero (j : Fin (rankA 0)) : basisA 0 j = free.classA 0 constantOne :=
  (gauge.classA_repA 0 _).symm.trans (congrArg _ (repA_basisA_zero j))

theorem basisB_zero (j : Fin (rankA 0)) : basisB 0 j = free.classB 1 lengthForm :=
  (gauge.classB_repB 1 _).symm.trans (congrArg _ (repB_basisB_zero j))

/-- A compatible identification sends the constant one to that of the first piece. -/
theorem componentA_identification (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) :
    componentA free 0 (Φ _ (residualA free 0 (free.classA 0 constantOne))).1 =
      free.classA 0 constantOne :=
  (hΦ.2.2.2.1 0 constantOne constantOne rfl).1

/-- It sends the length form to that of the first piece, as it keeps the pairing with the constant
one. -/
theorem componentB_identification (hb₁ : IsResidualPairing free b₁) (hb : IsResidualPairing free b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) (y : free.cohomologyB 1) :
    componentB free 1 (Φ _ (residualB free 1 y)).1 = y := by
  have hz : ∀ g (v : ResidualFields (interval leftEnd) g), v = 0 := fun g v =>
    Prod.ext (funext fun k => @Subsingleton.elim _ (subsingleton_left _).1 _ _)
      (funext fun k => @Subsingleton.elim _ (subsingleton_left _).2 _ _)
  refine sub_eq_zero.1 (eq_zero_of_classPairing_right free (p := 0) rfl _ fun z => ?_)
  refine LinearMap.congr_fun ((basisA 0).ext (f₂ := 0) fun i => ?_) z
  have h := classPairing_identification hz hb₁ hb hΦ (free.classA 0 constantOne) y
  rw [componentA_identification hΦ] at h
  rw [basisA_zero, map_sub, LinearMap.sub_apply, LinearMap.zero_apply, h, sub_self]

open Classical in
/-- In the coordinates the identification is the identity. -/
theorem identificationMatrix_free {ι : Type} (hb₁ : IsResidualPairing free b₁)
    (hb : IsResidualPairing free b) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) (k : Bool) (i : ι)
    (r : intervalBases.gaugeData.Res) :
    identificationMatrix intervalBases leftBases intervalBases ι Φ (k, i, r) =
      Pi.single (k, i, Sum.inl r) 1 := by
  obtain ⟨p, j⟩ := r
  have hp : p = 0 := by
    fin_cases p
    · rfl
    · exact (show Fin 0 from j).elim0
  subst hp
  funext ⟨k', i', r'⟩
  rcases r' with ⟨p', j'⟩ | ⟨p', j'⟩
  · have hp' : p' = 0 := by
      fin_cases p'
      · rfl
      · exact (show Fin 0 from j').elim0
    subst hp'
    obtain rfl : j' = j := Subsingleton.elim (α := Fin 1) _ _
    have hi : ∀ k, (Pi.single (k, i, Sum.inl ⟨(0 : Fin 2), j'⟩) 1 : Bool × ι ×
        (intervalBases.gaugeData.Res ⊕ leftBases.gaugeData.Res) → ℝ)
          (k, i', Sum.inl ⟨(0 : Fin 2), j'⟩) = if i = i' then 1 else 0 := fun k => by
      simp [Pi.single_apply, eq_comm]
    have hr : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (b : Basis (Fin 1) ℝ E) i j,
        b.repr (b i) j = 1 := fun b i j => by
      rw [Basis.repr_self, Subsingleton.elim i j, Finsupp.single_eq_same]
    cases k <;> cases k'
    · refine Eq.trans ?_ (hi false).symm
      by_cases h : i = i'
      · rw [if_pos h]
        refine (dif_pos ⟨h, rfl⟩).trans ?_
        refine (congrArg (fun x => (basisB 0).repr x (Fin.cast _ j'))
          (componentB_identification hb₁ hb hΦ (basisB 0 j'))).trans ?_
        exact hr _ _ _
      · rw [if_neg h]
        exact dif_neg fun h' => h h'.1
    · simp [identificationMatrix]
    · simp [identificationMatrix]
    · refine Eq.trans ?_ (hi true).symm
      by_cases h : i = i'
      · rw [if_pos h]
        refine (dif_pos ⟨h, rfl⟩).trans ?_
        refine (congrArg (fun x => (basisA 0).repr x (Fin.cast _ j')) ((congrArg (fun x =>
          componentA free 0 (Φ _ (residualA free 0 x)).1) (basisA_zero j')).trans
            ((componentA_identification hΦ).trans (basisA_zero j').symm))).trans ?_
        exact hr _ _ _
      · rw [if_neg h]
        exact dif_neg fun h' => h h'.1
  · exact (show Fin 0 from j').elim0

/-- A variable of the whole interval as one of its first piece. -/
def inFirst (G : BoundaryGluing free (interval leftEnd) free) :
    (intervalBases.gaugeData.variables Unit).Point →
      (gluedVariables intervalBases leftBases G Unit).Point
  | ⟨Sum.inl (k, i, r), v⟩ => ⟨Sum.inl (k, i, Sum.inl r), v⟩
  | ⟨Sum.inr a, α⟩ => ⟨Sum.inr a, α⟩

/-- **Residual fields that survive:** when the free interval is cut into a free one and one fixed at
the seam, which has no residual fields, nothing is integrated out.  The fibre integral is the
functional itself, with the constant and the length form of the whole interval in place of those of
the first piece. -/
theorem exists_isResidualPushforward_free :
    ∃ G : BoundaryGluing free (interval leftEnd) free,
      ∀ F ∈ formalFunctionals (gluedVariables intervalBases leftBases G Unit) StateRing,
      ∀ Ψ₀ : List (intervalBases.gaugeData.variables Unit).Point → StateRing,
        IsResidualPushforward G intervalBases leftBases intervalBases F Ψ₀ ↔
          ∀ l, Ψ₀ l = F (l.map (inFirst G)) := by
  have h0 : gluedPart ∅ leftEnd = (∅ : Set Ends) := by
    refine eq_empty_of_forall_notMem ?_
    rintro (u | u) (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact he
    · exact nomatch h
    · exact he
    · obtain rfl : e = Sum.inr u := Sum.inr.inj h
      exact nomatch he
  obtain ⟨G⟩ : Nonempty (BoundaryGluing free (interval leftEnd) free) := by
    have h := Nonempty.intro (halves ∅ leftEnd (notMem_empty _) ⟨0, rfl⟩)
    rwa [h0] at h
  refine ⟨G, fun F hF Ψ₀ => (isResidualPushforward_iff_of_identificationMatrix G (e := Sum.inl)
    (fun y => ?_) (fun _ => rfl) (fun hb₁ _ hb hΦ => identificationMatrix_free hb₁ hb hΦ) hF).trans
      (forall_congr' fun l => ?_)⟩
  · rcases y with r | r
    · exact ⟨r, rfl⟩
    · exact (show Fin 0 from r.2).elim0
  · rw [show relabelled G intervalBases leftBases intervalBases Sum.inl = inFirst G from
      funext fun ⟨x, v⟩ => by rcases x with ⟨k, i, r⟩ | a <;> rfl]

end Free

end BVBFV.ResidualPushforwardSanity

end
