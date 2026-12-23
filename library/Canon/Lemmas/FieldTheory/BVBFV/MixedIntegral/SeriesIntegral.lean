/-
Gaussian averages of series as integrals, over lines of all degrees.
-/
import Canon.Lemmas.FieldTheory.BVBFV.MixedIntegral.FibreIntegral
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward

/-!
# Gaussian averages of series are integrals

The Gaussian average of a series is defined by Wick's rule, and so is the fibre integral over a
Lagrangian subspace.  At each order in the vertex variable at which the series is a polynomial on
the lines, and at each number `ħ`, both are integrals: the Berezin integral over the lines of odd
degree, and the oscillatory integral of the result over those of even degree.

## Main results

* `Supplements.MixedIntegral.exists_sign_isSeriesExpectation`: for Gaussian averages.
* `Supplements.MixedIntegral.exists_integral_of_isFibreIntegral`: for fibre integrals.
-/

open BVBFV Finset Filter MeasureTheory Topology
open scoped Manifold ContDiff Nat Matrix

noncomputable section

namespace Supplements.MixedIntegral

variable {m : ℕ} {deg : Fin m → ℤ} {W : GradedSpace.{0}} {q : Matrix (Fin m) (Fin m) ℝ}

section Homomorphisms

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- An additive map that is semilinear over a homomorphism passes a scalar factor of a product. -/
theorem comp_mul_of_semilinear {i : A →+* B} {e : A →+* C} {v : B →+ C}
    (hv : ∀ a b, v (i a * b) = e a * v b) (h : List W.Point → A) (g : List W.Point → B) :
    v ∘ mul (i ∘ h) g = mul (e ∘ h) (v ∘ g) := by
  funext l
  induction l generalizing h g with
  | nil => simp only [Function.comp_apply, mul_nil, hv]
  | cons x l ih =>
    have h1 : twist (W.degree x.1) (i ∘ h) = i ∘ twist (W.degree x.1) h := funext fun l => by
      simp [twist, koszulSign]
    have h2 : twist (W.degree x.1) (e ∘ h) = e ∘ twist (W.degree x.1) h := funext fun l => by
      simp [twist, koszulSign]
    rw [Function.comp_apply, mul_cons, mul_cons, map_add, h1, h2]
    exact congrArg₂ (· + ·) (ih (insertion x h) g) (ih (twist _ h) (insertion x g))

/-- Homomorphisms pass exponentials. -/
theorem comp_exp [Algebra ℝ A] [Algebra ℝ C] (e : A →ₐ[ℝ] C) (f : List W.Point → A) :
    e ∘ exp f = exp (e ∘ f) := by
  have hp (f : List W.Point → A) (k : ℕ) : e ∘ pow f k = pow (e ∘ f) k := by
    induction k with
    | zero =>
      funext l
      simp only [pow, one, Function.comp_apply, apply_ite e, map_one, map_zero]
    | succ k ih =>
      rw [pow, pow, ← ih]
      exact comp_mul_of_semilinear (i := .id A) (e := e.toRingHom) (v := e.toRingHom.toAddMonoidHom)
        (fun a b => map_mul e a b) f _
  funext l
  rw [Function.comp_apply, exp, exp, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul]
  refine congrArg _ ((congrFun (hp _ k) l).trans (congrArg (pow · k l) (funext fun l => ?_)))
  simp only [Function.comp_apply, apply_ite e, map_zero]

end Homomorphisms

section Values

variable (h : ℂˣ)

/-- The value of a Laurent polynomial in `ħ` at a number. -/
def hbarValue : LaurentPolynomial ℂ →ₐ[ℝ] ℂ where
  toRingHom := LaurentPolynomial.eval₂ (RingHom.id ℂ) h
  commutes' r := LaurentPolynomial.eval₂_C (RingHom.id ℂ) h (r : ℂ)

theorem hbarValue_hbarMonomial (c : ℂ) (e : ℤ) :
    hbarValue h (hbarMonomial c e) = c * (h : ℂ) ^ e := by
  change LaurentPolynomial.eval₂ (RingHom.id ℂ) h _ = _
  rw [hbarMonomial, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
    Units.val_zpow_eq_zpow_val, RingHom.id_apply]

/-- The value of a series in the vertex variable at the order `K`, for a number `ħ`. -/
def orderValue (K : ℕ) : StateRing →+ ℂ where
  toFun a := hbarValue h (PowerSeries.coeff K a)
  map_zero' := by simp
  map_add' a b := by simp

theorem orderValue_apply (K : ℕ) (a : StateRing) :
    orderValue h K a = hbarValue h (PowerSeries.coeff K a) := rfl

theorem orderValue_C_mul (K : ℕ) (a : LaurentPolynomial ℂ) (b : StateRing) :
    orderValue h K (PowerSeries.C a * b) = hbarValue h a * orderValue h K b := by
  rw [orderValue_apply, PowerSeries.coeff_C_mul, map_mul, orderValue_apply]

/-- The weight at a number `ħ`. -/
theorem orderValue_exp_mul (K : ℕ) (g : List (W.prod (lineSpace deg)).Point → StateRing) :
    orderValue h K ∘ mul (exp (seriesQuadratic deg q W)) g =
      mul (exp (lineQuadratic deg q (Complex.I / h) W)) (orderValue h K ∘ g) := by
  let u : List (W.prod (lineSpace deg)).Point → LaurentPolynomial ℂ
    | [⟨Sum.inr r, x⟩, ⟨Sum.inr s, y⟩] =>
      hbarMonomial (Complex.I * ((show ℝ from x) * (show ℝ from y) * q r s : ℝ)) (-1)
    | _ => 0
  let c : LaurentPolynomial ℂ →ₐ[ℝ] StateRing :=
    (Algebra.ofId (LaurentPolynomial ℂ) StateRing).restrictScalars ℝ
  have hu : seriesQuadratic deg q W = c ∘ u := by
    funext l
    rcases l with _ | ⟨⟨i | r, x⟩, _ | ⟨⟨j | s, y⟩, _ | ⟨z, l⟩⟩⟩ <;>
      first | exact (map_zero c).symm | rfl
  have hu' : hbarValue h ∘ u = lineQuadratic deg q (Complex.I / h) W := by
    funext l
    rcases l with _ | ⟨⟨i | r, x⟩, _ | ⟨⟨j | s, y⟩, _ | ⟨z, l⟩⟩⟩ <;>
      first | exact map_zero (hbarValue h) | refine (hbarValue_hbarMonomial h _ _).trans ?_
    rw [zpow_neg_one, lineQuadratic, div_eq_mul_inv, mul_right_comm]
  rw [hu, ← comp_exp, ← hu', ← comp_exp]
  exact comp_mul_of_semilinear (i := c.toRingHom) (e := (hbarValue h).toRingHom)
    (orderValue_C_mul h K) _ _

theorem orderValue_smul (K : ℕ) (r : ℝ) (b : StateRing) :
    orderValue h K (r • b) = r * orderValue h K b := by
  rw [orderValue_apply, orderValue_apply, ← Complex.real_smul, ← map_smul]
  rfl

/-- Contractions at a number `ħ`. -/
theorem orderValue_iterate_seriesContraction (K j : ℕ)
    (g : List (W.prod (lineSpace deg)).Point → StateRing) :
    orderValue h K ∘ (seriesContraction deg q W)^[j] g =
      (contraction deg q W)^[j] (orderValue h K ∘ g) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext l
    simp only [Function.comp_apply, seriesContraction, contraction, map_sum, orderValue_smul]

/-- The values of a formal function are a formal function. -/
theorem orderValue_comp_mem (K : ℕ) {g : List (W.prod (lineSpace deg)).Point → StateRing}
    (hg : g ∈ formalFunctions _ StateRing) : orderValue h K ∘ g ∈ formalFunctions _ ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · rw [Function.comp_apply, hg.1, map_add]
    rfl
  · rw [Function.comp_apply, hg.2.1, orderValue_smul, Complex.real_smul]
    rfl
  · rw [Function.comp_apply, hg.2.2, koszulSign, koszulSign, ← zsmul_eq_mul, ← zsmul_eq_mul,
      map_zsmul]
    rfl

/-- The Gaussian average at a number `ħ`, for a function with finitely many contractions. -/
theorem orderValue_of_isSeriesExpectation {g : List (W.prod (lineSpace deg)).Point → StateRing}
    {Ψ : List W.Point → StateRing} (hΨ : IsSeriesExpectation deg q W g Ψ) (l : List W.Point)
    (K N : ℕ) (hN : ∀ k, N < k → (contraction deg q W)^[k] (orderValue h K ∘ g)
      (l.map (parameterPoint deg W)) = 0) :
    orderValue h K (Ψ l) = ∑ k ∈ range (N + 1), (Complex.I * h / 2) ^ k / k ! *
      (contraction deg q W)^[k] (orderValue h K ∘ g) (l.map (parameterPoint deg W)) := by
  obtain ⟨h1, h2⟩ := hΨ l K
  have h3 (j : ℕ) : hbarValue h (hbarMonomial ((Complex.I / 2) ^ j / (j ! : ℂ)) j *
      PowerSeries.coeff K ((seriesContraction deg q W)^[j] g (l.map (parameterPoint deg W)))) =
        (Complex.I * h / 2) ^ j / j ! *
          (contraction deg q W)^[j] (orderValue h K ∘ g) (l.map (parameterPoint deg W)) := by
    rw [map_mul, hbarValue_hbarMonomial, ← orderValue_iterate_seriesContraction, zpow_natCast,
      Function.comp_apply, orderValue_apply]
    ring
  rw [orderValue_apply, h2]
  refine ((hbarValue h).toLinearMap.toAddMonoidHom.map_finsum
    (h1.subset fun j => right_ne_zero_of_mul)).trans ?_
  refine (finsum_congr h3).trans (finsum_eq_sum_of_support_subset _ fun j hj => ?_)
  rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
  by_contra hlt
  exact hj (by simp only [hN j (not_le.1 hlt), mul_zero])

end Values

/-- Many contractions of a polynomial are zero. -/
theorem iterate_contraction_eq_zero {f : List (W.prod (lineSpace deg)).Point → ℂ} {N : ℕ}
    (hf : ∀ k, N < k.length → f k = 0) (j : ℕ) (l : List (W.prod (lineSpace deg)).Point)
    (hj : N < 2 * j + l.length) : (contraction deg q W)^[j] f l = 0 := by
  induction j generalizing l with
  | zero => exact hf l (by simpa using hj)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine sum_eq_zero fun r _ => sum_eq_zero fun s _ => ?_
    rw [ih _ (by simp only [List.length_cons]; omega), mul_zero]

/-- **The Gaussian average is an integral.**  Let the series `g` be at the order `K` in the vertex
variable a polynomial on the lines, for given parameters `l`.  At a number `ħ`, take the Berezin
integral of `exp (i Q / ħ) g` over the lines of odd degree.  This is a function `H` of the
coordinates on those of even degree, whose integral with a damping factor that tends to one tends
to the Gaussian integral times the Gaussian average of `g`, up to a sign that depends on `Q`
alone. -/
theorem exists_sign_isSeriesExpectation (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))
    (hdet : q.det ≠ 0) (hsymm : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ (W : GradedSpace.{0})
      {g : List (W.prod (lineSpace deg)).Point → StateRing} {Ψ : List W.Point → StateRing},
      g ∈ formalFunctions (W.prod (lineSpace deg)) StateRing → IsSeriesExpectation deg q W g Ψ →
      ∀ (l : List W.Point) (K N : ℕ), (∀ k : List (lineSpace deg).Point, N < k.length →
        PowerSeries.coeff K (g (l.map (parameterPoint deg W) ++
          k.map fun x => ⟨Sum.inr x.1, x.2⟩)) = 0) →
      ∀ {ħ : ℝ} {h : ℂˣ}, 0 < ħ → (h : ℂ) = ħ → ∃ H : ({r // Even (deg r)} → ℝ) → ℂ,
        (∀ x, HasSum (berezinTerm
          (orderValue h K ∘ mul (exp (seriesQuadratic deg q W)) g) l x) (H x)) ∧
        Tendsto (fun δ : ℝ => ∫ x : {r // Even (deg r)} → ℝ,
          Complex.exp (-(δ * (x ⬝ᵥ x : ℝ))) * H x) (𝓝[>] 0)
            (𝓝 (ε * gaussianIntegral deg q ħ * orderValue h K (Ψ l))) := by
  obtain ⟨ε, hε, hmain⟩ := exists_sign_berezinTerm hpar hdet hsymm
  refine ⟨ε, hε, fun W g Ψ hg hΨ l K N hN ħ h hħ e => ?_⟩
  have hg' := orderValue_comp_mem h K hg
  have hpol (k : List (noParameters.prod (lineSpace deg)).Point) (hk : N < k.length) :
      atParameters deg W l (orderValue h K ∘ g) k = 0 := by
    obtain ⟨k, rfl⟩ := Function.Surjective.list_map
      (f := fun x : (lineSpace deg).Point => (⟨Sum.inr x.1, x.2⟩ : (noParameters.prod _).Point))
      (fun | ⟨Sum.inr r, t⟩ => ⟨⟨r, t⟩, rfl⟩) k
    rw [List.length_map] at hk
    rw [atParameters, List.map_map, Function.comp_apply, orderValue_apply]
    exact (congrArg _ (hN k hk)).trans (map_zero _)
  obtain ⟨H, hH, hlim⟩ := hmain W _ hg' l N hpol ħ hħ
  refine ⟨H, fun x => by rw [orderValue_exp_mul, e]; exact hH x, ?_⟩
  rw [orderValue_of_isSeriesExpectation h hΨ l K N fun k hk => ?_]
  · rw [e]
    exact hlim
  · rw [← iterate_contraction_atParameters hpar hdet hg']
    exact iterate_contraction_eq_zero hpol k [] (by simp; omega)

section Fibre

open Classical in
/-- **The fibre integral of a series is an integral over the Lagrangian subspace.**  Restrict the
series `F` to the smaller variables and to the lines `e`, which span the subspace, and take at the
number `ħ` the Berezin integral over the lines of odd degree.  This is a function `H` of the
coordinates on those of even degree.  If the factor `g` next to the Gaussian weight is a polynomial
on the lines, the integral of `H` with a damping factor that tends to one, times the square root of
the Berezinian, tends to the value of the fibre integral times its constant, up to a sign. -/
theorem exists_integral_of_isFibreIntegral {n : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {aPart : Set N}
    {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ} {deg' : ρ' → ℕ}
    {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
    {Ψ₀ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing}
    {κ : LaurentSeries ℂ}
    (hF : FieldTheoryResults.BVBFV.IsFibreIntegral n aPart deg deg' M L F Ψ₀ κ) :
    ∃ (m : ℕ) (de : Fin m → ℤ) (e f : Fin m → Bool × ι × ρ → ℝ)
      (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ) (q : Matrix (Fin m) (Fin m) ℝ)
      (g : List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point →
        StateRing) (ε z : ℂ) (d : ℤ),
      Submodule.span ℝ (Set.range e) = L ∧ (ε = 1 ∨ ε = -1) ∧ κ = HahnSeries.single d z ∧
      BVBFV.comap (FieldTheoryResults.BVBFV.fibreMap n aPart deg deg' de e M) F =
        mul (exp (seriesQuadratic de q _)) g ∧
      ∀ (l : List (compositeSpace n N ι ρ' aPart deg').Point) (K A : ℕ),
      (∀ k : List (lineSpace de).Point, A < k.length → PowerSeries.coeff K
        (g (l.map (parameterPoint de _) ++ k.map fun x => ⟨Sum.inr x.1, x.2⟩)) = 0) →
      ∀ {ħ : ℝ} {h : ℂˣ}, 0 < ħ → (h : ℂ) = ħ → ∃ H : ({r // Even (de r)} → ℝ) → ℂ,
        (∀ x, HasSum (berezinTerm (orderValue h K ∘
          BVBFV.comap (FieldTheoryResults.BVBFV.fibreMap n aPart deg deg' de e M) F) l x) (H x)) ∧
        Tendsto (fun δ : ℝ => √(FieldTheoryResults.BVBFV.frameBerezinian deg' de σ M e f) *
          ∫ x : {r // Even (de r)} → ℝ, Complex.exp (-(δ * (x ⬝ᵥ x : ℝ))) * H x) (𝓝[>] 0)
            (𝓝 (ε * (z * (ħ : ℂ) ^ d) * orderValue h K (Ψ₀ l))) := by
  obtain ⟨m, de, e, f, σ, q, g, hL, -, -, -, -, -, heven, hq, hdet, hg, -, hFg, hΨ, rfl⟩ := hF
  have hpar (r s : Fin m) (h : q r s ≠ 0) : Even (de r + de s) := by
    rw [by_contra fun h' => h ((hq r s).2 h')]
    exact Even.zero
  obtain ⟨ε, hε, hmain⟩ := exists_sign_isSeriesExpectation hpar hdet fun r s => (hq r s).1
  refine ⟨m, de, e, f, σ, q, g, ε, _, _, hL, hε, rfl, hFg, fun l K A hA ħ h hħ e' => ?_⟩
  obtain ⟨H, hH, hlim⟩ := hmain _ hg hΨ l K A hA hħ e'
  refine ⟨H, fun x => by rw [hFg]; exact hH x, ?_⟩
  have hB : 0 ≤ FieldTheoryResults.BVBFV.frameBerezinian deg' de σ M e f :=
    div_nonneg (abs_nonneg _) (abs_nonneg _)
  generalize FieldTheoryResults.BVBFV.frameBerezinian deg' de σ M e f = B at hB ⊢
  have hc : gaussianIntegral de q ħ * √B = gaussianNormalisation de q 1 * √B *
      (ħ : ℂ) ^ (((Fintype.card {r // Even (de r)} / 2 : ℕ) : ℤ) -
        (Fintype.card {r // Odd (de r)} / 2 : ℕ)) := by
    rcases hB.eq_or_lt with rfl | hB
    · simp
    · simpa using (FieldTheoryResults.BVBFV.gaussianIntegral_mul_eq_iff (p := 0) hq hdet hB).2
        ⟨by simpa using heven, by simp [FieldTheoryResults.BVBFV.gaussianFactor]⟩ ħ hħ
  rw [← hc]
  convert hlim.const_mul (√B : ℂ) using 2
  ring

end Fibre

end Supplements.MixedIntegral
