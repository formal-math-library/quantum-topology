import Canon.Lemmas.CobordismLow.Generic.JetAlgebra

/-!
# Finite jets have isolated zeros

Two functions of two variables whose Taylor polynomials of order `K` are the partial derivatives
of a finite jet have no common zero near the origin other than, possibly, the origin: some degree
`d ≤ K` has all its monomials in the ideal modulo higher degrees, and at a common zero `z` this
would make `‖z‖ ^ d` small against itself.

## Main definitions

* `CobordismLow.jetPolynomial`: the value of the truncated polynomial with given coefficients.

## Main results

* `CobordismLow.IsFiniteJet.eventually_ne_zero`: there is no other common zero nearby.
-/

open Filter Topology Asymptotics Module

noncomputable section

namespace CobordismLow

variable {K : ℕ}

/-- The value of a monomial at a point of the plane. -/
def monomialValue (z : ℝ × ℝ) (q : ℕ × ℕ) : ℝ := z.1 ^ q.1 * z.2 ^ q.2

/-- A monomial is bounded by the power of the norm of its degree. -/
theorem abs_monomialValue_le (z : ℝ × ℝ) (q : ℕ × ℕ) :
    |monomialValue z q| ≤ ‖z‖ ^ (q.1 + q.2) := by
  rw [monomialValue, abs_mul, abs_pow, abs_pow, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (norm_fst_le z) _)
    (pow_le_pow_left₀ (abs_nonneg _) (norm_snd_le z) _) (by positivity) (by positivity)

/-- The value of the polynomial of degree at most `K` with the coefficients `f`. -/
def jetPolynomial (K : ℕ) (f : ℕ × ℕ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ q : JetIndex K, f q.exponents * monomialValue z q.exponents

/-- The value at a point of a vector of coefficients, linear in the vector. -/
def jetEval (z : ℝ × ℝ) : EuclideanSpace ℝ (JetIndex K) →ₗ[ℝ] ℝ where
  toFun v := ∑ β : JetIndex K, v β * monomialValue z β.exponents
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a v := by simp [mul_assoc, Finset.mul_sum]

/-- Monomials of higher degree are small against lower powers of the norm. -/
theorem isLittleO_monomialValue {d : ℕ} {q : ℕ × ℕ} (h : d < q.1 + q.2) :
    (fun z => monomialValue z q) =o[𝓝 0] fun z : ℝ × ℝ => ‖z‖ ^ d := by
  refine IsBigO.trans_isLittleO (g := fun z : ℝ × ℝ => ‖z‖ ^ (q.1 + q.2)) ?_
    ((isLittleO_pow_pow h).comp_tendsto (tendsto_norm_zero (E := ℝ × ℝ)))
  exact IsBigO.of_norm_le fun z => abs_monomialValue_le z q

/-- A column is the product of a monomial and a partial derivative up to higher degrees. -/
theorem isLittleO_jetEval_jetColumn (c : ℕ × ℕ → ℝ) (a : Bool × JetIndex K) :
    (fun z => monomialValue z a.2.exponents * jetPolynomial K (gradCoeff c a.1) z -
      jetEval z (jetColumn K c a)) =o[𝓝 0] fun z : ℝ × ℝ => ‖z‖ ^ K := by
  classical
  obtain ⟨b, α⟩ := a
  let low : Finset (JetIndex K) := Finset.univ.filter fun q =>
    α.exponents.1 + α.exponents.2 + (q.exponents.1 + q.exponents.2) ≤ K
  have key : ∀ z, jetEval z (jetColumn K c (b, α)) = ∑ q ∈ low,
      gradCoeff c b q.exponents * (monomialValue z α.exponents * monomialValue z q.exponents) := by
    intro z
    simp only [jetEval, LinearMap.coe_mk, AddHom.coe_mk, jetColumn_apply, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun β hβ => JetIndex.mk (β.exponents.1 - α.exponents.1)
        (β.exponents.2 - α.exponents.2) ?_)
      (fun q hq => JetIndex.mk (q.exponents.1 + α.exponents.1)
        (q.exponents.2 + α.exponents.2) ?_) ?_ ?_ ?_ ?_ ?_
    · have : β.exponents.1 + β.exponents.2 ≤ K := β.2
      omega
    · simp [low] at hq
      omega
    · intro β hβ
      have : β.exponents.1 + β.exponents.2 ≤ K := β.2
      simp [low] at hβ ⊢
      omega
    · intro q hq
      simp
    · intro β hβ
      simp at hβ
      exact JetIndex.exponents_injective (Prod.ext (by simp; omega) (by simp; omega))
    · intro q hq
      exact JetIndex.exponents_injective (Prod.ext (by simp) (by simp))
    · intro β hβ
      simp at hβ
      simp only [JetIndex.exponents_mk, monomialValue]
      rw [show z.1 ^ α.exponents.1 * z.2 ^ α.exponents.2 *
          (z.1 ^ (β.exponents.1 - α.exponents.1) * z.2 ^ (β.exponents.2 - α.exponents.2)) =
        (z.1 ^ α.exponents.1 * z.1 ^ (β.exponents.1 - α.exponents.1)) *
          (z.2 ^ α.exponents.2 * z.2 ^ (β.exponents.2 - α.exponents.2)) by ring,
        ← pow_add, ← pow_add, Nat.add_sub_cancel' hβ.1, Nat.add_sub_cancel' hβ.2]
  have hdiff : (fun z => monomialValue z α.exponents * jetPolynomial K (gradCoeff c b) z -
      jetEval z (jetColumn K c (b, α))) = fun z => ∑ q ∈ lowᶜ, gradCoeff c b q.exponents *
        monomialValue z (α.exponents + q.exponents) := by
    funext z
    rw [key, jetPolynomial, Finset.mul_sum, ← Finset.sum_compl_add_sum low, sub_eq_iff_eq_add]
    congr 1
    · exact Finset.sum_congr rfl fun q _ => by
        simp only [monomialValue, Prod.fst_add, Prod.snd_add, pow_add]
        ring
    · exact Finset.sum_congr rfl fun q _ => by ring
  rw [hdiff]
  refine IsLittleO.fun_sum fun q hq => IsLittleO.const_mul_left (isLittleO_monomialValue ?_) _
  simp [low] at hq ⊢
  omega

/-- The vectors of coefficients of degree at least `d`. -/
def degreePart (K d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (JetIndex K)) :=
  Submodule.span ℝ ((fun β => EuclideanSpace.single β (1 : ℝ)) ''
    {β : JetIndex K | d ≤ β.exponents.1 + β.exponents.2})

/-- In a finite jet some degree lies, up to higher degrees, among the multiples of the gradient. -/
theorem IsFiniteJet.exists_degreePart_le {c : ℕ × ℕ → ℝ} (hc : IsFiniteJet K c) :
    ∃ d ≤ K, degreePart K d ≤ gradientSpan K c ⊔ degreePart K (d + 1) := by
  by_contra! h
  let Q : ℕ → Submodule ℝ (EuclideanSpace ℝ (JetIndex K)) := fun d =>
    gradientSpan K c ⊔ degreePart K d
  have hQ : ∀ d ≤ K, finrank ℝ (Q (d + 1)) < finrank ℝ (Q d) := fun d hd => by
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (sup_le le_sup_left ?_) fun hle =>
      h d hd (le_sup_right.trans hle))
    exact le_trans (Submodule.span_mono (Set.image_mono fun β (hβ : d + 1 ≤ _) =>
      show d ≤ _ by omega)) le_sup_right
  have hs : ∀ m ≤ K + 1, finrank ℝ (gradientSpan K c) + m ≤ finrank ℝ (Q (K + 1 - m)) := by
    intro m hm
    induction m with
    | zero => exact Submodule.finrank_mono le_sup_left
    | succ m ih =>
      have := hQ (K + 1 - (m + 1)) (by omega)
      rw [show K + 1 - (m + 1) + 1 = K + 1 - m by omega] at this
      have := ih (by omega)
      omega
  have h1 := hs (K + 1) le_rfl
  have h2 := Submodule.finrank_le (Q (K + 1 - (K + 1)))
  rw [finrank_euclideanSpace] at h2
  have : IsFiniteJet K c := hc
  simp only [IsFiniteJet] at this
  omega

/-- **Isolation.** Two functions with the Taylor polynomials of a finite jet's gradient have no
common zero near the origin, except possibly the origin. -/
theorem IsFiniteJet.eventually_ne_zero {c : ℕ × ℕ → ℝ} (hc : IsFiniteJet K c)
    {h : Bool → ℝ × ℝ → ℝ}
    (hh : ∀ b, (fun z => h b z - jetPolynomial K (gradCoeff c b) z) =o[𝓝 0]
      fun z : ℝ × ℝ => ‖z‖ ^ K) :
    ∀ᶠ z in 𝓝[≠] (0 : ℝ × ℝ), h false z ≠ 0 ∨ h true z ≠ 0 := by
  let l : Filter (ℝ × ℝ) := 𝓝 0 ⊓ 𝓟 {z | h false z = 0 ∧ h true z = 0}
  obtain ⟨d, hd, hle⟩ := hc.exists_degreePart_le
  let small : Submodule ℝ (EuclideanSpace ℝ (JetIndex K)) :=
    { carrier := {v | (fun z => jetEval z v) =o[l] fun z : ℝ × ℝ => ‖z‖ ^ d}
      add_mem' := fun {v w} hv hw =>
        (IsLittleO.add hv hw).congr_left fun z => (map_add (jetEval z) v w).symm
      zero_mem' := (isLittleO_zero _ _).congr_left fun z => (map_zero (jetEval z)).symm
      smul_mem' := fun a v hv =>
        (IsLittleO.const_mul_left hv a).congr_left fun z => (map_smul (jetEval z) a v).symm }
  have hsingle : ∀ (β : JetIndex K) z,
      jetEval z (EuclideanSpace.single β (1 : ℝ)) = monomialValue z β.exponents := fun β z => by
    simp [jetEval]
  have hpow : (fun z : ℝ × ℝ => ‖z‖ ^ K) =O[l] fun z : ℝ × ℝ => ‖z‖ ^ d := by
    rcases hd.eq_or_lt with rfl | hlt
    · exact isBigO_refl _ _
    · exact (((isLittleO_pow_pow hlt).comp_tendsto (tendsto_norm_zero (E := ℝ × ℝ))).mono
        inf_le_left).isBigO
  have hgrad : gradientSpan K c ≤ small := by
    rw [gradientSpan, Submodule.span_le]
    rintro _ ⟨⟨b, α⟩, rfl⟩
    refine IsLittleO.trans_isBigO ?_ hpow
    have h1 : (fun z => monomialValue z α.exponents * jetPolynomial K (gradCoeff c b) z) =o[l]
        fun z : ℝ × ℝ => ‖z‖ ^ K := by
      have hb : (fun z => jetPolynomial K (gradCoeff c b) z) =o[l]
          fun z : ℝ × ℝ => ‖z‖ ^ K := by
        refine ((hh b).mono inf_le_left).neg_left.congr' ?_ EventuallyEq.rfl
        refine eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_)
        cases b <;> simp [hz.1, hz.2]
      have hm : (fun z => monomialValue z α.exponents) =O[l] fun _ => (1 : ℝ) := by
        have hcont : Continuous fun z : ℝ × ℝ => monomialValue z α.exponents := by
          unfold monomialValue; fun_prop
        exact ((hcont.tendsto 0).isBigO_one ℝ).mono inf_le_left
      simpa using hm.mul_isLittleO hb
    exact (h1.sub ((isLittleO_jetEval_jetColumn c (b, α)).mono inf_le_left)).congr_left
      fun z => by simp
  have hhigh : degreePart K (d + 1) ≤ small := by
    rw [degreePart, Submodule.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    exact ((isLittleO_monomialValue (Nat.lt_of_succ_le hβ)).mono inf_le_left).congr_left
      fun z => (hsingle β z).symm
  have hall : ∀ β : JetIndex K, β.exponents.1 + β.exponents.2 = d →
      (fun z => monomialValue z β.exponents) =o[l] fun z : ℝ × ℝ => ‖z‖ ^ d := fun β hβ =>
    ((hle.trans (sup_le hgrad hhigh) (Submodule.subset_span ⟨β, hβ.ge, rfl⟩) :
      EuclideanSpace.single β (1 : ℝ) ∈ small) : _ =o[l] _).congr_left (hsingle β)
  have hfst : (fun z : ℝ × ℝ => z.1 ^ d) =o[l] fun z : ℝ × ℝ => ‖z‖ ^ d :=
    (hall (JetIndex.mk d 0 (by omega)) (by simp)).congr_left fun z => by simp [monomialValue]
  have hsnd : (fun z : ℝ × ℝ => z.2 ^ d) =o[l] fun z : ℝ × ℝ => ‖z‖ ^ d :=
    (hall (JetIndex.mk 0 d (by omega)) (by simp)).congr_left fun z => by simp [monomialValue]
  have hzero : ∀ᶠ z in l, z = (0 : ℝ × ℝ) := by
    filter_upwards [hfst.def (show (0 : ℝ) < 1 / 2 by norm_num),
      hsnd.def (show (0 : ℝ) < 1 / 2 by norm_num)] with z h1 h2
    by_contra hz
    have hpos : 0 < ‖z‖ ^ d := pow_pos (norm_pos_iff.2 hz) d
    simp only [Real.norm_eq_abs, abs_pow, abs_norm] at h1 h2
    rcases max_choice |z.1| |z.2| with hm | hm <;>
      rw [show ‖z‖ = max |z.1| |z.2| from rfl, hm] at h1 h2 hpos <;> linarith
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_inf_principal.1 hzero] with z hz hne
  by_contra hcon
  push Not at hcon
  exact hne (hz ⟨hcon.1, hcon.2⟩)

end CobordismLow
