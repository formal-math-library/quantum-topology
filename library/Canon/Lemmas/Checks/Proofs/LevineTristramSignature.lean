/-
The Levine–Tristram signatures as homomorphisms of the algebraic concordance group.
-/
import Canon.Knot.AlgebraicConcordanceGroup.Proofs.WitnessInfinite
import Canon.Lemmas.AlgebraicConcordance.BlockForm
import Canon.Lemmas.AlgebraicConcordance.GroupMaps
import Canon.Lemmas.Knot.AveragedSignature
import Canon.Lemmas.LinearAlgebra.IntSymplecticBasis

/-!
# The Levine–Tristram signatures of the algebraic concordance group

Livingston's survey defines the signature of a Seifert matrix `V` at a unit complex number `ω` as
the mean of the signatures of `(1 - ω) V + (1 - conj ω) Vᵀ` on the two sides of `ω`, and says that
it is a homomorphism from the algebraic concordance group to the integers.

## Main results

* `Checks.LevineTristramSignature.existsUnique_isSignatureAt`: the homomorphism.
* `Checks.LevineTristramSignature.exists_eq_two_mul`: its image contains the even integers, for
  `ω ≠ 1`.
-/

open Filter Matrix LaurentPolynomial LinearMap.BilinForm
open Knot.AlgebraicConcordanceGroup (mk)
open AbstractSeifertForm (twistForm)
open Knot.IsTwistedIntersectionMatrix (conjugate conjugate_C conjugate_T conjugate_mul
  conjugate_sub)
open scoped Topology ComplexConjugate

noncomputable section

namespace Checks.LevineTristramSignature

/-- The Levine–Tristram form at `exp (i x)` of the Gram matrix of `U`. -/
abbrev formAt (U : AbstractSeifertForm) (x : ℝ) : Matrix (Fin U.rank) (Fin U.rank) ℂ :=
  levineTristramForm (Circle.exp x : ℂ) (LinearMap.BilinForm.toMatrix' U.form)

/-- The signature of an orthogonal sum is the sum of the signatures. -/
theorem hermitianSignature_add (U V : AbstractSeifertForm) (x : ℝ) :
    (formAt (U.add V) x).hermitianSignature =
      (formAt U x).hermitianSignature + (formAt V x).hermitianSignature := by
  rw [formAt, AbstractSeifertForm.toMatrix'_add, reindex_apply, ltForm_submatrix,
    ltForm_fromBlocks_zero, ← reindex_apply]
  simp only [hermitianSignature, charpoly_reindex, charpoly_fromBlocks_zero₂₁,
    Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero),
    Multiset.filter_add, Multiset.card_add, Nat.cast_add]
  ring

/-- The signature of the negative form. -/
theorem hermitianSignature_neg (U : AbstractSeifertForm) (x : ℝ) :
    (formAt U.neg x).hermitianSignature = -(formAt U x).hermitianSignature := by
  have h : LinearMap.BilinForm.toMatrix' U.neg.form = -LinearMap.BilinForm.toMatrix' U.form :=
    map_neg LinearMap.BilinForm.toMatrix' U.form
  rw [formAt, h, ltForm_neg, AlgConc.Witness.hermitianSignature_neg (isHermitian_ltForm _ _)]

/-- The signature of a metabolic form is zero where the form is nonsingular. -/
theorem hermitianSignature_eq_zero {U : AbstractSeifertForm} (h : U.form.IsMetabolic) {x : ℝ}
    (hx : (formAt U x).det ≠ 0) : (formAt U x).hermitianSignature = 0 :=
  AlgConc.Witness.hermitianSignature_eq_zero_of_hasMetaboliser
    ((isMetabolic_iff_hasMetaboliser U.form (ratIncl _) ratIncl_injective exists_ratIncl_eq
      (ratForm U.form) (ratForm_ratIncl _)).1 h) hx

/-- The signature is even where the form is nonsingular. -/
theorem even_hermitianSignature {U : AbstractSeifertForm} {x : ℝ} (hx : (formAt U x).det ≠ 0) :
    Even (formAt U x).hermitianSignature := by
  have hA := isHermitian_ltForm (Circle.exp x : ℂ) (LinearMap.BilinForm.toMatrix' U.form)
  have hn := (exists_transpose_mul_mul_eq_pairsMatrix_int _ (by
    rw [transpose_sub, transpose_transpose, neg_sub]) U.isUnit_det_skew_toMatrix').1
  have h0 : ∀ i, hA.eigenvalues i ≠ 0 := fun i hi => hx (by
    rw [hA.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Complex.ofReal_eq_zero.2 hi))
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun i => 0 < hA.eigenvalues i)
  rw [Finset.filter_congr fun i _ => (not_lt.trans (h0 i).le_iff_lt : _ ↔ hA.eigenvalues i < 0),
    Finset.card_univ, Fintype.card_fin] at hcard
  have h : (formAt U x).hermitianSignature =
      ((Finset.univ.filter fun i => 0 < hA.eigenvalues i).card : ℤ) -
        (Finset.univ.filter fun i => hA.eigenvalues i < 0).card := by
    simp only [hermitianSignature, hA.roots_charpoly_eq_eigenvalues, Multiset.filter_map,
      Multiset.card_map]
    rfl
  obtain ⟨r, hr⟩ := hn
  exact ⟨r - (Finset.univ.filter fun i => hA.eigenvalues i < 0).card, by omega⟩

/-- The form over the Laurent polynomials. -/
def laurentForm {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℂ[T;T⁻¹] :=
  (1 - T 1 : ℂ[T;T⁻¹]) • of fun i j => C (V i j : ℂ) - T (-1) * C (V j i : ℂ)

/-- The form over the Laurent polynomials is hermitian. -/
theorem conjugate_laurentForm {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    conjugate (laurentForm V j i) = laurentForm V i j := by
  have h1 : conjugate (1 : ℂ[T;T⁻¹]) = 1 := by simpa using conjugate_T 0
  have h2 : (T (-1) : ℂ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp
  have h3 (k : ℤ) : conj (k : ℂ) = k := map_intCast _ k
  simp only [laurentForm, Matrix.smul_apply, of_apply, smul_eq_mul, conjugate_mul, conjugate_sub,
    h1, conjugate_C, conjugate_T, h3, neg_neg]
  linear_combination (C (V i j : ℂ) - C (V j i : ℂ)) * h2

/-- Its values on the circle are the Levine–Tristram forms. -/
theorem map_laurentForm {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (ζ : Circle) :
    (laurentForm V).map (eval₂ (RingHom.id ℂ) (Circle.toUnits ζ)) =
      levineTristramForm (ζ : ℂ) V := by
  have h : conj (ζ : ℂ) = (ζ : ℂ)⁻¹ := by rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  rw [ltForm_eq_smul (Circle.norm_coe ζ)]
  ext i j
  simp [laurentForm, eval₂_T, h, mul_comm]

/-- Its determinant is not zero if the skew part of the matrix is nonsingular. -/
theorem det_laurentForm_ne_zero {n : ℕ} {V : Matrix (Fin n) (Fin n) ℤ} (hV : (V - Vᵀ).det ≠ 0) :
    (laurentForm V).det ≠ 0 := by
  rw [laurentForm, det_smul]
  refine mul_ne_zero (pow_ne_zero _ fun h => ?_) fun h => hV ?_
  · have := congrArg (eval₂ (RingHom.id ℂ) (-1)) h
    norm_num [eval₂_T] at this
  · have := congrArg (eval₂ (RingHom.id ℂ) 1) h
    rw [RingHom.map_det, map_zero] at this
    refine Int.cast_injective (α := ℂ) ?_
    rw [Int.cast_zero, ← this, Int.cast_det]
    congr 1
    ext i j
    simp [eval₂_T]

/-- The form is nonsingular near every point, except perhaps at the point. -/
theorem eventually_det_ne_zero (U : AbstractSeifertForm) (θ : ℝ) :
    ∀ᶠ x in 𝓝[≠] θ, (formAt U x).det ≠ 0 := by
  filter_upwards [Knot.IsCassonGordonSignature.eventually_eval_exp_ne_zero
    (det_laurentForm_ne_zero U.isUnit_det_skew_toMatrix'.ne_zero) θ] with x hx
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, map_laurentForm] at hx

/-- The signature is constant on each side of every point, near it. -/
theorem exists_limits (U : AbstractSeifertForm) (θ : ℝ) :
    ∃ s₁ s₂ : ℤ, (∀ᶠ x in 𝓝[>] θ, (formAt U x).hermitianSignature = s₁) ∧
      ∀ᶠ x in 𝓝[<] θ, (formAt U x).hermitianSignature = s₂ := by
  obtain ⟨-, θ', s₁, s₂, hθ, h₁, h₂, -⟩ :=
    Knot.IsCassonGordonSignature.exists_isAveragedSignature
      (conjugate_laurentForm (LinearMap.BilinForm.toMatrix' U.form))
      (det_laurentForm_ne_zero U.isUnit_det_skew_toMatrix'.ne_zero) (Circle.exp θ)
  have he : ∀ x, Circle.exp (x + (θ' - θ)) = Circle.exp x := fun x => by
    rw [Circle.exp_add, Circle.exp_sub, hθ, div_self', mul_one]
  have hc : Tendsto (fun x => x + (θ' - θ)) (𝓝 θ) (𝓝 θ') := by
    simpa using (continuous_add_const (θ' - θ)).tendsto θ
  refine ⟨s₁, s₂, ?_, ?_⟩
  · have ht : Tendsto (fun x => x + (θ' - θ)) (𝓝[>] θ) (𝓝[>] θ') :=
      tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [Set.mem_Ioi] at hx ⊢
        linarith⟩
    filter_upwards [ht.eventually h₁] with x hx
    rw [he, map_laurentForm] at hx
    exact hx
  · have ht : Tendsto (fun x => x + (θ' - θ)) (𝓝[<] θ) (𝓝[<] θ') :=
      tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [Set.mem_Iio] at hx ⊢
        linarith⟩
    filter_upwards [ht.eventually h₂] with x hx
    rw [he, map_laurentForm] at hx
    exact hx

/-- Half the signature near a filter is a homomorphism, if the signature is constant near it. -/
theorem exists_half {F : Filter ℝ} [F.NeBot]
    (hs : ∀ U, ∃ s : ℤ, ∀ᶠ x in F, (formAt U x).hermitianSignature = s)
    (hd : ∀ U, ∀ᶠ x in F, (formAt U x).det ≠ 0) :
    ∃ σ : Knot.AlgebraicConcordanceGroup →+ ℤ,
      ∀ U, ∀ᶠ x in F, (formAt U x).hermitianSignature = 2 * σ (mk U) := by
  have hs' : ∀ U, ∃ s : ℤ, ∀ᶠ x in F, (formAt U x).hermitianSignature = 2 * s := fun U => by
    obtain ⟨s, h⟩ := hs U
    obtain ⟨x, hx, hx'⟩ := (h.and (hd U)).exists
    obtain ⟨r, hr⟩ := even_hermitianSignature hx'
    exact ⟨r, h.mono fun y hy => by rw [hy, ← hx, hr, two_mul]⟩
  choose s h using hs'
  have hadd : ∀ U V, s (U.add V) = s U + s V := fun U V => by
    obtain ⟨x, h1, h2, h3⟩ := ((h (U.add V)).and ((h U).and (h V))).exists
    rw [hermitianSignature_add, h2, h3] at h1
    omega
  have hmet : ∀ U V, U ≈ V → s U = s V := fun U V huv => by
    have hm : (U.add V.neg).form.IsMetabolic :=
      IsMetabolic.of_isometry huv (AbstractSeifertForm.splitEquiv U.rank V.rank).symm fun x y => by
        simp [AbstractSeifertForm.add, AbstractSeifertForm.neg]
    obtain ⟨x, hx, h1, h2⟩ := ((hd (U.add V.neg)).and ((h U).and (h V))).exists
    have h0 := hermitianSignature_eq_zero hm hx
    rw [hermitianSignature_add, hermitianSignature_neg, h1, h2] at h0
    omega
  refine ⟨AddMonoidHom.mk' (Quotient.lift s hmet) ?_, h⟩
  rintro ⟨U⟩ ⟨V⟩
  exact hadd U V

/-- `σ` is **the Levine–Tristram signature at `exp (i θ)`**: its value at the class of `U` is the
mean of the constant values that the signature of the Levine–Tristram form of `U` has on the two
sides of `exp (i θ)`. -/
def IsSignatureAt (θ : ℝ) (σ : Knot.AlgebraicConcordanceGroup →+ ℤ) : Prop :=
  ∀ U, ∃ s₁ s₂ : ℤ, (∀ᶠ x in 𝓝[>] θ, (formAt U x).hermitianSignature = s₁) ∧
    (∀ᶠ x in 𝓝[<] θ, (formAt U x).hermitianSignature = s₂) ∧ 2 * σ (mk U) = s₁ + s₂

/-- The Levine–Tristram signature at `exp (i θ)` is a homomorphism from the algebraic concordance
group to the integers. -/
theorem existsUnique_isSignatureAt (θ : ℝ) : ∃! σ, IsSignatureAt θ σ := by
  obtain ⟨ρ, hρ⟩ := exists_half (F := 𝓝[>] θ)
    (fun U => (exists_limits U θ).imp fun s₁ h => h.choose_spec.1)
    fun U => (eventually_det_ne_zero U θ).filter_mono (nhdsGT_le_nhdsNE θ)
  obtain ⟨ℓ, hℓ⟩ := exists_half (F := 𝓝[<] θ)
    (fun U => ⟨_, (exists_limits U θ).choose_spec.choose_spec.2⟩)
    fun U => (eventually_det_ne_zero U θ).filter_mono (nhdsLT_le_nhdsNE θ)
  refine ⟨ρ + ℓ, fun U => ⟨_, _, hρ U, hℓ U, by rw [AddMonoidHom.add_apply, mul_add]⟩,
    fun τ hτ => AddMonoidHom.ext ?_⟩
  rintro ⟨U⟩
  obtain ⟨s₁, s₂, h₁, h₂, h⟩ := hτ U
  obtain ⟨x, hx, hx'⟩ := (h₁.and (hρ U)).exists
  obtain ⟨y, hy, hy'⟩ := (h₂.and (hℓ U)).exists
  have h' : 2 * τ (mk U) = 2 * (ρ + ℓ) (mk U) := by
    rw [h, ← hx, ← hy, hx', hy', AddMonoidHom.add_apply, mul_add]
  exact mul_left_cancel₀ two_ne_zero h'

/-- The signature of a form of rank two at `exp (i x)`. -/
theorem hermitianSignature_twist {x : ℝ} {b : ℕ} (hx : 0 < 2 - 2 * Real.cos x)
    (hb : 0 < (2 - 2 * Real.cos x) * b - 1) :
    (levineTristramForm (Circle.exp x : ℂ) (AlgConc.Witness.twist 1 b)).hermitianSignature = 2 := by
  set ω : ℂ := (Circle.exp x : ℂ) with hω
  set u := 2 - 2 * Real.cos x with hu
  have h1 : ω * conj ω = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have h2 : ω + conj ω = 2 - (u : ℂ) := by
    rw [Complex.add_conj, hω, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hu]
    push_cast
    ring
  refine (AlgConc.Witness.hermitianSignature_fin_two (isHermitian_ltForm _ _)).2 ?_ ?_
  · have h : (levineTristramForm ω (AlgConc.Witness.twist 1 b)).det =
        ((u * (u * b - 1) : ℝ) : ℂ) := by
      rw [det_fin_two]
      simp [levineTristramForm, AlgConc.Witness.twist]
      linear_combination (1 - (b : ℂ) * (2 - (ω + conj ω) + (u : ℂ))) * h2 - h1
    rw [h, Complex.ofReal_re]
    exact mul_pos hx hb
  · have h : (levineTristramForm ω (AlgConc.Witness.twist 1 b)).trace =
        ((u * (b + 1) : ℝ) : ℂ) := by
      rw [trace_fin_two]
      simp [levineTristramForm, AlgConc.Witness.twist]
      linear_combination -((b : ℂ) + 1) * h2
    rw [h, Complex.ofReal_re]
    positivity

/-- The Levine–Tristram signature at a point other than `1` takes all even values. -/
theorem exists_eq_two_mul {θ : ℝ} (hθ : Circle.exp θ ≠ 1) {σ : Knot.AlgebraicConcordanceGroup →+ ℤ}
    (hσ : IsSignatureAt θ σ) (k : ℤ) : ∃ g, σ g = 2 * k := by
  have hu : 0 < 2 - 2 * Real.cos θ := by
    have h1 : Real.cos θ ≠ 1 := fun h => hθ (Circle.ext (by
      have h2 : Real.sin θ = 0 := by simpa [h] using Real.sin_sq_add_cos_sq θ
      rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h, h2]
      simp))
    linarith [(Real.cos_le_one θ).lt_of_ne h1]
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / (2 - 2 * Real.cos θ))
  have hb' : 0 < (2 - 2 * Real.cos θ) * b - 1 := by
    rw [div_lt_iff₀ hu] at hb
    linarith
  have key : ∀ᶠ x in 𝓝 θ, (formAt (twistForm 1 b) x).hermitianSignature = 2 := by
    have hc : Continuous fun x : ℝ => 2 - 2 * Real.cos x := by fun_prop
    have hc' : Continuous fun x : ℝ => (2 - 2 * Real.cos x) * b - 1 := by fun_prop
    filter_upwards [(hc.tendsto θ).eventually_const_lt hu,
      (hc'.tendsto θ).eventually_const_lt hb'] with x hx hx'
    exact (congrArg (fun V => (levineTristramForm (Circle.exp x : ℂ) V).hermitianSignature)
      (LinearMap.BilinForm.toMatrix'_toBilin' _)).trans (hermitianSignature_twist hx hx')
  obtain ⟨s₁, s₂, h₁, h₂, h⟩ := hσ (twistForm 1 b)
  obtain ⟨x, hx, hx'⟩ := (h₁.and (key.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨y, hy, hy'⟩ := (h₂.and (key.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨k • mk (twistForm 1 b), ?_⟩
  rw [map_zsmul, smul_eq_mul, show σ (mk (twistForm 1 b)) = 2 by omega, mul_comm]

end Checks.LevineTristramSignature
