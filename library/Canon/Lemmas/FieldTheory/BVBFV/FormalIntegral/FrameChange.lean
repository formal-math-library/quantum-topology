/-
The fibre integral in one frame determines that in every frame.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Berezinian
import Canon.Lemmas.FieldTheory.BVBFV.FormalIntegral.Functional

/-!
# One frame suffices for the fibre integral

The fibre integral over a Lagrangian subspace is defined by its value in every frame.  The value in
one frame gives that in every other one: the cofactor of the weight is carried to the cofactor and
every term of the stationary phase series to the same term, up to the factor of a half-density.

## Main definitions

* `phaseTerm deg q s g l k`: the terms of the stationary phase series.
* `IsFrameValue Q s e F F₀`: `F₀` is the integral of `F` over the lines of `e`.

## Main results

* `IsFrameValue.change`: the value in another frame.
* `isBVPushforward_of_isFrameValue`: one frame for each basis suffices.
* `isHalfDensity_of_isBVPushforward`: the fibre integral is a half-density.
-/

open Module Matrix
open BVBFV

noncomputable section

namespace Supplements.FibreIntegral

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)}
  {m m' : ℕ} {u u' : GradedBasis V₀} {e f : Fin m → Σ g, V g} {e' f' : Fin m' → Σ g, V g}
  {v v' : GradedBasis V}

section Normalisation

variable {Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}

/-- **The Gaussian integral in another frame** changes by the factor of a half-density. -/
theorem gaussianIntegral_change (hb : IsOddSymplectic b)
    (hb₀ : IsOddSymplectic fun g h => (b g h).compl₁₂ (Φ g) (Φ h))
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k)))
    (hQ : ∀ g h x y, Q g h x y = koszulSign ℝ g h * Q h g y x ∧ (Q g h x y ≠ 0 → Even (g + h)))
    (ha : IsAdapted b Φ L u e f v) (ha' : IsAdapted b Φ L u' e' f' v')
    {q : Matrix (Fin m) (Fin m) ℝ} (hq : ∀ r s, q r s = Q (e r).1 (e s).1 (e r).2 (e s).2)
    {q' : Matrix (Fin m') (Fin m') ℝ} (hq' : ∀ r s, q' r s = Q (e' r).1 (e' s).1 (e' r).2 (e' s).2)
    (hdet : q.det ≠ 0) (hdet' : q'.det ≠ 0) :
    gaussianIntegral (fun r => (e' r).1) q' 1 * ((|berezinian v v'| ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      ((|berezinian u u'| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * gaussianIntegral (fun r => (e r).1) q 1 := by
  classical
  have hΦ := hb₀.injective_of_preserves fun _ _ _ _ => rfl
  obtain ⟨-, hfin, hdeg, hsymm, -⟩ := hb
  have hW : ∀ g, ∀ x ∈ L g, x ∈ orthogonal b L g ∧
      x ∈ orthogonal b (fun g => LinearMap.range (Φ g)) g := fun g x hx => by
    rw [← (hL g).2] at hx
    exact Submodule.mem_inf.1 hx
  have hiso : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h, b g h x y = 0 := fun g h x hx y hy =>
    mem_orthogonal_iff.1 (hW g x hx).1 h y hy
  have horth : ∀ g, ∀ x ∈ L g, ∀ h z, b g h x (Φ h z) = 0 := fun g x hx h z =>
    mem_orthogonal_iff.1 (hW g x hx).2 h _ ⟨z, rfl⟩
  obtain rfl : q = Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2 := Matrix.ext hq
  obtain rfl : q' = Matrix.of fun r s => Q (e' r).1 (e' s).1 (e' r).2 (e' s).2 := Matrix.ext hq'
  set q : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2
  set q' : Matrix (Fin m') (Fin m') ℝ :=
    Matrix.of fun r s => Q (e' r).1 (e' s).1 (e' r).2 (e' s).2
  have h1 : gaussianIntegral (fun r => (e r).1) q 1 =
      gaussianNormalisation (fun r => (e r).1) q 1 :=
    gaussianIntegral_eq_of_det_ne_zero one_pos (fun r s => (hQ _ _ _ _).2)
      (fun r s => (hQ _ _ _ _).1) hdet
  have h2 : gaussianIntegral (fun r => (e' r).1) q' 1 =
      gaussianNormalisation (fun r => (e' r).1) q' 1 :=
    gaussianIntegral_eq_of_det_ne_zero one_pos (fun r s => (hQ _ _ _ _).2)
      (fun r s => (hQ _ _ _ _).1) hdet'
  rw [h1, h2]
  obtain ⟨σ, hσ⟩ := ha.exists_degree_equiv ha' hdeg
  have hee : ∀ r, ((e' ∘ σ.symm) r).1 = (e r).1 := fun r => by
    rw [← σ.apply_symm_apply r]
    simpa using (hσ (σ.symm r)).symm
  have ha₁ := ha'.reindex σ.symm
  set P : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun t r =>
    b ((e' ∘ σ.symm) r).1 (f t).1 ((e' ∘ σ.symm) r).2 (f t).2
  have hP : ∀ t r, P t r ≠ 0 → (e t).1 = (e r).1 := fun t r hne =>
    (ha.degree_change hdeg hne).trans (hee r)
  have hdetP : P.det ≠ 0 := left_ne_zero_of_mul (b := Matrix.det _) (by
    rw [← Matrix.det_mul, ha.change_mul_change ha₁, Matrix.det_one]; exact one_ne_zero)
  have hN' : gaussianNormalisation (fun r => (e' r).1) q' 1 =
      gaussianNormalisation (fun r => (e r).1) (Pᵀ * q * P) 1 := by
    rw [← gaussianNormalisation_reindex σ.symm,
      show (fun r => (e' r).1) ∘ σ.symm = fun r => (e r).1 from funext hee,
      show q'.submatrix σ.symm σ.symm = Pᵀ * q * P from ha.pairing_change ha₁]
  rw [ha.abs_berezinian hdeg hsymm hiso horth ha₁ hfin hΦ hee, hN',
    ← gaussianNormalisation_congr (fun r => (e r).1) (q := q) (P := P)
      (fun r s => (hQ _ _ _ _).1) hP hdetP 1]
  push_cast
  ring

end Normalisation

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- The restriction of a formal function to a fibre, by components and by a linear map. -/
theorem comap_fibreMap (e : Fin m → Σ g, V g)
    {F : List ((GradedSpace.ofDegrees V).prod B).Point → K} (hF : F ∈ formalFunctions _ K) :
    (fibreMap Φ e).comap F = comap (fibreInclusion Φ e) F := by
  rw [← GradedMap.comap_linear _ hF]
  refine congrArg (GradedLinearMap.comap · F) (congrArg GradedLinearMap.mk (funext fun i => ?_))
  rcases i with (g | i) | r <;> exact (add_zero _).symm

/-- A substitution passes a constant factor of the coefficients. -/
theorem comap_smul_const {W W' : GradedSpace.{0}} (M : GradedMap W' W 0) (F : List W.Point → ℂ)
    (z : K) : comap M (fun l => F l • z) = fun l => comap M F l • z :=
  funext fun l => by
    simp only [comap]
    rw [List.sum_smul, List.map_map]
    rfl

/-- A complex formal function times a constant. -/
theorem smul_const_mem {W : GradedSpace.{0}} {f : List W.Point → ℂ} (hf : f ∈ formalFunctions W ℂ)
    (z : K) : (fun l => f l • z) ∈ formalFunctions W K :=
  ⟨fun pre post i v v' => by simp only [hf.1, add_smul],
    fun pre post i c v => by simp only [hf.2.1, smul_assoc],
    fun pre post x y => by
      dsimp only
      rw [hf.2.2, koszulSign, ← smul_smul, Int.cast_smul_eq_zsmul, zsmul_eq_mul, koszulSign]⟩

/-- The quadratic exponent is even. -/
theorem twist_lineQuadratic_smul {deg : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}
    {W : GradedSpace.{0}} (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s)) (z : K) (c : ℤ) :
    twist c (fun l => lineQuadratic deg q Complex.I W l • z) =
      fun l => lineQuadratic deg q Complex.I W l • z := by
  funext l
  have h := congrFun (twist_lineQuadratic (W := W) hpar Complex.I c) l
  simp only [twist, koszulSign] at h ⊢
  conv_rhs => rw [← h, ← smul_smul, Int.cast_smul_eq_zsmul, zsmul_eq_mul]

/-- **The Gaussian weight in new coordinates.** -/
theorem comap_lineChange_exponential {W : GradedSpace.{0}} {deg : Fin m → ℤ} {deg' : Fin m' → ℤ}
    {A : Matrix (Fin m) (Fin m') ℝ} {q : Matrix (Fin m) (Fin m) ℝ} {q' : Matrix (Fin m') (Fin m') ℝ}
    (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s)) (hA : ∀ t r, A t r ≠ 0 → deg t = deg' r)
    (hq : Aᵀ * q * A = q') (z : K) :
    comap (lineChange W deg deg' A)
        (exponential (fun l => lineQuadratic deg q Complex.I W l • z) (zero_smul ℂ _)) =
      exponential (fun l => lineQuadratic deg' q' Complex.I W l • z) (zero_smul ℂ _) := by
  refine (congrArg (comap _) (exponential_eq_exp _)).trans
    (((comap_exp _ (twist_lineQuadratic_smul hpar z)).trans (congrArg exp ?_)).trans
      (exponential_eq_exp _).symm)
  rw [comap_smul_const, comap_lineChange_lineQuadratic hA, hq]

/-- The terms of the stationary phase series of a function `g` of parameters and lines beside the
weight `exp (i Q / s²)` with the matrix `q`: the Gaussian integral times the coefficients of the
expectation value. -/
def phaseTerm {W : GradedSpace.{0}} (deg : Fin m → ℤ) (q : GL (Fin m) ℝ) (s : K)
    (g : List (W.prod (lineSpace deg)).Point → K) (l : List W.Point) (k : ℕ) : K :=
  gaussianIntegral deg q 1 • (s ^ (2 * k + ∑ r, ((deg r).negOnePow : ℤ)) *
    (expectationValue deg q W g l).coeff k)

variable [TopologicalSpace K] {Q : ∀ g h, V g → V h → ℝ} {s : K}

/-- The function `F₀` is the **integral** over the lines of the vectors `e` of a function `F` of
parameters and the lines, for the quadratic exponent `Q`: the cofactor of the weight in `F` has a
stationary phase series with the sum `F₀`. -/
def IsFrameValue (Q : ∀ g h, V g → V h → ℝ) (s : K) (e : Fin m → Σ g, V g)
    (F : List (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point → K)
    (F₀ : List ((GradedSpace.ofDegrees V₀).prod B).Point → K) : Prop :=
  ∃ q : GL (Fin m) ℝ, (∀ r t, q r t = Q (e r).1 (e t).1 (e r).2 (e t).2) ∧
    ∃ g ∈ formalFunctions (((GradedSpace.ofDegrees V₀).prod B).prod
        (lineSpace fun r => (e r).1)) K,
      F = mul (exponential (fun l =>
        lineQuadratic (fun r => (e r).1) q Complex.I _ l • (s ^ 2)⁻¹) (zero_smul ℂ _)) g ∧
      ∀ l, HasSum (phaseTerm (fun r => (e r).1) q s g l) (F₀ l)

/-- **The integral in another frame.** -/
theorem IsFrameValue.change [IsTopologicalRing K] (hb : IsOddSymplectic b)
    (hb₀ : IsOddSymplectic fun g h => (b g h).compl₁₂ (Φ g) (Φ h))
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k))) (hQ : IsEvenForm Q)
    {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → K}
    (hΨ : IsHalfDensity Ψ) (hΨv : ∀ v, Ψ v ∈ formalFunctions _ K)
    (ha : IsFibreFrame b Φ L u e f v) (ha' : IsFibreFrame b Φ L u' e' f' v')
    {F₀ : List ((GradedSpace.ofDegrees V₀).prod B).Point → K}
    (h : IsFrameValue Q s e ((fibreMap Φ e).comap (Ψ v)) F₀) :
    IsFrameValue Q s e' ((fibreMap Φ e').comap (Ψ v')) (|berezinian u u'| ^ (1 / 2 : ℝ) • F₀) := by
  classical
  rw [isFibreFrame_iff_isAdapted] at ha ha'
  obtain ⟨Q, hQ', hQ⟩ := hQ
  obtain rfl := funext fun g => funext fun k => funext fun x => funext fun y => hQ' g k x y
  obtain ⟨q, hq, g, hg, hgeq, hsum⟩ := h
  have hdeg := hb.2.2.1
  set p : Matrix (Fin m) (Fin m) ℝ := q.val
  have hdet : p.det ≠ 0 := q.det_ne_zero
  set A : Matrix (Fin m) (Fin m') ℝ := Matrix.of fun t r => b (e' r).1 (f t).1 (e' r).2 (f t).2
  set A' : Matrix (Fin m') (Fin m) ℝ := Matrix.of fun r s => b (e s).1 (f' r).1 (e s).2 (f' r).2
  have hA : ∀ t r, A t r ≠ 0 → (e t).1 = (e' r).1 := fun t r hne => ha.degree_change hdeg hne
  have hAA' : A * A' = 1 := ha.change_mul_change ha'
  have hA'A : A' * A = 1 := ha'.change_mul_change ha
  set p' : Matrix (Fin m') (Fin m') ℝ :=
    Matrix.of fun r s => Q (e' r).1 (e' s).1 (e' r).2 (e' s).2
  have hp : p = Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2 := Matrix.ext hq
  have hp' : p' = Aᵀ * p * A := hp ▸ ha.pairing_change ha'
  have hr : p' * (A' * p⁻¹ * A'ᵀ) = 1 := by
    rw [hp', show Aᵀ * p * A * (A' * p⁻¹ * A'ᵀ) = Aᵀ * (p * (A * A') * p⁻¹) * A'ᵀ by
      simp only [Matrix.mul_assoc], hAA', Matrix.mul_one,
      Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.mul_one, ← Matrix.transpose_mul, hA'A,
      Matrix.transpose_one]
  have hinv : A * p'⁻¹ * Aᵀ = p⁻¹ := by
    rw [Matrix.inv_eq_right_inv hr, show A * (A' * p⁻¹ * A'ᵀ) * Aᵀ = A * A' * p⁻¹ * (A'ᵀ * Aᵀ) by
      simp only [Matrix.mul_assoc], hAA', ← Matrix.transpose_mul, hAA', Matrix.transpose_one,
      Matrix.mul_one, Matrix.one_mul]
  have hdet' : p'.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse hr
  have hpar : ∀ r s, p r s ≠ 0 → Even ((e r).1 + (e s).1) :=
    fun r s hrs => (hQ _ _ _ _).2 (hq r s ▸ hrs)
  set c : ℝ := |berezinian v v'| ^ (1 / 2 : ℝ)
  have hN := gaussianIntegral_change hb hb₀ hL hQ ha ha' (q := p) hq (q' := p') (fun _ _ => rfl)
    hdet hdet'
  set q' : GL (Fin m') ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet'
  have hsmul {W : GradedSpace.{0}} (F : List W.Point → K) : c • F = algebraMap ℝ K c • F :=
    funext fun l => Algebra.smul_def c (F l)
  refine ⟨q', fun _ _ => rfl, c • comap (lineChange _ (fun r => (e r).1) (fun r => (e' r).1) A) g,
    hsmul (comap _ g) ▸ Submodule.smul_mem _ _ (comap_mem _ hg), ?_, fun l => ?_⟩
  · rw [comap_fibreMap e' (hΨv v'), hΨ v v', hsmul, hsmul, comap_smul, mul_smul',
      ← comap_lineChange_fibreInclusion ha ha' hdeg (hΨv v), ← comap_fibreMap e (hΨv v), hgeq,
      comap_mul]
    exact congrArg (fun F => _ • mul F _) (comap_lineChange_exponential hpar hA hp'.symm _)
  · have hsum' : ∑ r, ((e' r).1.negOnePow : ℤ) = ∑ r, ((e r).1.negOnePow : ℤ) :=
      let ⟨σ, hσ⟩ := ha.exists_degree_equiv ha' hdeg
      Fintype.sum_equiv σ _ _ fun r => by rw [hσ r]
    have hterm (k : ℕ) : (expectationValue (fun r => (e' r).1) q' _
        (c • comap (lineChange _ (fun r => (e r).1) (fun r => (e' r).1) A) g) l).coeff k =
          algebraMap ℝ K c * (expectationValue (fun r => (e r).1) q _ g l).coeff k := by
      rw [expectationValue, expectationValue, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        show (q' : Matrix (Fin m') (Fin m') ℝ) = p' from rfl,
        wickContraction_iterate_comap hA hinv c hg k, Pi.smul_apply, Algebra.smul_def c,
        comap_lineChange_map_param, mul_smul_comm]
    rw [show (|berezinian u u'| ^ (1 / 2 : ℝ) • F₀) l =
      algebraMap ℝ K (|berezinian u u'| ^ (1 / 2 : ℝ)) * F₀ l from Algebra.smul_def _ _]
    refine ((hsum l).mul_left _).congr_fun fun k => ?_
    have key {a c d a' x y : K} (h : a * c = d * a') : a * (x * (c * y)) = d * (a' * (x * y)) := by
      linear_combination (x * y) * h
    rw [phaseTerm, phaseTerm, hterm, hsum', Algebra.smul_def, Algebra.smul_def]
    exact key ((map_mul _ _ _).symm.trans ((congrArg (algebraMap ℂ K) hN).trans (map_mul _ _ _)))

variable [IsTopologicalDivisionRing K] [T2Space K]

/-- **One frame for each basis suffices**: a function that is in one frame over every basis of `V₀`
the integral over the lines is the fibre integral. -/
theorem isBVPushforward_of_isFrameValue (hs : s ≠ 0) (hb : IsOddSymplectic b)
    (hb₀ : IsOddSymplectic fun g h => (b g h).compl₁₂ (Φ g) (Φ h))
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k))) (hQ : IsEvenForm Q)
    {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → K}
    {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → K}
    (hΨ : IsHalfDensity Ψ) (hΨv : ∀ v, Ψ v ∈ formalFunctions _ K)
    (h : ∀ u, ∃ (m : ℕ) (e f : Fin m → Σ g, V g) (v : GradedBasis V),
      IsFibreFrame b Φ L u e f v ∧ IsFrameValue Q s e ((fibreMap Φ e).comap (Ψ v)) (Ψ₀ u)) :
    IsBVPushforward b Φ L Q s Ψ Ψ₀ := by
  refine ⟨hs, hb, hb₀, hL, hQ, hΨ, hΨv, fun u => ?_, fun u m' e' f' v' hf' => ?_⟩
  · obtain ⟨m, e, f, v, hf, -⟩ := h u
    exact ⟨m, e, f, v, hf⟩
  · obtain ⟨m, e, f, v, hf, hv⟩ := h u
    have h1 := hv.change hb hb₀ hL hQ hΨ hΨv hf hf'
    rwa [berezinian_self hb₀.2.1, abs_one, Real.one_rpow, one_smul] at h1

/-- **The fibre integral is a half-density.** -/
theorem isHalfDensity_of_isBVPushforward
    {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → K}
    {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → K}
    (h : IsBVPushforward b Φ L Q s Ψ Ψ₀) : IsHalfDensity Ψ₀ := fun u u' => by
  obtain ⟨hs, hb, hb₀, hL, hQ, hΨ, hΨv, hframe, hval⟩ := id h
  obtain ⟨m, e, f, v, hf⟩ := hframe u
  have h1 : IsBVPushforward b Φ L Q s Ψ fun u' => |berezinian u u'| ^ (1 / 2 : ℝ) • Ψ₀ u :=
    isBVPushforward_of_isFrameValue hs hb hb₀ hL hQ hΨ hΨv fun u' =>
      let ⟨m', e', f', v', hf'⟩ := hframe u'
      ⟨m', e', f', v', hf', IsFrameValue.change hb hb₀ hL hQ hΨ hΨv hf hf' (hval u m e f v hf)⟩
  exact congrFun (h.unique h1) u'

end Supplements.FibreIntegral
