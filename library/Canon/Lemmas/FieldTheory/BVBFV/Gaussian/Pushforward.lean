/-
The fibre BV integral does not depend on the adapted bases.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.LineChange
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Normalisation
import Canon.Lemmas.FieldTheory.BVBFV.SymplecticComplex

/-!
# Independence of the fibre BV integral from its bases

Two sets of data for the fibre integral of a half-density differ by a change `A` of the
coordinates on the Lagrangian.  The cofactor of the quadratic weight is carried to the cofactor,
Wick's rule to Wick's rule, and the change of the normalisation cancels that of the half-density.
So the integral is unique and is a half-density.

## Main results

* `BVBFV.IsPushforward.eq_smul`
* `BVBFV.IsPushforward.isHalfDensity`, `BVBFV.IsPushforward.unique`
-/

open Module Matrix

noncomputable section

namespace BVBFV

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
  {L : ∀ g, Submodule ℝ (V g)} {m m' : ℕ}

/-- The exponential of an even functional is not a divisor of zero. -/
theorem eq_of_exp_mul_eq {W : GradedSpace.{0}} {R : Type*} [CommRing R] [Algebra ℝ R]
    {h g g' : List W.Point → R} (hh : ∀ b, twist b h = h)
    (heq : mul (exp h) g = mul (exp h) g') : g = g' := by
  have hneg : ∀ b, twist b (-h) = -h := fun b => by
    rw [← neg_one_smul R h, twist_smul, hh]
  have h0 : exp (-h + h) = one := by
    rw [neg_add_cancel]
    refine (eq_exp (fun b => by funext l; simp [twist]) (E := one) (by simp [one])
      fun x l => ?_).symm
    have e : insertion x (0 : List W.Point → R) = 0 := rfl
    rw [e, zero_mul']
    simp [one]
  have := congrArg (mul (exp (-h))) heq
  rwa [← mul_assoc', ← mul_assoc', ← exp_add hneg hh, h0, one_mul', one_mul'] at this

/-- Renumbering an adapted family. -/
theorem IsAdapted.reindex {u : GradedBasis V₀} {e f : Fin m → Σ g, V g} {v : GradedBasis V}
    (h : IsAdapted b Φ L u e f v) (σ : Fin m' ≃ Fin m) :
    IsAdapted b Φ L u (e ∘ σ) (f ∘ σ) v where
  mem r := h.mem (σ r)
  span_eq k := by
    refine Eq.trans (congrArg _ ?_) (h.span_eq k)
    ext x
    exact ⟨fun ⟨r, hr⟩ => ⟨σ r, hr⟩, fun ⟨r, hr⟩ => ⟨σ.symm r, by simpa using hr⟩⟩
  orth r := h.orth (σ r)
  dual r s := (h.dual (σ r) (σ s)).trans (by simp)
  range_iff k x := by
    rw [h.range_iff]
    refine or_congr_right (or_congr ?_ ?_) <;>
      exact ⟨fun ⟨r, hr⟩ => ⟨σ.symm r, by simpa using hr⟩, fun ⟨r, hr⟩ => ⟨σ r, hr⟩⟩

variable {Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {u u' : GradedBasis V₀}
  {e f : Fin m → Σ g, V g} {e' f' : Fin m' → Σ g, V g} {v v' : GradedBasis V}

/-- **A bilinear form on two adapted families.** -/
theorem IsAdapted.pairing_change (h : IsAdapted b Φ L u e f v)
    (h' : IsAdapted b Φ L u' e' f' v') :
    (Matrix.of fun r s => Q (e' r).1 (e' s).1 (e' r).2 (e' s).2) =
      (Matrix.of fun t r => b (e' r).1 (f t).1 (e' r).2 (f t).2)ᵀ *
        (Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) *
        (Matrix.of fun t r => b (e' r).1 (f t).1 (e' r).2 (f t).2) := by
  ext r s
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have e1 := h.linear_expansion (fun k => (Q k (e' s).1).flip (e' s).2) (h'.mem r)
  simp only [LinearMap.flip_apply] at e1
  rw [e1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h.linear_expansion (fun k => Q (e t).1 k (e t).2) (h'.mem s),
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t' _ => by rw [smul_eq_mul]; ring

variable {Q : ∀ g h, V g → V h → ℝ} {ħ : ℝ}
  {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
  {Ψ₀ Ψ₀' : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ}

/-- **Two fibre integrals at two bases** differ by the factor of a half-density. -/
theorem IsPushforward.eq_smul (h : IsPushforward b Φ L Q ħ Ψ Ψ₀)
    (h' : IsPushforward b Φ L Q ħ Ψ Ψ₀') (u u' : GradedBasis V₀) :
    Ψ₀' u' = |berezinian u u'| ^ (1 / 2 : ℝ) • Ψ₀ u := by
  classical
  obtain ⟨hb, hb₀, hL, ⟨Q, hQ', hQ⟩, hΨ, hΨv, h⟩ := h
  obtain ⟨-, -, -, -, -, -, h'⟩ := h'
  obtain rfl := funext fun g => funext fun k => funext fun x => funext fun y => hQ' g k x y
  have hΦ := hb₀.injective_of_preserves fun _ _ _ _ => rfl
  obtain ⟨m, e, f, v, g, h1, h2, h3, h4, h5, hdet, hgmem, hgeq, -, hval⟩ := h u
  obtain ⟨m', e', f', v', g', h1', h2', h3', h4', h5', -, -, hgeq', -, hval'⟩ := h' u'
  have ha : IsAdapted b Φ L u e f v := ⟨h1, h2, h3, h4, h5⟩
  have ha' : IsAdapted b Φ L u' e' f' v' := ⟨h1', h2', h3', h4', h5'⟩
  obtain ⟨-, hfin, hdeg, hsymm, -⟩ := hb
  have hW : ∀ g, ∀ x ∈ L g, x ∈ orthogonal b L g ∧
      x ∈ orthogonal b (fun g => LinearMap.range (Φ g)) g := fun g x hx => by
    rw [← (hL g).2] at hx
    exact Submodule.mem_inf.1 hx
  have hiso : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h, b g h x y = 0 := fun g h x hx y hy =>
    mem_orthogonal_iff.1 (hW g x hx).1 h y hy
  have horth : ∀ g, ∀ x ∈ L g, ∀ h z, b g h x (Φ h z) = 0 := fun g x hx h z =>
    mem_orthogonal_iff.1 (hW g x hx).2 h _ ⟨z, rfl⟩
  set q : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2
  set q' : Matrix (Fin m') (Fin m') ℝ :=
    Matrix.of fun r s => Q (e' r).1 (e' s).1 (e' r).2 (e' s).2
  set A : Matrix (Fin m) (Fin m') ℝ := Matrix.of fun t r => b (e' r).1 (f t).1 (e' r).2 (f t).2
  set A' : Matrix (Fin m') (Fin m) ℝ := Matrix.of fun r s => b (e s).1 (f' r).1 (e s).2 (f' r).2
  have hA : ∀ t r, A t r ≠ 0 → (e t).1 = (e' r).1 := fun t r hne => ha.degree_change hdeg hne
  have hAA' : A * A' = 1 := ha.change_mul_change ha'
  have hA'A : A' * A = 1 := ha'.change_mul_change ha
  replace hdet : q.det ≠ 0 := hdet
  have hq' : q' = Aᵀ * q * A := ha.pairing_change ha'
  have hinv : A * q'⁻¹ * Aᵀ = q⁻¹ := by
    have hr : q' * (A' * q⁻¹ * A'ᵀ) = 1 := by
      rw [hq', show Aᵀ * q * A * (A' * q⁻¹ * A'ᵀ) = Aᵀ * (q * (A * A') * q⁻¹) * A'ᵀ by
        simp only [Matrix.mul_assoc], hAA', Matrix.mul_one,
        Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.mul_one, ← Matrix.transpose_mul, hA'A,
        Matrix.transpose_one]
    rw [Matrix.inv_eq_right_inv hr, show A * (A' * q⁻¹ * A'ᵀ) * Aᵀ = A * A' * q⁻¹ * (A'ᵀ * Aᵀ) by
      simp only [Matrix.mul_assoc], hAA', ← Matrix.transpose_mul, hAA', Matrix.transpose_one,
      Matrix.mul_one, Matrix.one_mul]
  have hpar : ∀ {k : ℕ} (p : Fin k → Σ g, V g) r s,
      Q (p r).1 (p s).1 (p r).2 (p s).2 ≠ 0 → Even ((p r).1 + (p s).1) :=
    fun p r s => (hQ _ _ _ _).2
  set c : ℝ := |berezinian v v'| ^ (1 / 2 : ℝ) with hc
  -- the cofactor of the second data
  have hg' : g' = (c : ℂ) • comap
      (lineChange _ (fun r => (e r).1) (fun r => (e' r).1) A) g := by
    refine eq_of_exp_mul_eq (twist_lineQuadratic (hpar e') (Complex.I / ħ)) ?_
    rw [mul_smul']
    refine hgeq'.symm.trans ?_
    have hv : Ψ v' = (c : ℂ) • Ψ v := by
      rw [hΨ v v', ← hc]
      funext l
      simp [Complex.real_smul]
    rw [hv, comap_smul, ← comap_lineChange_fibreInclusion ha ha' hdeg (hΨv v)]
    refine congrArg _ ((congrArg (comap _) hgeq).trans ((comap_mul _ _ _).trans ?_))
    refine congrArg (mul · _) ?_
    rw [comap_exp _ (twist_lineQuadratic (hpar e) (Complex.I / ħ))]
    exact congrArg exp ((comap_lineChange_lineQuadratic hA _).trans
      (congrArg (lineQuadratic _ · _ _) hq'.symm))
  -- Wick's rule
  have hE : gaussianExpectation (fun r => (e' r).1) q' ħ _ g' =
      (c : ℂ) • gaussianExpectation (fun r => (e r).1) q ħ _ g := by
    rw [hg', gaussianExpectation_smul]
    refine congrArg _ (funext fun l => tsum_congr fun k => congrArg (HMul.hMul _) ?_)
    have := contraction_iterate_comap hA hinv 1 hgmem k
    rw [one_smul, one_smul] at this
    rw [this]
    exact comap_lineChange_map_param _ l
  -- the normalisation
  obtain ⟨σ, hσ⟩ := ha.exists_degree_equiv ha' hdeg
  have hee : ∀ r, ((e' ∘ σ.symm) r).1 = (e r).1 := fun r => by
    rw [← σ.apply_symm_apply r]
    simpa using (hσ (σ.symm r)).symm
  have ha₁ := ha'.reindex σ.symm
  set P : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun t r =>
    b ((e' ∘ σ.symm) r).1 (f t).1 ((e' ∘ σ.symm) r).2 (f t).2
  have hN : gaussianNormalisation (fun r => (e' r).1) q' ħ * c =
      ((|berezinian u u'| ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        gaussianNormalisation (fun r => (e r).1) q ħ := by
    have hP : ∀ t r, P t r ≠ 0 → (e t).1 = (e r).1 := fun t r hne =>
      (ha.degree_change hdeg hne).trans (hee r)
    have hdetP : P.det ≠ 0 := left_ne_zero_of_mul (b := Matrix.det _) (by
      rw [← Matrix.det_mul, ha.change_mul_change ha₁, Matrix.det_one]; exact one_ne_zero)
    have hN' : gaussianNormalisation (fun r => (e' r).1) q' ħ =
        gaussianNormalisation (fun r => (e r).1) (Pᵀ * q * P) ħ := by
      rw [← gaussianNormalisation_reindex σ.symm,
        show (fun r => (e' r).1) ∘ σ.symm = fun r => (e r).1 from funext hee,
        show q'.submatrix σ.symm σ.symm = Pᵀ * q * P from ha.pairing_change ha₁]
    rw [hc, ha.abs_berezinian hdeg hsymm hiso horth ha₁ hfin hΦ hee, hN',
      ← gaussianNormalisation_congr (fun r => (e r).1) (q := q) (P := P)
        (fun r s => (hQ _ _ _ _).1) hP hdetP ħ]
    push_cast
    ring
  rw [hval, hval']
  show gaussianNormalisation (fun r => (e' r).1) q' ħ •
      gaussianExpectation (fun r => (e' r).1) q' ħ _ g' = _
  rw [hE, smul_smul, hN]
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  exact mul_assoc _ _ _

/-- **The fibre integral of a half-density is a half-density.** -/
theorem IsPushforward.isHalfDensity (h : IsPushforward b Φ L Q ħ Ψ Ψ₀) : IsHalfDensity Ψ₀ :=
  fun u u' => h.eq_smul h u u'

/-- **The fibre integral is unique.** -/
theorem IsPushforward.unique (h : IsPushforward b Φ L Q ħ Ψ Ψ₀)
    (h' : IsPushforward b Φ L Q ħ Ψ Ψ₀') : Ψ₀' = Ψ₀ := by
  funext u
  exact (h.eq_smul h' u u).trans (h.isHalfDensity u u).symm

end BVBFV
