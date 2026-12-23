/-
The kernel of a diagonal Cauchy-Riemann operator on the strip.
-/
import Canon.Lemmas.FloerAnalysis.CR.ModelModes
import Canon.Lemmas.FloerAnalysis.CR.LineDerivative
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The kernel of a diagonal operator

With real boundary values and coefficients `i κ_k(t)` equal to `i a_k` near `-∞` and `i b_k` near
`+∞`, a section is in the kernel exactly when it is a combination of the finitely many
`exp (-∫ (πn + κ_k)) exp (iπns)` with `πn + a_k < 0 < πn + b_k`.

## Main result

* `FloerAnalysis.finrank_ker_diagonal`.
-/

open Set MeasureTheory Filter HeegaardFloer Module
open scoped ENNReal ContDiff ComplexConjugate Real Topology

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For non integral ends, the integers between `a / π` and `b / π` are the `m` with
`π (-m) + a < 0 < π (-m) + b`. -/
lemma mem_Ioc_floor_iff {a b : ℝ} (hb : ∀ n : ℤ, π * n + b ≠ 0) (m : ℤ) :
    m ∈ Finset.Ioc ⌊a / π⌋ ⌊b / π⌋ ↔
      π * (-m : ℤ) + a < 0 ∧ 0 < π * (-m : ℤ) + b := by
  rw [Finset.mem_Ioc, Int.floor_lt, Int.le_floor, div_lt_iff₀ Real.pi_pos,
    le_div_iff₀ Real.pi_pos]
  have h := hb (-m)
  push_cast at h ⊢
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, lt_of_le_of_ne (by linarith) (Ne.symm h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- The coefficient of a scaled mode. -/
lemma modeCoeff_const_mul_stripMode (r : ℝ) (m n : ℤ) :
    modeCoeff n (fun s => (r : ℂ) * stripMode m s) = if m = n then r else 0 := by
  have h := modeCoeff_stripMode m n
  simp only [modeCoeff] at h ⊢
  simp only [mul_assoc, Complex.re_ofReal_mul, intervalIntegral.integral_const_mul, h]
  split <;> simp

/-- The coefficient is additive on maps continuous on the interval. -/
lemma modeCoeff_add {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (n : ℤ) : modeCoeff n (fun s => f s + g s) = modeCoeff n f + modeCoeff n g := by
  simp only [modeCoeff, add_mul, Complex.add_re]
  refine intervalIntegral.integral_add ?_ ?_ <;>
  · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (Complex.continuous_re.comp_continuousOn ?_)
    first
      | exact hf.mul (by fun_prop)
      | exact hg.mul (by fun_prop)

/-- The coefficient commutes with real scalars. -/
lemma modeCoeff_smul (r : ℝ) (f : ℝ → ℂ) (n : ℤ) :
    modeCoeff n (fun s => r • f s) = r * modeCoeff n f := by
  simp only [modeCoeff, Complex.real_smul, mul_assoc, Complex.re_ofReal_mul]
  rw [intervalIntegral.integral_const_mul]

variable {R : Submodule ℝ (Fin d → ℂ)} {κ : Fin d → ℝ → ℝ} {a b : Fin d → ℝ} {T : ℝ}
  {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {D : stripBoundarySpace (fun _ => R) (fun _ => R) p →L[ℝ]
    Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))}

/-- On an element of the kernel every coefficient is a multiple of the exponential solution. -/
theorem coeff_eq_of_mem_ker (hκ : ∀ k, ContDiff ℝ ∞ (κ k))
    (hA : ∀ x v k, A x v k = Complex.I * (κ k x.2 : ℂ) * v k)
    (hD : IsCauchyRiemannOperator A D) (hR : ∀ v, v ∈ R ↔ ∀ k, (v k).im = 0)
    {ξ : stripBoundarySpace (fun _ => R) (fun _ => R) p} (hξ : D ξ = 0)
    {u : ℝ × ℝ → Fin d → ℂ} (hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (he : (fun x => ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) x).1)
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] u)
    (hedge : ∀ t, u (0, t) ∈ R ∧ u (1, t) ∈ R) (k : Fin d) (n : ℤ) (t : ℝ) :
    modeCoeff n (fun s => u (s, t) k) =
      modeCoeff n (fun s => u (s, 0) k) * modeExp (modeRate (κ k) n) t := by
  set r := modeRate (κ k) n
  have hr : ContDiff ℝ ∞ r := contDiff_const.add (hκ k)
  set W : ℝ → ℝ := modeExp fun x => -r x
  have hW : ContDiff ℝ ∞ W := contDiff_modeExp hr.neg
  set c : ℝ → ℝ := fun t => modeCoeff n fun s => u (s, t) k
  have hc : Continuous c := continuous_modeCoeff_slice hu k n
  have key : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, deriv ψ x * (W x * c x) = 0 := fun ψ hψ hψ' => by
    have e := integral_mode_diagonal (fun k => (hκ k).continuous) hA hD hR ξ hu he hedge k n
      (φ := fun x => ψ x * W x) (hψ.mul hW) hψ'.mul_right
    have hz : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
        ψ x.2 * W x.2 * ((-Complex.I * D ξ x k) * conj (stripMode n x.1)).re = 0 := by
      rw [hξ]
      filter_upwards [Lp.coeFn_zero (Fin d → ℂ) p
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))] with x hx
      simp only [hx, Pi.zero_apply, mul_zero, zero_mul, Complex.zero_re]
    rw [integral_congr_ae hz, integral_zero] at e
    rw [← neg_eq_zero, ← integral_neg]
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans e.symm
    have hd : deriv (fun y => ψ y * W y) x = deriv ψ x * W x + ψ x * (r x * W x) := by
      have h1 := (hψ.differentiable (by simp) x).hasDerivAt.mul
        (hasDerivAt_modeExp hr.neg.continuous x)
      refine h1.deriv.trans ?_
      simp only [W, neg_neg]
    simp only [hd]
    ring
  have h := eq_const_of_integral_deriv_eq_zero (hW.continuous.mul hc) key t 0
  simp only [W, Pi.mul_apply, modeExp_zero, one_mul, modeExp_neg] at h
  rw [show modeCoeff n (fun s => u (s, t) k) = c t from rfl,
    show modeCoeff n (fun s => u (s, 0) k) = c 0 from rfl, ← h]
  field_simp [(modeExp_pos r t).ne']

/-- A bounded map has bounded coefficients. -/
lemma abs_modeCoeff_le {f : ℝ → ℂ} {M : ℝ} (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ M) (n : ℤ) :
    |modeCoeff n f| ≤ M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M)
    (f := fun s => (f s * conj (stripMode n s)).re) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      refine (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans ?_)
      rw [norm_mul, Complex.norm_conj, norm_stripMode, mul_one]
      exact hM s (Ioc_subset_Icc_self hs)
  simpa [modeCoeff] using h

/-- A section whose representative vanishes on the strip is zero. -/
theorem section_eq_zero (ξ : stripBoundarySpace (fun _ => R) (fun _ => R) p)
    (h : (fun x => ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) x).1)
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] 0) : ξ = 0 := by
  set J : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
  set O : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  have hO : interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) = O := by
    rw [interior_prod_eq, interior_Icc, interior_univ]
  have hOm : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have heq : volume.restrict O = volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    refine Measure.restrict_congr_set ?_
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc EventuallyEq.rfl
  have hd : ∀ (v : ℝ × ℝ) (g : ℝ × ℝ → Fin d → ℂ),
      MemLp g p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) →
      HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) v (fun x => (J x).1) g →
      g =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] 0 := fun v g hg hw => by
    rw [← heq] at hg ⊢
    have hloc : LocallyIntegrableOn g O volume := fun x hx => by
      obtain ⟨U, hU, hi⟩ := hg.locallyIntegrable Fact.out x
      refine ⟨O ∩ U, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hU), ?_⟩
      have hi' : Integrable g ((volume.restrict O).restrict U) := hi
      rw [Measure.restrict_restrict' hOm.measurableSet, inter_comm] at hi'
      exact hi'
    have h0 := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hOm hloc fun w hw1 hw2 hw3 => by
      obtain ⟨-, -, he⟩ := hw w hw1 hw2 (hO.symm ▸ hw3)
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h' =>
          hx (prod_mono Ioo_subset_Icc_self Subset.rfl (hw3 h')), zero_smul]] at he
      rw [he, integral_congr_ae (g := fun _ => (0 : Fin d → ℂ)) (h.mono fun x hx => by
        simp only [J] at hx ⊢; simp [hx]), integral_zero, neg_zero]
    exact (ae_restrict_iff' hOm.measurableSet).2 h0
  have hP := Lp.memLp J
  obtain ⟨h1, h2⟩ := ξ.2.1
  let Q := ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))
  have e1 := hd _ (fun x => (J x).2.1)
    (((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp Q).comp_memLp' hP) h1
  have e2 := hd _ (fun x => (J x).2.2)
    (((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp Q).comp_memLp' hP) h2
  have hJ0 : J = 0 := by
    refine Lp.ext ?_
    filter_upwards [h, e1, e2, Lp.coeFn_zero ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))] with x hx hx1 hx2 h0
    rw [h0]
    exact Prod.ext hx (Prod.ext hx1 hx2)
  exact Subtype.ext hJ0

/-- The index set of the kernel. -/
abbrev KernelModes (a b : Fin d → ℝ) : Type :=
  (k : Fin d) × {m : ℤ // m ∈ Finset.Ioc ⌊a k / π⌋ ⌊b k / π⌋}

/-- The dimension of the kernel of a diagonal operator. -/
theorem finrank_ker_diagonal (hκ : ∀ k, ContDiff ℝ ∞ (κ k))
    (hend : ∀ k, HasEndValues (κ k) (a k) (b k) T) (ha : ∀ k (n : ℤ), π * n + a k ≠ 0)
    (hb : ∀ k (n : ℤ), π * n + b k ≠ 0)
    (hA : ∀ x v k, A x v k = Complex.I * (κ k x.2 : ℂ) * v k)
    (hD : IsCauchyRiemannOperator A D) (hR : ∀ v, v ∈ R ↔ ∀ k, (v k).im = 0)
    (hbd : ∀ (ξ : stripBoundarySpace (fun _ => R) (fun _ => R) p) (u : ℝ × ℝ → Fin d → ℂ),
      ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) →
      (fun x => ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
          (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) x).1)
        =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] u →
      ∃ M, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖u x‖ ≤ M) :
    FiniteDimensional ℝ D.ker ∧
      finrank ℝ D.ker = ∑ k, (⌊b k / π⌋ - ⌊a k / π⌋).toNat := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  have hsub : ∀ s ∈ Icc (0 : ℝ) 1, ((s, (0 : ℝ)) : ℝ × ℝ) ∈ S := fun s hs => ⟨hs, mem_univ _⟩
  have huniq : ∀ {u v : ℝ × ℝ → Fin d → ℂ}, ContinuousOn u S → ContinuousOn v S →
      u =ᵐ[volume.restrict S] v → EqOn u v S := fun hu hv h =>
    Measure.eqOn_of_ae_eq h hu hv (by
      rw [interior_prod_eq, interior_Icc, interior_univ, closure_prod_eq,
        closure_Ioo zero_ne_one, closure_univ])
  choose rep hrc hre hrb using fun ξ : stripBoundarySpace (fun _ => R) (fun _ => R) p => ξ.2.2
  let L : D.ker →ₗ[ℝ] (KernelModes a b → ℝ) :=
    { toFun := fun ξ i => modeCoeff (-i.2.1) fun s => rep ξ (s, 0) i.1
      map_add' := fun ξ η => by
        funext i
        have he : EqOn (rep (ξ + η : D.ker)) (rep ξ + rep η) S := by
          refine huniq (hrc _) ((hrc _).add (hrc _)) ?_
          filter_upwards [hre (ξ + η : D.ker), hre ξ, hre η, Lp.coeFn_add
            ((ξ : stripBoundarySpace (fun _ => R) (fun _ => R) p) :
              Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict S))
            ((η : stripBoundarySpace (fun _ => R) (fun _ => R) p) :
              Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict S))]
            with x e₁ e₂ e₃ e₄
          rw [← e₁, Pi.add_apply, ← e₂, ← e₃]
          exact congrArg Prod.fst e₄
        simp only [Pi.add_apply]
        rw [← modeCoeff_add (continuousOn_slice (hrc _) _ _) (continuousOn_slice (hrc _) _ _)]
        exact modeCoeff_congr (fun s hs => congrFun (he (hsub s hs)) i.1) _
      map_smul' := fun c ξ => by
        funext i
        have he : EqOn (rep (c • ξ : D.ker)) (c • rep ξ) S := by
          refine huniq (hrc _) ((hrc _).const_smul c) ?_
          filter_upwards [hre (c • ξ : D.ker), hre ξ, Lp.coeFn_smul c
            ((ξ : stripBoundarySpace (fun _ => R) (fun _ => R) p) :
              Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict S))] with x e₁ e₂ e₃
          rw [← e₁, Pi.smul_apply, ← e₂]
          exact congrArg Prod.fst e₃
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← modeCoeff_smul]
        exact modeCoeff_congr (fun s hs => congrFun (he (hsub s hs)) i.1) _ }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    refine Subtype.ext (section_eq_zero _ ((hre ξ).trans ?_))
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with x hx
    funext k
    refine eqOn_zero_of_modeCoeff_eq_zero (continuousOn_slice (hrc _) k x.2) (fun n => ?_) hx.1
    rw [coeff_eq_of_mem_ker hκ hA hD hR (LinearMap.mem_ker.1 ξ.2) (hrc _) (hre _) (hrb _) k n]
    suffices h : modeCoeff n (fun s => rep ξ (s, 0) k) = 0 by rw [h, zero_mul]
    by_cases hn : -n ∈ Finset.Ioc ⌊a k / π⌋ ⌊b k / π⌋
    · have := congrFun hξ ⟨k, ⟨-n, hn⟩⟩
      simpa [L] using this
    · obtain ⟨M, hM⟩ := hbd _ _ (hrc ξ) (hre ξ)
      refine eq_zero_of_bounded ((hend k).modeRate n) (ha k n) (hb k n) (fun h => hn ?_) (C := M)
        fun t => ?_
      · rw [mem_Ioc_floor_iff (hb k), neg_neg]; exact h
      · rw [← coeff_eq_of_mem_ker hκ hA hD hR (LinearMap.mem_ker.1 ξ.2) (hrc _) (hre _) (hrb _)
          k n t]
        exact abs_modeCoeff_le (fun s hs =>
          (norm_le_pi_norm _ k).trans (hM (s, t) ⟨hs, mem_univ _⟩)) n
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℝ (KernelModes a b)).span_eq,
      Submodule.span_le]
    rintro _ ⟨⟨k, m, hm⟩, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_Ioc_floor_iff (hb k) m).1 hm
    obtain ⟨δ, hδ, C, hC⟩ := exists_decay_modeExp ((hend k).modeRate (-m)) h1 h2
    have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
    obtain ⟨ξ, hξ, hDξ⟩ := exists_blockSection (p := p) (fun k => (hκ k).continuous) hA hD hR k (-m)
      (c := modeExp (modeRate (κ k) (-m))) (g := fun _ => 0) continuous_const
      (fun t => (hasDerivAt_modeExp ((hend k).modeRate (-m)).continuous t).congr_deriv (by ring))
      (hend k).exists_abs_le hδ (C := C) hC (fun t => by simp [mul_nonneg hC0 (Real.exp_pos _).le])
    have hker : D ξ = 0 := by
      refine Lp.ext ?_
      filter_upwards [hDξ, Lp.coeFn_zero (Fin d → ℂ) p (volume.restrict S)] with x h₁ h₂
      rw [h₁, h₂]
      simp [modeBlock]
    refine ⟨⟨ξ, hker⟩, funext fun ⟨k', m', hm'⟩ => ?_⟩
    have he : EqOn (rep ξ) (modeSection k (-m) (modeExp (modeRate (κ k) (-m)))) S :=
      huniq (hrc ξ) (((continuous_single k).comp ((Complex.continuous_ofReal.comp
        ((continuous_modeExp ((hend k).modeRate (-m)).continuous).comp continuous_snd)).mul
          (by fun_prop))).continuousOn) ((hre ξ).symm.trans hξ)
    change modeCoeff (-m') (fun s => rep ξ (s, 0) k') = _
    rw [modeCoeff_congr (g := fun s => modeSection k (-m) (modeExp (modeRate (κ k) (-m))) (s, 0) k')
      (fun s hs => by simp [he (hsub s hs)]), Pi.basisFun_apply]
    rcases eq_or_ne k' k with rfl | hk
    · simp only [modeSection, Pi.single_eq_same, modeCoeff_const_mul_stripMode, modeExp_zero,
        neg_inj, Pi.single_apply, Sigma.mk.injEq, heq_eq_eq, true_and, Subtype.mk.injEq]
      simp [eq_comm]
    · simp [modeSection, hk, modeCoeff]
  let e := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  refine ⟨e.symm.finiteDimensional, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Fintype.card_coe, Int.card_Ioc]

end FloerAnalysis
