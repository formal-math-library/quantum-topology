/-
The sign of a normal zero, with equations that are means.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Flip
import Canon.Lemmas.FloerAnalysis.SquareStrip.CoherentSigns
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlanePaths
import Canon.Lemmas.FloerAnalysis.SquareStrip.ZeroWeights

/-!
# The sign of a normal zero

The normal form of the Cauchy-Riemann operator on the strip has two more solutions after the
insertion of a normal zero.  Two equations detect them, the real and the imaginary part of the value
at the zero.  For square integrable paths these equations are inner products with a fixed path.  We
show that they have the sign one.

## Main definition

* `FloerAnalysis.Orientation.complexClock`: the inner products with a path and with `i` times it.

## Main result

* `FloerAnalysis.Orientation.IsRealisedSign.eq_one`: **the sign is one.**
-/

open scoped ContDiff Topology BoundedContinuousFunction RealInnerProductSpace ComplexConjugate
open Set Filter MeasureTheory HeegaardFloer Metric SingularInstanton
open FurtherProofs.InstantonKnot
open StableMappingClass.Moduli (wirtingerBar wirtinger_mul differentiableAt_of_wirtingerBar_eq_zero)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis.Orientation.Realisation

/-- Operators which only differ in last components are invertible together, if the components are
maps of each other on the solutions without right-hand side. -/
private theorem isInvertible_of_snd {G F W : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S S' : G →L[ℝ] F × W} (hS : S.IsInvertible) (h1 : ∀ x, (S' x).1 = (S x).1) {C : W →L[ℝ] W}
    (hC : C.IsInvertible) (h2 : ∀ x y, S x = (0, y) → (S' x).2 = C y) : S'.IsInvertible := by
  obtain ⟨S, rfl⟩ := hS
  obtain ⟨C, rfl⟩ := hC
  refine ⟨S.trans (.skewProd (.refl ℝ F) C
    (.snd ℝ F W ∘L S' ∘L S.symm.toContinuousLinearMap ∘L .inl ℝ F W)),
    ContinuousLinearMap.ext fun x => Prod.ext (h1 x).symm ?_⟩
  have h3 : x = S.symm ((S x).1, 0) + S.symm (0, (S x).2) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact (S.symm_apply_apply x).symm
  have h4 : (S' x).2 = (S' (S.symm ((S x).1, 0))).2 + (S' (S.symm (0, (S x).2))).2 := by
    conv_lhs => rw [h3, map_add]
    rfl
  rw [h4, h2 _ _ (S.apply_symm_apply _), add_comm]
  rfl

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T} {b : Border U T}
  {R : Realisation U0 T0 Q0 W E} {L : W →L[ℝ] E}
  {S S' : W × (Fin b.m → ℝ) →L[ℝ] E × (Fin b.n → ℝ)}

/-- Other operators which read the same border. -/
private theorem Reads.of_snd (h : R.Reads L b S) (hD : R.Realises D L) (h' : R.HasVectors L b.ψ S')
    {C : (Fin b.n → ℝ) →L[ℝ] Fin b.n → ℝ} (hC : 0 < C.det)
    (hS' : ∀ (u : U0) (p : Fin b.m → ℝ), D u + ∑ j, p j • b.ψ j = 0 →
      b.Q u + b.M.mulVec p = C (S' (R.emb u, p)).2) : R.Reads L b S' := by
  obtain ⟨A, hA, hAQ⟩ := h.exists_lastMap
  let A' := A.toContinuousLinearEquivOfDetNeZero hA.ne'
  let C' := C.toContinuousLinearEquivOfDetNeZero hC.ne'
  refine ⟨h', isInvertible_of_snd h.isInvertible (fun x => ?_)
    (C := (A'.trans C'.symm).toContinuousLinearMap) ⟨_, rfl⟩ fun x y hx => ?_, C, hC,
      fun u p y hu => ?_⟩
  · exact (h'.fst_eq x.1 x.2).trans (h.fst_eq x.1 x.2).symm
  · obtain ⟨u, hu, hu'⟩ := h.exists_good hD (x := x.1) (p := x.2) (f := 0)
      ((congrArg Prod.fst hx).trans (map_zero _).symm)
    have h1 := hAQ u x.2 y (by rw [hu]; exact hx)
    rw [hS' u x.2 hu', hu] at h1
    exact (C'.symm_apply_eq.2 h1.symm).symm
  · have h1 := (h'.fst_eq_iff hD u p 0).1 ((congrArg Prod.fst hu).trans (map_zero _).symm)
    rw [hS' u p h1, hu]

end FloerAnalysis.Orientation.Realisation

namespace FloerAnalysis.Orientation

variable {d : ℕ} [NeZero d] {a : Fin d → ℝ}

/-- The rate of the normal zero near it. -/
private theorem zeroRate_half {q : ℝ × ℝ} (h : |q.2| < 1) :
    zeroRate (1 / 2, 0) q = -(2 * Real.pi * Complex.I) * rise q.2 := by
  simp only [zeroRate, sub_zero, angleExp_half, deriv_rise_of_abs_lt h]
  simp

/-- Solutions are holomorphic near the zero, up to a factor. -/
private theorem differentiableAt_growthFactor_mul {u : sectionSubmodule d}
    (hu : modelOperator (normalPotential a a (1 / 2, 0)) u = 0) {z : ℂ}
    (hz : z ∈ ball (1 / 2 : ℂ) (1 / 4)) : DifferentiableAt ℂ
      (fun z => growthFactor (a 0) z * (u : ℝ × ℝ → Fin d → ℂ) (z.re, z.im) 0) z := by
  have hre : |z.re - 1 / 2| < 1 / 4 := by
    have h1 := (Complex.abs_re_le_norm (z - 1 / 2)).trans_lt (mem_ball_iff_norm.1 hz)
    simpa using h1
  have him : |z.im| < 1 / 4 := by
    have h1 := (Complex.abs_im_le_norm (z - 1 / 2)).trans_lt (mem_ball_iff_norm.1 hz)
    simpa using h1
  obtain ⟨h1, h2⟩ := abs_lt.1 hre
  have hp : (z.re, z.im) ∈ strip := ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have hn : strip ∈ 𝓝 (z.re, z.im) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem
  set L := fderivWithin ℝ (u : ℝ × ℝ → Fin d → ℂ) strip (z.re, z.im)
  have hL : HasFDerivAt (u : ℝ × ℝ → Fin d → ℂ) L (z.re, z.im) :=
    ((u.2.1.2.1.differentiableOn (by simp) _ hp).hasFDerivWithinAt).hasFDerivAt hn
  have hf : HasFDerivAt (fun z : ℂ => (u : ℝ × ℝ → Fin d → ℂ) (z.re, z.im) 0)
      (ContinuousLinearMap.proj 0 ∘L L ∘L Complex.equivRealProdCLM) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) 0).hasFDerivAt.comp z
      (hL.comp z Complex.equivRealProdCLM.hasFDerivAt)
  have hE : DifferentiableAt ℝ (growthFactor (a 0)) z :=
    (contDiff_growthFactor (a 0)).differentiable (by simp) z
  refine differentiableAt_of_wirtingerBar_eq_zero (hE.mul hf.differentiableAt) ?_
  have h3 := congrFun (congrFun hu (z.re, z.im)) 0
  rw [modelOperator, fieldOperator_apply _ _ _ hp] at h3
  have h4 : normalPotential a a (1 / 2, 0) (z.re, z.im) ((u : ℝ × ℝ → Fin d → ℂ) (z.re, z.im)) 0 =
      Complex.I * (a 0 + 2 * Real.pi * rise z.im) * (u : ℝ × ℝ → Fin d → ℂ) (z.re, z.im) 0 := by
    rw [normalPotential, zeroRate_half (by linarith), stdPotential]
    simp [firstEntry_apply, diagI, CR.diagTerm_apply]
    ring
  have h5 : L (1, 0) 0 + Complex.I * L (0, 1) 0 +
      Complex.I * (a 0 + 2 * Real.pi * rise z.im) * (u : ℝ × ℝ → Fin d → ℂ) (z.re, z.im) 0 = 0 := by
    rw [← h4]
    exact h3
  have h6 : (ContinuousLinearMap.proj 0 ∘L L ∘L Complex.equivRealProdCLM : ℂ →L[ℝ] ℂ) 1 =
      L (1, 0) 0 := rfl
  have h7 : (ContinuousLinearMap.proj 0 ∘L L ∘L Complex.equivRealProdCLM : ℂ →L[ℝ] ℂ) Complex.I =
      L (0, 1) 0 := rfl
  rw [(wirtinger_mul hE hf.differentiableAt).2, wirtingerBar_growthFactor _ (by linarith),
    wirtingerBar, hf.fderiv, h6, h7]
  linear_combination (growthFactor (a 0) z / 2) * h5

/-- Inner products with vectors along the first coordinate. -/
theorem inner_smul_single (c : ℂ) (y : EuclideanSpace ℂ (Fin d)) :
    ⟪c • EuclideanSpace.single (0 : Fin d) (1 : ℂ), y⟫ = (conj c * y 0).re := by
  rw [PiLp.inner_apply, Finset.sum_eq_single 0 (fun k _ hk => by simp [hk]) (by simp)]
  simp [Complex.inner, mul_comm]

/-- Two real equations, which together are complex linear. -/
def complexClock {α β : ℝ} (p : SquarePaths (IntervalFunctions d α β)) :
    SquarePaths (IntervalFunctions d α β) →L[ℝ] Fin 2 → ℝ :=
  .pi ![innerSL ℝ p, innerSL ℝ (Complex.I • p)]

/-- **The equations at the zero**, on solutions. -/
private theorem complexClock_sectionPath {u : sectionSubmodule d}
    (hu : modelOperator (normalPotential a a (1 / 2, 0)) u = 0)
    {p : SquarePaths (IntervalFunctions d 0 1)} (hp : IsPlanePath (zeroVector d (a 0)) p) :
    complexClock p (sectionPath d u) = -(2 * Real.pi) •
      ![((u : ℝ × ℝ → Fin d → ℂ) (1 / 2, 0) 0).re, ((u : ℝ × ℝ → Fin d → ℂ) (1 / 2, 0) 0).im] := by
  set F : ℂ → ℂ := fun z => growthFactor (a 0) z * (u : ℝ × ℝ → Fin d → ℂ) (z.re, z.im) 0
  have hF (z : ℂ) (hz : z ∈ ball (1 / 2 : ℂ) (1 / 4)) : DifferentiableAt ℂ F z :=
    differentiableAt_growthFactor_mul hu hz
  set f : ℂ → EuclideanSpace ℂ (Fin d) := fun z =>
    hermitian d ((u : ℝ × ℝ → Fin d → ℂ) (z.re, z.im))
  have hf : IsPlanePath f (sectionPath d u) := by
    filter_upwards [coeFn_stripPath (Submodule.inclusion sectionSubmodule_le u)] with t ht
    exact (ht ▸ coeFn_stripSlice (Submodule.inclusion sectionSubmodule_le u) t :)
  have hfm : AEStronglyMeasurable f := by
    have h1 : MeasurableSet {z : ℂ | z.re ∈ Icc (0 : ℝ) 1} :=
      Complex.measurable_re measurableSet_Icc
    have h2 : {z : ℂ | z.re ∈ Icc (0 : ℝ) 1}.indicator f = f := indicator_eq_self.2 fun z hz =>
      not_not.1 fun h => hz (by
        change hermitian d ((u : ℝ × ℝ → Fin d → ℂ) (z.re, z.im)) = 0
        rw [u.2.1.1 (z.re, z.im) fun h' => h h'.1, map_zero])
    rw [← h2, aestronglyMeasurable_indicator_iff h1]
    exact ((hermitian d).continuous.comp_continuousOn (u.2.1.2.1.continuousOn.comp
      (Complex.continuous_re.prodMk Complex.continuous_im).continuousOn
      fun z hz => ⟨hz, mem_univ _⟩)).aestronglyMeasurable h1
  have key (c : ℂ) {q : SquarePaths (IntervalFunctions d 0 1)}
      (hq : IsPlanePath (fun z => c • zeroVector d (a 0) z) q) :
      ⟪q, sectionPath d u⟫ =
        (conj c * -(2 * Real.pi * (u : ℝ × ℝ → Fin d → ℂ) (1 / 2, 0) 0)).re := by
    rw [hq.inner_eq hf ((continuous_zeroVector _).const_smul c).aestronglyMeasurable hfm,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · have h1 (z : ℂ) : ⟪c • zeroVector d (a 0) z, f z⟫ =
          Complex.reCLM (conj c * (zeroWeight z * F z)) := by
        have h2 : conj (growthFactor (a 0) z) = growthFactor (a 0) z := Complex.conj_ofReal _
        rw [zeroVector, smul_smul, inner_smul_single, map_mul, map_mul, Complex.conj_conj, h2,
          hermitian_apply, Complex.reCLM_apply]
        simp only [F, mul_assoc]
      have h2 : F (1 / 2) = 2 * (u : ℝ × ℝ → Fin d → ℂ) (1 / 2, 0) 0 := by
        have e1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
        have e2 : (1 / 2 : ℂ).im = 0 := by norm_num
        simp only [F, growthFactor, e1, e2, mul_zero, Real.exp_zero]
        norm_num
      simp only [h1]
      rw [Complex.reCLM.integral_comp_comm ((integrable_zeroWeight_mul hF).const_mul _),
        integral_const_mul, integral_zeroWeight_mul hF, h2, Complex.reCLM_apply]
      ring_nf
    · intro z hz
      have h1 : z ∉ closedBall (1 / 2 : ℂ) (1 / 8) := fun h => hz (by
        have h2 := (Complex.abs_re_le_norm (z - 1 / 2)).trans (mem_closedBall_iff_norm.1 h)
        have h3 : |z.re - 1 / 2| ≤ 1 / 8 := by simpa using h2
        obtain ⟨h4, h5⟩ := abs_le.1 h3
        exact ⟨by linarith, by linarith⟩)
      rw [zeroVector, zeroWeight_eq_zero h1, map_zero, zero_mul, zero_smul, smul_zero,
        inner_zero_left]
  have h1 := key 1 (q := p) (by simpa only [one_smul] using hp)
  have h2 := key Complex.I (q := Complex.I • p) (by
    filter_upwards [hp, Lp.coeFn_smul Complex.I p] with t e1 e2
    rw [e2, Pi.smul_apply]
    filter_upwards [e1, Lp.coeFn_smul Complex.I (p t)] with s e3 e4
    rw [e4, Pi.smul_apply, e3])
  ext i
  fin_cases i
  · refine h1.trans ?_
    simp
  · refine h2.trans ?_
    simp

/-- The border of the normal insertion at the zero. -/
private def zeroBorder (d : ℕ) [NeZero d] : StripBorder d :=
  StripRep.sphereSumBorder (noBorder d) (normalField d (1 / 2, 0)) (fun _ => Fin.elim0)
    (fun _ : Fin 1 => (1 / 2, 0)) fun _ => .proj 0

private theorem zeroBorder_Q (u : ℝ × ℝ → Fin d → ℂ) : (zeroBorder d).Q u =
    ![(u (1 / 2, 0) 0).re, (u (1 / 2, 0) 0).im] := by
  funext i
  change Fin 2 at i
  fin_cases i
  · rfl
  · rfl

variable {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
  StripBorder d → ℤ}

omit [NeZero d] in
theorem stdPotential_self (a : Fin d → ℝ) : stdPotential a a = fun _ => diagI a :=
  funext fun q => by
    rw [stdPotential]
    module

private theorem isInsertion_half (a : Fin d → ℝ) :
    IsInsertion a a (fun _ => diagI a) (normalPotential a a (1 / 2, 0))
      (normalField d (1 / 2, 0)) (fun _ : Fin 1 => (1 / 2, 0)) fun _ => .proj 0 := by
  rw [← stdPotential_self a]
  exact isInsertion_normal a a ⟨by norm_num, by norm_num⟩

/-- **The official sign** of the normal insertion into a constant potential. -/
private theorem sign_zeroBorder (h : IsSignSystem sgn) (hn : FarFloer.Signs.IsNormalised sgn)
    (ha : IsGeneric a) : IsModelFraming (zeroBorder d) (normalPotential a a (1 / 2, 0)) ∧
      sgn a (shiftEnd 1 a) (normalPotential a a (1 / 2, 0)) (zeroBorder d) = 1 := by
  have h1 : IsLift (normalField d (1 / 2, 0)) (noBorder d) fun _ => Fin.elim0 :=
    ⟨fun i => i.elim0, fun _ _ => funext fun i => i.elim0⟩
  have h2 := isModelFraming_noBorder ha
  refine ⟨(isInsertion_half a).isFraming_of_isLift ha ha h2 h1, ?_⟩
  have h3 := hn a a ha ha 1 _ _ _ _ _ (isInsertion_half a) _ _ h2 h1
  rw [FarFloer.Signs.sign_noBorder_eq_one h ha, one_mul] at h3
  exact_mod_cast h3

/-- **The equations at the zero** have the sign one. -/
theorem IsRealisedSign.eq_one (h : IsSignSystem sgn) (hn : FarFloer.Signs.IsNormalised sgn)
    (ha : IsGeneric a) {τ : BorderFunction (SquarePaths (IntervalFunctions d 0 1))
      (SquarePaths (IntervalFunctions d 0 1))}
    (hτ : IsRealisedSign a (shiftEnd 1 a) (sgn a (shiftEnd 1 a)) τ)
    {B : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hB : ∀ t, IsSliceTerm (fun s => normalPotential a a (1 / 2, 0) (s, t)) (B t))
    {p : SquarePaths (IntervalFunctions d 0 1)} (hp : IsPlanePath (zeroVector d (a 0)) p) :
    (clockOperator (stripGreen d) B (complexClock p)).IsInvertible ∧
      τ (clockOperator (stripGreen d) B (complexClock p) ∘L .fst ℝ _ (Fin 0 → ℝ)) = 1 := by
  obtain ⟨h1, h2⟩ := sign_zeroBorder h hn ha
  have hS := (isInsertion_half a).potential'
  have hb : IsGeneric (shiftEnd 1 a) := isGeneric_shiftEnd _ ha
  have hD := realises_greenOperator ha hb hS hB
  obtain ⟨T, hT, -⟩ := hD.exists_reads (isFredholm_index_greenOperator ha hb hS hB).1 h1 ⊥
  have h3 : (squareRealisation d).Reads (greenOperator (stripGreen d) B) (zeroBorder d)
      (clockOperator (stripGreen d) B (complexClock p) ∘L .fst ℝ _ (Fin 0 → ℝ)) := by
    refine hT.of_snd hD ⟨fun j => j.elim0, fun x q => ?_⟩ (C := -(2 * Real.pi)⁻¹ • .id ℝ _) ?_
      fun u q hu => ?_
    · exact (add_zero (greenOperator (stripGreen d) B x)).symm
    · change 0 < LinearMap.det ((-(2 * Real.pi)⁻¹ : ℝ) • (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] _))
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
      rw [Module.finrank_fin_fun]
      exact even_two.pow_pos (neg_ne_zero.2 (by positivity))
    · have h4 : modelOperator (normalPotential a a (1 / 2, 0)) u = 0 := (add_zero _).symm.trans hu
      have h5 : (zeroBorder d).Q u = -(2 * Real.pi)⁻¹ • complexClock p (sectionPath d u) := by
        rw [complexClock_sectionPath h4 hp, zeroBorder_Q, smul_smul, neg_mul_neg,
          inv_mul_cancel₀ (by positivity), one_smul]
      rw [← timeGreen_squareEmb] at h5
      exact (congrArg _ (Matrix.mulVec_empty (zeroBorder d).M q)).trans ((add_zero _).trans h5)
  have h4 : (clockOperator (stripGreen d) B (complexClock p)).IsInvertible :=
    h3.isInvertible.comp (f := (ContinuousLinearEquiv.prodUnique ℝ _
      (Fin 0 → ℝ)).symm.toContinuousLinearMap) ⟨_, rfl⟩
  refine ⟨h4, ?_⟩
  exact (hτ hS hB h1 ⟨_, h3, rfl⟩).symm.trans h2

end FloerAnalysis.Orientation
