/-
Normal forms of Cauchy-Riemann operators between square integrable paths.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Ratio
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripPaths
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripTerms
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadBorders

/-!
# Normal forms between square integrable paths

The normal form of a Cauchy-Riemann operator on the strip is the derivative in the time plus a path
of operators on the interval.  So it is realised by an operator `1 + b R` on the square integrable
paths, where `R` is the inverse of the operator with the constant potential `i π / 2`.

## Main definitions

* `FloerAnalysis.Orientation.squareRealisation`: sections and right-hand sides as paths.
* `FloerAnalysis.Orientation.IsSliceTerm A β`: the term `β` of a potential on the interval.

## Main results

* `FloerAnalysis.Orientation.exists_isSliceTerm`: bounded potentials have terms.
* `FloerAnalysis.Orientation.greenOperator_squareEmb`: **the operators of the potentials.**
-/

open scoped ContDiff BoundedContinuousFunction
open Set Filter MeasureTheory HeegaardFloer
open FurtherProofs.InstantonKnot (SquarePaths timeGreen greenOperator)

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- Multiplication of decaying functions by a field with bounded derivatives. -/
def targetMul {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : HasBoundedDeriv A strip) :
    targetSubmodule d →ₗ[ℝ] targetSubmodule d where
  toFun f := ⟨fun p => A p ((f : ℝ × ℝ → Fin d → ℂ) p), clm_apply_mem_stripTargets hA f.2⟩
  map_add' _ _ := Subtype.ext (funext fun p => map_add (A p) _ _)
  map_smul' c _ := Subtype.ext (funext fun p => map_smul (A p) c _)

/-- Constant fields have bounded derivatives. -/
theorem hasBoundedDeriv_const (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    HasBoundedDeriv (fun _ => A) strip :=
  hasBoundedDeriv_of_uniform (.of_const (c := fun _ : Unit => A) (C := ‖A‖) fun _ => le_rfl)

/-- The path of `-i f`. -/
def squareTarget (d : ℕ) : targetSubmodule d →ₗ[ℝ] SquarePaths (IntervalFunctions d 0 1) :=
  stripPath ∘ₗ targetMul (hasBoundedDeriv_const (-Gauge.mulI d))

/-- The constant potential `i π / 2`. -/
def squarePotential (d : ℕ) : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  fun _ => diagI fun _ => intervalMass 0 1

theorem squarePotential_apply (p : ℝ × ℝ) (v : Fin d → ℂ) :
    squarePotential d p v = ((intervalMass 0 1 : ℝ) : ℂ) • Complex.I • v :=
  funext fun k => by simp [squarePotential, diagI, mul_assoc]

theorem isGeneric_intervalMass : IsGeneric fun _ : Fin d => intervalMass 0 1 := fun _ n h => by
  have h1 : Real.pi * (1 - 2 * n) = 0 := by
    rw [intervalMass] at h
    linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact Real.pi_ne_zero h2
  · have h3 : (1 : ℤ) - 2 * n = 0 := by exact_mod_cast h2
    omega

theorem sectionSubmodule_le : sectionSubmodule d ≤ targetSubmodule d := fun _ h => h.1

/-- The paths of sections. -/
def sectionPath (d : ℕ) : sectionSubmodule d →ₗ[ℝ] SquarePaths (IntervalFunctions d 0 1) :=
  stripPath ∘ₗ Submodule.inclusion sectionSubmodule_le

/-- The sections as the values of the operator with the constant potential. -/
def squareEmb (d : ℕ) : sectionSubmodule d →ₗ[ℝ] SquarePaths (IntervalFunctions d 0 1) :=
  squareTarget d ∘ₗ ((stripModel d).realises _ _ (squarePotential d) isGeneric_intervalMass
    isGeneric_intervalMass (isPotential_diagI _)).toLinearMap

/-- The inverse of the operator on the interval, on the slices of a section. -/
private theorem intervalInverse_stripSlice (u : sectionSubmodule d) {w : targetSubmodule d}
    (hw : ∀ p ∈ strip, (w : ℝ × ℝ → Fin d → ℂ) p = ((intervalMass 0 1 : ℝ) : ℂ) •
      (u : ℝ × ℝ → Fin d → ℂ) p - Complex.I • (partialField (1, 0)
        (Submodule.inclusion sectionSubmodule_le u) : ℝ × ℝ → Fin d → ℂ) p) (t : ℝ) :
    intervalInverse 0 1 (stripSlice w t) =
      stripSlice (Submodule.inclusion sectionSubmodule_le u) t := by
  set f := Submodule.inclusion sectionSubmodule_le u
  have hc (g : targetSubmodule d) : ContinuousOn
      (fun s => hermitian d ((g : ℝ × ℝ → Fin d → ℂ) (s, t))) (Icc 0 1) :=
    (hermitian d).continuous.comp_continuousOn (g.2.2.1.continuousOn.comp (by fun_prop)
      fun s hs => ⟨hs, mem_univ t⟩)
  have hr {v : Fin d → ℂ} (hv : v ∈ realVectors d) :
      conjVector d (hermitian d v) = hermitian d v := by
    ext k
    rw [conjVector_apply, hermitian_apply]
    exact Complex.conj_eq_iff_im.2 (hv k)
  have h1 := intervalInverse_eq (α := 0) (β := 1) zero_lt_one subset_rfl (hc f)
    (hc (partialField (1, 0) f)) (fun s hs => ((hermitian d).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_space f hs t))) (hr (u.2.2 t).1) (hr (u.2.2 t).2) (f := stripSlice w t) ?_
  · refine Lp.ext (h1.trans ?_)
    filter_upwards [coeFn_stripSlice f t, ae_restrict_mem measurableSet_Icc] with s h2 hs
    rw [indicator_of_mem hs, h2]
  · filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 (coeFn_stripSlice w t)] with s h2 hs
    rw [h2 hs, hw (s, t) ⟨hs, mem_univ t⟩]
    rfl

/-- **The Green operator** gives the section back. -/
theorem timeGreen_squareEmb (u : sectionSubmodule d) :
    timeGreen (intervalInverse 0 1) (squareEmb d u) = sectionPath d u := by
  set f := Submodule.inclusion sectionSubmodule_le u with hf
  let w : targetSubmodule d := intervalMass 0 1 • f -
    targetMul (hasBoundedDeriv_const (Gauge.mulI d)) (partialField (1, 0) f)
  have h1 : squareEmb d u = stripPath (partialField (0, 1) f) + stripPath w := by
    rw [← map_add]
    refine congrArg stripPath (Subtype.ext (funext fun p => ?_))
    by_cases hp : p ∈ strip
    · change -(Complex.I • modelOperator (squarePotential d) u p) =
        (partialField (0, 1) f : ℝ × ℝ → Fin d → ℂ) p + (intervalMass 0 1 •
          (u : ℝ × ℝ → Fin d → ℂ) p - Complex.I • (partialField (1, 0) f : ℝ × ℝ → Fin d → ℂ) p)
      have h1 : modelOperator (squarePotential d) u p =
          (partialField (1, 0) f : ℝ × ℝ → Fin d → ℂ) p + Complex.I •
            (partialField (0, 1) f : ℝ × ℝ → Fin d → ℂ) p + intervalMass 0 1 • Complex.I •
              (u : ℝ × ℝ → Fin d → ℂ) p := by
        rw [partialField_apply _ _ hp, partialField_apply _ _ hp, ← Complex.coe_smul,
          ← squarePotential_apply p]
        exact fieldOperator_apply _ _ _ hp
      rw [h1, smul_add, smul_add, smul_comm Complex.I (intervalMass 0 1), smul_smul Complex.I,
        smul_smul Complex.I, Complex.I_mul_I]
      module
    · have h1 (x : targetSubmodule d) : (x : ℝ × ℝ → Fin d → ℂ) p = 0 := x.2.1 p hp
      exact (h1 _).trans (h1 _).symm
  have h2 := (isTimeDeriv_stripPath f).timeGreen_eq (G := intervalInverse 0 1)
    (isSymmetric_intervalInverse zero_lt_one subset_rfl) (y := stripPath w) (Lp.ext ?_)
  · rw [h1, h2]
    rfl
  · filter_upwards [(intervalInverse 0 1).coeFn_compLpL (stripPath w), coeFn_stripPath f,
      coeFn_stripPath w] with t h3 h4 h5
    rw [h3, h4, h5]
    exact intervalInverse_stripSlice u (fun p hp => rfl) t

/-- The operator `β` on the interval is the term of the potential `A`: multiplication by
`-i (A - i π / 2)`. -/
def IsSliceTerm (A : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (β : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1) : Prop :=
  ∀ {f : IntervalFunctions d 0 1} {g : ℝ → Fin d → ℂ},
    f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun s => hermitian d (g s)) →
      β f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun s =>
        hermitian d (-(Complex.I • (A s (g s) - squarePotential d (s, 0) (g s))))

variable {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {b : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}

/-- Terms of near potentials are near. -/
theorem IsSliceTerm.norm_sub_le {A A' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {β β' : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1} (h : IsSliceTerm A β)
    (h' : IsSliceTerm A' β') {ε : ℝ} (hε : 0 ≤ ε) (hA : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s - A' s‖ ≤ ε) :
    ‖β - β'‖ ≤ ‖(hermitian d : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d))‖ *
      (ε * ‖((hermitian d).symm : EuclideanSpace ℂ (Fin d) →L[ℝ] (Fin d → ℂ))‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f =>
    Lp.norm_le_mul_norm_of_ae_le_mul ?_
  have hf : f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun s => hermitian d ((hermitian d).symm (f s)) :=
    .of_forall fun s => ((hermitian d).apply_symm_apply _).symm
  filter_upwards [h hf, h' hf, Lp.coeFn_sub (β f) (β' f), ae_restrict_mem measurableSet_Icc]
    with s h1 h2 h3 hs
  have h4 : ‖(A s - A' s) ((hermitian d).symm (f s))‖ ≤
      ε * (‖((hermitian d).symm : EuclideanSpace ℂ (Fin d) →L[ℝ] (Fin d → ℂ))‖ * ‖f s‖) :=
    (A s - A' s).le_of_opNorm_le_of_le (hA s hs)
      (((hermitian d).symm : EuclideanSpace ℂ (Fin d) →L[ℝ] (Fin d → ℂ)).le_opNorm _)
  rw [sub_apply, h3, Pi.sub_apply, h1, h2, ← map_sub, mul_assoc, mul_assoc]
  refine (ContinuousLinearMap.le_opNorm (hermitian d : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d))
    _).trans (mul_le_mul_of_nonneg_left (Eq.trans_le ?_ h4) (norm_nonneg _))
  rw [neg_sub_neg, ← smul_sub, norm_smul, Complex.norm_I, one_mul, sub_sub_sub_cancel_right,
    norm_sub_rev, sub_apply]

/-- **Bounded potentials have terms.** -/
theorem exists_isSliceTerm (hS : ContinuousOn S strip) {C : ℝ} (hC : ∀ p ∈ strip, ‖S p‖ ≤ C) :
    ∃ b : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1,
      ∀ t, IsSliceTerm (fun s => S (s, t)) (b t) := by
  let i (p : ℝ × ℝ) : ℝ × ℝ := (projIcc (0 : ℝ) 1 zero_le_one p.1, p.2)
  have hi (p : ℝ × ℝ) : i p ∈ strip := ⟨Subtype.coe_prop _, mem_univ _⟩
  let e (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
      EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
    (hermitian d : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d)) ∘L
      (-(Gauge.mulI d ∘L (A - squarePotential d 0))) ∘L
        ((hermitian d).symm : EuclideanSpace ℂ (Fin d) →L[ℝ] (Fin d → ℂ))
  have he : Continuous e := by fun_prop
  obtain ⟨C', hC'⟩ := (isCompact_closedBall (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    C).exists_bound_of_continuousOn he.continuousOn
  let T : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
    .ofNormedAddCommGroup (fun p => e (S (i p))) (he.comp (hS.comp_continuous (by fun_prop) hi))
      C' fun p => hC' _ (mem_closedBall_zero_iff.2 (hC _ (hi p)))
  refine ⟨sliceTerm 0 1 T, fun t f g hf => ?_⟩
  rw [sliceTerm_apply]
  filter_upwards [coeFn_fibreMul (timeSlice T t) f, hf, ae_restrict_mem measurableSet_Icc]
    with s h1 h2 hs
  have h3 : i (s, t) = (s, t) := Prod.ext (congrArg Subtype.val
    (projIcc_of_mem zero_le_one hs)) rfl
  rw [h1, h2]
  change e (S (i (s, t))) (hermitian d (g s)) = _
  rw [h3]
  change hermitian d (-(Gauge.mulI d ((S (s, t) - squarePotential d 0)
    ((hermitian d).symm (hermitian d (g s)))))) = _
  rw [(hermitian d).symm_apply_apply]
  rfl

/-- **The operators of the potentials** on paths. -/
theorem greenOperator_squareEmb (hb : ∀ t, IsSliceTerm (fun s => S (s, t)) (b t))
    {u : sectionSubmodule d} {f : targetSubmodule d} (hf : modelOperator S u = f) :
    greenOperator (timeGreen (intervalInverse 0 1)) b (squareEmb d u) = squareTarget d f := by
  have hD := (stripModel d).realises _ _ (squarePotential d) isGeneric_intervalMass
    isGeneric_intervalMass (isPotential_diagI _)
  let g : targetSubmodule d := f - hD.toLinearMap u
  have hg {p : ℝ × ℝ} (hp : p ∈ strip) : (g : ℝ × ℝ → Fin d → ℂ) p =
      S p ((u : ℝ × ℝ → Fin d → ℂ) p) - squarePotential d p ((u : ℝ × ℝ → Fin d → ℂ) p) := by
    change (f : ℝ × ℝ → Fin d → ℂ) p - modelOperator (squarePotential d) u p = _
    rw [← hf, modelOperator, modelOperator, fieldOperator_apply _ _ _ hp,
      fieldOperator_apply _ _ _ hp, add_sub_add_left_eq_sub]
  have h1 : fibreMul volume 2 b (sectionPath d u) = squareTarget d g := by
    refine Lp.ext ?_
    filter_upwards [coeFn_fibreMul b (sectionPath d u), coeFn_stripPath (Submodule.inclusion
      sectionSubmodule_le u), coeFn_stripPath (targetMul (hasBoundedDeriv_const (-Gauge.mulI d)) g)]
      with t h1 h2 h3
    rw [h1]
    refine (congrArg (b t) h2).trans (Eq.trans (Lp.ext ?_) h3.symm)
    filter_upwards [hb t (coeFn_stripSlice (Submodule.inclusion sectionSubmodule_le u) t),
      coeFn_stripSlice (targetMul (hasBoundedDeriv_const (-Gauge.mulI d)) g) t,
      ae_restrict_mem measurableSet_Icc] with s h4 h5 hs
    rw [h4, h5]
    refine congrArg (hermitian d) ?_
    change _ = -(Complex.I • (g : ℝ × ℝ → Fin d → ℂ) (s, t))
    rw [hg ⟨hs, mem_univ t⟩]
    rfl
  change squareEmb d u + fibreMul volume 2 b (timeGreen _ (squareEmb d u)) = _
  rw [timeGreen_squareEmb, h1]
  change squareTarget d (hD.toLinearMap u) + _ = _
  rw [← map_add, add_sub_cancel]

/-- **The realisation** of the normal forms between square integrable paths. -/
def squareRealisation (d : ℕ) : Realisation (sectionSubmodule d) (targetSubmodule d)
    (Realisation.boundedForms (squareEmb d)) (SquarePaths (IntervalFunctions d 0 1))
      (SquarePaths (IntervalFunctions d 0 1)) := by
  have h1 : Function.Injective (squareEmb d) := fun u v h => by
    have h2 := congrArg (timeGreen (intervalInverse 0 1)) h
    rw [timeGreen_squareEmb, timeGreen_squareEmb] at h2
    exact Submodule.inclusion_injective _ (stripPath_injective h2)
  have h2 (v : Fin d → ℂ) : Gauge.mulI d (-Gauge.mulI d v) = v := by
    rw [map_neg, Gauge.mulI_apply, Gauge.mulI_apply, smul_smul, Complex.I_mul_I, neg_one_smul,
      neg_neg]
  have h3 : Function.LeftInverse (targetMul (hasBoundedDeriv_const (Gauge.mulI d)))
      (targetMul (hasBoundedDeriv_const (-Gauge.mulI d))) := fun f =>
    Subtype.ext (funext fun p => h2 _)
  have h4 : Function.RightInverse (targetMul (hasBoundedDeriv_const (Gauge.mulI d)))
      (targetMul (hasBoundedDeriv_const (-Gauge.mulI d))) := fun f =>
    Subtype.ext (funext fun p => (map_neg (Gauge.mulI d) _).symm.trans (h2 _))
  exact {
    emb := squareEmb d
    tgt := squareTarget d
    emb_injective := h1
    tgt_injective := stripPath_injective.comp h3.injective
    denseRange_tgt := by
      rw [DenseRange, squareTarget, LinearMap.coe_comp, h4.surjective.range_comp]
      exact denseRange_stripPath
    exists_form := fun _ hq => hq
    forms_separate := fun _ => Realisation.eq_zero_of_boundedForms h1 }

end FloerAnalysis.Orientation
