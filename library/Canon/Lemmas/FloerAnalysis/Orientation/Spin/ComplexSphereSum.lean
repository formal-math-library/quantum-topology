/-
Signs at the complex structure are kept by sums with spheres.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ZeroMapTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ComplexSign
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ComplexTilt
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Signs at the complex structure and sums with spheres

A sum with spheres at the complex structure is the end of a family of sums with spheres along the
scaling of a tamed path: tilt the two frames back inside the strip and change the potential of the
sum.  So the signs that a coherent orientation for the path gives at the complex structure are kept
by sums with spheres.

## Main definitions

* `FloerAnalysis.Orientation.spliceTerm`: the change of the potential.

## Main results

* `FloerAnalysis.Orientation.isSphereSum_untiltedRep`: the sum with spheres for the path.
* `FloerAnalysis.Orientation.unscaledSign_sphereSum`: the law.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton SeidelSmith

set_option maxSynthPendingDepth 3

noncomputable section

namespace FloerAnalysis.Orientation

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {χ : ℝ × ℝ → ℝ} {r r' : StripRep d X}
  {J K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

/-- A field that carries one operator to another carries those with other structures to one another
if the potential makes up for its derivative. -/
theorem fieldOperator_fieldMul_change {A A' A₀ A₀' B B₀ B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {ξ : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip)
    (hM : DifferentiableWithinAt ℝ M HeegaardFloer.strip q)
    (hξ : DifferentiableWithinAt ℝ ξ HeegaardFloer.strip q)
    (h : fieldOperator A₀' B₀ (fieldMul M ξ) q = M q (fieldOperator A₀ B ξ q))
    (h₀ : A₀' q * M q = M q * A₀ q) (h₁ : A' q * M q = M q * A q)
    (hB : (B₀ q - B' q) * M q = (A' q - A₀' q) * fderivWithin ℝ M HeegaardFloer.strip q (0, 1)) :
    fieldOperator A' B' (fieldMul M ξ) q = M q (fieldOperator A B ξ q) := by
  have hprod : fderivWithin ℝ (fieldMul M ξ) HeegaardFloer.strip q (0, 1) =
      M q (fderivWithin ℝ ξ HeegaardFloer.strip q (0, 1)) +
        fderivWithin ℝ M HeegaardFloer.strip q (0, 1) (ξ q) := by
    rw [show fieldMul M ξ = fun w => M w (ξ w) from rfl,
      fderivWithin_clm_apply (uniqueDiffOn_strip q hq) hM hξ]
    simp
  have k₀ := DFunLike.congr_fun h₀ (fderivWithin ℝ ξ HeegaardFloer.strip q (0, 1))
  have k₁ := DFunLike.congr_fun h₁ (fderivWithin ℝ ξ HeegaardFloer.strip q (0, 1))
  have k₂ := DFunLike.congr_fun hB (ξ q)
  simp only [fieldOperator_apply _ _ _ hq, hprod, fieldMul_apply, map_add, sub_apply,
    mul_apply_eq_comp] at h k₀ k₁ k₂ ⊢
  linear_combination (norm := module) h + k₁ - k₀ - k₂

/-- A sum with spheres has a cut-off that vanishes off the strip. -/
theorem exists_spliceCutoff_strip (hS : r.IsSphereSum K r' M p v) :
    ∃ χ, IsSpliceCutoff χ r r' M p ∧ ∀ q ∉ HeegaardFloer.strip, χ q = 0 := by
  obtain ⟨S, c, ρ, ⟨hρ, hdisc, -, -⟩, hp, hout⟩ := hS.exists_sphere
  have hcont : Continuous (StripRep.distFrom c) := by
    unfold StripRep.distFrom
    exact ((Complex.equivRealProdCLM.symm.continuous).sub continuous_const).norm
  have him : ∀ q : ℝ × ℝ, |q.2| ≤ |c.2| + StripRep.distFrom c q := fun q => by
    have h1 := Complex.abs_im_le_norm (Complex.equivRealProd.symm q - Complex.equivRealProd.symm c)
    have h2 := abs_sub_abs_le_abs_sub q.2 c.2
    rw [show (Complex.equivRealProd.symm q - Complex.equivRealProd.symm c).im = q.2 - c.2 by
      simp] at h1
    unfold StripRep.distFrom
    linarith
  set U : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-(|c.2| + ρ + 1)) (|c.2| + ρ + 1)
  obtain ⟨χ, h0, h1, hm⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ × ℝ)
    (s := Uᶜ) (t := {q | StripRep.distFrom c q ≤ ρ}) (isOpen_Ioo.prod isOpen_Ioo).isClosed_compl
    (isClosed_le hcont continuous_const)
    (disjoint_compl_left_iff_subset.2 fun q hq => ⟨(hdisc q hq).1, abs_lt.1 (by
      have h2 := him q
      have h3 : StripRep.distFrom c q ≤ ρ := hq
      linarith)⟩)
  refine ⟨χ, ⟨⟨χ.contMDiff.contDiff, hm, fun q hq => h0 fun h => ?_, |c.2| + ρ + 1, fun q hq =>
    h0 fun h => ?_⟩, fun k => ?_, fun k => hdisc _ (hp k).le, fun q hq hne => ?_⟩, fun q hq =>
      h0 fun h => hq ⟨Ioo_subset_Icc_self h.1, mem_univ _⟩⟩
  · rcases hq with e | e <;> simpa [e] using h.1
  · exact (abs_lt.2 h.2).not_ge hq
  · filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds (hp k)] with q hq using h1 hq.le
  · obtain ⟨e1, e2⟩ := hout q hq (le_of_not_ge fun h => hne (h1 h))
    exact ⟨e1, e2.trans (by simp [frameChange])⟩

/-- The term of the potential that the tilt of a sum removes. -/
def spliceTerm (χ : ℝ × ℝ → ℝ) (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r' : StripRep d X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (q : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (lead r' (Scaling.scaledPath (fun _ _ => (0 : ℝ)) J) q -
      lead (untiltedRep χ r' J 0) (Scaling.scaledPath (fun _ _ => (1 : ℝ)) J) q) *
    fderivWithin ℝ M HeegaardFloer.strip q (0, 1) * Ring.inverse (M q)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **Tilted to the complex structure** the sum is the given one. -/
theorem sumTiltedRep_untiltedRep (hu : ∀ q, IsUnit (frameUntilt χ r' J q)) :
    sumTiltedRep χ M (untiltedRep χ r' J (spliceTerm χ M r' J)) J 0 = r' := by
  have h := tiltedRep_untiltedRep (B := spliceTerm χ M r' J) hu
  have hB : sumPotential χ M (untiltedRep χ r' J (spliceTerm χ M r' J)) J 0 = r'.potential := by
    funext q
    rw [sumPotential, h]
    exact add_sub_cancel_right _ _
  rw [sumTiltedRep, hB, h]
  rfl

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}

section Untilted

variable {x y z : X} {φ φ' : WhitneyClass Tα Tβ x y}
  {B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {q : ℝ × ℝ}
  (hJ : IsTamedPath Tα Tβ J)
include hJ

/-- Tilted back without another term, the representative is over the class. -/
theorem isOver_untiltedRep_zero (hr : r.IsOver φ) (hχ : IsCutoff χ) :
    (untiltedRep χ r J 0).IsOver φ :=
  isOver_untiltedRep hJ hr hχ contDiffOn_const (EndLimit.const 0)

/-- Where the cut-off is one, the structure in the frame tilted back is `i` in the frame. -/
theorem lead_untiltedRep_of_one (hr : r.IsOver φ) (hχ : IsCutoff χ)
    (hoff : ∀ q ∉ HeegaardFloer.strip, χ q = 0) (hq : q ∈ HeegaardFloer.strip) (h1 : χ q = 1) :
    lead (untiltedRep χ r J B) (Scaling.scaledPath (fun _ _ => (1 : ℝ)) J) q =
      lead r (Scaling.scaledPath (fun _ _ => (0 : ℝ)) J) q := by
  have h := lead_tiltedRep hJ (isOver_untiltedRep_zero hJ hr hχ) hχ (left_mem_Icc.2 zero_le_one) hq
  rw [tiltedRep_untiltedRep (isUnit_frameUntilt hJ hr hχ hoff), h1] at h
  rw [show (0 : ℝ) + 1 * (1 - 0) = 1 by ring] at h
  exact h.symm

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Tilting two frames back keeps the change between them. -/
theorem frameChange_untiltedRep (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hχ : IsCutoff χ)
    (hq : q ∈ HeegaardFloer.strip) (hm : r'.map q = r.map q) :
    (untiltedRep χ r' J B').coframe q * (untiltedRep χ r J B).frame q =
      r'.coframe q * r.frame q := by
  have hu : IsUnit (frameUntilt χ r' J q) := isUnit_frameDeviation hJ hr' hq (hχ.mem q)
  have e : r'.coframe q * r.frame q * frameUntilt χ r J q =
      frameUntilt χ r' J q * (r'.coframe q * r.frame q) := by
    have h1 : r'.frame q * r'.coframe q = 1 := (hr'.2.1 q hq).1
    have h2 : r.frame q * r.coframe q = 1 := (hr.2.1 q hq).1
    rw [frameUntilt, frameUntilt, mul_add, add_mul, mul_one, one_mul, mul_smul_comm,
      smul_mul_assoc, frameDeviation, frameDeviation, hm]
    simp only [mul_assoc]
    rw [← mul_assoc (r'.frame q), h1, one_mul, ← mul_assoc (r.frame q), h2, one_mul]
  show Ring.inverse (frameUntilt χ r' J q) * r'.coframe q * (r.frame q * frameUntilt χ r J q) = _
  rw [mul_assoc, ← mul_assoc (r'.coframe q), e, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

variable (hS : r.IsSphereSum K r' M p v) (hχ : IsSpliceCutoff χ r r' M p)
  (hoff : ∀ q ∉ HeegaardFloer.strip, χ q = 0) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
include hχ hr hr'

/-- The term vanishes at the ends. -/
theorem endLimit_spliceTerm (σ : ℤˣ) : EndLimit (spliceTerm χ M r' J) (fun _ => 0) σ := by
  have hend : ∀ {z : X}, r.HasEnd z σ → r'.HasEnd z σ → (untiltedRep χ r' J 0).HasEnd z σ →
      EndLimit (spliceTerm χ M r' J) (fun _ => 0) σ := by
    intro z he he' het
    obtain ⟨a, ha⟩ := exists_endLimit_lead hr' he' (hJ.scaled (left_mem_Icc.2 zero_le_one)).1
    obtain ⟨a', ha'⟩ := exists_endLimit_lead (isOver_untiltedRep_zero hJ hr' hχ.cutoff) het
      (hJ.scaled (right_mem_Icc.2 zero_le_one)).1
    refine (((ha.prodMk ha').prodMk (hχ.exists_endLimit_derivMul hr hr' he he')).comp_contDiff
      (Φ := fun w : (((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) ×
        ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => (w.1.1 - w.1.2) * w.2)
      (((contDiff_fst.comp contDiff_fst).sub (contDiff_snd.comp contDiff_fst)).clm_comp
        contDiff_snd)).congr (T₀ := 0) (fun q _ _ => mul_assoc _ _ _) |>.congr_limit fun s _ => ?_
    simp
  have ho := isOver_untiltedRep_zero hJ hr' hχ.cutoff
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact hend hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2 ho.2.2.2.2.2.2
  · exact hend hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1 ho.2.2.2.2.2.1

omit hr in
include hS hoff in
/-- The term is smooth. -/
theorem contDiffOn_spliceTerm : ContDiffOn ℝ ∞ (spliceTerm χ M r' J) HeegaardFloer.strip := by
  intro q hq
  by_cases hp : q ∈ range p
  · obtain ⟨k, rfl⟩ := hp
    have h : spliceTerm χ M r' J =ᶠ[𝓝[HeegaardFloer.strip] p k] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin,
        (hχ.eventually_one k).filter_mono nhdsWithin_le_nhds] with q hq h1
      rw [spliceTerm, lead_untiltedRep_of_one hJ hr' hχ.cutoff hoff hq h1, sub_self, zero_mul,
        zero_mul]
    exact contDiffWithinAt_const.congr_of_eventuallyEq h (h.self_of_nhdsWithin hq)
  have hA := ((hasUniformDerivBounds_coefficients hr'
    (hJ.scaled (left_mem_Icc.2 zero_le_one)).1).1.1 ()).of_le (le_refl (∞ : WithTop ℕ∞)) q hq
  have hA₁ := ((hasUniformDerivBounds_coefficients (isOver_untiltedRep_zero hJ hr' hχ.cutoff)
    (hJ.scaled (right_mem_Icc.2 zero_le_one)).1).1.1 ()).of_le (le_refl (∞ : WithTop ℕ∞)) q hq
  have hM := ((hS.contDiffOn.fderivWithin (m := ∞) uniqueDiffOn_strip (by simp)).clm_apply
    (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))) q hq
  obtain ⟨u, hu⟩ := ContinuousLinearMap.isUnit_iff_bijective.2 (hS.bijective q hq hp)
  have hI := u.contDiffAt_ringInverse (n := ∞)
  rw [hu] at hI
  exact ((hA.sub hA₁).clm_comp hM).clm_comp
    (hI.comp_contDiffWithinAt q (hS.contDiffOn q hq))

include hS hoff in
/-- **The sum tilted back** is over the class. -/
theorem isOver_untiltedRep_spliceTerm : (untiltedRep χ r' J (spliceTerm χ M r' J)).IsOver φ' :=
  isOver_untiltedRep hJ hr' hχ.cutoff (contDiffOn_spliceTerm hJ hS hχ hoff hr')
    (endLimit_spliceTerm hJ hχ hr hr')

omit hS in
include hoff in
/-- **The field intertwines the structures** in the frames tilted back. -/
theorem lead_untiltedRep_mul (hS : r.IsSphereSum (complexPath d X) r' M p v)
    (hq : q ∈ HeegaardFloer.strip) :
    lead (untiltedRep χ r' J B') J q * M q = M q * lead (untiltedRep χ r J B) J q := by
  by_cases h1 : χ q = 1
  · have e := fun {u v : X} {ψ : WhitneyClass Tα Tβ u v} {r : StripRep d X} {B} (hr : r.IsOver ψ) =>
      (lead_scaledPath_one hJ (untiltedRep χ r J B) hq).symm.trans
        (lead_untiltedRep_of_one hJ hr hχ.cutoff hoff hq h1)
    rw [e hr, e hr', scaledPath_zero]
    exact ContinuousLinearMap.ext fun w => (hS.map_complexStructure q hq w).symm
  · obtain ⟨e1, e2⟩ := hχ.outside q hq h1
    set r₁ := untiltedRep χ r J B
    set r₁' := untiltedRep χ r' J B'
    have eM : M q = r₁'.coframe q * r₁.frame q := by
      rw [frameChange_untiltedRep hJ hr hr' hχ.cutoff hq e1, e2]
      simp [frameChange, ContinuousLinearMap.mul_def]
    have h : r₁.frame q * r₁.coframe q = 1 := ((isOver_untiltedRep_zero hJ hr hχ.cutoff).2.1 q hq).1
    have h' : r₁'.frame q * r₁'.coframe q = 1 :=
      ((isOver_untiltedRep_zero hJ hr' hχ.cutoff).2.1 q hq).1
    set A := GLUB.flatPath J q.1 (r.map q)
    rw [eM, show lead r₁' J q = r₁'.coframe q * (A * r₁'.frame q) from by
        show r₁'.coframe q * (GLUB.flatPath J q.1 (r'.map q) * r₁'.frame q) = _
        rw [e1],
      show lead r₁ J q = r₁.coframe q * (A * r₁.frame q) from rfl]
    simp only [mul_assoc]
    rw [← mul_assoc (r₁'.frame q), h', one_mul, ← mul_assoc (r₁.frame q), h, one_mul]

omit hS in
include hoff in
/-- **Tilted back, a sum with spheres** at the complex structure is one for the path. -/
theorem isSphereSum_untiltedRep (hS : r.IsSphereSum (complexPath d X) r' M p v) :
    (untiltedRep χ r J 0).IsSphereSum J (untiltedRep χ r' J (spliceTerm χ M r' J)) M p v := by
  have ho := isOver_untiltedRep_zero hJ hr hχ.cutoff
  have ho' := isOver_untiltedRep_spliceTerm hJ hS hχ hoff hr hr'
  refine ⟨fun s hs z w => hJ.1.1 s hs z w, ⟨⟨ho.2.1, ho.2.2.1⟩, ho'.2.1, ho'.2.2.1⟩, ?_,
    hS.injective, hS.contDiffOn, fun q hq w => ?_, hS.bijective, hS.surjective, hS.eq_zero_iff,
    hS.simpleZero, fun k w => ?_, fun ξ hξ => ?_⟩
  · obtain ⟨S, c, ρ, h1, h2, h3⟩ := hS.exists_sphere
    refine ⟨S, c, ρ, h1, h2, fun q hq hqc => ⟨(h3 q hq hqc).1, (h3 q hq hqc).2.trans ?_⟩⟩
    exact (frameChange_untiltedRep hJ hr hr' hχ.cutoff hq (h3 q hq hqc).1).symm
  · exact (DFunLike.congr_fun (lead_untiltedRep_mul hJ hχ hoff hr hr' hS hq) w).symm
  · have hq : p k ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self (hχ.interior k).1, mem_univ _⟩
    have e := (lead_scaledPath_one hJ (untiltedRep χ r' J (spliceTerm χ M r' J)) hq).symm.trans
      (lead_untiltedRep_of_one hJ hr' hχ.cutoff hoff hq (hχ.eventually_one k).self_of_nhds)
    rw [scaledPath_zero] at e
    show v k (lead (untiltedRep χ r' J (spliceTerm χ M r' J)) J (p k) w) = _
    rw [e]
    exact hS.apply_complexStructure k w
  · funext q
    have hD := congrFun (hS.operator_comp ξ hξ) q
    rw [operator_eq_fieldOperator, operator_eq_fieldOperator] at hD ⊢
    by_cases hq : q ∈ HeegaardFloer.strip
    swap
    · rw [fieldOperator_of_notMem _ _ _ hq, fieldOperator_of_notMem _ _ _ hq, map_zero]
    refine fieldOperator_fieldMul_change hq ((hS.contDiffOn q hq).differentiableWithinAt (by simp))
      ((hξ.1.2.1 q hq).differentiableWithinAt (by simp)) (B := (untiltedRep χ r J 0).potential)
      (B₀ := r'.potential) (A₀ := lead r (complexPath d X)) (A₀' := lead r' (complexPath d X)) ?_ ?_
      (lead_untiltedRep_mul hJ hχ hoff hr hr' hS hq) ?_
    · rw [show (untiltedRep χ r J 0).potential = r.potential from funext fun q => add_zero _]
      exact hD
    · exact ContinuousLinearMap.ext fun w => (hS.map_complexStructure q hq w).symm
    · have e := lead_scaledPath_one hJ (untiltedRep χ r' J (spliceTerm χ M r' J)) hq
      show (r'.potential q - (r'.potential q + spliceTerm χ M r' J q)) * M q = _
      rw [sub_add_cancel_left, ← e, spliceTerm, scaledPath_zero, neg_mul]
      by_cases h1 : χ q = 1
      · have h := lead_untiltedRep_of_one (B := spliceTerm χ M r' J) hJ hr' hχ.cutoff hoff hq h1
        rw [scaledPath_zero] at h
        rw [h, show lead (untiltedRep χ r' J 0) (Scaling.scaledPath (fun _ _ => (1 : ℝ)) J) q =
          lead r' (complexPath d X) q from h]
        simp
      · rw [mul_assoc, Ring.inverse_mul_cancel _ (hχ.isUnit hS hq h1), mul_one, ← neg_mul, neg_sub]
        rfl

end Untilted
section Law

variable {x y : ↥(Tα ∩ Tβ)} {φ φ' : WhitneyClass Tα Tβ (x : X) y}
  {o : CoherentOrientation {J} Tα Tβ} {f : StripBorder d}
  {Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ} (hT : IsStraightPair (d := d) Tα Tβ)
  (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
  (hQ : ∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = f.Q ξ)
include hT hJ hr hr' hQ

/-- Tilted to the complex structure, a sum with spheres for the path keeps the sign. -/
theorem unscaledSign_sumTiltedRep (hS : r.IsSphereSum J r' M p v) (hχ : IsSpliceCutoff χ r r' M p)
    (hf : f.IsFraming ((tiltedRep χ r J 0).operator (complexPath d X)) (stripSections d)
      (stripTargets d) (stripForms d))
    (hf' : (StripRep.sphereSumBorder f M Q p v).IsFraming
      ((sumTiltedRep χ M r' J 0).operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    unscaledSign o φ' (sumTiltedRep χ M r' J 0) (StripRep.sphereSumBorder f M Q p v) =
      unscaledSign o φ (tiltedRep χ r J 0) f := by
  set θ : ℝ → ℝ := Real.smoothTransition
  have hθ : Continuous θ := Real.smoothTransition.continuous
  have hθm : ∀ τ, θ τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have hθ0 : θ 0 = 0 := Real.smoothTransition.zero
  have hθ1 : θ 1 = 1 := Real.smoothTransition.one
  have hγ : ContinuousOn (fun t : ℝ => (t, θ t)) (Icc 0 1) := (continuous_id.prodMk hθ).continuousOn
  have hγm : MapsTo (fun t : ℝ => (t, θ t)) (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := fun t ht =>
    ⟨ht, hθm t⟩
  have hδ : ContinuousOn (fun t : ℝ => (1 - t, θ (1 - t))) (Icc 0 1) := by fun_prop
  have hδm : MapsTo (fun t : ℝ => (1 - t, θ (1 - t))) (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := fun t ht =>
    ⟨⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, hθm _⟩
  set R : ℝ → StripRep d X := fun τ => tiltedRep χ r J (θ τ)
  set R' : ℝ → StripRep d X := fun τ => sumTiltedRep χ M r' J (θ τ)
  have hR : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).IsOver φ := fun τ _ =>
    isOver_tiltedRep hJ hr hχ.cutoff (hθm τ)
  have hR' : ∀ τ ∈ Icc (0 : ℝ) 1, (R' τ).IsOver φ' := fun τ _ =>
    hχ.isOver_sumTiltedRep hJ hS hr hr' (hθm τ)
  have hc : StripRep.IsContinuousFamily R (x : X) y :=
    isContinuousFamily_tiltedRep hJ hr hχ.cutoff hθ hθm
  have hc' : StripRep.IsContinuousFamily R' (x : X) y :=
    hχ.isContinuousFamily_sumTiltedRep hJ hS hr hr' hθ hθm
  obtain ⟨hD, hDc⟩ := realises_scalingOperator hT hJ isCompact_Icc hR hc hδ hδm
  obtain ⟨hD', hDc'⟩ := realises_scalingOperator hT hJ isCompact_Icc hR' hc' hδ hδm
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, IsZeroMap (scalingOperator (R (1 - t)) J (θ (1 - t)))
      (scalingOperator (R' (1 - t)) J (θ (1 - t))) M p v := fun t _ =>
    hχ.isZeroMap hJ hS hr hr' (hθm _)
  have hR0 : R 0 = tiltedRep χ r J 0 := congrArg (tiltedRep χ r J) hθ0
  have hR0' : R' 0 = sumTiltedRep χ M r' J 0 := congrArg (sumTiltedRep χ M r' J) hθ0
  have hR1 : R 1 = r := (congrArg (tiltedRep χ r J) hθ1).trans tiltedRep_one
  have hR1' : R' 1 = r' := (congrArg (sumTiltedRep χ M r' J) hθ1).trans sumTiltedRep_one
  rw [← hR0] at hf ⊢
  rw [← hR0'] at hf' ⊢
  obtain ⟨b, Qb, σ, hb, hlift, hb', ht, ht'⟩ := IsZeroMap.exists_transportSign hz
    (fun t ht => (hD t ht).1) (fun t ht => (hD t ht).2) hDc (fun t ht => (hD' t ht).1)
    (fun t ht => (hD' t ht).2) hDc' hQ
    (by simpa only [sub_self, hθ0, scalingOperator_zero] using hf)
    (by simpa only [sub_self, hθ0, scalingOperator_zero] using hf')
  simp only [sub_zero, hθ1, hJ.scalingOperator_one] at hb hb'
  have hσ := TransportSign.reverse (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (fun t ht => (hD t ht).1.isLinearMap) ht
  have hσ' := TransportSign.reverse (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (fun t ht => (hD' t ht).1.isLinearMap) ht'
  simp only [sub_sub_cancel] at hσ hσ'
  have g0 : ((0 : ℝ), θ 0) = (0, 0) := by rw [hθ0]
  have g1 : ((1 : ℝ), θ 1) = (1, 1) := by rw [hθ1]
  rw [unscaledSign_eq_of_path hT hJ hR hc hγ hγm g0 g1 hf hb hσ,
    unscaledSign_eq_of_path hT hJ hR' hc' hγ hγm g0 g1 hf' hb' hσ']
  rw [hR1] at hb ⊢
  rw [hR1'] at hb' ⊢
  exact congrArg (σ * ·) (o.sign_sphereSum φ φ' J r r' b n M p v Qb rfl hr hr' hS hlift.eq hb hb')

/-- **The sign at the complex structure is kept by sums with spheres.** -/
theorem unscaledSign_sphereSum (hS : r.IsSphereSum (complexPath d X) r' M p v)
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hf' : (StripRep.sphereSumBorder f M Q p v).IsFraming (r'.operator (complexPath d X))
      (stripSections d) (stripTargets d) (stripForms d)) :
    unscaledSign o φ' r' (StripRep.sphereSumBorder f M Q p v) = unscaledSign o φ r f := by
  obtain ⟨χ, hχ, hoff⟩ := exists_spliceCutoff_strip hS
  have hχ₁ : IsSpliceCutoff χ (untiltedRep χ r J 0) (untiltedRep χ r' J (spliceTerm χ M r' J)) M
      p :=
    ⟨hχ.cutoff, hχ.eventually_one, hχ.interior, fun q hq hne => ⟨(hχ.outside q hq hne).1,
      (hχ.outside q hq hne).2.trans (by
        have e := frameChange_untiltedRep (B := 0) (B' := spliceTerm χ M r' J) hJ hr hr' hχ.cutoff
          hq (hχ.outside q hq hne).1
        simpa [frameChange, ContinuousLinearMap.mul_def] using e.symm)⟩⟩
  have hR := (tiltedRep_untiltedRep (B := 0) (isUnit_frameUntilt hJ hr hχ.cutoff hoff)).trans
    (show _ = r from Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun q => add_zero _))))
  have hR' := sumTiltedRep_untiltedRep (M := M) (isUnit_frameUntilt hJ hr' hχ.cutoff hoff)
  have h := unscaledSign_sumTiltedRep (o := o) hT hJ (isOver_untiltedRep_zero hJ hr hχ.cutoff)
    (isOver_untiltedRep_spliceTerm hJ hS hχ hoff hr hr') hQ
    (isSphereSum_untiltedRep hJ hχ hoff hr hr' hS) hχ₁ (by rw [hR]; exact hf)
    (by rw [hR']; exact hf')
  rwa [hR, hR'] at h

end Law

end FloerAnalysis.Orientation
