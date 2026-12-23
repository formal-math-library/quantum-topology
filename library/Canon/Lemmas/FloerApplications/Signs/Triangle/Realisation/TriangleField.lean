/-
Cauchy-Riemann operators on the triangle given by two coefficient fields.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.EndFactors
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedCoeff

/-!
# Operators of coefficient fields on the triangle

The operator of two fields `A`, `B` on the triangle is `ξ ↦ ρ (∂ξ/∂s + A ∂ξ/∂t + B ξ)`.  In the
coordinates of the middle corner it is the weight over the derivative `k` of the change of
coordinates, read in the complex structure `A`, times `∂/∂σ + A ∂/∂τ + B'`, `B'` the field `B`
times the conjugate of `k` in that structure.  When the fields have bounded derivatives at the
three ends the operator carries admitted unknowns to admitted right-hand sides.

## Main definitions

* `FarFloer.Signs.triangleFieldOperator`: the operator of two fields.
* `FarFloer.Signs.cornerField`: the term of order zero at the middle corner.
* `FarFloer.Signs.IsTriangleField`: smooth fields with bounded derivatives at the ends.
* `FarFloer.Signs.triangleTargetSubmodule`, `FarFloer.Signs.triangleSectionSubmodule`: the
  spaces of good right-hand sides and unknowns.

## Main results

* `FarFloer.Signs.triangleFieldOperator_mem_targets`: the operator preserves decay.
* `FarFloer.Signs.isLinearMap_triangleFieldOperator`: the operator is linear.
* `FarFloer.Signs.cornerEquation`: the change of coordinates at the middle corner.
-/

open Set Complex HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Transverse (endMap endMap_apply endMap_mem_strip halfStrip_subset_strip)
open FarFloer.ContactIndependence
open scoped ContDiff Real Topology

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {A B A' B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The operator `ξ ↦ ρ (∂ξ/∂s + A ∂ξ/∂t + B ξ)` of two fields, zero off the triangle. -/
def triangleFieldOperator (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (ξ : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) : Fin d → ℂ :=
  open Classical in
  if p ∈ triangleStrip then
    triangleWeight p • (fderivWithin ℝ ξ strip p (1, 0) +
      A p (fderivWithin ℝ ξ strip p (0, 1)) + B p (ξ p))
  else 0

/-- The field of order zero read in the coordinates of the middle corner. -/
def cornerField (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (scaleBy (starRingEnd ℂ (cornerDerivative q)) (A (cornerPoint q))).comp (B (cornerPoint q))

/-- Smooth coefficient fields on the triangle: the first squares to minus one and is uniformly
totally real on the edges, and near the three ends they have bounded derivatives of all orders in
the coordinates of those ends. -/
structure IsTriangleField (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn_lead : ContDiffOn ℝ ∞ A triangleStrip
  contDiffOn_zero : ContDiffOn ℝ ∞ B triangleStrip
  sq : ∀ x ∈ triangleStrip, ∀ v, A x (A x v) = -v
  injective : ∃ k : ℝ, ∀ x ∈ triangleStrip, x.1 = 0 ∨ x.1 = 1 → ∀ v,
    ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A x v)‖)
  stripBounds : ∀ σ : ℤˣ, ∃ T, HasBoundedDerivs (A ∘ endMap σ) T ∧
    HasBoundedDerivs (B ∘ endMap σ) T
  cornerBounds : ∃ T, HasBoundedDerivs ((A ∘ cornerPoint) ∘ endMap (-1)) T ∧
    HasBoundedDerivs (cornerField A B ∘ endMap (-1)) T

/-- The triangle has unique derivatives. -/
theorem uniqueDiffOn_triangleStrip : UniqueDiffOn ℝ triangleStrip :=
  TR.uniqueDiffOn_strip.inter isOpen_compl_singleton

/-- Derivatives within the triangle are those within the strip. -/
theorem fderivWithin_triangleStrip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    fderivWithin ℝ f triangleStrip p = fderivWithin ℝ f strip p :=
  fderivWithin_inter (isOpen_compl_singleton.mem_nhds hp.2)

/-- A map smooth on the triangle is differentiable within the strip at its points. -/
theorem differentiableWithinAt_strip {f : ℝ × ℝ → Fin d → ℂ} (hf : ContDiffOn ℝ ∞ f triangleStrip)
    {p : ℝ × ℝ} (hp : p ∈ triangleStrip) : DifferentiableWithinAt ℝ f strip p :=
  (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
    ((hf p hp).differentiableWithinAt (by simp))

/-- The end of the strip beyond time zero lies in the triangle. -/
theorem endRegion_subset_triangleStrip (σ : ℤˣ) : endRegion σ 0 ⊆ triangleStrip := fun p hp =>
  ⟨hp.1, fun h => by simpa [mem_singleton_iff.1 h] using hp.2⟩

/-- The middle end goes to the triangle. -/
theorem mapsTo_cornerPoint : MapsTo cornerPoint (endRegion (-1) 0) triangleStrip := fun q hq =>
  (cornerPoint_mem hq.1 (by simpa using hq.2)).1

/-- The membership in the good right-hand sides by limits at the ends. -/
theorem mem_triangleTargets_iff {f : ℝ × ℝ → Fin d → ℂ} :
    f ∈ triangleTargets d ↔ (∀ p ∉ triangleStrip, f p = 0) ∧ ContDiffOn ℝ ∞ f triangleStrip ∧
      (∀ σ : ℤˣ, EndLimit f (fun _ => 0) σ) ∧ EndLimit (f ∘ cornerPoint) (fun _ => 0) (-1) := by
  refine ⟨fun ⟨h0, hf, hm, hp, hc⟩ => ⟨h0, hf, fun σ => ?_, ?_⟩,
    fun ⟨h0, hf, h, hc⟩ => ⟨h0, hf, (h (-1)).convergesAtEnd, (h 1).convergesAtEnd,
      hc.convergesAtEnd⟩⟩
  · have hc' : ConvergesAtEnd f (fun _ => 0) σ := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> assumption
    exact endLimit_of_convergesAtEnd (hf.mono (endRegion_subset_triangleStrip σ))
      contDiffOn_const hc'
  · exact endLimit_of_convergesAtEnd (hf.comp (contDiffOn_cornerPoint.mono fun q hq => by
      simpa using hq.2) mapsTo_cornerPoint) contDiffOn_const hc

/-- The good right-hand sides form a space. -/
def triangleTargetSubmodule (d : ℕ) : Submodule ℝ (ℝ × ℝ → Fin d → ℂ) where
  carrier := triangleTargets d
  zero_mem' := mem_triangleTargets_iff.2 ⟨fun _ _ => rfl, contDiffOn_const,
    fun σ => EndLimit.const 0 σ, EndLimit.const 0 (-1)⟩
  add_mem' := by
    intro f g hf hg
    obtain ⟨hf0, hfs, hfe, hfc⟩ := mem_triangleTargets_iff.1 hf
    obtain ⟨hg0, hgs, hge, hgc⟩ := mem_triangleTargets_iff.1 hg
    exact mem_triangleTargets_iff.2 ⟨fun p hp => by simp [hf0 p hp, hg0 p hp], hfs.add hgs,
      fun σ => ((hfe σ).add (hge σ)).congr_limit fun _ _ => (add_zero 0).symm,
      (hfc.add hgc).congr_limit fun _ _ => (add_zero 0).symm⟩
  smul_mem' := by
    intro c f hf
    obtain ⟨hf0, hfs, hfe, hfc⟩ := mem_triangleTargets_iff.1 hf
    exact mem_triangleTargets_iff.2 ⟨fun p hp => by simp [hf0 p hp], hfs.const_smul c,
      fun σ => (EndLimit.const c σ).smul (hfe σ), (EndLimit.const c (-1)).smul hfc⟩

/-- The good unknowns form a space. -/
def triangleSectionSubmodule (d : ℕ) : Submodule ℝ (ℝ × ℝ → Fin d → ℂ) where
  carrier := triangleSections d
  zero_mem' := ⟨(triangleTargetSubmodule d).zero_mem, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  add_mem' := fun hf hg => ⟨(triangleTargetSubmodule d).add_mem hf.1 hg.1, fun t =>
    ⟨fun k => by simp [(hf.2 t).1 k, (hg.2 t).1 k], fun k => by simp [(hf.2 t).2 k, (hg.2 t).2 k]⟩⟩
  smul_mem' := fun c f hf => ⟨(triangleTargetSubmodule d).smul_mem c hf.1, fun t =>
    ⟨fun k => by simp [(hf.2 t).1 k], fun k => by simp [(hf.2 t).2 k]⟩⟩

/-- The value of the operator on the triangle. -/
theorem triangleFieldOperator_apply (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (ξ : ℝ × ℝ → Fin d → ℂ) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    triangleFieldOperator A B ξ p = triangleWeight p • (fderivWithin ℝ ξ strip p (1, 0) +
      A p (fderivWithin ℝ ξ strip p (0, 1)) + B p (ξ p)) :=
  if_pos hp

/-- The operator vanishes off the triangle. -/
theorem triangleFieldOperator_of_notMem (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (ξ : ℝ × ℝ → Fin d → ℂ) {p : ℝ × ℝ} (hp : p ∉ triangleStrip) :
    triangleFieldOperator A B ξ p = 0 :=
  if_neg hp

/-- On good unknowns the operator is linear. -/
theorem isLinearMap_triangleFieldOperator (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    IsLinearMap ℝ fun u : triangleSectionSubmodule d => triangleFieldOperator A B u := by
  have hd : ∀ (w : triangleSectionSubmodule d) {x : ℝ × ℝ}, x ∈ triangleStrip →
      DifferentiableWithinAt ℝ (w : ℝ × ℝ → Fin d → ℂ) strip x := fun w x hx =>
    differentiableWithinAt_strip w.2.1.2.1 hx
  refine ⟨fun u v => funext fun x => ?_, fun c u => funext fun x => ?_⟩ <;>
    by_cases hx : x ∈ triangleStrip
  · rw [Pi.add_apply, triangleFieldOperator_apply A B _ hx, triangleFieldOperator_apply A B _ hx,
      triangleFieldOperator_apply A B _ hx, Submodule.coe_add,
      fderivWithin_add (TR.uniqueDiffOn_strip x hx.1) (hd u hx) (hd v hx)]
    simp only [add_apply, map_add, Pi.add_apply, smul_add]
    abel
  · simp [triangleFieldOperator_of_notMem A B _ hx]
  · rw [Pi.smul_apply, triangleFieldOperator_apply A B _ hx, triangleFieldOperator_apply A B _ hx,
      Submodule.coe_smul, fderivWithin_const_smul (TR.uniqueDiffOn_strip x hx.1) (hd u hx)]
    simp only [smul_apply, map_smul, Pi.smul_apply, smul_add, smul_comm c]
  · simp [triangleFieldOperator_of_notMem A B _ hx]

/-- The scaling by the conjugate is the factor of the punctured strip. -/
theorem scaleBy_conj (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (k : ℂ) :
    scaleBy (starRingEnd ℂ k) A = Punctured.cornerFactor A k := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [scaleBy, Punctured.cornerFactor_apply, sub_eq_add_neg]

/-- The derivative within the strip of a map read in the coordinates of the middle corner. -/
theorem fderivWithin_comp_cornerPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {q : ℝ × ℝ} (hs : q ∈ strip)
    (hq : q.2 < 0) (hf : DifferentiableWithinAt ℝ f strip (cornerPoint q)) (v : ℝ × ℝ) :
    fderivWithin ℝ (f ∘ cornerPoint) strip q v =
      ((cornerDerivative q).re * v.1 - (cornerDerivative q).im * v.2) •
          fderivWithin ℝ f strip (cornerPoint q) (1, 0) +
        ((cornerDerivative q).re * v.2 + (cornerDerivative q).im * v.1) •
          fderivWithin ℝ f strip (cornerPoint q) (0, 1) := by
  set k := cornerDerivative q
  set Df := fderivWithin ℝ f strip (cornerPoint q)
  have hopen : IsOpen {y : ℝ × ℝ | y.2 < 0} := isOpen_lt continuous_snd continuous_const
  have h : HasFDerivWithinAt (f ∘ cornerPoint) (Df.comp (equivRealProdCLM.toContinuousLinearMap.comp
      ((((ContinuousLinearMap.id ℂ ℂ).smulRight k).restrictScalars ℝ).comp
        equivRealProdCLM.symm.toContinuousLinearMap))) strip q :=
    (hasFDerivWithinAt_inter (hopen.mem_nhds hq)).1 (hf.hasFDerivWithinAt.comp q
      (hasFDerivAt_cornerPoint hq).hasFDerivWithinAt fun y hy => (cornerPoint_mem hy.1 hy.2).1.1)
  rw [h.fderivWithin (TR.uniqueDiffOn_strip q hs), ← map_smul, ← map_smul, ← map_add]
  show Df (equivRealProdCLM (equivRealProdCLM.symm v • k)) = _
  congr 1
  simp [Prod.ext_iff]
  constructor <;> ring

/-- **The change of coordinates.**  In the coordinates of the middle corner the factor times the
equation on the strip is the equation of that end. -/
theorem cornerEquation {f : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ} (hs : q ∈ strip) (hq : q.2 < 0)
    (hf : DifferentiableWithinAt ℝ f strip (cornerPoint q))
    (hsq : ∀ v, A (cornerPoint q) (A (cornerPoint q) v) = -v) :
    Punctured.cornerFactor (A (cornerPoint q)) (cornerDerivative q)
        (fderivWithin ℝ f strip (cornerPoint q) (1, 0) +
          A (cornerPoint q) (fderivWithin ℝ f strip (cornerPoint q) (0, 1)) +
            B (cornerPoint q) (f (cornerPoint q))) =
      fderivWithin ℝ (f ∘ cornerPoint) strip q (1, 0) +
        A (cornerPoint q) (fderivWithin ℝ (f ∘ cornerPoint) strip q (0, 1)) +
          cornerField A B q (f (cornerPoint q)) := by
  rw [fderivWithin_comp_cornerPoint hs hq hf, fderivWithin_comp_cornerPoint hs hq hf, cornerField,
    scaleBy_conj]
  simp only [Punctured.cornerFactor_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, hsq,
    mul_one, mul_zero, sub_zero, add_zero, zero_sub, zero_add]
  module

/-- **Decay.**  Fields with bounded derivatives carry good unknowns to good right-hand sides. -/
theorem triangleFieldOperator_mem_targets (h : IsTriangleField A B)
    (u : triangleSectionSubmodule d) :
    triangleFieldOperator A B u ∈ triangleTargetSubmodule d := by
  obtain ⟨hu0, hus, hue, huc⟩ := mem_triangleTargets_iff.1 u.2.1
  set f : ℝ × ℝ → Fin d → ℂ := (u : ℝ × ℝ → Fin d → ℂ)
  set X : ℝ × ℝ → Fin d → ℂ := fun p =>
    fderivWithin ℝ f strip p (1, 0) + A p (fderivWithin ℝ f strip p (0, 1)) + B p (f p)
  have hder : ∀ {g : ℝ × ℝ → Fin d → ℂ} {σ : ℤˣ}, EndLimit g (fun _ => 0) σ → ∀ v : ℝ × ℝ,
      EndLimit (fun p => fderivWithin ℝ g strip p v) (fun _ => 0) σ := fun hg v =>
    (hg.fderivWithin_apply v).congr_limit fun s _ => by simp
  have hadd : ∀ {g g' : ℝ × ℝ → Fin d → ℂ} {σ : ℤˣ}, EndLimit g (fun _ => 0) σ →
      EndLimit g' (fun _ => 0) σ → EndLimit (fun p => g p + g' p) (fun _ => 0) σ := fun hg hg' =>
    (hg.add hg').congr_limit fun _ _ => (add_zero 0).symm
  refine mem_triangleTargets_iff.2 ⟨fun p hp => triangleFieldOperator_of_notMem A B f hp, ?_,
    fun σ => ?_, ?_⟩
  · have hD : ∀ v, ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ f strip p v) triangleStrip := fun v =>
      ((hus.fderivWithin uniqueDiffOn_triangleStrip le_rfl).clm_apply contDiffOn_const).congr
        fun p hp => by rw [fderivWithin_triangleStrip f hp]
    have hρ : ContDiffOn ℝ ∞ triangleWeight triangleStrip := fun p hp =>
      (contDiffAt_triangleWeight hp.2).contDiffWithinAt
    exact (hρ.smul (((hD (1, 0)).add (h.contDiffOn_lead.clm_apply (hD (0, 1)))).add
      (h.contDiffOn_zero.clm_apply hus))).congr fun p hp => triangleFieldOperator_apply A B f hp
  · obtain ⟨T, hA, hB⟩ := h.stripBounds σ
    refine ((endLimit_triangleWeight σ).1.smul (f := X) (hadd (hadd (hder (hue σ) (1, 0))
      ((hder (hue σ) (0, 1)).clm_apply hA)) ((hue σ).clm_apply hB))).congr (T₀ := 1)
        fun p hp ht => ?_
    exact triangleFieldOperator_apply A B f ⟨hp, fun h0 => by
      rw [mem_singleton_iff.1 h0] at ht
      simp at ht
      linarith⟩
  · obtain ⟨T, hA, hB⟩ := h.cornerBounds
    obtain ⟨l, -, hm, -⟩ := exists_endLimit_cornerFactor
    set Y : ℝ × ℝ → Fin d → ℂ := fun q => fderivWithin ℝ (f ∘ cornerPoint) strip q (1, 0) +
      A (cornerPoint q) (fderivWithin ℝ (f ∘ cornerPoint) strip q (0, 1)) +
        cornerField A B q (f (cornerPoint q))
    have hY : EndLimit Y (fun _ => 0) (-1) :=
      hadd (hadd (hder huc (1, 0)) ((hder huc (0, 1)).clm_apply hA)) (huc.clm_apply hB)
    have hre := hm.comp_contDiff (Φ := fun z : ℂ => z.re) reCLM.contDiff
    have him := hm.comp_contDiff (Φ := fun z : ℂ => -z.im) imCLM.contDiff.neg
    refine (hadd (hre.smul hY) (him.smul (hY.clm_apply hA))).congr (T₀ := 1) fun q hq ht => ?_
    have hτ : q.2 < 0 := by simp at ht; linarith
    have hx := (cornerPoint_mem hq hτ).1
    have key := cornerEquation (B := B) hq hτ (differentiableWithinAt_strip hus hx) (h.sq _ hx)
    simp only [Function.comp_apply, triangleFieldOperator_apply A B f hx, Y]
    rw [← key, neg_smul, ← sub_eq_add_neg, ← Punctured.cornerFactor_apply,
      Punctured.cornerFactor_cornerFactor (h.sq _ hx),
      div_mul_cancel₀ _ (cornerDerivative_ne_zero hτ)]
    simp [Punctured.cornerFactor_apply]

end FarFloer.Signs
