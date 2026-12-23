import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition
import Canon.CobordismGeneral.FramedFunctions.Proofs.Engine.Patch

/-!
# Validity along the axis of a fibre

In a fibre `ℝ × E` the first variable is an axis.  A family with a label is valid along the axis at
a point when the derivative along the axis, with its first two derivatives along the axis and the
label, forms a good jet.  This is validity of the derivative on the line through the point, an
open condition, kept by small changes in a finite-dimensional space of functions.

## Main definitions

* `CobordismGeneral.FramedFunctions.axisDeriv`: the derivative along the axis.
* `CobordismGeneral.FramedFunctions.IsAxisValid`: validity along the axis.

## Main results

* `CobordismGeneral.FramedFunctions.isValidPoint_axisDeriv_iff`: it is validity on the line.
* `CobordismGeneral.FramedFunctions.eventually_forall_isAxisValid_add`: it is kept on compact sets.
-/

open Set Filter Canon.Bordism
open CobordismLow.DimensionTwo (IsGoodJet IsValidAt isOpen_setOf_isGoodJet)
open CobordismGeneral.Engine (linePoint lineParam IsValidPoint)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Type} [TopologicalSpace P]

/-- The derivative along the axis. -/
def axisDeriv (f : (ℝ × E) × P → ℝ) (q : (ℝ × E) × P) : ℝ := fibreDeriv f q (1, 0)

/-- The derivative along the axis and the label form a good jet along the axis. -/
def IsAxisValid (f g : (ℝ × E) × P → ℝ) (q : (ℝ × E) × P) : Prop :=
  IsGoodJet (axisDeriv f q) (axisDeriv (axisDeriv f) q) (axisDeriv (axisDeriv (axisDeriv f)) q)
    (g q)

variable {U W : Set ((ℝ × E) × P)} {f f' g g' : (ℝ × E) × P → ℝ} {q : (ℝ × E) × P}

/-- The derivative along the axis of a smooth family is smooth. -/
theorem isSmoothAlongFibres_axisDeriv (hU : IsOpen U) (hf : IsSmoothAlongFibres f U) :
    IsSmoothAlongFibres (axisDeriv f) U :=
  (hf.fibreDeriv hU).comp_left (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × E))

/-- The derivative along the axis only depends on the family near the point. -/
theorem eqOn_axisDeriv (hW : IsOpen W) (h : EqOn f' f W) : EqOn (axisDeriv f') (axisDeriv f) W :=
  fun _ hq ↦ DFunLike.congr_fun (eventuallyEq_slice_of_eqOn hW h hq).fderiv_eq _

/-- Validity along the axis only depends on the family near the point and the label at it. -/
theorem IsAxisValid.congr (h : IsAxisValid f g q) (hW : IsOpen W) (hq : q ∈ W) (hf : EqOn f' f W)
    (hg : g' q = g q) : IsAxisValid f' g' q := by
  have h₁ := eqOn_axisDeriv hW hf
  have h₂ := eqOn_axisDeriv hW h₁
  unfold IsAxisValid at *
  rwa [h₁ hq, h₂ hq, eqOn_axisDeriv hW h₂ hq, hg]

/-- The derivative of a family on the line through a point is the derivative along the axis. -/
theorem hasDerivAt_linePoint (hf : IsSmoothAlongFibres f U) (hq : q ∈ U) :
    HasDerivAt (fun u ↦ f (linePoint u (lineParam q))) (axisDeriv f q) q.1.1 :=
  HasFDerivAt.comp_hasDerivAt (l := fun e ↦ f (e, q.2)) (f := fun u : ℝ ↦ (u, q.1.2)) q.1.1
    (hf.hasFDerivAt hq) ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))

/-- Near a point the derivatives of a family on the line through it are those along the axis. -/
theorem eventuallyEq_deriv_linePoint (hU : IsOpen U) (hf : IsSmoothAlongFibres f U) (hq : q ∈ U) :
    deriv (fun u ↦ f (linePoint u (lineParam q))) =ᶠ[𝓝 q.1.1]
      fun u ↦ axisDeriv f (linePoint u (lineParam q)) := by
  have hc : Continuous fun u : ℝ ↦ linePoint u (lineParam q) := by
    unfold linePoint lineParam
    fun_prop
  filter_upwards [(hU.preimage hc).eventually_mem (show q.1.1 ∈ _ from hq)] with u hu
  exact (hasDerivAt_linePoint hf (q := linePoint u (lineParam q)) hu).deriv

/-- Validity along the axis is validity on the line of the derivative along the axis. -/
theorem isValidPoint_axisDeriv_iff (hU : IsOpen U) (hf : IsSmoothAlongFibres f U) (hq : q ∈ U) :
    IsValidPoint (axisDeriv f) g q ↔ IsAxisValid f g q := by
  have hd := isSmoothAlongFibres_axisDeriv hU hf
  have hd' := isSmoothAlongFibres_axisDeriv hU hd
  change IsGoodJet (axisDeriv f q) _ _ (g q) ↔ _
  rw [(eventuallyEq_deriv_linePoint hU hd hq).deriv_eq,
    (hasDerivAt_linePoint hd' hq).deriv, (hasDerivAt_linePoint hd hq).deriv]
  rfl

section Perturbation

variable {ι : Type} [Fintype ι]

/-- The derivative along the axis of a sum with coefficients depending on the parameter. -/
theorem axisDeriv_add_sum (hf : IsSmoothAlongFibres f U) {Φ : ι → (ℝ × E) × P → ℝ}
    (hΦ : ∀ j, IsSmoothAlongFibres (Φ j) U) (c : P → ι → ℝ) (hq : q ∈ U) :
    axisDeriv (fun q ↦ f q + ∑ j, c q.2 j * Φ j q) q =
      axisDeriv f q + ∑ j, c q.2 j * axisDeriv (Φ j) q := by
  have h := (hf.hasFDerivAt hq).fun_add (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    ((hΦ j).hasFDerivAt hq).const_mul (c q.2 j))
  change fderiv ℝ (fun e ↦ f (e, q.2) + ∑ j, c q.2 j * Φ j (e, q.2)) q.1 (1, 0) = _
  rw [h.fderiv]
  simp [axisDeriv]

/-- The jets along the axis of a sum with coefficients depending on the parameter. -/
theorem eqOn_axisDeriv_add_sum (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
    {Φ : ι → (ℝ × E) × P → ℝ} (hΦ : ∀ j, IsSmoothAlongFibres (Φ j) U) (c : P → ι → ℝ) :
    EqOn (axisDeriv fun q ↦ f q + ∑ j, c q.2 j * Φ j q)
        (fun q ↦ axisDeriv f q + ∑ j, c q.2 j * axisDeriv (Φ j) q) U ∧
      EqOn (axisDeriv (axisDeriv fun q ↦ f q + ∑ j, c q.2 j * Φ j q))
        (fun q ↦ axisDeriv (axisDeriv f) q + ∑ j, c q.2 j * axisDeriv (axisDeriv (Φ j)) q) U ∧
      EqOn (axisDeriv (axisDeriv (axisDeriv fun q ↦ f q + ∑ j, c q.2 j * Φ j q)))
        (fun q ↦ axisDeriv (axisDeriv (axisDeriv f)) q +
          ∑ j, c q.2 j * axisDeriv (axisDeriv (axisDeriv (Φ j))) q) U := by
  have hf₁ := isSmoothAlongFibres_axisDeriv hU hf
  have hΦ₁ := fun j ↦ isSmoothAlongFibres_axisDeriv hU (hΦ j)
  have h₁ : EqOn (axisDeriv fun q ↦ f q + ∑ j, c q.2 j * Φ j q)
      (fun q ↦ axisDeriv f q + ∑ j, c q.2 j * axisDeriv (Φ j) q) U :=
    fun q hq ↦ axisDeriv_add_sum hf hΦ c hq
  have h₂ := (eqOn_axisDeriv hU h₁).trans fun q hq ↦ axisDeriv_add_sum hf₁ hΦ₁ c hq
  exact ⟨h₁, h₂, (eqOn_axisDeriv hU h₂).trans fun q hq ↦ axisDeriv_add_sum
    (isSmoothAlongFibres_axisDeriv hU hf₁) (fun j ↦ isSmoothAlongFibres_axisDeriv hU (hΦ₁ j)) c hq⟩

/-- Validity on a compact set survives adding finitely many functions with small coefficients. -/
theorem eventually_forall_isAxisValid_add (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
    (hg : ContinuousOn g U) {Φ : ι → (ℝ × E) × P → ℝ} (hΦ : ∀ j, IsSmoothAlongFibres (Φ j) U)
    {V : Set ((ℝ × E) × P)} (hV : IsCompact V) (hVU : V ⊆ U)
    (hv : ∀ q ∈ V, IsAxisValid f g q) :
    ∃ δ > 0, ∀ c : P → ι → ℝ, (∀ s, ‖c s‖ < δ) →
      ∀ q ∈ V, IsAxisValid (fun q ↦ f q + ∑ j, c q.2 j * Φ j q) g q := by
  let jet : (ι → ℝ) × ((ℝ × E) × P) → ℝ × ℝ × ℝ × ℝ := fun w ↦
    (axisDeriv f w.2 + ∑ j, w.1 j * axisDeriv (Φ j) w.2,
      axisDeriv (axisDeriv f) w.2 + ∑ j, w.1 j * axisDeriv (axisDeriv (Φ j)) w.2,
      axisDeriv (axisDeriv (axisDeriv f)) w.2 +
        ∑ j, w.1 j * axisDeriv (axisDeriv (axisDeriv (Φ j))) w.2, g w.2)
  have hlin : ∀ {a : (ℝ × E) × P → ℝ} {b : ι → (ℝ × E) × P → ℝ}, IsSmoothAlongFibres a U →
      (∀ j, IsSmoothAlongFibres (b j) U) →
      ContinuousOn (fun w : (ι → ℝ) × ((ℝ × E) × P) ↦ a w.2 + ∑ j, w.1 j * b j w.2)
        (univ ×ˢ U) := fun {a b} ha hb ↦
    (ha.continuousOn.comp continuousOn_snd fun w hw ↦ hw.2).add
      (continuousOn_finsetSum _ fun j _ ↦
        ((continuous_apply j).comp continuous_fst).continuousOn.mul
        ((hb j).continuousOn.comp continuousOn_snd fun w hw ↦ hw.2))
  have hd := fun {a : (ℝ × E) × P → ℝ} (ha : IsSmoothAlongFibres a U) ↦
    isSmoothAlongFibres_axisDeriv hU ha
  have hjet : ContinuousOn jet (univ ×ˢ U) :=
    (hlin (hd hf) fun j ↦ hd (hΦ j)).prodMk ((hlin (hd (hd hf)) fun j ↦ hd (hd (hΦ j))).prodMk
      ((hlin (hd (hd (hd hf))) fun j ↦ hd (hd (hd (hΦ j)))).prodMk
        (hg.comp continuousOn_snd fun w hw ↦ hw.2)))
  have hev : ∀ᶠ c in 𝓝 (0 : ι → ℝ), ∀ q ∈ V,
      jet (c, q) ∈ {j : ℝ × ℝ × ℝ × ℝ | IsGoodJet j.1 j.2.1 j.2.2.1 j.2.2.2} :=
    hV.eventually_forall_of_forall_eventually fun q hq ↦
      (hjet.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hVU hq⟩)).eventually_mem
        (isOpen_setOf_isGoodJet.mem_nhds (show jet (0, q) ∈ _ by
          simp only [jet, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
          exact hv q hq))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun c hc q hq ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := eqOn_axisDeriv_add_sum hU hf hΦ c
  unfold IsAxisValid
  rw [h₁ (hVU hq), h₂ (hVU hq), h₃ (hVU hq)]
  exact hδ' (by simpa [dist_zero_right] using hc q.2) q hq

end Perturbation

end CobordismGeneral.FramedFunctions
