/-
The kernels of the glued exponent; glued states are states.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.KernelTerm
import Canon.Lemmas.FieldTheory.BVBFV.Glued.GluedLinearForms

/-!
# The kernels of the glued exponent

On pairs of boundary fields of the glued manifold the exponent of the glued state is `i/ħ` times
the functional of a smooth kernel: the propagators of the two pieces and their composite along the
seam.  A residual field followed by a boundary field gives the functional of a smooth form.  Hence
the exponent is regular and glued states are states.

## Main results

* `BVBFV.BoundaryGluing.exists_gluedKernel`: pairs of boundary fields.
* `BVBFV.BoundaryGluing.isRegular_gluedExponent`, `BVBFV.BoundaryGluing.isState_of_isGluedState`.
-/

open scoped Manifold ContDiff
open Manifold Module Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {Q : PolarisedManifold n} (H : GaugeFixing Q)

/-- The effective action vanishes on two `𝔸`-fields and on two `𝔹`-fields. -/
theorem effectiveAction_same_part (k l : ℕ) :
    (∀ (a : formsOn Q Q.aPart k) (a' : formsOn Q Q.aPart l),
      effectiveAction H [⟨Sum.inr (Sum.inl k), a⟩, ⟨Sum.inr (Sum.inl l), a'⟩] = 0) ∧
    ∀ (b : formsOn Q Q.bPart k) (b' : formsOn Q Q.bPart l),
      effectiveAction H [⟨Sum.inr (Sum.inr k), b⟩, ⟨Sum.inr (Sum.inr l), b'⟩] = 0 :=
  ⟨fun a a' => show (0 : ℝ) + _ * 0 = 0 by simp, fun b b' => show (0 : ℝ) + _ * 0 = 0 by simp⟩

/-- The effective action on a `𝔹`- and an `𝔸`-field: the boundary kernel. -/
theorem effectiveAction_bField_aField {k r : ℕ} (b : formsOn Q Q.bPart k)
    (a : formsOn Q Q.aPart r) :
    effectiveAction H [⟨Sum.inr (Sum.inr k), b⟩, ⟨Sum.inr (Sum.inl r), a⟩] =
      (-1) ^ (n + 1) * (-1) ^ ((k + n) * (1 + r)) *
        boundaryKernelIntegral H.propagator b.1 a.1 := by
  show _ + _ * (0 : ℝ) = _
  rw [mul_zero, add_zero]
  rfl

namespace BoundaryGluing

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {ħ : ℝ} (hħ : ħ ≠ 0)

/-- The joining term vanishes if the first entry is killed by the seam fields. -/
theorem cross_eq_zero_of_seam {x : (stateFields P₁).Point}
    (h : ∀ (q : ℕ) (β : formsOn P₁ (range G.seam₁) q),
      effectiveAction G₁ [seamFieldB G β, x] = 0) (y : (stateFields P₂).Point) :
    (G.seamData G₁ G₂ ħ hħ).cross x y = 0 :=
  Finset.sum_eq_zero fun q _ => by
    rw [G.partner_eq_zero G₁ G₂ hħ (h q),
      (G.seamData G₁ G₂ ħ hħ).apply_second_zero (G.seamData G₁ G₂ ħ hħ).quadratic₂.1, mul_zero]

/-- The exponent vanishes on two `𝔸`-fields. -/
theorem gluedExponent_aField_aField {q r : ℕ} (α : formsOn P P.aPart q)
    (α' : formsOn P P.aPart r) :
    G.gluedExponent G₁ G₂ hħ [⟨Sum.inr (Sum.inl q), α⟩, ⟨Sum.inr (Sum.inl r), α'⟩] = 0 := by
  have hc : ∀ x (l : ℕ) (a : formsOn P P.aPart l), (G.seamData G₁ G₂ ħ hħ).cross x
      (G.rightRestriction ⟨Sum.inr (Sum.inl l), a⟩) = 0 :=
    fun x l a => G.cross_eq_zero G₁ G₂ hħ x fun k J => (effectiveAction_same_part G₂ k l).1 J _
  have e₁ : effectiveAction G₁ [G.leftRestriction ⟨Sum.inr (Sum.inl q), α⟩,
      G.leftRestriction ⟨Sum.inr (Sum.inl r), α'⟩] = 0 := (effectiveAction_same_part G₁ q r).1 _ _
  have e₂ : effectiveAction G₂ [G.rightRestriction ⟨Sum.inr (Sum.inl q), α⟩,
      G.rightRestriction ⟨Sum.inr (Sum.inl r), α'⟩] = 0 := (effectiveAction_same_part G₂ q r).1 _ _
  rw [G.gluedExponent_pair, hc _ r α', hc _ q α, e₁, e₂]
  simp

/-- The exponent vanishes on two `𝔹`-fields. -/
theorem gluedExponent_bField_bField {q r : ℕ} (β : formsOn P P.bPart q)
    (β' : formsOn P P.bPart r) :
    G.gluedExponent G₁ G₂ hħ [⟨Sum.inr (Sum.inr q), β⟩, ⟨Sum.inr (Sum.inr r), β'⟩] = 0 := by
  have hc : ∀ (l : ℕ) (b : formsOn P P.bPart l) y, (G.seamData G₁ G₂ ħ hħ).cross
      (G.leftRestriction ⟨Sum.inr (Sum.inr l), b⟩) y = 0 :=
    fun l b => G.cross_eq_zero_of_seam G₁ G₂ hħ fun k ψ =>
      (effectiveAction_same_part G₁ k l).2 _ _
  have e₁ : effectiveAction G₁ [G.leftRestriction ⟨Sum.inr (Sum.inr q), β⟩,
      G.leftRestriction ⟨Sum.inr (Sum.inr r), β'⟩] = 0 := (effectiveAction_same_part G₁ q r).2 _ _
  have e₂ : effectiveAction G₂ [G.rightRestriction ⟨Sum.inr (Sum.inr q), β⟩,
      G.rightRestriction ⟨Sum.inr (Sum.inr r), β'⟩] = 0 := (effectiveAction_same_part G₂ q r).2 _ _
  rw [G.gluedExponent_pair, hc q β, hc r β', e₁, e₂]
  simp

/-- The exponent on a `𝔹`- and an `𝔸`-field through the boundary kernels, the second piece also
getting the seam field which represents the kernel of the first. -/
theorem gluedExponent_bField_aField {p q : ℕ} (hpq : p + q = n) (β : formsOn P P.bPart p)
    (α : formsOn P P.aPart q) (J : formsOn P₂ (range G.seam₂) q)
    (hJ : ∀ ψ : formsOn P₁ (range G.seam₁) p, boundaryKernelIntegral G₁.propagator ψ.1
      (G.restrictLeft G.outer_aPart_left q α).1 =
        (-1 : ℝ) ^ (1 + n * (1 + q)) * seamIntegral G ψ J) :
    G.gluedExponent G₁ G₂ hħ [⟨Sum.inr (Sum.inr p), β⟩, ⟨Sum.inr (Sum.inl q), α⟩] =
      Complex.I / ħ * (((-1) ^ (n + 1) * (-1) ^ ((p + n) * (1 + q)) *
        (boundaryKernelIntegral G₁.propagator (G.restrictLeft G.outer_bPart_left p β).1
            (G.restrictLeft G.outer_aPart_left q α).1 +
          (boundaryKernelIntegral G₂.propagator (G.restrictRight G.outer_bPart_right p β).1
              (G.restrictRight G.outer_aPart_right q α).1 +
            boundaryKernelIntegral G₂.propagator (G.restrictRight G.outer_bPart_right p β).1
              J.1)) : ℝ) : ℂ) := by
  set y : (gluedFields G).Point := ⟨Sum.inr (Sum.inr p), β⟩
  set x : (gluedFields G).Point := ⟨Sum.inr (Sum.inl q), α⟩
  set w : PairResidual P₁ P₂ (1 - (q : ℤ)) := 0
  have hw : G.gluedExponent G₁ G₂ hħ [y, leftPoint _ w] = 0 :=
    G.gluedExponent_zero_right G₁ G₂ hħ _ _
  have he := G.gluedExponent_add_eq G₁ G₂ hħ y α w rfl J fun p' hp' ψ => ?_
  · have e₁ : effectiveAction G₁ [G.leftRestriction y, leftPoint _ w.1] = 0 :=
      effectiveAction_bField_of_fst_eq_zero G₁ (G.restrictLeft G.outer_bPart_left p β) rfl
    have e₂ : effectiveAction G₂ [G.rightRestriction y, leftPoint _ w.2] = 0 :=
      effectiveAction_bField_of_fst_eq_zero G₂ (G.restrictRight G.outer_bPart_right p β) rfl
    have e₃ : effectiveAction G₁ [G.leftRestriction y, G.leftRestriction x] = _ :=
      effectiveAction_bField_aField G₁ (G.restrictLeft G.outer_bPart_left p β)
        (G.restrictLeft G.outer_aPart_left q α)
    have e₄ : effectiveAction G₂ [G.rightRestriction y, G.rightRestriction x] = _ :=
      effectiveAction_bField_aField G₂ (G.restrictRight G.outer_bPart_right p β)
        (G.restrictRight G.outer_aPart_right q α)
    have e₅ : effectiveAction G₂ [G.rightRestriction y, seamFieldA G J] =
        (-1) ^ (n + 1) * (-1) ^ ((p + n) * (1 + q)) * boundaryKernelIntegral G₂.propagator
          (G.restrictRight G.outer_bPart_right p β).1 J.1 :=
      effectiveAction_bField_aField G₂ (G.restrictRight G.outer_bPart_right p β)
        (G.seamInclusionA q J)
    rw [hw, add_zero, e₁, e₂, e₃, e₄, e₅] at he
    rw [he]
    refine congrArg (fun z : ℂ => Complex.I / (ħ : ℂ) * z) (congrArg Complex.ofReal ?_)
    ring
  · obtain rfl : p' = p := by omega
    rw [show effectiveAction G₁ [seamFieldB G ψ, leftPoint _ w.1] = 0 from
        effectiveAction_bField_of_fst_eq_zero G₁ _ rfl, add_zero,
      show effectiveAction G₁ [seamFieldB G ψ, G.leftRestriction x] = _ from
        effectiveAction_bField_aField G₁ _ (G.restrictLeft G.outer_aPart_left q α)]
    show _ * boundaryKernelIntegral G₁.propagator ψ.1 _ = _
    rw [hJ ψ, ← mul_assoc, ← pow_add, ← pow_add]
    refine congrArg (· * _) (neg_one_pow_congr ?_)
    rw [show n + 1 + (p' + n) * (1 + q) + (1 + n * (1 + q)) =
      n + p' * (1 + q) + 2 * (1 + n * (1 + q)) by ring]
    simp [Nat.even_add]

/-- **On pairs of boundary fields the exponent is `i/ħ` times the functional of a kernel.** -/
theorem exists_gluedKernel :
    ∃ k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ,
      IsSmoothForm ((𝓡 n).prod (𝓡 n)) k ∧ (∀ z ∉ P.bPart ×ˢ P.aPart, k z = 0) ∧
      ∀ (j j' : (boundaryFields P).Index) (v : (boundaryFields P).space j)
        (w : (boundaryFields P).space j'),
        G.gluedExponent G₁ G₂ hħ [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] =
          Complex.I / ħ * kernelTermFunctional (PairResidual P₁ P₂) k
            [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] := by
  obtain ⟨K, hK, hK0, hKi⟩ := G.exists_seamKernel G₁ G₂
  have hl : ContMDiff (𝓡 n) (𝓡 n) ∞ (Sum.inl : P₁.N → P₁.N ⊕ P₂.N) := ContMDiff.inl
  have hr : ContMDiff (𝓡 n) (𝓡 n) ∞ (Sum.inr : P₂.N → P₁.N ⊕ P₂.N) := ContMDiff.inr
  have ol := Orientation.preserves_inl P₁.boundaryOrientation P₂.boundaryOrientation
  have or' := Orientation.preserves_inr P₁.boundaryOrientation P₂.boundaryOrientation
  obtain ⟨k₁, hk₁, hk₁0, hk₁i⟩ := G.exists_outerKernel hl hl Sum.inl_injective Sum.inl_injective
    ol ol G₁.isPropagator.isSmoothForm_boundaryPart fun w₁ w₂ x y h₁ h₂ h =>
      boundaryPart_eq_zero _ (h.imp (G.outer_aPart_left w₁ x h₁) (G.outer_bPart_left w₂ y h₂))
  obtain ⟨k₂, hk₂, hk₂0, hk₂i⟩ := G.exists_outerKernel hr hr Sum.inr_injective Sum.inr_injective
    or' or' G₂.isPropagator.isSmoothForm_boundaryPart fun w₁ w₂ x y h₁ h₂ h =>
      boundaryPart_eq_zero _ (h.imp (G.outer_aPart_right w₁ x h₁) (G.outer_bPart_right w₂ y h₂))
  obtain ⟨k₃, hk₃, hk₃0, hk₃i⟩ := G.exists_outerKernel hr hl Sum.inr_injective Sum.inl_injective
    or' ol hK fun w₁ w₂ x y h₁ h₂ h =>
      hK0 x y (h.imp (G.outer_aPart_right w₁ x h₁) (G.outer_bPart_left w₂ y h₂))
  have hk : IsSmoothForm ((𝓡 n).prod (𝓡 n)) (k₁ + (k₂ + k₃)) := hk₁.add (hk₂.add hk₃)
  have hBA : ∀ (p q : ℕ) (β : formsOn P P.bPart p) (α : formsOn P P.aPart q),
      G.gluedExponent G₁ G₂ hħ [⟨Sum.inr (Sum.inr p), β⟩, ⟨Sum.inr (Sum.inl q), α⟩] =
        Complex.I / ħ * kernelTermFunctional (PairResidual P₁ P₂) (k₁ + (k₂ + k₃))
          [⟨Sum.inr (Sum.inr p), β⟩, ⟨Sum.inr (Sum.inl q), α⟩] := by
    intro p q β α
    by_cases hpq : p + q = n
    swap
    · rw [G.gluedExponent_eq_zero_of_degree G₁ G₂ hħ ⟨Sum.inr (Sum.inr p), β⟩
          ⟨Sum.inr (Sum.inl q), α⟩ (show (n : ℤ) - 1 - p + (1 - q) ≠ 0 by omega),
        show kernelTermFunctional (PairResidual P₁ P₂) (k₁ + (k₂ + k₃)) _ = 0 from
          hasDegree_kernelTermFunctional [_, _] (by
            show (n : ℤ) - 1 - p + (1 - q + 0) ≠ (n : ℤ) - n
            omega), mul_zero]
    obtain ⟨J, hJ, hJi⟩ := hKi p q hpq (G.restrictRight G.outer_bPart_right p β)
      (G.restrictLeft G.outer_aPart_left q α)
    rw [G.gluedExponent_bField_aField G₁ G₂ hħ hpq β α J hJ, hJi,
      boundaryKernelIntegral_eq_boundaryPart _ (formsOn_bPart_apply _)
        (G.restrictLeft G.outer_aPart_left q α).2.2,
      boundaryKernelIntegral_eq_boundaryPart _ (formsOn_bPart_apply _)
        (G.restrictRight G.outer_aPart_right q α).2.2]
    refine congrArg (fun z : ℂ => Complex.I / (ħ : ℂ) * z) (congrArg Complex.ofReal ?_)
    show _ = (-1) ^ (n + 1) * (-1) ^ ((p + n) * (1 + q) + (n + n) * q) *
      pairIntegral (k₁ + (k₂ + k₃)) β.1 α.1 + _ * 0
    rw [pairIntegral_add hk₁ (hk₂.add hk₃) β.2.1 α.2.1, pairIntegral_add hk₂ hk₃ β.2.1 α.2.1,
      hk₁i, hk₂i, hk₃i, pow_add _ ((p + n) * (1 + q)),
      Even.neg_one_pow ⟨n * q, add_mul n n q⟩, mul_one, mul_zero, add_zero]
    rfl
  refine ⟨_, hk, fun z hz => ?_, ?_⟩
  · have h : z.1 ∈ P.aPart ∨ z.2 ∈ P.bPart := by
      by_cases h1 : z.1 ∈ P.aPart
      · exact Or.inl h1
      · exact Or.inr fun h2 => hz ⟨h1, h2⟩
    rw [Pi.add_apply, Pi.add_apply, hk₁0 z h, hk₂0 z h, hk₃0 z h, add_zero, add_zero]
  have hcomm : ∀ x y : (gluedFields G).Point, G.gluedExponent G₁ G₂ hħ [x, y] =
      koszulSign ℂ ((gluedFields G).degree x.1) ((gluedFields G).degree y.1) *
        G.gluedExponent G₁ G₂ hħ [y, x] :=
    (G.isQuadratic_gluedExponent G₁ G₂ hħ).1.2.2 [] []
  intro j j' v w
  rcases j with q | p <;> rcases j' with r | r
  · refine (G.gluedExponent_aField_aField G₁ G₂ hħ v w).trans ?_
    simp [kernelTermFunctional, orderedKernelTerm]
  · refine (hcomm ⟨Sum.inr (Sum.inl q), v⟩ ⟨Sum.inr (Sum.inr r), w⟩).trans ?_
    rw [hBA r q w v]
    refine (mul_left_comm _ _ _).trans (congrArg _ ?_)
    exact ((kernelTermFunctional_mem hk).2.2 [] [] _ _).symm
  · exact hBA p r v w
  · refine (G.gluedExponent_bField_bField G₁ G₂ hħ v w).trans ?_
    simp [kernelTermFunctional, orderedKernelTerm]

/-- **The exponent of a glued state is a regular functional.** -/
theorem isRegular_gluedExponent : IsRegular (G.gluedExponent G₁ G₂ hħ) := by
  refine (isRegular_iff _).2 ⟨(G.isQuadratic_gluedExponent G₁ G₂ hħ).1, fun r m i => ?_⟩
  by_cases hlen : r.length + m = 2
  swap
  · convert (kernelFunctions i).zero_mem using 1
    funext β
    exact (G.isQuadratic_gluedExponent G₁ G₂ hħ).2.2 _ (by simpa [residualList] using hlen)
  rcases m with _ | _ | _ | m
  · exact mem_kernelFunctions_zero i _
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (show r.length = 1 by omega)
    obtain ⟨⟨g⟩, v⟩ := x
    obtain ⟨p, α, hα, -, -, hvα⟩ := G.exists_linearB_gluedExponent G₁ G₂ hħ
      (((v.1.1, 0), (v.2.1, 0)) : PairResidual P₁ P₂ g) rfl rfl
    obtain ⟨q, β, hβ, -, -, hvβ⟩ := G.exists_linearA_gluedExponent G₁ G₂ hħ
      (((0, v.1.2), (0, v.2.2)) : PairResidual P₁ P₂ g) rfl rfl
    convert (kernelFunctions i).smul_mem (Complex.I / ħ) ((kernelFunctions i).add_mem
      (hasKernels_linearB (V := PairResidual P₁ P₂) hα [] 1 i)
      (hasKernels_linearA (V := PairResidual P₁ P₂) hβ [] 1 i)) using 1
    funext b
    show G.gluedExponent G₁ G₂ hħ [leftPoint _ v, ⟨Sum.inr (i 0), b 0⟩] = Complex.I / ħ *
      (linearB _ α [⟨Sum.inr (i 0), b 0⟩] + linearA _ β [⟨Sum.inr (i 0), b 0⟩])
    rw [mul_add, ← hvα, ← hvβ]
    refine Eq.trans ?_ ((G.isQuadratic_gluedExponent G₁ G₂ hħ).1.1 [] [_] (Sum.inl ⟨g⟩) _ _)
    refine congrArg (fun u : PairResidual P₁ P₂ g =>
      G.gluedExponent G₁ G₂ hħ [leftPoint _ u, ⟨Sum.inr (i 0), b 0⟩]) ?_
    show v = ((v.1.1 + 0, 0 + v.1.2), (v.2.1 + 0, 0 + v.2.2))
    simp only [add_zero, zero_add]
    rfl
  · obtain rfl := List.length_eq_zero_iff.1 (show r.length = 0 by omega)
    obtain ⟨k, hk, -, hval⟩ := G.exists_gluedKernel G₁ G₂ hħ
    convert (kernelFunctions i).smul_mem (Complex.I / ħ)
      (hasKernels_kernelTermFunctional (V := PairResidual P₁ P₂) hk [] 2 i) using 1
    funext β
    exact hval _ _ (β 0) (β 1)
  · omega

include hħ in
/-- **Glued states of perturbative states are states.** -/
theorem isState_of_isGluedState {T₁ : GradedBasis (ResidualFields P₁) → ℂ}
    {T₂ : GradedBasis (ResidualFields P₂) → ℂ}
    {Ψ : GradedBasis (PairResidual P₁ P₂) → List (gluedFields G).Point → ℂ}
    (hΨ : IsGluedState G ħ (perturbativeState G₁ ħ T₁) (perturbativeState G₂ ħ T₂) Ψ) :
    IsState Ψ := by
  obtain ⟨c, hc⟩ := G.exists_gluedState_eq_exp G₁ G₂ hħ hΨ
  exact ⟨hΨ.1, fun e => hc e ▸ ((G.isRegular_gluedExponent G₁ G₂ hħ).exp.smul _).isDistributional⟩

end BoundaryGluing

end BVBFV
