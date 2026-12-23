/-
The derivatives of the glued exponent along residual fields of one kind.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.LinearTerm
import Canon.Lemmas.FieldTheory.BVBFV.Glued.GluedPeriods
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Pushforward
import Canon.Lemmas.FieldTheory.BVBFV.Glued.SeamKernel

/-!
# The linear forms of the glued exponent

As a function of one boundary field, the effective action against a fixed entry is the integral
with a smooth form.  So along a residual field of the first kind the derivative of the glued
exponent is `i/ħ` times a linear functional of the `𝔹`-fields, given by a smooth form supported
on `∂₂M`, and along one of the second kind a linear functional of the `𝔸`-fields.

## Main results

* `BVBFV.GaugeFixing.exists_boundaryWedgeIntegral_eq_aField`: the action on an `𝔸`-field.
* `BVBFV.BoundaryGluing.exists_linearB_gluedExponent`: the first kind.
* `BVBFV.BoundaryGluing.exists_linearA_gluedExponent`: the second kind.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology Module Set Function Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

open Classical in
/-- A smooth form set to zero off an open and closed set is smooth. -/
theorem isSmoothForm_indicator {s : Set P.N} (hs : IsClopen s) {k : ℕ}
    {θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (hθ : IsSmoothForm (𝓡 n) θ) :
    IsSmoothForm (𝓡 n) (fun x => if x ∈ s then θ x else 0) := by
  refine isSmoothForm_of_forall_contDiffWithinAt fun z => ?_
  set e := extChartAt (𝓡 n) z
  by_cases hz : z ∈ s
  · refine (hθ z _ (mem_extChartAt_target z) |>.mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin z)).congr_of_eventuallyEq_of_mem
      (formInChart_eventuallyEq_of_eventuallyEq z (mem_extChartAt_target z) ?_) (mem_range_self _)
    rw [e.left_inv (mem_extChartAt_source z)]
    filter_upwards [hs.isOpen.mem_nhds hz] with y hy
    exact if_pos hy
  · refine (isSmoothForm_zero z _ (mem_extChartAt_target z) |>.mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin z)).congr_of_eventuallyEq_of_mem
      (formInChart_eventuallyEq_of_eventuallyEq z (mem_extChartAt_target z) ?_) (mem_range_self _)
    rw [e.left_inv (mem_extChartAt_source z)]
    filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hz] with y hy
    exact if_neg hy

/-- The boundary integral is homogeneous in the second form. -/
theorem boundaryWedgeIntegral_smul_right {p r : ℕ}
    (β : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ) (c : ℝ)
    (θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ) :
    boundaryWedgeIntegral β (c • θ) = c * boundaryWedgeIntegral β θ :=
  integral_wedgeForms_smul_right _ c _ _

/-- The boundary integral is homogeneous in the first form. -/
theorem boundaryWedgeIntegral_smul_left {p r : ℕ} (c : ℝ)
    (θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ)
    (α : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ) :
    boundaryWedgeIntegral (c • θ) α = c * boundaryWedgeIntegral θ α :=
  integral_wedgeForms_smul_left _ c _ _

/-- The boundary integral is additive in the second form. -/
theorem boundaryWedgeIntegral_add_right {p r : ℕ}
    {β : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ}
    {θ θ' : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 n) β)
    (hθ : IsSmoothForm (𝓡 n) θ) (hθ' : IsSmoothForm (𝓡 n) θ') :
    boundaryWedgeIntegral β (θ + θ') =
      boundaryWedgeIntegral β θ + boundaryWedgeIntegral β θ' :=
  integral_wedgeForms_add_right _ hβ hθ hθ'

/-- The boundary integral is additive in the first form. -/
theorem boundaryWedgeIntegral_add_left {p r : ℕ}
    {θ θ' : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ}
    {α : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ} (hθ : IsSmoothForm (𝓡 n) θ)
    (hθ' : IsSmoothForm (𝓡 n) θ') (hα : IsSmoothForm (𝓡 n) α) :
    boundaryWedgeIntegral (θ + θ') α =
      boundaryWedgeIntegral θ α + boundaryWedgeIntegral θ' α :=
  integral_wedgeForms_add_left _ hθ hθ' hα

/-- **As a function of an `𝔸`-field, the action against an entry** is the integral with one form
on the boundary. -/
theorem GaugeFixing.exists_boundaryWedgeIntegral_eq_aField (G : GaugeFixing P) {p r : ℕ}
    (hpr : r + p = n) (z : (stateFields P).Point) :
    ∃ θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) θ ∧
      ∀ α : formsOn P P.aPart p,
        effectiveAction G [⟨Sum.inr (Sum.inl p), α⟩, z] = boundaryWedgeIntegral θ α.1 := by
  have hzero : ∀ α : formsOn P P.aPart p, boundaryWedgeIntegral
      (0 : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ) α.1 = 0 := fun α => by
    rw [← zero_smul ℝ (0 : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ),
      boundaryWedgeIntegral_smul_left, zero_mul]
  obtain ⟨i | (i | i), v⟩ := z
  · obtain ⟨g⟩ := i
    by_cases hr : (r : ℤ) = (n : ℤ) - 1 - g
    · let k₀ : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g} := ⟨r, hr⟩
      refine ⟨(koszulSign ℝ (1 - (p : ℤ)) g * ((-1) ^ (n + 1) * (-1) ^ (r * (1 + p)))) •
          pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (G.repB r (v.2 k₀)).1.1,
        ((G.repB r (v.2 k₀)).1.2.1.pullback P.smooth_incl).const_smul _, fun α => ?_⟩
      show (0 : ℝ) + _ * orderedAction G ⟨Sum.inl ⟨g⟩, v⟩ _ = _
      rw [zero_add, boundaryWedgeIntegral_smul_left, mul_assoc (koszulSign ℝ _ _)]
      exact congrArg _ (finsum_eq_single _ k₀ fun k hk =>
        absurd (Subtype.ext (Nat.cast_injective (k.2.trans hr.symm))) hk)
    · refine ⟨0, isSmoothForm_zero, fun α => (hzero α).symm ▸ ?_⟩
      refine effectiveAction_eq_zero_of_degree G _ _ ?_
      show (1 : ℤ) - p + g ≠ 0
      omega
  · refine ⟨0, isSmoothForm_zero, fun α => (hzero α).symm ▸ ?_⟩
    show (0 : ℝ) + _ * 0 = 0
    rw [mul_zero, add_zero]
  · by_cases hi : i + p = n
    swap
    · refine ⟨0, isSmoothForm_zero, fun α => (hzero α).symm ▸ ?_⟩
      refine effectiveAction_eq_zero_of_degree G _ _ ?_
      show (1 : ℤ) - p + ((n : ℤ) - 1 - i) ≠ 0
      omega
    obtain rfl : i = r := by omega
    obtain ⟨Γ, hΓ, -, hint⟩ := exists_kernelForm_first G hpr v
    refine ⟨(koszulSign ℝ (1 - (p : ℤ)) ((n : ℤ) - 1 - i) *
      ((-1) ^ (n + 1) * (-1) ^ ((i + n) * (1 + p)))) • Γ, hΓ.const_smul _, fun α => ?_⟩
    show (0 : ℝ) + _ * orderedAction G ⟨Sum.inr (Sum.inr i), v⟩ _ = _
    rw [zero_add, boundaryWedgeIntegral_smul_left, mul_assoc (koszulSign ℝ _ _)]
    exact congrArg _ (congrArg _ (hint α))

namespace BoundaryGluing

variable {P₁ P₂ : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- Smooth forms on the boundaries of the pieces give one on a part of the boundary of the glued
manifold with the sum of the integrals. -/
theorem exists_outerFormOn {s : Set P.N} {s₁ : Set P₁.N} {s₂ : Set P₂.N} (hs : IsClopen s)
    (h₁ : ∀ w y, G.outer w = Sum.inl y → w ∈ s → y ∈ s₁)
    (h₂ : ∀ w y, G.outer w = Sum.inr y → w ∈ s → y ∈ s₂) {r : ℕ}
    {θ₁ : (x : P₁.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ}
    {θ₂ : (x : P₂.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ} (hθ₁ : IsSmoothForm (𝓡 n) θ₁)
    (hθ₂ : IsSmoothForm (𝓡 n) θ₂) :
    ∃ θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) θ ∧
      (∀ x ∉ s, θ x = 0) ∧ ∀ (p : ℕ) (ψ : formsOn P s p),
        boundaryWedgeIntegral ψ.1 θ =
          boundaryWedgeIntegral (G.restrictLeft h₁ p ψ).1 θ₁ +
            boundaryWedgeIntegral (G.restrictRight h₂ p ψ).1 θ₂ ∧
        boundaryWedgeIntegral θ ψ.1 =
          boundaryWedgeIntegral θ₁ (G.restrictLeft h₁ p ψ).1 +
            boundaryWedgeIntegral θ₂ (G.restrictRight h₂ p ψ).1 := by
  classical
  obtain ⟨γ, hγ, -, hint⟩ := G.exists_outerForm hθ₁ hθ₂
  refine ⟨fun x => if x ∈ s then γ x else 0, isSmoothForm_indicator hs hγ, fun x hx => if_neg hx,
    fun p ψ => ⟨Eq.trans ?_ (hint s p ψ).1, Eq.trans ?_ (hint s p ψ).2⟩⟩ <;>
  refine congrArg (integral (𝓡 n) P.boundaryOrientation) (funext fun x => ?_) <;>
  by_cases hx : x ∈ s
  · exact wedgeForms_apply_congr rfl (if_pos hx)
  · exact (BoundaryKernel.wedgeForms_eq_zero_left (ψ.2.2 x hx)).trans
      (BoundaryKernel.wedgeForms_eq_zero_left (ψ.2.2 x hx)).symm
  · exact wedgeForms_apply_congr (if_pos hx) rfl
  · exact (BoundaryKernel.wedgeForms_eq_zero_right (ψ.2.2 x hx)).trans
      (BoundaryKernel.wedgeForms_eq_zero_right (ψ.2.2 x hx)).symm

variable (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {ħ : ℝ} (hħ : ħ ≠ 0)

omit G in
/-- The effective action vanishes on a zero entry. -/
theorem effectiveAction_zero_right {Q : PolarisedManifold n} (G : GaugeFixing Q)
    (y : (stateFields Q).Point) (i : (stateFields Q).Index) :
    effectiveAction G [y, ⟨i, 0⟩] = 0 := by
  rw [← zero_smul ℝ (0 : (stateFields Q).space i)]
  exact ((effectiveAction_mem G).2.1 [y] [] i 0 0).trans (zero_smul ℝ _)

/-- The glued exponent on entries in the opposite order. -/
theorem gluedExponent_swap (x y : (gluedFields G).Point) :
    G.gluedExponent G₁ G₂ hħ [x, y] =
      ((koszulSign ℝ ((gluedFields G).degree x.1) ((gluedFields G).degree y.1) : ℝ) : ℂ) *
        G.gluedExponent G₁ G₂ hħ [y, x] := by
  rw [show ((koszulSign ℝ ((gluedFields G).degree x.1) ((gluedFields G).degree y.1) : ℝ) : ℂ) =
    koszulSign ℂ ((gluedFields G).degree x.1) ((gluedFields G).degree y.1) by simp [koszulSign]]
  exact (G.isQuadratic_gluedExponent G₁ G₂ hħ).1.2.2 [] [] x y

/-- The glued exponent vanishes on a zero entry. -/
theorem gluedExponent_zero_right (y : (gluedFields G).Point) (i : (gluedFields G).Index) :
    G.gluedExponent G₁ G₂ hħ [y, ⟨i, 0⟩] = 0 := by
  rw [← zero_smul ℝ (0 : (gluedFields G).space i)]
  exact ((G.isQuadratic_gluedExponent G₁ G₂ hħ).1.2.1 [y] [] i 0 0).trans (zero_smul ℝ _)

/-- The glued exponent vanishes on entries whose degrees are not opposite. -/
theorem gluedExponent_eq_zero_of_degree (x y : (gluedFields G).Point)
    (h : (gluedFields G).degree x.1 + (gluedFields G).degree y.1 ≠ 0) :
    G.gluedExponent G₁ G₂ hħ [x, y] = 0 :=
  G.hasDegree_gluedExponent G₁ G₂ hħ _ (by simpa [GradedSpace.listDegree] using h)

/-- **The derivative of the glued exponent along a residual field of the first kind** is `i/ħ`
times a linear functional of the `𝔹`-fields. -/
theorem exists_linearB_gluedExponent {g : ℤ} (v : PairResidual P₁ P₂ g) (hv₁ : v.1.2 = 0)
    (hv₂ : v.2.2 = 0) :
    ∃ (p : ℕ) (α : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ),
      IsSmoothForm (𝓡 n) α ∧ (∀ x ∉ P.bPart, α x = 0) ∧ ((p : ℤ) = 1 - g ∨ v = 0) ∧
      ∀ (j : (boundaryFields P).Index) (w : (boundaryFields P).space j),
        G.gluedExponent G₁ G₂ hħ [leftPoint _ v, ⟨Sum.inr j, w⟩] =
          Complex.I / ħ * linearB (PairResidual P₁ P₂) α [⟨Sum.inr j, w⟩] := by
  by_cases hg : g ≤ 1
  swap
  · have h0 : v = 0 := Prod.ext
      (Prod.ext (funext fun k => absurd k.2 (by have := Int.natCast_nonneg k.1; omega)) hv₁)
      (Prod.ext (funext fun k => absurd k.2 (by have := Int.natCast_nonneg k.1; omega)) hv₂)
    refine ⟨0, 0, isSmoothForm_zero, fun _ _ => rfl, Or.inr h0, fun j w => ?_⟩
    have hS : G.gluedExponent G₁ G₂ hħ [leftPoint _ v, ⟨Sum.inr j, w⟩] = 0 := by
      subst h0
      rw [G.gluedExponent_swap G₁ G₂ hħ]
      exact mul_eq_zero_of_right _ (G.gluedExponent_zero_right G₁ G₂ hħ _ (Sum.inl ⟨g⟩))
    rcases j with j | j
    · rw [hS]; exact (mul_zero _).symm
    · rw [hS]
      show (0 : ℂ) = _ * (boundaryWedgeIntegral _ _ : ℂ)
      rw [← zero_smul ℝ (0 : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ),
        boundaryWedgeIntegral_smul_right, zero_mul, Complex.ofReal_zero, mul_zero]
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, g = 1 - (p : ℤ) := ⟨(1 - g).toNat, by omega⟩
  refine ⟨p, ?_⟩
  have hA : ∀ (i : ℕ) (a : formsOn P P.aPart i),
      G.gluedExponent G₁ G₂ hħ [leftPoint _ v, ⟨Sum.inr (Sum.inl i), a⟩] = 0 := fun i a => by
    rw [G.gluedExponent_swap G₁ G₂ hħ, G.gluedExponent_pair]
    have hc₁ : (G.seamData G₁ G₂ ħ hħ).cross (G.leftRestriction ⟨Sum.inr (Sum.inl i), a⟩)
        (G.rightRestriction (leftPoint _ v)) = 0 :=
      G.cross_eq_zero G₁ G₂ hħ _ fun r J => effectiveAction_aField_of_snd_eq_zero G₂ J hv₂
    have hc₂ : (G.seamData G₁ G₂ ħ hħ).cross (G.leftRestriction (leftPoint _ v))
        (G.rightRestriction ⟨Sum.inr (Sum.inl i), a⟩) = 0 :=
      G.cross_eq_zero G₁ G₂ hħ _ fun r J => show (0 : ℝ) + _ * 0 = 0 by simp
    rw [hc₁, hc₂]
    refine mul_eq_zero_of_right _ ?_
    show _ * (effectiveAction G₁ [⟨Sum.inr (Sum.inl i), _⟩, leftPoint _ v.1] : ℂ) + 0 +
      (_ * 0 + _ * (effectiveAction G₂ [⟨Sum.inr (Sum.inl i), _⟩, leftPoint _ v.2] : ℂ)) = 0
    rw [effectiveAction_aField_of_snd_eq_zero G₁ _ hv₁,
      effectiveAction_aField_of_snd_eq_zero G₂ _ hv₂]
    simp
  have hdeg : ∀ (i : ℕ) (b : formsOn P P.bPart i), i + p ≠ n →
      G.gluedExponent G₁ G₂ hħ [leftPoint _ v, ⟨Sum.inr (Sum.inr i), b⟩] = 0 := fun i b hi => by
    refine G.gluedExponent_eq_zero_of_degree G₁ G₂ hħ _ _ ?_
    show (1 : ℤ) - p + ((n : ℤ) - 1 - i) ≠ 0
    omega
  by_cases hp : p ≤ n
  swap
  · refine ⟨0, isSmoothForm_zero, fun _ _ => rfl, Or.inl (by omega), fun j w => ?_⟩
    rcases j with i | i
    · exact (hA i w).trans (mul_zero _).symm
    · refine (hdeg i w (by omega)).trans ?_
      show (0 : ℂ) = _ * (boundaryWedgeIntegral _ _ : ℂ)
      rw [boundaryWedgeIntegral_eq_zero_of_degree _ _ (by omega), Complex.ofReal_zero, mul_zero]
  obtain ⟨q, rfl⟩ : ∃ q : Fin (n + 1), n - (q : ℕ) = p := ⟨⟨n - p, by omega⟩, by simp; omega⟩
  let φ : formsOn P P.aPart (n - (q : ℕ)) := 0
  obtain ⟨J, hJ⟩ := G.exists_seamField G₁ (n - (q : ℕ))
    (G.leftRestriction ⟨Sum.inr (Sum.inl (n - (q : ℕ))), φ⟩) (leftPoint _ v.1)
  obtain ⟨θ₁, hθ₁, h₁⟩ := G₁.exists_boundaryWedgeIntegral_eq_bField q (leftPoint _ v.1)
  obtain ⟨θ₂, hθ₂, h₂⟩ := G₂.exists_boundaryWedgeIntegral_eq_bField q (leftPoint _ v.2)
  obtain ⟨θ₃, hθ₃, h₃⟩ := G₂.exists_boundaryWedgeIntegral_eq_bField q (seamFieldA G J)
  obtain ⟨θ, hθ, hθ0, hθi⟩ := G.exists_outerFormOn P.isClopen_aPart.compl
    G.outer_bPart_left G.outer_bPart_right hθ₁ (hθ₃.add hθ₂)
  set ε : ℝ := koszulSign ℝ (1 - ((n - (q : ℕ) : ℕ) : ℤ)) ((n : ℤ) - 1 - (q : ℕ))
  refine ⟨ε • θ, hθ.const_smul _, fun x hx => by rw [Pi.smul_apply, hθ0 x hx, smul_zero],
    Or.inl (by omega), fun j w => ?_⟩
  rcases j with i | i
  · exact (hA i w).trans (mul_zero _).symm
  by_cases hi : i = (q : ℕ)
  swap
  · refine (hdeg i w (by have := q.2; omega)).trans ?_
    show (0 : ℂ) = _ * (boundaryWedgeIntegral _ _ : ℂ)
    rw [boundaryWedgeIntegral_eq_zero_of_degree _ _ (by have := q.2; omega), Complex.ofReal_zero,
      mul_zero]
  subst hi
  let y : (gluedFields G).Point := ⟨Sum.inr (Sum.inr (q : ℕ)), w⟩
  have hmain := G.gluedExponent_add_eq G₁ G₂ hħ y φ v hv₂ J hJ
  have hzl : effectiveAction G₁ [G.leftRestriction y,
      G.leftRestriction ⟨Sum.inr (Sum.inl (n - (q : ℕ))), φ⟩] = 0 := by
    show effectiveAction G₁ [_, (⟨Sum.inr (Sum.inl (n - (q : ℕ))),
      G.restrictLeft G.outer_aPart_left _ φ⟩ : (stateFields P₁).Point)] = 0
    rw [map_zero]
    exact effectiveAction_zero_right G₁ _ _
  have hzr : effectiveAction G₂ [G.rightRestriction y,
      G.rightRestriction ⟨Sum.inr (Sum.inl (n - (q : ℕ))), φ⟩] = 0 := by
    show effectiveAction G₂ [_, (⟨Sum.inr (Sum.inl (n - (q : ℕ))),
      G.restrictRight G.outer_aPart_right _ φ⟩ : (stateFields P₂).Point)] = 0
    rw [map_zero]
    exact effectiveAction_zero_right G₂ _ _
  rw [show G.gluedExponent G₁ G₂ hħ [y, ⟨Sum.inr (Sum.inl (n - (q : ℕ))), φ⟩] = 0 from
    G.gluedExponent_zero_right G₁ G₂ hħ y _, zero_add, hzl, hzr] at hmain
  rw [G.gluedExponent_swap G₁ G₂ hħ, hmain]
  show _ = _ * (boundaryWedgeIntegral w.1 (ε • θ) : ℂ)
  have hw : boundaryWedgeIntegral w.1 θ =
      effectiveAction G₁ [G.leftRestriction y, leftPoint _ v.1] +
        (effectiveAction G₂ [G.rightRestriction y, seamFieldA G J] +
          effectiveAction G₂ [G.rightRestriction y, leftPoint _ v.2]) := by
    refine (hθi _ w).1.trans (congrArg₂ (· + ·) (h₁ _).symm
      ((boundaryWedgeIntegral_add_right ?_ hθ₃ hθ₂).trans (congrArg₂ (· + ·) (h₃ _).symm
        (h₂ _).symm)))
    exact (G.restrictRight G.outer_bPart_right _ w).2.1
  rw [boundaryWedgeIntegral_smul_right, hw]
  simp only [zero_add, Complex.ofReal_mul, Complex.ofReal_add]
  show (ε : ℂ) * (Complex.I / ħ * _) = _
  ring_nf

/-- **The derivative of the glued exponent along a residual field of the second kind** is `i/ħ`
times a linear functional of the `𝔸`-fields. -/
theorem exists_linearA_gluedExponent {g : ℤ} (v : PairResidual P₁ P₂ g) (hv₁ : v.1.1 = 0)
    (hv₂ : v.2.1 = 0) :
    ∃ (q : ℕ) (β : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ),
      IsSmoothForm (𝓡 n) β ∧ (∀ x ∉ P.aPart, β x = 0) ∧
      ((q : ℤ) = (n : ℤ) - 1 - g ∨ v = 0) ∧
      ∀ (j : (boundaryFields P).Index) (w : (boundaryFields P).space j),
        G.gluedExponent G₁ G₂ hħ [leftPoint _ v, ⟨Sum.inr j, w⟩] =
          Complex.I / ħ * linearA (PairResidual P₁ P₂) β [⟨Sum.inr j, w⟩] := by
  by_cases hg : g ≤ (n : ℤ) - 1
  swap
  · have h0 : v = 0 := Prod.ext
      (Prod.ext hv₁ (funext fun k => absurd k.2 (by have := Int.natCast_nonneg k.1; omega)))
      (Prod.ext hv₂ (funext fun k => absurd k.2 (by have := Int.natCast_nonneg k.1; omega)))
    refine ⟨0, 0, isSmoothForm_zero, fun _ _ => rfl, Or.inr h0, fun j w => ?_⟩
    have hS : G.gluedExponent G₁ G₂ hħ [leftPoint _ v, ⟨Sum.inr j, w⟩] = 0 := by
      subst h0
      rw [G.gluedExponent_swap G₁ G₂ hħ]
      exact mul_eq_zero_of_right _ (G.gluedExponent_zero_right G₁ G₂ hħ _ (Sum.inl ⟨g⟩))
    rcases j with j | j
    · rw [hS]
      show (0 : ℂ) = _ * (boundaryWedgeIntegral _ _ : ℂ)
      rw [← zero_smul ℝ (0 : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ),
        boundaryWedgeIntegral_smul_left, zero_mul, Complex.ofReal_zero, mul_zero]
    · rw [hS]; exact (mul_zero _).symm
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, g = (n : ℤ) - 1 - k := ⟨((n : ℤ) - 1 - g).toNat, by omega⟩
  refine ⟨k, ?_⟩
  obtain ⟨κ, hκ⟩ := G.exists_formsOn_seam₁ (q := k)
    (((G₂.repB k (componentB P₂ k v.2)).1.2.1).pullback G.contMDiff_incl_seam₂)
  have hmain : ∀ y : (gluedFields G).Point,
      G.gluedExponent G₁ G₂ hħ [leftPoint _ v, y] =
        ((koszulSign ℝ ((n : ℤ) - 1 - k) ((gluedFields G).degree y.1) : ℝ) : ℂ) *
          (Complex.I / ħ * ((effectiveAction G₁ [G.leftRestriction y, leftPoint _ v.1] +
            effectiveAction G₁ [G.leftRestriction y, seamFieldB G κ] +
            effectiveAction G₂ [G.rightRestriction y, leftPoint _ v.2] : ℝ) : ℂ)) := fun y => by
    rw [G.gluedExponent_swap G₁ G₂ hħ, G.gluedExponent_pureB_eq G₁ G₂ hħ y v hv₁ κ hκ]
    rfl
  have hB : ∀ (i : ℕ) (b : formsOn P P.bPart i),
      G.gluedExponent G₁ G₂ hħ [leftPoint _ v, ⟨Sum.inr (Sum.inr i), b⟩] = 0 := fun i b => by
    rw [hmain]
    show _ * (_ * ((effectiveAction G₁ [⟨Sum.inr (Sum.inr i), _⟩, leftPoint _ v.1] +
      effectiveAction G₁ [⟨Sum.inr (Sum.inr i), _⟩, seamFieldB G κ] +
      effectiveAction G₂ [⟨Sum.inr (Sum.inr i), _⟩, leftPoint _ v.2] : ℝ) : ℂ)) = 0
    rw [effectiveAction_bField_of_fst_eq_zero G₁ _ hv₁,
      effectiveAction_bField_of_fst_eq_zero G₂ _ hv₂]
    show _ * (_ * ((0 + ((0 : ℝ) + _ * 0) + 0 : ℝ) : ℂ)) = 0
    simp
  have hdeg : ∀ (i : ℕ) (a : formsOn P P.aPart i), k + i ≠ n →
      G.gluedExponent G₁ G₂ hħ [leftPoint _ v, ⟨Sum.inr (Sum.inl i), a⟩] = 0 := fun i a hi => by
    refine G.gluedExponent_eq_zero_of_degree G₁ G₂ hħ _ _ ?_
    show (n : ℤ) - 1 - k + (1 - (i : ℤ)) ≠ 0
    omega
  by_cases hk : k ≤ n
  swap
  · refine ⟨0, isSmoothForm_zero, fun _ _ => rfl, Or.inl (by omega), fun j w => ?_⟩
    rcases j with i | i
    · refine (hdeg i w (by omega)).trans ?_
      show (0 : ℂ) = _ * (boundaryWedgeIntegral _ _ : ℂ)
      rw [boundaryWedgeIntegral_eq_zero_of_degree _ _ (by omega), Complex.ofReal_zero, mul_zero]
    · exact (hB i w).trans (mul_zero _).symm
  obtain ⟨p, hp⟩ : ∃ p, k + p = n := ⟨n - k, by omega⟩
  obtain ⟨θ₁, hθ₁, h₁⟩ := G₁.exists_boundaryWedgeIntegral_eq_aField hp (leftPoint _ v.1)
  obtain ⟨θ₂, hθ₂, h₂⟩ := G₁.exists_boundaryWedgeIntegral_eq_aField hp (seamFieldB G κ)
  obtain ⟨θ₃, hθ₃, h₃⟩ := G₂.exists_boundaryWedgeIntegral_eq_aField hp (leftPoint _ v.2)
  obtain ⟨θ, hθ, hθ0, hθi⟩ := G.exists_outerFormOn P.isClopen_aPart
    G.outer_aPart_left G.outer_aPart_right (hθ₁.add hθ₂) hθ₃
  set ε : ℝ := koszulSign ℝ ((n : ℤ) - 1 - k) (1 - (p : ℤ))
  refine ⟨ε • θ, hθ.const_smul _, fun x hx => by rw [Pi.smul_apply, hθ0 x hx, smul_zero],
    Or.inl (by omega), fun j w => ?_⟩
  rcases j with i | i
  swap
  · exact (hB i w).trans (mul_zero _).symm
  by_cases hi : i = p
  swap
  · refine (hdeg i w (by omega)).trans ?_
    show (0 : ℂ) = _ * (boundaryWedgeIntegral _ _ : ℂ)
    rw [boundaryWedgeIntegral_eq_zero_of_degree _ _ (by omega), Complex.ofReal_zero, mul_zero]
  subst hi
  rw [hmain]
  show _ = _ * (boundaryWedgeIntegral (ε • θ) w.1 : ℂ)
  have hw : boundaryWedgeIntegral θ w.1 =
      effectiveAction G₁ [G.leftRestriction ⟨Sum.inr (Sum.inl i), w⟩, leftPoint _ v.1] +
        effectiveAction G₁ [G.leftRestriction ⟨Sum.inr (Sum.inl i), w⟩, seamFieldB G κ] +
        effectiveAction G₂ [G.rightRestriction ⟨Sum.inr (Sum.inl i), w⟩, leftPoint _ v.2] := by
    refine (hθi _ w).2.trans (congrArg₂ (· + ·) ((boundaryWedgeIntegral_add_left hθ₁ hθ₂ ?_).trans
      (congrArg₂ (· + ·) (h₁ _).symm (h₂ _).symm)) (h₃ _).symm)
    exact (G.restrictLeft G.outer_aPart_left _ w).2.1
  rw [boundaryWedgeIntegral_smul_left, hw]
  simp only [Complex.ofReal_mul, Complex.ofReal_add]
  show (ε : ℂ) * _ = _
  ring_nf

end BoundaryGluing

end BVBFV
