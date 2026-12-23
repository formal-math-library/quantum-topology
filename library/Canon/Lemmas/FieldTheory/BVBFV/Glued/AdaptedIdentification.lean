/-
An identification whose images are period vectors of the glued exponent.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.AdaptedRepresentatives
import Canon.Lemmas.FieldTheory.BVBFV.Glued.GluedPeriods
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.PairedPeriods

/-!
# The adapted identification

There is a compatible identification of the residual fields of a glued manifold which sends the
class of a closed form `α` relative to `∂₁M` to a period vector of the glued exponent for `α`, and
the class of a closed form `β` relative to `∂₂M` to a vector which meets no residual field and
has, on closed `𝔸`-fields, the boundary integrals of `β`.  The two free components are the
classes pairing as the adapted forms on the pieces.

## Main results

* `BVBFV.BoundaryGluing.isPeriodVector_of_isAdaptedA`: period vectors from adapted pairs.
* `BVBFV.BoundaryGluing.gluedExponent_of_isAdaptedB`: the mirrored values.
* `BVBFV.BoundaryGluing.exists_adaptedIdentification`: the identification.
-/

open scoped Manifold ContDiff
open Manifold Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The effective action vanishes on the zero `𝔸`-field. -/
theorem effectiveAction_zero_inl (G : GaugeFixing P) (z : (stateFields P).Point) (q : ℕ) :
    effectiveAction G [z, ⟨Sum.inr (Sum.inl q), (0 : formsOn P P.aPart q)⟩] = 0 := by
  have h := (effectiveAction_mem G).2.1 [z] [] (Sum.inr (Sum.inl q)) 0 (0 : formsOn P P.aPart q)
  exact (congrArg (fun v => effectiveAction G [z, ⟨Sum.inr (Sum.inl q), v⟩])
    (zero_smul ℝ (0 : formsOn P P.aPart q))).symm.trans (h.trans (zero_smul ℝ _))

namespace BoundaryGluing

variable {P₁ P₂ : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {ħ : ℝ} (hħ : ħ ≠ 0)

/-- An integral of the restriction of a form against a field is the sum of those over the
boundaries of the pieces. -/
theorem boundaryWedgeIntegral_eq_add_left {k r : ℕ}
    {Ψ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ}
    (hΨ : IsSmoothForm (𝓡∂ (n + 1)) Ψ) (φ : formsOn P P.aPart r) :
    boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Ψ) φ.1 =
      boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) Ψ))
          (G.restrictLeft G.outer_aPart_left r φ).1 +
        boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) Ψ))
          (G.restrictRight G.outer_aPart_right r φ).1 := by
  rw [boundaryWedgeIntegral_comm _ φ.1,
    G.boundaryWedgeIntegral_eq_add G.outer_aPart_left G.outer_aPart_right φ hΨ, mul_add,
    ← boundaryWedgeIntegral_comm, ← boundaryWedgeIntegral_comm]

/-- The restriction of the zero `𝔸`-field to the first piece has no action. -/
theorem effectiveAction_restriction_zero_left {p : ℕ} (z : (stateFields P₁).Point) :
    effectiveAction G₁ [z, G.leftRestriction
      (⟨Sum.inr (Sum.inl p), (0 : formsOn P P.aPart p)⟩ : (gluedFields G).Point)] = 0 :=
  (congrArg (fun v => effectiveAction G₁ [z, ⟨Sum.inr (Sum.inl p), v⟩])
    (map_zero (G.restrictLeft G.outer_aPart_left p))).trans (effectiveAction_zero_inl G₁ z p)

/-- The restriction of the zero `𝔸`-field to the second piece has no action. -/
theorem effectiveAction_restriction_zero_right {p : ℕ} (z : (stateFields P₂).Point) :
    effectiveAction G₂ [z, G.rightRestriction
      (⟨Sum.inr (Sum.inl p), (0 : formsOn P P.aPart p)⟩ : (gluedFields G).Point)] = 0 :=
  (congrArg (fun v => effectiveAction G₂ [z, ⟨Sum.inr (Sum.inl p), v⟩])
    (map_zero (G.restrictRight G.outer_aPart_right p))).trans (effectiveAction_zero_inl G₂ z p)

/-- The seam field of a class of the first piece: it represents the action of the class, and is
the restriction to `∂₁M₂` of a form on the second piece which agrees with it on the seam and
vanishes on the rest of `∂₁M₂`. -/
theorem exists_seamFieldA_of_class {p : ℕ} (a₁ : P₁.cohomologyA p)
    {θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hθ0 : ∀ z ∈ P₂.aPart, z ∉ range G.seam₂ → pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl θ z = 0)
    (hθseam : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) θ =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) (G₁.repA p a₁).1.1) :
    ∃ J : formsOn P₂ (range G.seam₂) p,
      (∀ p', p' + p = n → ∀ β : formsOn P₁ (range G.seam₁) p',
        effectiveAction G₁ [seamFieldB G β, G.leftRestriction
            (⟨Sum.inr (Sum.inl p), (0 : formsOn P P.aPart p)⟩ : (gluedFields G).Point)] +
          effectiveAction G₁ [seamFieldB G β, leftPoint _ (residualA P₁ p a₁)] =
          (-1 : ℝ) ^ (n + p' * (1 + p)) * seamIntegral G β J) ∧
      ∀ z ∈ P₂.aPart, (G.seamInclusionA p J).1 z = pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl θ z := by
  obtain ⟨J, hJ⟩ := G.exists_formsOn_seam₂
    ((G₁.repA p a₁).1.2.1.pullback G.contMDiff_incl_seam₁)
  refine ⟨J, fun p' _ β => ?_, fun z hz => ?_⟩
  · rw [(G.effectiveAction_restriction_zero_left G₁ _), zero_add]
    refine (effectiveAction_inr_residualA G₁ (seamFieldB G β).2 a₁).trans ?_
    rw [← pow_add]
    refine congrArg _ ((G.boundaryWedgeIntegral_seam₁ β
      ((G₁.repA p a₁).1.2.1.pullback P₁.smooth_incl)).trans ?_)
    rw [seamIntegral, hJ, ← pullback_comp (P₁.smooth_incl.mdifferentiable (by simp))
      (G.seam₁_spec.1.mdifferentiable (by simp))]
  · by_cases hzs : z ∈ range G.seam₂
    · obtain ⟨s, rfl⟩ := hzs
      refine apply_eq_of_pullback_eq (G.bijective_mfderiv_seam₂ s).2 (congrFun ?_ s)
      show pullback (𝓡 n) (𝓡 n) G.seam₂ J.1 = _
      rw [hJ, ← hθseam, pullback_comp (P₂.smooth_incl.mdifferentiable (by simp))
        (G.seam₂_spec.1.mdifferentiable (by simp))]
    · exact (J.2.2 z hzs).trans (hθ0 z hz hzs).symm

/-- The glued exponent against the zero `𝔸`-field and a pair of classes relative to `∂₁`. -/
theorem gluedExponent_zero_add_eq (y : (gluedFields G).Point) {p : ℕ} (a₁ : P₁.cohomologyA p)
    (a₂ : P₂.cohomologyA p) (J : formsOn P₂ (range G.seam₂) p)
    (hJ : ∀ p', p' + p = n → ∀ β : formsOn P₁ (range G.seam₁) p',
      effectiveAction G₁ [seamFieldB G β, G.leftRestriction
          (⟨Sum.inr (Sum.inl p), (0 : formsOn P P.aPart p)⟩ : (gluedFields G).Point)] +
        effectiveAction G₁ [seamFieldB G β, leftPoint _ (residualA P₁ p a₁)] =
        (-1 : ℝ) ^ (n + p' * (1 + p)) * seamIntegral G β J) :
    G.gluedExponent G₁ G₂ hħ [y, ⟨Sum.inr (Sum.inl p), (0 : formsOn P P.aPart p)⟩] +
        G.gluedExponent G₁ G₂ hħ
          [y, leftPoint (boundaryFields P) (residualA P₁ p a₁, residualA P₂ p a₂)] =
      Complex.I / ħ *
        ((effectiveAction G₁ [G.leftRestriction y, leftPoint _ (residualA P₁ p a₁)] +
          (effectiveAction G₂ [G.rightRestriction y, seamFieldA G J] +
            effectiveAction G₂ [G.rightRestriction y, leftPoint _ (residualA P₂ p a₂)]) : ℝ) : ℂ) := by
  refine (G.gluedExponent_add_eq G₁ G₂ hħ y (0 : formsOn P P.aPart p)
    (residualA P₁ p a₁, residualA P₂ p a₂) rfl J hJ).trans ?_
  rw [G.effectiveAction_restriction_zero_left G₁,
    G.effectiveAction_restriction_zero_right G₂, zero_add, zero_add]

/-- The boundary periods of an adapted pair add up to those of the form. -/
theorem boundaryWedgeIntegral_adaptedA {p p' : ℕ} {α : P.closedA p} {α₁ : P₁.closedA p}
    (hα₁ : α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1)
    {a₁ : P₁.cohomologyA p} (ha₁ : P₁.classA p α₁ = a₁)
    {θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hθ : G.IsAdaptedA (G₁.repA p a₁) α θ) {α' : P.closedA p} (h : P.classA p α' = P.classA p α)
    (ψ : formsOn P P.bPart p') (hψd : Manifold.extDeriv (𝓡 n) ψ.1 = 0) :
    boundaryWedgeIntegral (G.restrictLeft G.outer_bPart_left p' ψ).1
        (pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl (G₁.repA p a₁).1.1) +
      boundaryWedgeIntegral (G.restrictRight G.outer_bPart_right p' ψ).1
        (pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl θ) =
      boundaryWedgeIntegral ψ.1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl α'.1.1) := by
  obtain ⟨hd₁, hd₂⟩ := G.extDeriv_restrict_eq_zero G.outer_bPart_left G.outer_bPart_right ψ hψd
  rw [P.boundaryWedgeIntegral_eq_of_classA_eq α' α h ψ.2.1 hψd,
    G.boundaryWedgeIntegral_eq_add G.outer_bPart_left G.outer_bPart_right ψ α.1.2.1,
    hθ.2.2.2.2.1 p' _ (G.restrictRight G.outer_bPart_right p' ψ).2.1 hd₂, ← hα₁,
    P₁.boundaryWedgeIntegral_eq_of_classA_eq α₁ (G₁.repA p a₁)
      (ha₁.trans (G₁.classA_repA p a₁).symm) (G.restrictLeft G.outer_bPart_left p' ψ).2.1 hd₁]

/-- **An adapted pair gives a period vector of the glued exponent**: the class on the first piece
and the class which pairs as the adapted form on the second. -/
theorem isPeriodVector_of_isAdaptedA {p : ℕ} {α : P.closedA p} {α₁ : P₁.closedA p}
    (hα₁ : α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1)
    {a₁ : P₁.cohomologyA p} (ha₁ : P₁.classA p α₁ = a₁)
    {θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hθ : G.IsAdaptedA (G₁.repA p a₁) α θ) {a₂ : P₂.cohomologyA p}
    (ha₂ : ∀ k (y : P₂.cohomologyB k),
      classPairing P₂ p k y a₂ = P₂.wedgeIntegral (G₂.repB k y).1.1 θ)
    {α' : P.closedA p} (h : P.classA p α' = P.classA p α) :
    IsPeriodVector (P := P) (V := PairResidual P₁ P₂) ħ (G.gluedExponent G₁ G₂ hħ)
      (0 : formsOn P P.aPart p) α'.1.1 (residualA P₁ p a₁, residualA P₂ p a₂) := by
  obtain ⟨J, hJ, hφ₂⟩ := G.exists_seamFieldA_of_class G₁ a₁ hθ.2.2.1 hθ.2.2.2.1
  refine ⟨fun g v => (G.gluedExponent_zero_add_eq G₁ G₂ hħ _ a₁ a₂ J hJ).trans ?_,
    fun p' hp ψ hψd => (G.gluedExponent_zero_add_eq G₁ G₂ hħ _ a₁ a₂ J hJ).trans ?_⟩
  · refine mul_eq_zero_of_right _ (Complex.ofReal_eq_zero.2 ?_)
    exact (congrArg₂ (· + ·) (effectiveAction_residual_residual G₁ v.1 (residualA P₁ p a₁))
      (G₂.effectiveAction_residual_add_eq_zero v.2 (residualA P₂ p a₂) (G.seamInclusionA p J)
        hθ.1 hθ.2.1 hφ₂)).trans (add_zero 0)
  · refine congrArg _ (congrArg Complex.ofReal ?_)
    refine (congrArg₂ (· + ·)
      ((effectiveAction_inr_residualA G₁ (G.restrictLeft G.outer_bPart_left p' ψ) a₁).trans
        (congrArg (· * _) (pow_add (-1 : ℝ) n (p' * (1 + p))).symm))
      (G₂.effectiveAction_bField_add_of_pairing hp (G.restrictRight G.outer_bPart_right p' ψ)
        (G.extDeriv_restrict_eq_zero G.outer_bPart_left G.outer_bPart_right ψ hψd).2
        (G.seamInclusionA p J) hθ.1 hθ.2.1 hφ₂ a₂ ha₂)).trans ?_
    exact (mul_add _ _ _).symm.trans
      (congrArg _ (G.boundaryWedgeIntegral_adaptedA G₁ hα₁ ha₁ hθ h ψ hψd))

/-- The seam field of a class of the second piece: it restricts as the representative, and is the
restriction to `∂₂M₁` of a form on the first piece which agrees with it on the seam and vanishes
on the rest of `∂₂M₁`. -/
theorem exists_seamFieldB_of_class {k : ℕ} (b₁ : P₁.cohomologyB k) (b₂ : P₂.cohomologyB k)
    {θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ}
    (hθ0 : ∀ z ∈ P₁.bPart, z ∉ range G.seam₁ → pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl θ z = 0)
    (hθseam : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) θ =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) (G₂.repB k b₂).1.1) :
    let w : PairResidual P₁ P₂ ((n : ℤ) - 1 - k) := (residualB P₁ k b₁, residualB P₂ k b₂)
    ∃ B : formsOn P₁ (range G.seam₁) k,
      pullback (𝓡 n) (𝓡 n) G.seam₁ B.1 = pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂)
        (G₂.repB k (componentB P₂ k w.2)).1.1 ∧
      ∀ z ∈ P₁.bPart, B.1 z = pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl θ z := by
  intro w
  obtain ⟨B, hB⟩ := G.exists_formsOn_seam₁ ((G₂.repB k b₂).1.2.1.pullback G.contMDiff_incl_seam₂)
  refine ⟨B, by rw [componentB_residualB]; exact hB, fun z hz => ?_⟩
  by_cases hzs : z ∈ range G.seam₁
  · obtain ⟨s, rfl⟩ := hzs
    refine apply_eq_of_pullback_eq (G.bijective_mfderiv_seam₁ s).2 (congrFun ?_ s)
    rw [hB, ← hθseam, pullback_comp (P₁.smooth_incl.mdifferentiable (by simp))
      (G.seam₁_spec.1.mdifferentiable (by simp))]
  · exact (B.2.2 z hzs).trans (hθ0 z hz hzs).symm

/-- The signs of exchanging the two entries on the two levels cancel. -/
theorem koszulSign_mul_ofReal_koszulSign (a b : ℤ) (c : ℂ) (x y z : ℝ) :
    koszulSign ℂ a b *
        (c * ((koszulSign ℝ b a * x + koszulSign ℝ b a * y + koszulSign ℝ b a * z : ℝ) : ℂ)) =
      c * ((x + y + z : ℝ) : ℂ) := by
  rw [← show ((koszulSign ℝ a b : ℝ) : ℂ) = koszulSign ℂ a b by simp [koszulSign],
    koszulSign_comm a b, ← mul_add, ← mul_add, Complex.ofReal_mul]
  have h : (koszulSign ℝ b a : ℂ) * koszulSign ℝ b a = 1 := by
    rw [← Complex.ofReal_mul, koszulSign_mul_self, Complex.ofReal_one]
  linear_combination c * ((x + y + z : ℝ) : ℂ) * h

/-- The glued exponent on a residual vector of pure `B` kind before an `𝔸`-field. -/
theorem gluedExponent_pureB_inl {k r : ℕ} (w : PairResidual P₁ P₂ ((n : ℤ) - 1 - k))
    (hw : w.1.1 = 0) (B : formsOn P₁ (range G.seam₁) k)
    (hB : pullback (𝓡 n) (𝓡 n) G.seam₁ B.1 =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) (G₂.repB k (componentB P₂ k w.2)).1.1)
    (φ : formsOn P P.aPart r) :
    G.gluedExponent G₁ G₂ hħ [leftPoint (boundaryFields P) w, ⟨Sum.inr (Sum.inl r), φ⟩] =
      Complex.I / ħ *
        ((effectiveAction G₁ [leftPoint _ w.1,
              ⟨Sum.inr (Sum.inl r), G.restrictLeft G.outer_aPart_left r φ⟩] +
            effectiveAction G₁ [seamFieldB G B,
              ⟨Sum.inr (Sum.inl r), G.restrictLeft G.outer_aPart_left r φ⟩] +
            effectiveAction G₂ [leftPoint _ w.2,
              ⟨Sum.inr (Sum.inl r), G.restrictRight G.outer_aPart_right r φ⟩] : ℝ) : ℂ) := by
  refine ((G.isQuadratic_gluedExponent G₁ G₂ hħ).1.2.2 [] []
    (leftPoint (boundaryFields P) w) ⟨Sum.inr (Sum.inl r), φ⟩).trans ?_
  rw [List.nil_append, G.gluedExponent_pureB_eq G₁ G₂ hħ _ w hw B hB,
    effectiveAction_comm G₁ _ (leftPoint _ w.1), effectiveAction_comm G₁ _ (seamFieldB G B),
    effectiveAction_comm G₂ _ (leftPoint _ w.2)]
  exact koszulSign_mul_ofReal_koszulSign ((n : ℤ) - 1 - k) (1 - (r : ℤ)) _ _ _ _

/-- The boundary periods of a mirrored adapted pair add up to those of the form. -/
theorem boundaryWedgeIntegral_adaptedB {k r : ℕ} {β : P.closedB k} {β₂ : P₂.closedB k}
    (hβ₂ : β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
    {b₂ : P₂.cohomologyB k} (hb₂ : P₂.classB k β₂ = b₂)
    {θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ}
    (hθ : G.IsAdaptedB (G₂.repB k b₂) β θ) {β' : P.closedB k} (h : P.classB k β' = P.classB k β)
    (φ : formsOn P P.aPart r) (hφd : Manifold.extDeriv (𝓡 n) φ.1 = 0) :
    boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl θ)
        (G.restrictLeft G.outer_aPart_left r φ).1 +
      boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl (G₂.repB k b₂).1.1)
        (G.restrictRight G.outer_aPart_right r φ).1 =
      boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β'.1.1) φ.1 := by
  obtain ⟨hd₁, hd₂⟩ := G.extDeriv_restrict_eq_zero G.outer_aPart_left G.outer_aPart_right φ hφd
  rw [P.boundaryWedgeIntegral_eq_of_classB_eq β' β h φ.2.1 hφd,
    G.boundaryWedgeIntegral_eq_add_left β.1.2.1 φ,
    hθ.2.2.2.2.1 r _ (G.restrictLeft G.outer_aPart_left r φ).2.1 hd₁, ← hβ₂,
    P₂.boundaryWedgeIntegral_eq_of_classB_eq β₂ (G₂.repB k b₂)
      (hb₂.trans (G₂.classB_repB k b₂).symm) (G.restrictRight G.outer_aPart_right r φ).2.1 hd₂]

/-- **An adapted pair gives the mirrored values of the glued exponent**: with the class which
pairs as the adapted form on the first piece and the class on the second. -/
theorem gluedExponent_of_isAdaptedB {k : ℕ} {β : P.closedB k} {β₂ : P₂.closedB k}
    (hβ₂ : β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
    {b₂ : P₂.cohomologyB k} (hb₂ : P₂.classB k β₂ = b₂)
    {θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ}
    (hθ : G.IsAdaptedB (G₂.repB k b₂) β θ) {b₁ : P₁.cohomologyB k}
    (hb₁ : ∀ j (x : P₁.cohomologyA j),
      classPairing P₁ j k b₁ x = P₁.wedgeIntegral θ (G₁.repA j x).1.1)
    {β' : P.closedB k} (h : P.classB k β' = P.classB k β) :
    let w : PairResidual P₁ P₂ ((n : ℤ) - 1 - k) := (residualB P₁ k b₁, residualB P₂ k b₂)
    (∀ (g : ℤ) (v : PairResidual P₁ P₂ g), G.gluedExponent G₁ G₂ hħ
      [leftPoint (boundaryFields P) v, leftPoint (boundaryFields P) w] = 0) ∧
    ∀ (r : ℕ) (φ : formsOn P P.aPart r), k + r = n → Manifold.extDeriv (𝓡 n) φ.1 = 0 →
      G.gluedExponent G₁ G₂ hħ [leftPoint (boundaryFields P) w, ⟨Sum.inr (Sum.inl r), φ⟩] =
        Complex.I / ħ * (((-1 : ℝ) ^ (n + 1 + k * (1 + r)) * boundaryWedgeIntegral
          (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β'.1.1) φ.1 : ℝ) : ℂ) := by
  intro w
  obtain ⟨B, hB, hψ₁⟩ := G.exists_seamFieldB_of_class G₂ b₁ b₂ hθ.2.2.1 hθ.2.2.2.1
  refine ⟨fun g v => (G.gluedExponent_pureB_eq G₁ G₂ hħ _ w rfl B hB).trans ?_,
    fun r φ hkr hφd => (G.gluedExponent_pureB_inl G₁ G₂ hħ w rfl B hB φ).trans ?_⟩
  · refine mul_eq_zero_of_right _ (Complex.ofReal_eq_zero.2 ?_)
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (effectiveAction_residual_residual G₁ v.1 w.1)
      (G₁.effectiveAction_residual_bField_eq_zero v.1 (seamFieldB G B).2 hθ.1 hθ.2.1 hψ₁))
      (effectiveAction_residual_residual G₂ v.2 w.2)).trans
        ((add_zero _).trans (add_zero 0))
  · refine congrArg _ (congrArg Complex.ofReal ?_)
    refine (congrArg₂ (· + ·)
      (G₁.effectiveAction_aField_add_of_pairing hkr (G.restrictLeft G.outer_aPart_left r φ)
        (G.extDeriv_restrict_eq_zero G.outer_aPart_left G.outer_aPart_right φ hφd).1
        (seamFieldB G B).2 hθ.1 hθ.2.1 hψ₁ b₁ hb₁)
      ((effectiveAction_residualB_inl G₂ b₂ (G.restrictRight G.outer_aPart_right r φ)).trans
        (congrArg (· * _) (pow_add (-1 : ℝ) (n + 1) (k * (1 + r))).symm))).trans ?_
    exact (mul_add _ _ _).symm.trans
      (congrArg _ (G.boundaryWedgeIntegral_adaptedB G₂ hβ₂ hb₂ hθ h φ hφd))

/-- Closed forms restrict to closed forms on the first piece. -/
theorem extDeriv_pullback_fold_inl_eq_zero {p : ℕ}
    {η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡∂ (n + 1)) η) (hd : Manifold.extDeriv (𝓡∂ (n + 1)) η = 0) :
    Manifold.extDeriv (𝓡∂ (n + 1))
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) η) = 0 := by
  rw [extDeriv_pullback hη G.contMDiff_fold_inl, hd, pullback_zero]

/-- Closed forms restrict to closed forms on the second piece. -/
theorem extDeriv_pullback_fold_inr_eq_zero {p : ℕ}
    {η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡∂ (n + 1)) η) (hd : Manifold.extDeriv (𝓡∂ (n + 1)) η = 0) :
    Manifold.extDeriv (𝓡∂ (n + 1))
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) η) = 0 := by
  rw [extDeriv_pullback hη G.contMDiff_fold_inr, hd, pullback_zero]

/-- The pairing of two forms is that of their adapted forms with the representatives. -/
theorem wedgeIntegral_eq_of_adapted {p q : ℕ} (hpq : q + p = n + 1) {α : P.closedA p}
    {β : P.closedB q} {c₁ : P₁.closedA p} {c₂ : P₂.closedB q}
    {θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ} (hθ : G.IsAdaptedA c₁ α θ)
    {θ' : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hθ' : G.IsAdaptedB c₂ β θ') :
    P.wedgeIntegral β.1.1 α.1.1 =
      P₁.wedgeIntegral θ' c₁.1.1 + P₂.wedgeIntegral c₂.1.1 θ := by
  obtain ⟨hAs, hAd, hA0, hAseam, -, hA⟩ := hθ
  obtain ⟨-, -, -, -, -, hB⟩ := hθ'
  rw [G.wedgeIntegral_eq_add β.1.2.1 α.1.2.1]
  exact (hA q _ _ hpq (β.1.2.1.pullback G.contMDiff_fold_inl)
    (β.1.2.1.pullback G.contMDiff_fold_inr)
    (G.extDeriv_pullback_fold_inl_eq_zero β.1.2.1 (P.extDeriv_eq_zero β))
    (G.extDeriv_pullback_fold_inr_eq_zero β.1.2.1 (P.extDeriv_eq_zero β))
    (fun z hz hzs => G.pullback_inl_bPart_eq_zero β.1.2 hz hzs)
    ((G.pullback_seam₁ β.1.1).trans (G.pullback_seam₂ β.1.1).symm)).trans
      (hB p c₁.1.1 θ hpq c₁.1.2.1 hAs (P₁.extDeriv_eq_zero c₁) hAd hA0 hAseam.symm)

/-- The pairings of the classes given by adapted pairs add up to that of the glued classes. -/
theorem classPairing_add_of_adapted {p q : ℕ} {α : P.closedA p} {β : P.closedB q}
    {a₁ : P₁.cohomologyA p} {a₂ : P₂.cohomologyA p} {b₁ : P₁.cohomologyB q}
    {b₂ : P₂.cohomologyB q}
    {θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hθ : G.IsAdaptedA (G₁.repA p a₁) α θ)
    {θ' : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hθ' : G.IsAdaptedB (G₂.repB q b₂) β θ')
    (hb₁ : classPairing P₁ p q b₁ a₁ = P₁.wedgeIntegral θ' (G₁.repA p a₁).1.1)
    (ha₂ : classPairing P₂ p q b₂ a₂ = P₂.wedgeIntegral (G₂.repB q b₂).1.1 θ) :
    classPairing P₁ p q b₁ a₁ + classPairing P₂ p q b₂ a₂ =
      classPairing P p q (P.classB q β) (P.classA p α) := by
  by_cases hpq : q + p = n + 1
  swap
  · rw [classPairing_eq_zero P₁ (by omega), classPairing_eq_zero P₂ (by omega),
      classPairing_eq_zero P (by omega)]
    simp
  rw [hb₁, ha₂, classPairing_apply, G.wedgeIntegral_eq_of_adapted hpq hθ hθ']

/-- The class pairing as an adapted form extends by zero, where that is defined. -/
theorem exists_extensionA_of_adapted {p : ℕ} {L : P.cohomologyA p →ₗ[ℝ] P.closedA p}
    {Θ : P.cohomologyA p →ₗ[ℝ] smoothForms (𝓡∂ (n + 1)) P₂.M p}
    {τ : P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p} (hL : ∀ x, P.classA p (L x) = x)
    (hτ : ∀ k x (y : P₂.cohomologyB k),
      classPairing P₂ p k y (τ x) = P₂.wedgeIntegral (G₂.repB k y).1.1 (Θ x).1)
    (α : P.closedA p)
    (h : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) (L (P.classA p α)).1.1 = 0 ∧
      (Θ (P.classA p α)).1 =
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) (L (P.classA p α)).1.1) :
    ∃ (α' : P.closedA p) (α₂ : P₂.closedA p),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α'.1.1 = 0 ∧
      α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α'.1.1 ∧
      τ (P.classA p α) = P₂.classA p α₂ ∧ P.classA p α' = P.classA p α := by
  refine ⟨L (P.classA p α), ⟨⟨_, G.pullback_inr_mem_of_inl_eq_zero _ h.1⟩,
    LinearMap.mem_ker.2 ?_⟩, h.1, rfl, G₂.classA_eq_of_pairing _ _ fun j y => ?_, hL _⟩
  · show Manifold.extDeriv (𝓡∂ (n + 1)) (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
      (L (P.classA p α)).1.1) = 0
    exact G.extDeriv_pullback_fold_inr_eq_zero (L (P.classA p α)).1.2.1 (P.extDeriv_eq_zero _)
  · exact (hτ j _ y).trans (congrArg (P₂.wedgeIntegral (G₂.repB j y).1.1) h.2)

/-- The class pairing as a mirrored adapted form extends by zero, where that is defined. -/
theorem exists_extensionB_of_adapted {q : ℕ} {L : P.cohomologyB q →ₗ[ℝ] P.closedB q}
    {Θ : P.cohomologyB q →ₗ[ℝ] smoothForms (𝓡∂ (n + 1)) P₁.M q}
    {σ : P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q} (hL : ∀ y, P.classB q (L y) = y)
    (hσ : ∀ k y (x : P₁.cohomologyA k),
      classPairing P₁ k q (σ y) x = P₁.wedgeIntegral (Θ y).1 (G₁.repA k x).1.1)
    (β : P.closedB q)
    (h : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) (L (P.classB q β)).1.1 = 0 ∧
      (Θ (P.classB q β)).1 =
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) (L (P.classB q β)).1.1) :
    ∃ (β' : P.closedB q) (β₁ : P₁.closedB q),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β'.1.1 = 0 ∧
      β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β'.1.1 ∧
      σ (P.classB q β) = P₁.classB q β₁ ∧ P.classB q β' = P.classB q β := by
  refine ⟨L (P.classB q β), ⟨⟨_, G.pullback_inl_mem_of_inr_eq_zero _ h.1⟩,
    LinearMap.mem_ker.2 ?_⟩, h.1, rfl, G₁.classB_eq_of_pairing _ _ fun j x => ?_, hL _⟩
  · show Manifold.extDeriv (𝓡∂ (n + 1)) (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
      (L (P.classB q β)).1.1) = 0
    exact G.extDeriv_pullback_fold_inl_eq_zero (L (P.classB q β)).1.2.1 (P.extDeriv_eq_zero _)
  · exact (hσ j _ x).trans (congrArg (P₁.wedgeIntegral · (G₁.repA j x).1.1) h.2)

/-- An identification given on classes by restrictions and maps agreeing with extensions by zero
is compatible. -/
theorem isCompatibleIdentification_of_classes
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    (h₁ : ∀ g h v w, pairForm b₁ b₂ g h (Φ g v) (Φ h w) = b g h v w)
    (h₂ : ∀ g v, v.2 = 0 → (Φ g v).1.2 = 0 ∧ (Φ g v).2.2 = 0)
    (h₃ : ∀ g v, v.1 = 0 → (Φ g v).1.1 = 0 ∧ (Φ g v).2.1 = 0)
    {resA : ∀ p, P.closedA p →ₗ[ℝ] P₁.closedA p}
    {rA : ∀ p, P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p}
    (hresA : ∀ p α, (resA p α).1.1 =
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1)
    (hrA : ∀ p α, rA p (P.classA p α) = P₁.classA p (resA p α))
    {resB : ∀ q, P.closedB q →ₗ[ℝ] P₂.closedB q}
    {rB : ∀ q, P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q}
    (hresB : ∀ q β, (resB q β).1.1 =
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
    (hrB : ∀ q β, rB q (P.classB q β) = P₂.classB q (resB q β))
    {τ : ∀ p, P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p}
    (hτ : ∀ p (α : P.closedA p),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0 →
      ∃ (α' : P.closedA p) (α₂ : P₂.closedA p),
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α'.1.1 = 0 ∧
        α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α'.1.1 ∧
        τ p (P.classA p α) = P₂.classA p α₂ ∧ P.classA p α' = P.classA p α)
    {σ : ∀ q, P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q}
    (hσ : ∀ q (β : P.closedB q),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0 →
      ∃ (β' : P.closedB q) (β₁ : P₁.closedB q),
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β'.1.1 = 0 ∧
        β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β'.1.1 ∧
        σ q (P.classB q β) = P₁.classB q β₁ ∧ P.classB q β' = P.classB q β)
    (hΦA : ∀ (p : ℕ) x, Φ (1 - p) (residualA P p x) =
      (residualA P₁ p (rA p x), residualA P₂ p (τ p x)))
    (hΦB : ∀ (q : ℕ) y, Φ ((n : ℤ) - 1 - q) (residualB P q y) =
      (residualB P₁ q (σ q y), residualB P₂ q (rB q y))) :
    IsCompatibleIdentification G b₁ b₂ b Φ := by
  refine ⟨h₁, h₂, h₃, fun p α α₁ hα₁ => ?_, fun q β β₂ hβ₂ => ?_⟩
  · have e : resA p α = α₁ := Subtype.ext (Subtype.ext ((hresA p α).trans hα₁.symm))
    rw [hΦA]
    refine ⟨(componentA_residualA P₁ p _).trans ((hrA p α).trans (congrArg _ e)), fun h0 => ?_⟩
    exact (hτ p α (hα₁.symm.trans h0)).imp fun α' => Exists.imp fun α₂ h =>
      ⟨h.1, h.2.1, (componentA_residualA P₂ p _).trans h.2.2.1, h.2.2.2⟩
  · have e : resB q β = β₂ := Subtype.ext (Subtype.ext ((hresB q β).trans hβ₂.symm))
    rw [hΦB]
    refine ⟨(componentB_residualB P₂ q _).trans ((hrB q β).trans (congrArg _ e)), fun h0 => ?_⟩
    exact (hσ q β (hβ₂.symm.trans h0)).imp fun β' => Exists.imp fun β₁ h =>
      ⟨h.1, h.2.1, (componentB_residualB P₁ q _).trans h.2.2.1, h.2.2.2⟩

include G hħ in
/-- **The adapted identification**: a compatible identification which sends classes relative to
`∂₁M` to period vectors of the glued exponent and has the mirrored values on those relative to
`∂₂M`. -/
theorem exists_adaptedIdentification
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b) :
    ∃ Φ, IsCompatibleIdentification G b₁ b₂ b Φ ∧
      (∀ (p : ℕ) (α : P.closedA p), IsPeriodVector (P := P) (V := PairResidual P₁ P₂) ħ
        (G.gluedExponent G₁ G₂ hħ) (0 : formsOn P P.aPart p) α.1.1
        (Φ _ (residualA P p (P.classA p α)))) ∧
      ∀ (k : ℕ) (β : P.closedB k),
        (∀ (g : ℤ) (v : PairResidual P₁ P₂ g), G.gluedExponent G₁ G₂ hħ
          [leftPoint (boundaryFields P) v,
            leftPoint (boundaryFields P) (Φ _ (residualB P k (P.classB k β)))] = 0) ∧
        ∀ (r : ℕ) (φ : formsOn P P.aPart r), k + r = n → Manifold.extDeriv (𝓡 n) φ.1 = 0 →
          G.gluedExponent G₁ G₂ hħ [leftPoint (boundaryFields P)
              (Φ _ (residualB P k (P.classB k β))), ⟨Sum.inr (Sum.inl r), φ⟩] =
            Complex.I / ħ * (((-1 : ℝ) ^ (n + 1 + k * (1 + r)) * boundaryWedgeIntegral
              (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β.1.1) φ.1 : ℝ) : ℂ) := by
  choose resA rA hresA hrA using G.exists_restrictionA
  choose resB rB hresB hrB using G.exists_restrictionB
  choose L Θ hL hA hA0 using fun p => G.exists_adaptedFormsA G₁ (hresA p) (hrA p)
  choose L' Θ' hL' hB hB0 using fun q => G.exists_adaptedFormsB G₂ (hresB q) (hrB q)
  choose τ hτ using fun p => G₂.exists_classA_of_pairing (Θ p)
  choose σ hσ using fun q => G₁.exists_classB_of_pairing (Θ' q)
  have hadd : ∀ q p y x, classPairing P₁ p q (σ q y) (rA p x) +
      classPairing P₂ p q (rB q y) (τ p x) = classPairing P p q y x := fun q p y x =>
    (G.classPairing_add_of_adapted G₁ G₂ (hA p x) (hB q y) (hσ q p y _) (hτ p q x _)).trans
      (by rw [hL, hL'])
  obtain ⟨h₁, h₂, h₃, hΦA, hΦB⟩ := residualMap_spec hb₁ hb₂ hb rA rB τ σ hadd
  revert h₁ h₂ h₃ hΦA hΦB
  generalize (fun g => (residualMap rA σ g).prod (residualMap τ rB g)) = Φ
  intro h₁ h₂ h₃ hΦA hΦB
  refine ⟨Φ, G.isCompatibleIdentification_of_classes h₁ h₂ h₃ hresA hrA hresB hrB
    (fun p α hα => G.exists_extensionA_of_adapted G₂ (hL p) (hτ p) α (hA0 p α hα))
    (fun q β hβ => G.exists_extensionB_of_adapted G₁ (hL' q) (hσ q) β (hB0 q β hβ)) hΦA hΦB,
    fun p α => ?_, fun k β => ?_⟩
  · rw [hΦA]
    exact G.isPeriodVector_of_isAdaptedA G₁ G₂ hħ (hresA p (L p (P.classA p α)))
      ((hrA p _).symm.trans (congrArg (rA p) (hL p _))) (hA p _) (fun j y => hτ p j _ y)
      (hL p _).symm
  · rw [hΦB]
    exact G.gluedExponent_of_isAdaptedB G₁ G₂ hħ (hresB k (L' k (P.classB k β)))
      ((hrB k _).symm.trans (congrArg (rB k) (hL' k _))) (hB k _) (fun j x => hσ k j _ x)
      (hL' k _).symm

end BoundaryGluing

end BVBFV
