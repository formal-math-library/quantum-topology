/-
Period vectors of the glued exponent.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.JoiningTerm
import Canon.Lemmas.FieldTheory.BVBFV.Glued.OuterIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.PeriodVector
import Canon.Lemmas.Manifold.CutAlongExact
import Canon.Lemmas.Manifold.LocalCohomology.ClosedDuality

/-!
# Period vectors of the glued exponent

A closed form `Φ` on the glued manifold and its restriction `φ` to `∂₁M` have a period vector for
the exponent of the glued state.  The first piece gives the component `w₁` from the restriction of
`Φ`.  The seam field which represents the action of the first piece on `φ + w₁` differs from the
restriction of `Φ` by an exact form, so it is the restriction of a closed form on the second
piece with the periods of `Φ` on the outer boundary, and this gives the component `w₂`.

## Main results

* `BVBFV.BoundaryGluing.mem_coboundariesOn_seam`: forms on the seam without periods are exact.
* `BVBFV.BoundaryGluing.exists_closed_with_seam_restriction`: the correction on the second piece.
* `BVBFV.BoundaryGluing.exists_isPeriodVector_gluedExponent`: the period vectors.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- **A form on the seam without periods against closed forms is exact.** -/
theorem mem_coboundariesOn_seam {r : ℕ} (hr : r ≤ n)
    {θ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin r]→L[ℝ] ℝ} (hθ : IsSmoothForm (𝓡 n) θ)
    (h : ∀ p, p + r = n → ∀ κ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 n) κ → Manifold.extDeriv (𝓡 n) κ = 0 →
      integral (𝓡 n) G.seamOrientation (wedgeForms κ θ) = 0) :
    θ ∈ coboundariesOn (I := 𝓡 n) (unrestricted (I := 𝓡 n) (M := G.S)) univ r := by
  have hclosed : Manifold.extDeriv (𝓡 n) θ = 0 := by
    rcases hr.eq_or_lt with rfl | hlt
    · exact funext fun s => PolarisedManifold.alternating_eq_zero (Nat.lt_succ_self r) _
    obtain ⟨p, hp⟩ : ∃ p, p + r + 1 = n := ⟨n - r - 1, by omega⟩
    refine eq_zero_of_forall_integral_wedge_eq_zero G.seamOrientation (p := p) (q := r + 1)
      (by omega) hθ.extDeriv fun γ hγ => ?_
    have hdim : p + r + 1 = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [finrank_euclideanSpace_fin]; exact hp
    have h0 := integral_extDeriv_wedgeForms G.seamOrientation hdim hγ hθ
    rw [integral_extDeriv_eq_zero G.seamOrientation hdim
        (WedgeAlgebra.isSmoothForm_wedgeForms hγ hθ),
      h (p + 1) (by omega) _ hγ.extDeriv (extDeriv_extDeriv hγ), zero_add, eq_comm,
      mul_eq_zero] at h0
    exact h0.resolve_left (pow_ne_zero _ (by norm_num))
  refine mem_coboundariesOn_of_pairing_eq_zero
    (isDualityDetermined_of_isCompact (o := G.seamOrientation) isCompact_univ)
    (q := n - r) (by rw [finrank_euclideanSpace_fin]; omega)
    ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hθ univ, fun x _ => congrFun hclosed x⟩
    fun κ hκ => ?_
  rw [pairing, wedgeForms_comm, integral_smul_form _ _ _ (by simp; omega), integral_castForm,
    h (n - r) (by omega) κ (isSmoothForm_of_forall_contDiffWithinAt fun x =>
      (hκ.1 x (mem_univ x)).1) (funext fun x => hκ.2 x (mem_univ x)), mul_zero]

/-- Forms with the same pull-back by a map agree at the images of points where its differential is
surjective. -/
theorem apply_eq_of_pullback_eq {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] {f : X → Y} {x : X}
    (hf : Surjective (mfderiv (𝓡 n) (𝓡 n) f x)) {r : ℕ}
    {η η' : (y : Y) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ}
    (h : pullback (𝓡 n) (𝓡 n) f η x = pullback (𝓡 n) (𝓡 n) f η' x) : η (f x) = η' (f x) := by
  ext v
  choose u hu using fun i => hf (v i)
  have h2 := congrArg (fun a => a u) h
  simp only [pullback_apply] at h2
  rwa [show (fun i => mfderiv (𝓡 n) (𝓡 n) f x (u i)) = v from funext hu] at h2

/-- **A closed form on the second piece with a prescribed restriction to the seam**, when this
has the periods of a given one: nothing changes on the outer boundary. -/
theorem exists_closed_with_seam_restriction {r : ℕ}
    {A : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin r]→L[ℝ] ℝ}
    (hA : IsSmoothForm (𝓡∂ (n + 1)) A) (hAd : Manifold.extDeriv (𝓡∂ (n + 1)) A = 0)
    (J : formsOn P₂ (range G.seam₂) r)
    (h : ∀ p, p + r = n → ∀ κ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 n) κ → Manifold.extDeriv (𝓡 n) κ = 0 →
      integral (𝓡 n) G.seamOrientation (wedgeForms κ (pullback (𝓡 n) (𝓡 n) G.seam₂ J.1 -
        pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) A)) = 0) :
    ∃ A' : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin r]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (n + 1)) A' ∧ Manifold.extDeriv (𝓡∂ (n + 1)) A' = 0 ∧
      (∀ z ∉ range G.seam₂, pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl A' z =
        pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl A z) ∧
      ∀ z ∈ range G.seam₂, pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl A' z = J.1 z := by
  have hseam : ∀ A' : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin r]→L[ℝ] ℝ,
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) A' = pullback (𝓡 n) (𝓡 n) G.seam₂ J.1 →
      ∀ z ∈ range G.seam₂, pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl A' z = J.1 z := by
    rintro A' hA' _ ⟨s, rfl⟩
    refine apply_eq_of_pullback_eq (G.bijective_mfderiv_seam₂ s).2 ?_
    rw [← hA', pullback_comp (P₂.smooth_incl.mdifferentiable (by simp))
      (G.seam₂_spec.1.mdifferentiable (by simp))]
  by_cases hr : r ≤ n
  swap
  · exact ⟨A, hA, hAd, fun _ _ => rfl, fun z _ =>
      (PolarisedManifold.alternating_eq_zero (not_le.1 hr) _).trans
        (PolarisedManifold.alternating_eq_zero (not_le.1 hr) _).symm⟩
  rcases isEmpty_or_nonempty G.S with hS | hS
  · exact ⟨A, hA, hAd, fun _ _ => rfl, hseam A (funext fun s => isEmptyElim s)⟩
  have hθ := G.mem_coboundariesOn_seam hr
    ((J.2.1.pullback G.seam₂_spec.1).sub (hA.pullback G.contMDiff_incl_seam₂)) h
  cases r with
  | zero =>
    exact ⟨A, hA, hAd, fun _ _ => rfl, hseam A
      (funext fun s => (sub_eq_zero.1 (hθ s (mem_univ s))).symm)⟩
  | succ l =>
    obtain ⟨τ, hτ, hτd⟩ := hθ
    have hτs : IsSmoothForm (𝓡 n) τ :=
      isSmoothForm_of_forall_contDiffWithinAt fun x => (hτ x (mem_univ x)).1
    set T := range (Sum.map P₁.incl P₂.incl ∘ G.outer)
    have hT : IsClosed T := (isCompact_range ((P₁.smooth_incl.sumMap P₂.smooth_incl).continuous.comp
      G.outer_spec.1.continuous)).isClosed
    have hinj : Injective (Sum.map P₁.incl P₂.incl) :=
      P₁.incl_spec.1.injective.sumMap P₂.incl_spec.1.injective
    obtain ⟨ν, hν, hν0, -, hνm⟩ := G.isCutAlong.exists_extension hτs hT.isOpen_compl (by
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) ⟨w, hw⟩
      · exact G.inl_seam₁_notMem_range_outer s
          ⟨w, hinj (hw.trans (show _ = Sum.map P₁.incl P₂.incl (Sum.inl (G.seam₁ s)) from rfl))⟩
      · exact G.inr_seam₂_notMem_range_outer s
          ⟨w, hinj (hw.trans (show _ = Sum.map P₁.incl P₂.incl (Sum.inr (G.seam₂ s)) from rfl))⟩)
    have hinr : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (Sum.inr : P₂.M → P₁.M ⊕ P₂.M) :=
      ContMDiff.inr
    set μ := pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Sum.inr : P₂.M → P₁.M ⊕ P₂.M) ν
    have hμ : IsSmoothForm (𝓡∂ (n + 1)) μ := hν.pullback hinr
    refine ⟨A + Manifold.extDeriv (𝓡∂ (n + 1)) μ, hA.add hμ.extDeriv, ?_, fun z hz => ?_,
      hseam _ ?_⟩
    · rw [extDeriv_add hA hμ.extDeriv, hAd, extDeriv_extDeriv hμ, add_zero]
    · rw [pullback_add, Pi.add_apply, ← extDeriv_pullback hμ P₂.smooth_incl,
        extDeriv_congr_of_eqOn (η' := 0) G.seam₂_spec.2.2.2.1.isClosed.isOpen_compl
          (fun y hy => ?_) hz,
        show Manifold.extDeriv (𝓡 n) (0 : (y : P₂.N) → TangentSpace (𝓡 n) y [⋀^Fin l]→L[ℝ] ℝ) z
          = 0 from extDeriv_zero_apply z, add_zero]
      obtain ⟨w, hw, -⟩ := G.exists_outer_eq_inr hy
      exact BoundaryKernel.pullback_eq_zero_apply (BoundaryKernel.pullback_eq_zero_apply
        (hν0 (Sum.inr (P₂.incl y)) fun hT' => hT' ⟨w, by rw [comp_apply, hw]; rfl⟩))
    · rw [pullback_add, ← extDeriv_pullback hμ G.contMDiff_incl_seam₂,
        ← pullback_comp (hinr.mdifferentiable (by simp))
          (G.contMDiff_incl_seam₂.mdifferentiable (by simp)), hνm]
      funext s
      show _ + Manifold.extDeriv (𝓡 n) τ s = _
      rw [hτd s (mem_univ s)]
      exact add_sub_cancel _ _

/-- The extension of a field which is the restriction of a form agrees with that form. -/
theorem outerExtension_eq_pullback {s : Set P.N} {q : ℕ} (φ : formsOn P s q)
    {Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hφ : ∀ y ∈ s, φ.1 y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ y) {w : P.N} (hws : w ∈ s) :
    G.outerExtension s q φ (G.outer w) =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (G.fold ∘ Sum.map P₁.incl P₂.incl) Φ (G.outer w) := by
  refine apply_eq_of_pullback_eq (G.bijective_mfderiv_outer w).2 ?_
  refine (congrFun (G.outerExtension_spec φ).2.2 w).trans ((hφ w hws).trans ?_)
  rw [show P.incl = (G.fold ∘ Sum.map P₁.incl P₂.incl) ∘ G.outer from
      funext G.outer_spec.2.2.2.1,
    pullback_comp ((G.contMDiff_fold.comp (P₁.smooth_incl.sumMap
        P₂.smooth_incl)).mdifferentiable (by simp))
      (G.outer_spec.1.mdifferentiable (by simp))]

/-- The restriction of a field which is the restriction of a form agrees with that form on the
outer boundary of the first piece. -/
theorem restrictLeft_eq_pullback {s : Set P.N} {s₁ : Set P₁.N}
    (h₁ : ∀ w y, G.outer w = Sum.inl y → w ∈ s → y ∈ s₁) {q : ℕ} (φ : formsOn P s q)
    {Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hφ : ∀ y ∈ s, φ.1 y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ y) {w : P.N} {z : P₁.N}
    (hw : G.outer w = Sum.inl z) (hws : w ∈ s) :
    (G.restrictLeft h₁ q φ).1 z = pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) Φ) z := by
  have hd := (G.contMDiff_fold.comp (P₁.smooth_incl.sumMap P₂.smooth_incl)).mdifferentiable
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have e := G.outerExtension_eq_pullback φ hφ hws
  rw [hw] at e
  rw [← pullback_comp (G.contMDiff_fold_inl.mdifferentiable (by simp))
      (P₁.smooth_incl.mdifferentiable (by simp)),
    show (G.fold ∘ Sum.inl) ∘ P₁.incl = (G.fold ∘ Sum.map P₁.incl P₂.incl) ∘ Sum.inl from rfl,
    pullback_comp hd (ContMDiff.inl.mdifferentiable (n := ∞) (by simp))]
  ext v
  exact congrArg (fun a => a fun i => mfderiv (𝓡 n) (𝓡 n)
    (Sum.inl : P₁.N → P₁.N ⊕ P₂.N) z (v i)) e

/-- The restriction of a field which is the restriction of a form agrees with that form on the
outer boundary of the second piece. -/
theorem restrictRight_eq_pullback {s : Set P.N} {s₂ : Set P₂.N}
    (h₂ : ∀ w y, G.outer w = Sum.inr y → w ∈ s → y ∈ s₂) {q : ℕ} (φ : formsOn P s q)
    {Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hφ : ∀ y ∈ s, φ.1 y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ y) {w : P.N} {z : P₂.N}
    (hw : G.outer w = Sum.inr z) (hws : w ∈ s) :
    (G.restrictRight h₂ q φ).1 z = pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) Φ) z := by
  have hd := (G.contMDiff_fold.comp (P₁.smooth_incl.sumMap P₂.smooth_incl)).mdifferentiable
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have e := G.outerExtension_eq_pullback φ hφ hws
  rw [hw] at e
  rw [← pullback_comp (G.contMDiff_fold_inr.mdifferentiable (by simp))
      (P₂.smooth_incl.mdifferentiable (by simp)),
    show (G.fold ∘ Sum.inr) ∘ P₂.incl = (G.fold ∘ Sum.map P₁.incl P₂.incl) ∘ Sum.inr from rfl,
    pullback_comp hd (ContMDiff.inr.mdifferentiable (n := ∞) (by simp))]
  ext v
  exact congrArg (fun a => a fun i => mfderiv (𝓡 n) (𝓡 n)
    (Sum.inr : P₂.N → P₁.N ⊕ P₂.N) z (v i)) e

variable (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)

/-- The seam field representing the action of the first piece on two entries, with the sign of
the joining term. -/
theorem exists_seamField (r : ℕ) (x y : (stateFields P₁).Point) :
    ∃ J : formsOn P₂ (range G.seam₂) r, ∀ p, p + r = n →
      ∀ β : formsOn P₁ (range G.seam₁) p,
        effectiveAction G₁ [seamFieldB G β, x] + effectiveAction G₁ [seamFieldB G β, y] =
          (-1 : ℝ) ^ (n + p * (1 + r)) * seamIntegral G β J := by
  by_cases hr : r ≤ n
  swap
  · exact ⟨0, fun p hp => absurd hp (by omega)⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin (n + 1), n - (q : ℕ) = r := ⟨⟨n - r, by omega⟩, by simp; omega⟩
  obtain ⟨A, hA⟩ := G.exists_seamPartner G₁ q x
  obtain ⟨B, hB⟩ := G.exists_seamPartner G₁ q y
  refine ⟨(-1 : ℝ) ^ (n + (q : ℕ) * (1 + (n - (q : ℕ)))) • (A + B), fun p hp β => ?_⟩
  have := q.2
  obtain rfl : p = (q : ℕ) := by omega
  rw [← G.seamPairing_apply q β, map_smul, map_add, smul_eq_mul, G.seamPairing_apply,
    G.seamPairing_apply, ← hA, ← hB, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul]

variable {ħ : ℝ} (hħ : ħ ≠ 0)

/-- **Every closed form on the glued manifold has a period vector** for the glued exponent. -/
theorem exists_isPeriodVector_gluedExponent {q : ℕ} (φ : formsOn P P.aPart q)
    {Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ) (hΦd : Manifold.extDeriv (𝓡∂ (n + 1)) Φ = 0)
    (hφ : ∀ y ∈ P.aPart, φ.1 y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ y) :
    ∃ w : PairResidual P₁ P₂ (1 - (q : ℤ)), w.1.2 = 0 ∧ w.2.2 = 0 ∧
      IsPeriodVector (P := P) (V := PairResidual P₁ P₂) ħ (G.gluedExponent G₁ G₂ hħ) φ Φ w := by
  obtain ⟨hA₁, hA₂⟩ := G.exists_outer_of_mem_aPart
  have hc : Complex.I / (ħ : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  have real_of : ∀ {a b v : ℝ}, Complex.I / ħ * (a : ℂ) + Complex.I / ħ * (b : ℂ) =
      Complex.I / ħ * (v : ℂ) → a + b = v := fun h =>
    Complex.ofReal_injective (by
      push_cast
      exact mul_left_cancel₀ hc ((mul_add _ _ _).trans h))
  set Φ₁ := pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) Φ
  set Φ₂ := pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) Φ
  have hΦ₁ : IsSmoothForm (𝓡∂ (n + 1)) Φ₁ := hΦ.pullback G.contMDiff_fold_inl
  have hΦ₂ : IsSmoothForm (𝓡∂ (n + 1)) Φ₂ := hΦ.pullback G.contMDiff_fold_inr
  have hΦ₁d : Manifold.extDeriv (𝓡∂ (n + 1)) Φ₁ = 0 := by
    rw [extDeriv_pullback hΦ G.contMDiff_fold_inl, hΦd, pullback_zero]
  have hΦ₂d : Manifold.extDeriv (𝓡∂ (n + 1)) Φ₂ = 0 := by
    rw [extDeriv_pullback hΦ G.contMDiff_fold_inr, hΦd, pullback_zero]
  set φ₁ := G.restrictLeft G.outer_aPart_left q φ
  set φ₂ := G.restrictRight G.outer_aPart_right q φ
  obtain ⟨w₁, hw₁, hw₁v, hw₁ψ⟩ := G₁.exists_isPeriodVector ħ φ₁ hΦ₁ hΦ₁d fun z hz => by
    obtain ⟨u, hu, huz⟩ := hA₁ z hz
    exact G.restrictLeft_eq_pullback _ φ hφ huz hu
  obtain ⟨J, hJ⟩ := G.exists_seamField G₁ q ⟨Sum.inr (Sum.inl q), φ₁⟩ (leftPoint _ w₁)
  have hper : ∀ p, p + q = n → ∀ κ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 n) κ → Manifold.extDeriv (𝓡 n) κ = 0 →
      integral (𝓡 n) G.seamOrientation (wedgeForms κ (pullback (𝓡 n) (𝓡 n) G.seam₂ J.1 -
        pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) Φ₂)) = 0 := by
    intro p hp κ hκ hκd
    obtain ⟨β, hβ⟩ := G.exists_formsOn_seam₁ hκ
    have hβd : Manifold.extDeriv (𝓡 n) β.1 = 0 := by
      refine eq_of_pullback_eq_of_eq_zero (fun s => (G.bijective_mfderiv_seam₁ s).2)
        (fun y hy => ?_) (fun _ _ => rfl) ?_
      · rw [extDeriv_congr_of_eqOn (η' := 0) G.seam₁_spec.2.2.2.1.isClosed.isOpen_compl
          (fun z hz => β.2.2 z hz) hy]
        exact extDeriv_zero_apply y
      · rw [← extDeriv_pullback β.2.1 G.seam₁_spec.1, hβ, hκd, pullback_zero]
    let β₁ : formsOn P₁ P₁.bPart p :=
      ⟨β.1, β.2.1, fun y hy => β.2.2 y fun hr => hy (G.seam₁_spec.2.2.2.2 hr)⟩
    have h1 := real_of (hw₁ψ p hp β₁ hβd)
    rw [show effectiveAction G₁ [⟨Sum.inr (Sum.inr p), β₁⟩, ⟨Sum.inr (Sum.inl q), φ₁⟩] +
        effectiveAction G₁ [⟨Sum.inr (Sum.inr p), β₁⟩, leftPoint _ w₁] =
        (-1 : ℝ) ^ (n + p * (1 + q)) * seamIntegral G β J from hJ p hp β,
      mul_right_inj' (pow_ne_zero _ (by norm_num)),
      G.boundaryWedgeIntegral_seam₁ β (hΦ₁.pullback P₁.smooth_incl),
      ← pullback_comp (P₁.smooth_incl.mdifferentiable (by simp))
        (G.seam₁_spec.1.mdifferentiable (by simp)), G.pullback_seam₁, ← G.pullback_seam₂,
      seamIntegral, hβ] at h1
    have hsub := integral_wedgeForms_add_right G.seamOrientation hκ
      ((J.2.1.pullback G.seam₂_spec.1).sub (hΦ₂.pullback G.contMDiff_incl_seam₂))
      (hΦ₂.pullback G.contMDiff_incl_seam₂)
    rw [sub_add_cancel, h1] at hsub
    linarith
  obtain ⟨A₂, hA₂s, hA₂d, hA₂o, hA₂J⟩ := G.exists_closed_with_seam_restriction hΦ₂ hΦ₂d J hper
  obtain ⟨w₂, hw₂, hw₂v, hw₂ψ⟩ := G₂.exists_isPeriodVector ħ (φ₂ + G.seamInclusionA q J)
    hA₂s hA₂d fun z hz => by
    show φ₂.1 z + J.1 z = _
    by_cases hzs : z ∈ range G.seam₂
    · obtain ⟨s, rfl⟩ := hzs
      rw [((G.restrict_spec G.outer_aPart_left G.outer_aPart_right φ).1 s).2, zero_add,
        hA₂J _ (mem_range_self s)]
    · obtain ⟨u, hu, huz⟩ := hA₂ z hz hzs
      rw [J.2.2 z hzs, add_zero, hA₂o z hzs]
      exact G.restrictRight_eq_pullback _ φ hφ huz hu
  have hadd : ∀ y₂ : (stateFields P₂).Point,
      effectiveAction G₂ [y₂, ⟨Sum.inr (Sum.inl q), φ₂⟩] +
        effectiveAction G₂ [y₂, seamFieldA G J] =
      effectiveAction G₂ [y₂, ⟨Sum.inr (Sum.inl q), φ₂ + G.seamInclusionA q J⟩] := fun y₂ =>
    ((effectiveAction_mem G₂).1 [y₂] [] (Sum.inr (Sum.inl q)) φ₂ (G.seamInclusionA q J)).symm
  have hmain : ∀ y : (gluedFields G).Point,
      G.gluedExponent G₁ G₂ hħ [y, ⟨Sum.inr (Sum.inl q), φ⟩] +
        G.gluedExponent G₁ G₂ hħ [y, leftPoint _ (w₁, w₂)] =
      Complex.I / ħ *
        ((effectiveAction G₁ [G.leftRestriction y, ⟨Sum.inr (Sum.inl q), φ₁⟩] +
            effectiveAction G₁ [G.leftRestriction y, leftPoint _ w₁] +
          (effectiveAction G₂ [G.rightRestriction y,
              ⟨Sum.inr (Sum.inl q), φ₂ + G.seamInclusionA q J⟩] +
            effectiveAction G₂ [G.rightRestriction y, leftPoint _ w₂]) : ℝ) : ℂ) := by
    intro y
    rw [G.gluedExponent_add_eq G₁ G₂ hħ y φ (w₁, w₂) hw₂ J hJ, ← hadd]
    rfl
  refine ⟨(w₁, w₂), hw₁, hw₂, fun g v => (hmain _).trans ?_, fun p hp ψ hψd =>
    (hmain _).trans ?_⟩
  · refine mul_eq_zero_of_right _ (Complex.ofReal_eq_zero.2 ?_)
    exact (congrArg₂ (· + ·) (real_of (v := 0) ((hw₁v g v.1).trans (by simp)))
      (real_of (v := 0) ((hw₂v g v.2).trans (by simp)))).trans (add_zero 0)
  · obtain ⟨hd₁, hd₂⟩ := G.extDeriv_restrict_eq_zero G.outer_bPart_left G.outer_bPart_right ψ hψd
    refine congrArg _ (congrArg Complex.ofReal ?_)
    refine (congrArg₂ (· + ·)
      (real_of (hw₁ψ p hp (G.restrictLeft G.outer_bPart_left p ψ) hd₁))
      (real_of (hw₂ψ p hp (G.restrictRight G.outer_bPart_right p ψ) hd₂))).trans ?_
    rw [← mul_add, G.boundaryWedgeIntegral_eq_add G.outer_bPart_left G.outer_bPart_right ψ hΦ]
    refine congrArg _ (congrArg₂ (· + ·) rfl ?_)
    refine congrArg (integral (𝓡 n) P₂.boundaryOrientation) (funext fun z => ?_)
    by_cases hzs : z ∈ range G.seam₂
    · obtain ⟨s, rfl⟩ := hzs
      have h0 := ((G.restrict_spec G.outer_bPart_left G.outer_bPart_right ψ).1 s).2
      exact (BoundaryKernel.wedgeForms_eq_zero_left h0).trans
        (BoundaryKernel.wedgeForms_eq_zero_left h0).symm
    · exact wedgeForms_apply_congr rfl (hA₂o z hzs)

end BVBFV.BoundaryGluing
