/-
Residual fields of two glued pieces as closed forms that agree on the seam.
-/
import Canon.FieldTheory.BVBFV.SeamSplitting.GluedForm
import Canon.Lemmas.FieldTheory.BVBFV.Glued.AdaptedIdentification
import Canon.Lemmas.FieldTheory.BVBFV.ReducedFields.Extension

/-!
# Residual fields as forms on the pieces

A class on the first piece that comes from the glued manifold is continued on the second piece by a
closed form with any given residual part.  The two forms give a class on the glued manifold.

## Main results

* `Supplements.existsUnique_extensionA`, `existsUnique_extensionB`
* `Supplements.IsGluedA.restrictA_eq`, `IsGluedB.restrictB_eq`: the restriction to the first and
  the second piece.
* `Supplements.IsGluedA.eq`, `IsGluedB.eq`: the residual part determines the class.
-/

open scoped Manifold ContDiff
open BVBFV BVBFV.BoundaryGluing Manifold Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {p q : ℕ}

/-- A class of `H(M, ∂₁M)` is determined by its pairings. -/
theorem cohomologyA_ext {x x' : P.cohomologyA p}
    (h : ∀ q y, classPairing P p q y x = classPairing P p q y x') : x = x' := by
  by_cases hp : p ≤ n + 1
  · refine sub_eq_zero.1 (eq_zero_of_classPairing_left P (q := n + 1 - p) (by omega) _ fun y => ?_)
    rw [map_sub, h, sub_self]
  · exact (P.cohomologyA_eq_zero (by omega) _).trans (P.cohomologyA_eq_zero (by omega) _).symm

/-- A class of `H(M, ∂₂M)` is determined by its pairings. -/
theorem cohomologyB_ext {y y' : P.cohomologyB q}
    (h : ∀ p x, classPairing P p q y x = classPairing P p q y' x) : y = y' := by
  by_cases hq : q ≤ n + 1
  · refine sub_eq_zero.1 (eq_zero_of_classPairing_right P (p := n + 1 - q) (by omega) _ fun x => ?_)
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  · exact (P.cohomologyB_eq_zero (by omega) _).trans (P.cohomologyB_eq_zero (by omega) _).symm

/-- A class on the first piece relative to `∂₂M₁` has zero restriction to the seam. -/
theorem pullback_seam₁_closedB (G : BoundaryGluing P₁ P₂ P) (b : P₁.closedB q) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) b.1.1 = 0 := by
  rw [pullback_comp (P₁.smooth_incl.mdifferentiable (by simp))
    (G.seam₁_spec.1.mdifferentiable (by simp))]
  funext x
  ext v
  rw [pullback_apply, b.1.2.2 _ (G.seam₁_spec.2.2.2.2 (mem_range_self x))]
  rfl

/-- Adding a closed form `r` relative to `∂₁M₂` to the form on the second piece adds its class. -/
theorem IsGluedA.add {a : P₁.closedA p}
    {θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ} {x : P.cohomologyA p}
    (h : IsGluedA G a θ x) (r : P₂.closedA p) :
    IsGluedA G a (θ + r.1.1) (x + G.extendA p (P₂.classA p r)) := by
  refine ⟨h.1.add r.1.2.1, ?_, fun z hz hzs => ?_, ?_, fun q β => ?_⟩
  · rw [extDeriv_add h.1 r.1.2.1, h.2.1, P₂.extDeriv_eq_zero r, add_zero]
  · rw [pullback_add, Pi.add_apply, h.2.2.1 z hz hzs, r.1.2.2 z hz, add_zero]
  · rw [pullback_add, G.pullback_seam₂_closedA, add_zero, h.2.2.2.1]
  · obtain ⟨β₂, hβ⟩ := G.exists_restrictB β
    have e := (G.classPairing_extendA (P.classB q β) (P₂.classA p r)).trans
      ((congrArg (fun y => classPairing P₂ p q y _) (G.restrictB_class β β₂ hβ)).trans
        (classPairing_apply P₂ β₂ r))
    rw [P₂.wedgeIntegral_add_right (β.1.2.1.pullback G.contMDiff_fold_inr) h.1 r.1.2.1, ← hβ]
    exact (map_add _ x _).trans ((congrArg₂ (· + ·) (h.2.2.2.2 q β) e).trans
      (by rw [← hβ]; exact add_assoc _ _ _))

/-- Adding a closed form `r` relative to `∂₂M₁` to the form on the first piece adds its class. -/
theorem IsGluedB.add {b : P₂.closedB q}
    {θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ} {y : P.cohomologyB q}
    (h : IsGluedB G θ b y) (r : P₁.closedB q) :
    IsGluedB G (θ + r.1.1) b (y + G.extendB q (P₁.classB q r)) := by
  refine ⟨h.1.add r.1.2.1, ?_, fun z hz hzs => ?_, ?_, fun p α => ?_⟩
  · rw [extDeriv_add h.1 r.1.2.1, h.2.1, P₁.extDeriv_eq_zero r, add_zero]
  · rw [pullback_add, Pi.add_apply, h.2.2.1 z hz hzs, r.1.2.2 z hz, add_zero]
  · rw [pullback_add, pullback_seam₁_closedB, add_zero, h.2.2.2.1]
  · obtain ⟨α₁, hα⟩ := G.exists_restrictA α
    have e := (G.classPairing_extendB (P₁.classB q r) (P.classA p α)).trans
      ((congrArg (fun x => classPairing P₁ p q _ x) (G.restrictA_class α α₁ hα)).trans
        (classPairing_apply P₁ r α₁))
    rw [P₁.wedgeIntegral_add_left h.1 r.1.2.1 (α.1.2.1.pullback G.contMDiff_fold_inl), ← hα]
    exact (LinearMap.congr_fun (map_add _ y _) _).trans
      ((congrArg₂ (· + ·) (h.2.2.2.2 p α) e).trans (by rw [← hα]; exact add_right_comm _ _ _))

/-- The integral of a product with a closed form on `M` relative to `∂₁M` is that with the forms of
an adapted pair. -/
theorem wedgeIntegral_of_isAdaptedA (hpq : q + p = n + 1) {c : P₁.closedA p} {α : P.closedA p}
    {θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ} (h : G.IsAdaptedA c α θ)
    (β : P.closedB q) :
    P.wedgeIntegral β.1.1 α.1.1 =
      P₁.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1) c.1.1 +
        P₂.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1) θ := by
  rw [G.wedgeIntegral_eq_add β.1.2.1 α.1.2.1]
  exact h.2.2.2.2.2 q _ _ hpq (β.1.2.1.pullback G.contMDiff_fold_inl)
    (β.1.2.1.pullback G.contMDiff_fold_inr)
    (G.extDeriv_pullback_fold_inl_eq_zero β.1.2.1 (P.extDeriv_eq_zero β))
    (G.extDeriv_pullback_fold_inr_eq_zero β.1.2.1 (P.extDeriv_eq_zero β))
    (fun z hz hzs => G.pullback_inl_bPart_eq_zero β.1.2 hz hzs)
    ((G.pullback_seam₁ β.1.1).trans (G.pullback_seam₂ β.1.1).symm)

/-- The integral of a product with a closed form on `M` relative to `∂₂M` is that with the forms of
an adapted pair. -/
theorem wedgeIntegral_of_isAdaptedB (hpq : q + p = n + 1) {c : P₂.closedB q} {β : P.closedB q}
    {θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ} (h : G.IsAdaptedB c β θ)
    (α : P.closedA p) :
    P.wedgeIntegral β.1.1 α.1.1 =
      P₁.wedgeIntegral θ (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) +
        P₂.wedgeIntegral c.1.1
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1) := by
  rw [G.wedgeIntegral_eq_add β.1.2.1 α.1.2.1]
  exact h.2.2.2.2.2 p _ _ hpq (α.1.2.1.pullback G.contMDiff_fold_inl)
    (α.1.2.1.pullback G.contMDiff_fold_inr)
    (G.extDeriv_pullback_fold_inl_eq_zero α.1.2.1 (P.extDeriv_eq_zero α))
    (G.extDeriv_pullback_fold_inr_eq_zero α.1.2.1 (P.extDeriv_eq_zero α))
    (fun z hz hzs => G.pullback_inr_aPart_eq_zero α.1.2 hz hzs)
    ((G.pullback_seam₁ α.1.1).trans (G.pullback_seam₂ α.1.1).symm)

/-- The class of the first form of an adapted pair is glued from the second and the representative.
-/
theorem isGluedA_of_isAdaptedA {c : P₁.closedA p} {α : P.closedA p}
    {θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ} (h : G.IsAdaptedA c α θ) :
    IsGluedA G c θ (P.classA p α) := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun q β => (classPairing_apply P β α).trans ?_⟩
  by_cases hpq : p + q = n + 1
  · exact wedgeIntegral_of_isAdaptedA ((add_comm q p).trans hpq) h β
  · exact (P.wedgeIntegral_eq_zero_of_ne hpq _ _).trans ((congrArg₂ (· + ·)
      (P₁.wedgeIntegral_eq_zero_of_ne hpq _ _)
      (P₂.wedgeIntegral_eq_zero_of_ne hpq _ _)).trans (add_zero 0)).symm

/-- The class of the first form of an adapted pair is glued from the second and the representative.
-/
theorem isGluedB_of_isAdaptedB {c : P₂.closedB q} {β : P.closedB q}
    {θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ} (h : G.IsAdaptedB c β θ) :
    IsGluedB G θ c (P.classB q β) := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun p α => (classPairing_apply P β α).trans ?_⟩
  by_cases hpq : p + q = n + 1
  · exact wedgeIntegral_of_isAdaptedB ((add_comm q p).trans hpq) h α
  · exact (P.wedgeIntegral_eq_zero_of_ne hpq _ _).trans ((congrArg₂ (· + ·)
      (P₁.wedgeIntegral_eq_zero_of_ne hpq _ _)
      (P₂.wedgeIntegral_eq_zero_of_ne hpq _ _)).trans (add_zero 0)).symm

/-- The restriction of a glued class to the first piece is the class of the form there. -/
theorem IsGluedA.restrictA_eq {a : P₁.closedA p}
    {θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ} {x : P.cohomologyA p}
    (h : IsGluedA G a θ x) : G.restrictA p x = P₁.classA p a := by
  refine cohomologyA_ext fun q y => ?_
  obtain ⟨b, rfl⟩ := classB_surjective P₁ _ y
  obtain ⟨β, β₁, h0, h₁, e⟩ := FurtherNotions.BVBFV.exists_extension_by_zeroB G b
  rw [← e, ← G.classPairing_extendB, G.extendB_class β β₁ h0 h₁, h.2.2.2.2, classPairing_apply,
    ← h₁, P₂.wedgeIntegral_eq_zero_left _ h0, add_zero]

/-- The restriction of a glued class to the second piece is the class of the form there. -/
theorem IsGluedB.restrictB_eq {b : P₂.closedB q}
    {θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ} {y : P.cohomologyB q}
    (h : IsGluedB G θ b y) : G.restrictB q y = P₂.classB q b := by
  refine cohomologyB_ext fun p x => ?_
  obtain ⟨a, rfl⟩ := classA_surjective P₂ _ x
  obtain ⟨α, α₂, h0, h₂, e⟩ := FurtherNotions.BVBFV.exists_extension_by_zeroA G a
  rw [← e, ← G.classPairing_extendA, G.extendA_class α α₂ h0 h₂, h.2.2.2.2, classPairing_apply,
    ← h₂, P₁.wedgeIntegral_eq_zero_right _ h0, zero_add]

/-- **A glued class is determined** by the form on the first piece and the integrals of the products
of the form on the second with the representatives there. -/
theorem IsGluedA.eq (f : GaugeFixing P₂) {a : P₁.closedA p}
    {θ θ' : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ} {x x' : P.cohomologyA p}
    (h : IsGluedA G a θ x) (h' : IsGluedA G a θ' x') (e : ∀ k (y : P₂.cohomologyB k),
      P₂.wedgeIntegral (f.repB k y).1.1 θ = P₂.wedgeIntegral (f.repB k y).1.1 θ') : x = x' := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, θ = θ' + ψ := ⟨θ - θ', (add_sub_cancel θ' θ).symm⟩
  have hψ : ψ ∈ smoothForms (𝓡∂ (n + 1)) P₂.M p := by
    simpa using (smoothForms (𝓡∂ (n + 1)) P₂.M p).sub_mem h.1 h'.1
  have hd : Manifold.extDeriv (𝓡∂ (n + 1)) ψ = 0 := by
    simpa [extDeriv_add h'.1 hψ, h'.2.1] using h.2.1
  have hz : ∀ z ∈ P₂.aPart, pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl ψ z = 0 := fun z hz => by
    by_cases hzs : z ∈ range G.seam₂
    · obtain ⟨s, rfl⟩ := hzs
      refine apply_eq_of_pullback_eq (η' := 0) (G.bijective_mfderiv_seam₂ s).2 (congrFun ?_ s)
      rw [← pullback_comp (P₂.smooth_incl.mdifferentiable (by simp))
        (G.seam₂_spec.1.mdifferentiable (by simp)), pullback_zero]
      simpa [pullback_add, h'.2.2.2.1] using h.2.2.2.1
    · simpa [pullback_add, h'.2.2.1 z hz hzs] using h.2.2.1 z hz hzs
  let r : P₂.closedA p := ⟨⟨ψ, hψ, hz⟩, LinearMap.mem_ker.2 hd⟩
  have hr : P₂.classA p r = 0 := cohomologyA_ext fun k y => by
    have hk := e k y
    rw [P₂.wedgeIntegral_add_right (f.repB k y).1.2.1 h'.1 hψ, add_eq_left] at hk
    rw [map_zero, ← f.classB_repB k y, classPairing_apply]
    exact hk
  have hx := h'.add r
  rw [hr, map_zero, add_zero] at hx
  refine cohomologyA_ext fun q y => ?_
  obtain ⟨β, rfl⟩ := classB_surjective P _ y
  exact (h.2.2.2.2 q β).trans (hx.2.2.2.2 q β).symm

/-- **A glued class is determined** by the form on the second piece and the integrals of the
products of the form on the first with the representatives there. -/
theorem IsGluedB.eq (f : GaugeFixing P₁) {b : P₂.closedB q}
    {θ θ' : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ} {y y' : P.cohomologyB q}
    (h : IsGluedB G θ b y) (h' : IsGluedB G θ' b y') (e : ∀ k (x : P₁.cohomologyA k),
      P₁.wedgeIntegral θ (f.repA k x).1.1 = P₁.wedgeIntegral θ' (f.repA k x).1.1) : y = y' := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, θ = θ' + ψ := ⟨θ - θ', (add_sub_cancel θ' θ).symm⟩
  have hψ : ψ ∈ smoothForms (𝓡∂ (n + 1)) P₁.M q := by
    simpa using (smoothForms (𝓡∂ (n + 1)) P₁.M q).sub_mem h.1 h'.1
  have hd : Manifold.extDeriv (𝓡∂ (n + 1)) ψ = 0 := by
    simpa [extDeriv_add h'.1 hψ, h'.2.1] using h.2.1
  have hz : ∀ z ∈ P₁.bPart, pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl ψ z = 0 := fun z hz => by
    by_cases hzs : z ∈ range G.seam₁
    · obtain ⟨s, rfl⟩ := hzs
      refine apply_eq_of_pullback_eq (η' := 0) (G.bijective_mfderiv_seam₁ s).2 (congrFun ?_ s)
      rw [← pullback_comp (P₁.smooth_incl.mdifferentiable (by simp))
        (G.seam₁_spec.1.mdifferentiable (by simp)), pullback_zero]
      simpa [pullback_add, h'.2.2.2.1] using h.2.2.2.1
    · simpa [pullback_add, h'.2.2.1 z hz hzs] using h.2.2.1 z hz hzs
  let r : P₁.closedB q := ⟨⟨ψ, hψ, hz⟩, LinearMap.mem_ker.2 hd⟩
  have hr : P₁.classB q r = 0 := cohomologyB_ext fun k x => by
    have hk := e k x
    rw [P₁.wedgeIntegral_add_left h'.1 hψ (f.repA k x).1.2.1, add_eq_left] at hk
    rw [map_zero, LinearMap.zero_apply, ← f.classA_repA k x, classPairing_apply]
    exact hk
  have hy := h'.add r
  rw [hr, map_zero, add_zero] at hy
  refine cohomologyB_ext fun p x => ?_
  obtain ⟨α, rfl⟩ := classA_surjective P _ x
  exact (h.2.2.2.2 p α).trans (hy.2.2.2.2 p α).symm

/-- **The classes on the first piece that come from `M` are extended to `M`** linearly: their
representatives are continued on the second piece by closed forms without residual part. -/
theorem exists_extensionA (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂) (p : ℕ) :
    ∃ e : G.unpairedA p →ₗ[ℝ] P.cohomologyA p, ∀ a : G.unpairedA p, ∃ θ,
      IsGluedA G (f₁.repA p a) θ (e a) ∧ ∀ k y, P₂.wedgeIntegral (f₂.repB k y).1.1 θ = 0 := by
  obtain ⟨res, -, hres, -⟩ := G.exists_restrictionA p
  obtain ⟨L, Θ, hL, hA, -⟩ := G.exists_adaptedFormsA f₁ hres
    fun α => G.restrictA_class α _ (hres α)
  obtain ⟨τ, hτ⟩ := f₂.exists_classA_of_pairing (-Θ)
  obtain ⟨ξ, -, hξ, -⟩ := G.exists_orthogonal_extensions
  refine ⟨ξ p + G.extendA p ∘ₗ τ ∘ₗ ξ p, fun a => ?_⟩
  have h := hA (ξ p a)
  rw [hξ] at h
  obtain ⟨r, hr⟩ : ∃ r, P₂.classA p r = τ (ξ p a) := ⟨_, f₂.classA_repA p _⟩
  refine ⟨(Θ (ξ p a)).1 + r.1.1, ?_, fun k y => ?_⟩
  · have g := (isGluedA_of_isAdaptedA h).add r
    rw [hL, hr] at g
    exact g
  · have hk := classPairing_apply P₂ (f₂.repB k y) r
    rw [f₂.classB_repB, hr, hτ] at hk
    rw [P₂.wedgeIntegral_add_right (f₂.repB k y).1.2.1 h.1 r.1.2.1, ← hk,
      ← P₂.wedgeIntegral_add_right (f₂.repB k y).1.2.1 h.1 ((-Θ) (ξ p a)).2]
    exact P₂.wedgeIntegral_eq_zero_right _ (add_neg_cancel (Θ (ξ p a)).1)

/-- **The classes on the second piece that come from `M` are extended to `M`** linearly: their
representatives are continued on the first piece by closed forms without residual part. -/
theorem exists_extensionB (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂) (q : ℕ) :
    ∃ e : G.unpairedB q →ₗ[ℝ] P.cohomologyB q, ∀ b : G.unpairedB q, ∃ θ,
      IsGluedB G θ (f₂.repB q b) (e b) ∧ ∀ k x, P₁.wedgeIntegral θ (f₁.repA k x).1.1 = 0 := by
  obtain ⟨res, -, hres, -⟩ := G.exists_restrictionB q
  obtain ⟨L, Θ, hL, hB, -⟩ := G.exists_adaptedFormsB f₂ hres
    fun β => G.restrictB_class β _ (hres β)
  obtain ⟨σ, hσ⟩ := f₁.exists_classB_of_pairing (-Θ)
  obtain ⟨-, ζ, -, hζ, -⟩ := G.exists_orthogonal_extensions
  refine ⟨ζ q + G.extendB q ∘ₗ σ ∘ₗ ζ q, fun b => ?_⟩
  have h := hB (ζ q b)
  rw [hζ] at h
  obtain ⟨r, hr⟩ : ∃ r, P₁.classB q r = σ (ζ q b) := ⟨_, f₁.classB_repB q _⟩
  refine ⟨(Θ (ζ q b)).1 + r.1.1, ?_, fun k x => ?_⟩
  · have g := (isGluedB_of_isAdaptedB h).add r
    rw [hL, hr] at g
    exact g
  · have hk := classPairing_apply P₁ r (f₁.repA k x)
    rw [f₁.classA_repA, hr, hσ] at hk
    rw [P₁.wedgeIntegral_add_left h.1 r.1.2.1 (f₁.repA k x).1.2.1, ← hk,
      ← P₁.wedgeIntegral_add_left h.1 ((-Θ) (ζ q b)).2 (f₁.repA k x).1.2.1]
    exact P₁.wedgeIntegral_eq_zero_left _ (add_neg_cancel (Θ (ζ q b)).1)

/-- **There is exactly one extension** of the classes on the first piece that come from `M` which
continues their representatives on the second piece by closed forms without residual part. -/
theorem existsUnique_extensionA (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂) (p : ℕ) :
    ∃! e : G.unpairedA p →ₗ[ℝ] P.cohomologyA p, ∀ a : G.unpairedA p, ∃ θ,
      IsGluedA G (f₁.repA p a) θ (e a) ∧ ∀ k y, P₂.wedgeIntegral (f₂.repB k y).1.1 θ = 0 := by
  obtain ⟨e, he⟩ := exists_extensionA (G := G) f₁ f₂ p
  refine ⟨e, he, fun e' he' => LinearMap.ext fun a => ?_⟩
  obtain ⟨θ, h, h0⟩ := he a
  obtain ⟨θ', h', h0'⟩ := he' a
  exact h'.eq f₂ h fun k y => (h0' k y).trans (h0 k y).symm

/-- **There is exactly one extension** of the classes on the second piece that come from `M` which
continues their representatives on the first piece by closed forms without residual part. -/
theorem existsUnique_extensionB (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂) (q : ℕ) :
    ∃! e : G.unpairedB q →ₗ[ℝ] P.cohomologyB q, ∀ b : G.unpairedB q, ∃ θ,
      IsGluedB G θ (f₂.repB q b) (e b) ∧ ∀ k x, P₁.wedgeIntegral θ (f₁.repA k x).1.1 = 0 := by
  obtain ⟨e, he⟩ := exists_extensionB (G := G) f₁ f₂ q
  refine ⟨e, he, fun e' he' => LinearMap.ext fun b => ?_⟩
  obtain ⟨θ, h, h0⟩ := he b
  obtain ⟨θ', h', h0'⟩ := he' b
  exact h'.eq f₁ h fun k x => (h0' k x).trans (h0 k x).symm

end Supplements
