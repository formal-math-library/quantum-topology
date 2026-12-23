/-
Exactness for glued polarised manifolds.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GluingStokes
import Canon.Lemmas.FieldTheory.BVBFV.WedgeIntegralLinear
import Canon.Lemmas.Manifold.CutAlongSequence
import Canon.Lemmas.Manifold.SumForm

/-!
# Exactness of the sequence of a gluing

Dually stated: a class on the first piece which pairs to zero with every restriction from the
glued manifold comes from the connecting map of the seam, so it pairs to zero with every class
whose restriction to the seam is orthogonal to the classes of the second piece; and the same with
the pieces exchanged.

## Main results

* `BVBFV.BoundaryGluing.seam_eq_zero_of_restriction₁`, `seam_eq_zero_of_restriction₂`: restrictions
  are orthogonal on the seam to the classes of the other piece.
* `BVBFV.BoundaryGluing.wedgeIntegral_eq_zero_of_exact`: classes dying on different pieces are
  orthogonal.
* `BVBFV.BoundaryGluing.orthogonal_of_seam₁`, `orthogonal_of_seam₂`: exactness.
* `BVBFV.BoundaryGluing.exists_extension₂`: extension by zero from the second piece.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

open BoundaryKernel (wedgeForms_eq_zero_left wedgeForms_eq_zero_right integral_eq_zero)

namespace PolarisedManifold

variable {n : ℕ} (P : PolarisedManifold n) {p q : ℕ}

/-- The integral is additive in the first factor. -/
theorem wedgeIntegral_add_left {a a' : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {b : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (ha' : IsSmoothForm (𝓡∂ (n + 1)) a')
    (hb : IsSmoothForm (𝓡∂ (n + 1)) b) :
    P.wedgeIntegral (a + a') b = P.wedgeIntegral a b + P.wedgeIntegral a' b := by
  by_cases hpq : p + q = n + 1
  · exact integral_wedgeForms_add_left _ ha ha' hb
  · simp [P.wedgeIntegral_eq_zero_of_ne hpq]

/-- The integral is additive in the second factor. -/
theorem wedgeIntegral_add_right {a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {b b' : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (hb : IsSmoothForm (𝓡∂ (n + 1)) b)
    (hb' : IsSmoothForm (𝓡∂ (n + 1)) b') :
    P.wedgeIntegral a (b + b') = P.wedgeIntegral a b + P.wedgeIntegral a b' := by
  by_cases hpq : p + q = n + 1
  · exact integral_wedgeForms_add_right _ ha hb hb'
  · simp [P.wedgeIntegral_eq_zero_of_ne hpq]

/-- The integral with a zero first factor. -/
theorem wedgeIntegral_eq_zero_left {a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (b : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) (ha : a = 0) :
    P.wedgeIntegral a b = 0 :=
  integral_eq_zero _ fun x => wedgeForms_eq_zero_left (congrFun ha x)

/-- The integral with a zero second factor. -/
theorem wedgeIntegral_eq_zero_right (a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    {b : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ} (hb : b = 0) :
    P.wedgeIntegral a b = 0 :=
  integral_eq_zero _ fun x => wedgeForms_eq_zero_right (congrFun hb x)

/-- A closed form relative to a part has vanishing differential. -/
theorem extDeriv_eq_zero {t : Set P.N}
    (α : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t p)) :
    Manifold.extDeriv (𝓡∂ (n + 1)) α.1.1 = 0 :=
  LinearMap.mem_ker.1 α.2

end PolarisedManifold

namespace BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {p q : ℕ}

/-- Stokes' theorem for a product on the seam. -/
theorem seam_stokes {l m : ℕ} (hlm : l + m + 1 = n)
    {L : (x : G.S) → TangentSpace (𝓡 n) x [⋀^Fin l]→L[ℝ] ℝ}
    {N : (x : G.S) → TangentSpace (𝓡 n) x [⋀^Fin m]→L[ℝ] ℝ}
    (hL : IsSmoothForm (𝓡 n) L) (hN : IsSmoothForm (𝓡 n) N)
    {L' : (x : G.S) → TangentSpace (𝓡 n) x [⋀^Fin (l + 1)]→L[ℝ] ℝ}
    {N' : (x : G.S) → TangentSpace (𝓡 n) x [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hL' : Manifold.extDeriv (𝓡 n) L = L') (hN' : Manifold.extDeriv (𝓡 n) N = N') :
    integral (𝓡 n) G.seamOrientation (wedgeForms L' N) +
      (-1 : ℝ) ^ l * integral (𝓡 n) G.seamOrientation (wedgeForms L N') = 0 := by
  subst hL' hN'
  have hdim : l + m + 1 = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  rw [← integral_extDeriv_wedgeForms _ hdim hL hN]
  exact integral_extDeriv_eq_zero _ hdim (WedgeAlgebra.isSmoothForm_wedgeForms hL hN)

/-- The restriction of a class to the first piece is orthogonal on the seam to the classes of the
second. -/
theorem seam_eq_zero_of_restriction₁ (hpq : q + p = n) (β₂ : P₂.closedB q) (α : P.closedA p) :
    integral (𝓡 n) G.seamOrientation
      (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β₂.1.1)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) G.seam α.1.1)) = 0 := by
  rw [← G.pullback_seam₂ α.1.1,
    G.stokes_seam₂ hpq β₂.1.2.1 (α.1.2.1.pullback G.contMDiff_fold_inr) fun z hz => ?_,
    P₂.wedgeIntegral_eq_zero_left _ (P₂.extDeriv_eq_zero β₂), P₂.wedgeIntegral_eq_zero_right,
    mul_zero, add_zero, neg_zero]
  · rw [extDeriv_pullback α.1.2.1 G.contMDiff_fold_inr, P.extDeriv_eq_zero α, pullback_zero]
  · by_cases ha : z ∈ P₂.aPart
    · exact Or.inr (G.pullback_inr_aPart_eq_zero α.1.2 ha hz)
    · exact Or.inl (β₂.1.2.2 z ha)

/-- The restriction of a class to the second piece is orthogonal on the seam to the classes of the
first. -/
theorem seam_eq_zero_of_restriction₂ (hpq : q + p = n) (β : P.closedB q) (α₁ : P₁.closedA p) :
    integral (𝓡 n) G.seamOrientation
      (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) G.seam β.1.1)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α₁.1.1)) = 0 := by
  rw [← G.pullback_seam₁ β.1.1,
    G.stokes_seam₁ hpq (β.1.2.1.pullback G.contMDiff_fold_inl) α₁.1.2.1 fun z hz => ?_,
    P₁.wedgeIntegral_eq_zero_left, P₁.wedgeIntegral_eq_zero_right _ (P₁.extDeriv_eq_zero α₁),
    mul_zero, add_zero]
  · rw [extDeriv_pullback β.1.2.1 G.contMDiff_fold_inl, P.extDeriv_eq_zero β, pullback_zero]
  · by_cases ha : z ∈ P₁.aPart
    · exact Or.inr (α₁.1.2.2 z ha)
    · exact Or.inl (G.pullback_inl_bPart_eq_zero β.1.2 ha hz)

set_option maxHeartbeats 400000 in
/-- A class which dies on the first piece and one which dies on the second are orthogonal. -/
theorem wedgeIntegral_eq_zero_of_exact (hpq : q + p = n + 1) (β : P.closedB q) (α : P.closedA p)
    (hβ : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 ∈
      relativeExactForms (𝓡∂ (n + 1)) P₂.M (𝓡 n) P₂.incl P₂.bPart q)
    (hα : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 ∈
      relativeExactForms (𝓡∂ (n + 1)) P₁.M (𝓡 n) P₁.incl P₁.aPart p) :
    P.wedgeIntegral β.1.1 α.1.1 = 0 := by
  rw [G.wedgeIntegral_eq_add β.1.2.1 α.1.2.1]
  have hb0 : Manifold.extDeriv (𝓡∂ (n + 1))
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1) = 0 := by
    rw [extDeriv_pullback β.1.2.1 G.contMDiff_fold_inl, P.extDeriv_eq_zero β, pullback_zero]
  have ha0 : Manifold.extDeriv (𝓡∂ (n + 1))
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1) = 0 := by
    rw [extDeriv_pullback α.1.2.1 G.contMDiff_fold_inr, P.extDeriv_eq_zero α, pullback_zero]
  cases p with
  | zero =>
    rw [(Submodule.mem_bot ℝ).1 hα, P₁.wedgeIntegral_eq_zero_right _ rfl, zero_add]
    obtain ⟨l, rfl⟩ : ∃ l, q = l + 1 := ⟨n, by omega⟩
    obtain ⟨⟨lam, hlam⟩, hd⟩ := hβ
    rw [← hd]
    have h := G.stokes_seam₂ (show l + 0 = n by omega) hlam.1
      (α.1.2.1.pullback G.contMDiff_fold_inr) fun z hz => by
        by_cases ha : z ∈ P₂.aPart
        · exact Or.inr (G.pullback_inr_aPart_eq_zero α.1.2 ha hz)
        · exact Or.inl (hlam.2 z ha)
    rw [G.pullback_seam₂, ← G.pullback_seam₁, (Submodule.mem_bot ℝ).1 hα, pullback_zero,
      integral_eq_zero _ fun x => wedgeForms_eq_zero_right rfl,
      P₂.wedgeIntegral_eq_zero_right _ ha0, mul_zero, add_zero] at h
    exact neg_eq_zero.1 h.symm
  | succ m =>
    obtain ⟨⟨mu, hmu⟩, hdmu⟩ := hα
    have h₁ := G.stokes_seam₁ (show q + m = n by omega)
      (β.1.2.1.pullback G.contMDiff_fold_inl) hmu.1 fun z hz => by
        by_cases ha : z ∈ P₁.aPart
        · exact Or.inr (hmu.2 z ha)
        · exact Or.inl (G.pullback_inl_bPart_eq_zero β.1.2 ha hz)
    rw [show Manifold.extDeriv (𝓡∂ (n + 1)) mu =
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 from hdmu,
      P₁.wedgeIntegral_eq_zero_left _ hb0, zero_add, G.pullback_seam₁] at h₁
    cases q with
    | zero =>
      rw [(Submodule.mem_bot ℝ).1 hβ, P₂.wedgeIntegral_eq_zero_left _ rfl, add_zero]
      rw [← G.pullback_seam₂, (Submodule.mem_bot ℝ).1 hβ, pullback_zero,
        integral_eq_zero _ fun x => wedgeForms_eq_zero_left rfl, pow_zero, one_mul] at h₁
      exact h₁.symm
    | succ l =>
      obtain ⟨⟨lam, hlam⟩, hdlam⟩ := hβ
      have h₂ := G.stokes_seam₂ (show l + (m + 1) = n by omega) hlam.1
        (α.1.2.1.pullback G.contMDiff_fold_inr) fun z hz => by
          by_cases ha : z ∈ P₂.aPart
          · exact Or.inr (G.pullback_inr_aPart_eq_zero α.1.2 ha hz)
          · exact Or.inl (hlam.2 z ha)
      rw [show Manifold.extDeriv (𝓡∂ (n + 1)) lam =
          pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 from hdlam,
        P₂.wedgeIntegral_eq_zero_right _ ha0, mul_zero, add_zero, G.pullback_seam₂] at h₂
      have e₂ : Manifold.extDeriv (𝓡 n)
          (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) lam) =
            pullback (𝓡 n) (𝓡∂ (n + 1)) G.seam β.1.1 := by
        rw [extDeriv_pullback hlam.1 G.contMDiff_incl_seam₂, ← G.pullback_seam₂ β.1.1]
        exact congrArg _ hdlam
      have e₁ : Manifold.extDeriv (𝓡 n)
          (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) mu) =
            pullback (𝓡 n) (𝓡∂ (n + 1)) G.seam α.1.1 := by
        rw [extDeriv_pullback hmu.1 G.contMDiff_incl_seam₁, ← G.pullback_seam₁ α.1.1]
        exact congrArg _ hdmu
      have hS := G.seam_stokes (show l + m + 1 = n by omega)
        (hlam.1.pullback G.contMDiff_incl_seam₂) (hmu.1.pullback G.contMDiff_incl_seam₁) e₂ e₁
      have hsq : ((-1 : ℝ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
      rw [pow_succ] at h₁
      linear_combination (-(-1 : ℝ) ^ l) * hS + (-1 : ℝ) ^ l * h₁ +
          h₂ * ((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) -
        (P₁.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1)
            (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) +
          P₂.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
            (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1)) * hsq

/-- The boundary of the glued manifold consists of a part and the rest. -/
theorem boundary_eq_union (t : Set P.N) :
    (𝓡∂ (n + 1)).boundary P.M = P.incl '' t ∪ P.incl '' tᶜ := by
  rw [← image_union, union_compl_self, image_univ, P.incl_spec.2.1]

/-- The two copies of the seam in the pieces. -/
theorem range_copies :
    range (Sum.inl ∘ P₁.incl ∘ G.seam₁) ∪ range (Sum.inr ∘ P₂.incl ∘ G.seam₂) =
      (Sum.inl '' (P₁.incl '' range G.seam₁) ∪ Sum.inr '' (P₂.incl '' range G.seam₂) :
        Set (P₁.M ⊕ P₂.M)) := by
  simp only [range_comp]

/-- A boundary point of the first piece over a part of the boundary of the glued manifold is a
point of the part `s`, when `s` contains the points off the seam that lie over it. -/
theorem exists_mem_of_fold_inl_mem {t : Set P.N} (ht : IsClopen t) {x : P₁.M}
    (hx : G.fold (Sum.inl x) ∈ P.incl '' t) :
    ∃ z, P₁.incl z = x ∧ z ∉ range G.seam₁ ∧
      ∀ w, G.outer w = Sum.inl z → w ∈ t := by
  have hR := P.incl_spec.2.1.subset
  have hxb := (G.isCutAlong.preimage_clopen ((ht.compl.isClosed.isCompact.image
    P.smooth_incl.continuous).isClosed) (disjoint_image_of_injective P.incl_spec.1.injective
      disjoint_compl_right) (boundary_eq_union (P := P) t)).1 hx
  rw [ModelWithCorners.boundary_disjointUnion] at hxb
  rcases hxb with ⟨x', hx', he⟩ | ⟨x', -, he⟩
  · obtain rfl := Sum.inl_injective he
    obtain ⟨z, rfl⟩ := P₁.incl_spec.2.1.symm.subset hx'
    have hzs : z ∉ range G.seam₁ := fun hz => by
      obtain ⟨y, rfl⟩ := hz
      refine G.isCutAlong.notMem_copies ?_ (Or.inl ⟨y, rfl⟩)
      obtain ⟨w, -, hw⟩ := hx
      exact hR ⟨w, hw⟩
    refine ⟨z, rfl, hzs, fun w hw => ?_⟩
    obtain ⟨w', hw', hwi⟩ := hx
    obtain ⟨w'', hw'', hwi''⟩ := G.exists_outer_eq_inl hzs
    have e : w = w'' := G.outer_spec.2.1 (hw.trans hw''.symm)
    rw [e, ← P.incl_spec.1.injective (hwi.trans hwi''.symm)]
    exact hw'
  · exact absurd he (by simp)

/-- A boundary point of the second piece over a part of the boundary of the glued manifold. -/
theorem exists_mem_of_fold_inr_mem {t : Set P.N} (ht : IsClopen t) {x : P₂.M}
    (hx : G.fold (Sum.inr x) ∈ P.incl '' t) :
    ∃ z, P₂.incl z = x ∧ z ∉ range G.seam₂ ∧
      ∀ w, G.outer w = Sum.inr z → w ∈ t := by
  have hR := P.incl_spec.2.1.subset
  have hxb := (G.isCutAlong.preimage_clopen ((ht.compl.isClosed.isCompact.image
    P.smooth_incl.continuous).isClosed) (disjoint_image_of_injective P.incl_spec.1.injective
      disjoint_compl_right) (boundary_eq_union (P := P) t)).1 hx
  rw [ModelWithCorners.boundary_disjointUnion] at hxb
  rcases hxb with ⟨x', -, he⟩ | ⟨x', hx', he⟩
  · exact absurd he (by simp)
  · obtain rfl := Sum.inr_injective he
    obtain ⟨z, rfl⟩ := P₂.incl_spec.2.1.symm.subset hx'
    have hzs : z ∉ range G.seam₂ := fun hz => by
      obtain ⟨y, rfl⟩ := hz
      refine G.isCutAlong.notMem_copies ?_ (Or.inr ⟨y, rfl⟩)
      obtain ⟨w, -, hw⟩ := hx
      exact hR ⟨w, hw⟩
    refine ⟨z, rfl, hzs, fun w hw => ?_⟩
    obtain ⟨w', hw', hwi⟩ := hx
    obtain ⟨w'', hw'', hwi''⟩ := G.exists_outer_eq_inr hzs
    have e : w = w'' := G.outer_spec.2.1 (hw.trans hw''.symm)
    rw [e, ← P.incl_spec.1.injective (hwi.trans hwi''.symm)]
    exact hw'

/-- Closed forms on the pieces relative to a part of the boundary and with equal restrictions to
the seam make such a form on the disjoint union. -/
theorem exists_sum_cocycle {t : Set P.N} (ht : IsClopen t) {s₁ : Set P₁.N} {s₂ : Set P₂.N}
    (hs₁ : ∀ z w, G.outer w = Sum.inl z → w ∈ t → z ∈ s₁)
    (hs₂ : ∀ z w, G.outer w = Sum.inr z → w ∈ t → z ∈ s₂)
    (η : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P₁.M (𝓡 n) P₁.incl s₁ q))
    (ζ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P₂.M (𝓡 n) P₂.incl s₂ q))
    (heq : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) η.1.1 =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) ζ.1.1) :
    ∃ θ' ∈ cocyclesOn (I := 𝓡∂ (n + 1)) (tangentialZero (G.fold ⁻¹' (P.incl '' t))) univ q,
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inl θ' = η.1.1 ∧
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inr θ' = ζ.1.1 ∧
      pullback (𝓡 n) (𝓡∂ (n + 1)) (Sum.inl ∘ P₁.incl ∘ G.seam₁) θ' =
        pullback (𝓡 n) (𝓡∂ (n + 1)) (Sum.inr ∘ P₂.incl ∘ G.seam₂) θ' := by
  obtain ⟨θ', hθ', hl, hr⟩ := exists_sum_form η.1.2.1 ζ.1.2.1
  have hdθ' : Manifold.extDeriv (𝓡∂ (n + 1)) θ' = 0 := sum_form_ext
    (by rw [← extDeriv_pullback hθ' ContMDiff.inl, hl, P₁.extDeriv_eq_zero η, pullback_zero])
    (by rw [← extDeriv_pullback hθ' ContMDiff.inr, hr, P₂.extDeriv_eq_zero ζ, pullback_zero])
  have hi₁ := (mem_relativeForms_iff P₁.smooth_incl P₁.incl_spec.2.1.subset P₁.incl_spec.2.2
    s₁).1 η.1.2
  have hi₂ := (mem_relativeForms_iff P₂.smooth_incl P₂.incl_spec.2.1.subset P₂.incl_spec.2.2
    s₂).1 ζ.1.2
  refine ⟨θ', ⟨fun x _ => ⟨hθ'.contDiffWithinAt x, ?_⟩, fun x _ => congrFun hdθ' x⟩, hl, hr, ?_⟩
  · rcases x with x | x <;> intro hx v hv
    · obtain ⟨z, rfl, hzs, hz⟩ := G.exists_mem_of_fold_inl_mem ht hx
      obtain ⟨w, hw, -⟩ := G.exists_outer_eq_inl hzs
      refine (pullback_inl_apply θ' _ v).symm.trans ?_
      rw [hl]
      exact (hi₁ _ trivial).2 (mem_image_of_mem _ (hs₁ z w hw (hz w hw))) v hv
    · obtain ⟨z, rfl, hzs, hz⟩ := G.exists_mem_of_fold_inr_mem ht hx
      obtain ⟨w, hw, -⟩ := G.exists_outer_eq_inr hzs
      refine (pullback_inr_apply θ' _ v).symm.trans ?_
      rw [hr]
      exact (hi₂ _ trivial).2 (mem_image_of_mem _ (hs₂ z w hw (hz w hw))) v hv
  · rw [pullback_comp (g := Sum.inl) (ContMDiff.inl.mdifferentiable (n := ∞) (by simp))
        (G.contMDiff_incl_seam₁.mdifferentiable (by simp)),
      pullback_comp (g := Sum.inr) (ContMDiff.inr.mdifferentiable (n := ∞) (by simp))
        (G.contMDiff_incl_seam₂.mdifferentiable (by simp)), hl, hr, heq]

/-- The pull-back by the folding map, on each piece. -/
theorem pullback_fold_sum (ξ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) :
    pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inl (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) G.fold ξ) =
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) ξ ∧
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inr (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) G.fold ξ) =
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) ξ :=
  ⟨(pullback_comp (G.contMDiff_fold.mdifferentiable (by simp))
    (ContMDiff.inl.mdifferentiable (n := ∞) (by simp)) ξ).symm,
  (pullback_comp (G.contMDiff_fold.mdifferentiable (by simp))
    (ContMDiff.inr.mdifferentiable (n := ∞) (by simp)) ξ).symm⟩

/-- A form on the disjoint union of the pieces descends when the seam is empty. -/
theorem exists_descend_of_isEmpty [IsEmpty G.S] {t : Set P.N}
    {θ' : (x : P₁.M ⊕ P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hθ' : θ' ∈ cocyclesOn (I := 𝓡∂ (n + 1)) (tangentialZero (G.fold ⁻¹' (P.incl '' t))) univ q) :
    ∃ θ ∈ cocyclesOn (I := 𝓡∂ (n + 1)) (tangentialZero (P.incl '' t)) univ q,
      θ' = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) G.fold θ := by
  have hs : IsSmoothForm (𝓡∂ (n + 1)) θ' :=
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ'.1 x trivial).1
  obtain ⟨θ, hθ, hθπ, -⟩ := G.isCutAlong.exists_pullback_eq (U := ∅) (α := 0)
    (by rw [range_eq_empty]; exact isClosed_empty) hs isOpen_empty
    (by rw [range_eq_empty]) (fun y hy => absurd hy (notMem_empty y))
    (fun x hx => absurd hx (notMem_empty _))
  refine ⟨θ, ⟨fun y _ => ⟨hθ.contDiffWithinAt y, ?_⟩, fun y _ => congrFun
    (G.isCutAlong.pullback_injective (η' := 0) ?_) y⟩, hθπ.symm⟩
  · obtain ⟨x, rfl⟩ := G.isCutAlong.2.2.2.2.2.1.2.2.1 y
    exact G.isCutAlong.mem_tangentialZero_of_pullback
      ((image_subset_range _ _).trans P.incl_spec.2.1.subset)
      (by rw [hθπ]; exact (hθ'.1 x trivial).2)
  · rw [← extDeriv_pullback hθ G.contMDiff_fold, hθπ, pullback_zero]
    exact funext fun x => hθ'.2 x trivial

/-- **Gluing of closed functions on the pieces.** -/
theorem exists_glue_part_zero {t : Set P.N} (ht : IsClopen t) {s₁ : Set P₁.N} {s₂ : Set P₂.N}
    (hs₁ : ∀ z w, G.outer w = Sum.inl z → w ∈ t → z ∈ s₁)
    (hs₂ : ∀ z w, G.outer w = Sum.inr z → w ∈ t → z ∈ s₂)
    (η : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P₁.M (𝓡 n) P₁.incl s₁ 0))
    (ζ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P₂.M (𝓡 n) P₂.incl s₂ 0))
    (heq : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) η.1.1 =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) ζ.1.1) :
    ∃ θ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t 0),
      η.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1 ∧
      ζ.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) θ.1.1 := by
  obtain ⟨θ', hθ', hl, hr, heq'⟩ := G.exists_sum_cocycle ht hs₁ hs₂ η ζ heq
  have hRb : P.incl '' t ⊆ (𝓡∂ (n + 1)).boundary P.M :=
    (image_subset_range _ _).trans P.incl_spec.2.1.subset
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ cocyclesOn (I := 𝓡∂ (n + 1)) (tangentialZero (P.incl '' t)) univ 0,
      θ' = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) G.fold θ := by
    rcases isEmpty_or_nonempty G.S with hS | hS
    · exact G.exists_descend_of_isEmpty hθ'
    · exact G.isCutAlong.exists_glue_of_zero hRb hθ' heq'
  rw [(G.pullback_fold_sum θ).1] at hl
  rw [(G.pullback_fold_sum θ).2] at hr
  exact ⟨⟨⟨θ, (mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 t).2
    hθ.1⟩, LinearMap.mem_ker.2 (funext fun x => hθ.2 x trivial)⟩, hl.symm, hr.symm⟩

/-- **Gluing of closed forms on the pieces** relative to a part of the boundary: they are, up to
the differentials of forms vanishing on the seam and over the part, the restrictions of a closed
form relative to the part. -/
theorem exists_glue_part {t : Set P.N} (ht : IsClopen t) {s₁ : Set P₁.N} {s₂ : Set P₂.N}
    (hs₁ : ∀ z w, G.outer w = Sum.inl z → w ∈ t → z ∈ s₁)
    (hs₂ : ∀ z w, G.outer w = Sum.inr z → w ∈ t → z ∈ s₂)
    (η : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P₁.M (𝓡 n) P₁.incl s₁ (q + 1)))
    (ζ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P₂.M (𝓡 n) P₂.incl s₂ (q + 1)))
    (heq : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) η.1.1 =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) ζ.1.1) :
    ∃ (θ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t (q + 1)))
      (ν : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
      (μ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ),
      IsSmoothForm (𝓡∂ (n + 1)) ν ∧ IsSmoothForm (𝓡∂ (n + 1)) μ ∧
      (∀ z, (z ∈ range G.seam₁ ∨ ∃ w ∈ t, G.outer w = Sum.inl z) →
        pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl ν z = 0) ∧
      (∀ z, (z ∈ range G.seam₂ ∨ ∃ w ∈ t, G.outer w = Sum.inr z) →
        pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl μ z = 0) ∧
      η.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1 +
        Manifold.extDeriv (𝓡∂ (n + 1)) ν ∧
      ζ.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) θ.1.1 +
        Manifold.extDeriv (𝓡∂ (n + 1)) μ := by
  obtain ⟨θ', hθ', hl, hr, heq'⟩ := G.exists_sum_cocycle ht hs₁ hs₂ η ζ heq
  obtain ⟨θ, hθ, ν', hν', hrel⟩ : ∃ θ ∈ cocyclesOn (I := 𝓡∂ (n + 1))
      (tangentialZero (P.incl '' t)) univ (q + 1),
      ∃ ν ∈ smoothFormsOn (I := 𝓡∂ (n + 1)) (tangentialZero (G.fold ⁻¹' (P.incl '' t) ∪
          (range (Sum.inl ∘ P₁.incl ∘ G.seam₁) ∪ range (Sum.inr ∘ P₂.incl ∘ G.seam₂)))) univ q,
        θ' = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) G.fold θ +
          Manifold.extDeriv (𝓡∂ (n + 1)) ν := by
    rcases isEmpty_or_nonempty G.S with hS | hS
    · obtain ⟨θ, hθ, h⟩ := G.exists_descend_of_isEmpty hθ'
      refine ⟨θ, hθ, 0, Submodule.zero_mem _, ?_⟩
      rw [h, show Manifold.extDeriv (𝓡∂ (n + 1)) (0 : (x : P₁.M ⊕ P₂.M) →
        TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) = 0 from funext extDeriv_zero_apply,
        add_zero]
    · exact G.isCutAlong.exists_glue (ht.isClosed.isCompact.image P.smooth_incl.continuous).isClosed
        (ht.compl.isClosed.isCompact.image P.smooth_incl.continuous).isClosed
        (disjoint_image_of_injective P.incl_spec.1.injective disjoint_compl_right)
        (boundary_eq_union t) hθ' heq'
  have hν's : IsSmoothForm (𝓡∂ (n + 1)) ν' :=
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hν' x trivial).1
  rw [hrel, pullback_add, (G.pullback_fold_sum θ).1, ← extDeriv_pullback hν's ContMDiff.inl] at hl
  rw [hrel, pullback_add, (G.pullback_fold_sum θ).2, ← extDeriv_pullback hν's ContMDiff.inr] at hr
  refine ⟨⟨⟨θ, (mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 t).2
    hθ.1⟩, LinearMap.mem_ker.2 (funext fun x => hθ.2 x trivial)⟩,
    pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inl ν', pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inr ν',
    hν's.pullback ContMDiff.inl, hν's.pullback ContMDiff.inr, fun z hz => ?_, fun z hz => ?_,
    hl.symm, hr.symm⟩
  · refine (pullback_eq_zero_iff ((P₁.smooth_incl z).mdifferentiableAt (by simp))
      (P₁.incl_spec.2.1.subset ⟨z, rfl⟩) (P₁.incl_spec.2.2 z) _).2 fun v hv => ?_
    refine (pullback_inl_apply ν' _ v).trans ((hν' _ trivial).2 ?_ v hv)
    rcases hz with ⟨y, rfl⟩ | ⟨w, hw, hwz⟩
    · exact Or.inr (Or.inl ⟨y, rfl⟩)
    · refine Or.inl ⟨w, hw, ?_⟩
      rw [G.outer_spec.2.2.2.1, hwz]; rfl
  · refine (pullback_eq_zero_iff ((P₂.smooth_incl z).mdifferentiableAt (by simp))
      (P₂.incl_spec.2.1.subset ⟨z, rfl⟩) (P₂.incl_spec.2.2 z) _).2 fun v hv => ?_
    refine (pullback_inr_apply ν' _ v).trans ((hν' _ trivial).2 ?_ v hv)
    rcases hz with ⟨y, rfl⟩ | ⟨w, hw, hwz⟩
    · exact Or.inr (Or.inr ⟨y, rfl⟩)
    · refine Or.inl ⟨w, hw, ?_⟩
      rw [G.outer_spec.2.2.2.1, hwz]; rfl

/-- **Exactness at the first piece.**  If a class of `H(M₁, ∂₂M₁)` is orthogonal to the
restrictions from the glued manifold, and a class of `H(M₁, ∂₁M₁)` is orthogonal on the seam to
the classes of the second piece, then they are orthogonal. -/
theorem orthogonal_of_seam₁ (y : P₁.closedB q) (α₁ : P₁.closedA p) (hpq : q + p = n + 1)
    (hy : ∀ α : P.closedA p, P₁.wedgeIntegral y.1.1
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) = 0)
    (hα : ∀ l, l + p = n → ∀ β₂ : P₂.closedB l, integral (𝓡 n) G.seamOrientation
      (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β₂.1.1)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α₁.1.1)) = 0) :
    P₁.wedgeIntegral y.1.1 α₁.1.1 = 0 := by
  have hs₁ : ∀ z w, G.outer w = Sum.inl z → w ∈ P.bPart → z ∈ P₁.bPart := fun z w hw hwb hz =>
    hwb (by rw [G.outer_spec.2.2.2.2, mem_preimage, hw]; exact Or.inl (mem_image_of_mem _ hz))
  have hs₂ : ∀ z w, G.outer w = Sum.inr z → w ∈ P.bPart → z ∈ P₂.bPart := fun z w hw hwb hz =>
    hwb (by rw [G.outer_spec.2.2.2.2, mem_preimage, hw]; exact Or.inr (mem_image_of_mem _ hz))
  have hy0 : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) y.1.1 = 0 := by
    rw [pullback_comp (P₁.smooth_incl.mdifferentiable (by simp))
      (G.seam₁_spec.1.mdifferentiable (by simp))]
    funext x
    ext v
    rw [pullback_apply, y.1.2.2 _ (G.seam₁_spec.2.2.2.2 (mem_range_self x))]
    rfl
  have heq : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) y.1.1 =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) (0 : P₂.closedB q).1.1 := by
    rw [hy0]; exact (pullback_zero _).symm
  cases q with
  | zero =>
    obtain ⟨θ, hθ₁, hθ₂⟩ := G.exists_glue_part_zero P.isClopen_aPart.compl hs₁ hs₂ y 0 heq
    have h0 : P.classB 0 θ = 0 := P.eq_zero_of_wedgeIntegral_right hpq θ fun α => by
      rw [G.wedgeIntegral_eq_add θ.1.2.1 α.1.2.1, ← hθ₁, hy α, zero_add]
      exact P₂.wedgeIntegral_eq_zero_left _ (hθ₂.symm.trans rfl)
    have hθ0 : θ.1.1 = 0 :=
      (Submodule.mem_bot ℝ).1 ((Submodule.Quotient.mk_eq_zero _ (x := θ)).1 h0)
    refine P₁.wedgeIntegral_eq_zero_left _ ?_
    rw [hθ₁, hθ0, pullback_zero]
  | succ l =>
    obtain ⟨θ, ν, μ, hν, hμ, hν0, hμ0, hη, hζ⟩ :=
      G.exists_glue_part P.isClopen_aPart.compl hs₁ hs₂ y 0 heq
    have hdim : l + p = n := by omega
    have h0 : P.classB (l + 1) θ = 0 := P.eq_zero_of_wedgeIntegral_right hpq θ fun α => by
      have hαd₁ : Manifold.extDeriv (𝓡∂ (n + 1))
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) = 0 := by
        rw [extDeriv_pullback α.1.2.1 G.contMDiff_fold_inl, P.extDeriv_eq_zero α, pullback_zero]
      have hαd₂ : Manifold.extDeriv (𝓡∂ (n + 1))
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1) = 0 := by
        rw [extDeriv_pullback α.1.2.1 G.contMDiff_fold_inr, P.extDeriv_eq_zero α, pullback_zero]
      have h₁ := G.stokes_seam₁ hdim hν (α.1.2.1.pullback G.contMDiff_fold_inl) fun z hz => by
        by_cases ha : z ∈ P₁.aPart
        · exact Or.inr ((pullback_mem_relativeForms P₁.smooth_incl P₁.incl_spec.2.1
            P₁.incl_spec.2.2 P₁.incl_spec.1.injective P₁.isClopen_aPart.isOpen P.smooth_incl
            P.incl_spec.2.1.subset P.incl_spec.2.2 G.contMDiff_fold_inl G.fold_inl_mem_aPart
            α.1.2).2 z ha)
        · obtain ⟨w, hw, -⟩ := G.exists_outer_eq_inl hz
          refine Or.inl (hν0 z (Or.inr ⟨w, fun hwa => ?_, hw⟩))
          rw [G.outer_spec.2.2.2.2, mem_preimage, hw] at hwa
          rcases hwa with ⟨z', hz', he⟩ | ⟨z', -, he⟩
          · exact ha (Sum.inl_injective he ▸ hz')
          · exact absurd he (by simp)
      have h₂ := G.stokes_seam₂ hdim hμ (α.1.2.1.pullback G.contMDiff_fold_inr) fun z hz => by
        by_cases ha : z ∈ P₂.aPart
        · exact Or.inr (G.pullback_inr_aPart_eq_zero α.1.2 ha hz)
        · obtain ⟨w, hw, -⟩ := G.exists_outer_eq_inr hz
          refine Or.inl (hμ0 z (Or.inr ⟨w, fun hwa => ?_, hw⟩))
          rw [G.outer_spec.2.2.2.2, mem_preimage, hw] at hwa
          rcases hwa with ⟨z', -, he⟩ | ⟨z', hz', he⟩
          · exact absurd he (by simp)
          · exact ha (Sum.inr_injective he ▸ hz')
      have hνS : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) ν = 0 := by
        rw [pullback_comp (P₁.smooth_incl.mdifferentiable (by simp))
          (G.seam₁_spec.1.mdifferentiable (by simp))]
        funext x
        ext v
        rw [pullback_apply, hν0 _ (Or.inl (mem_range_self x))]
        rfl
      have hμS : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) μ = 0 := by
        rw [pullback_comp (P₂.smooth_incl.mdifferentiable (by simp))
          (G.seam₂_spec.1.mdifferentiable (by simp))]
        funext x
        ext v
        rw [pullback_apply, hμ0 _ (Or.inl (mem_range_self x))]
        rfl
      rw [integral_eq_zero _ fun x => wedgeForms_eq_zero_left (congrFun hνS x),
        P₁.wedgeIntegral_eq_zero_right _ hαd₁, mul_zero, add_zero] at h₁
      rw [integral_eq_zero _ fun x => wedgeForms_eq_zero_left (congrFun hμS x),
        P₂.wedgeIntegral_eq_zero_right _ hαd₂, mul_zero, add_zero] at h₂
      have e₁ : P₁.wedgeIntegral y.1.1
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) = _ :=
        (congrArg (fun a => P₁.wedgeIntegral a _) hη).trans
          (P₁.wedgeIntegral_add_left (θ.1.2.1.pullback G.contMDiff_fold_inl) hν.extDeriv
            (α.1.2.1.pullback G.contMDiff_fold_inl))
      have e₂ : P₂.wedgeIntegral (0 : P₂.closedB (l + 1)).1.1
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1) = _ :=
        (congrArg (fun a => P₂.wedgeIntegral a _) hζ).trans
          (P₂.wedgeIntegral_add_left (θ.1.2.1.pullback G.contMDiff_fold_inr) hμ.extDeriv
            (α.1.2.1.pullback G.contMDiff_fold_inr))
      rw [hy α] at e₁
      rw [P₂.wedgeIntegral_eq_zero_left _ (show (0 : P₂.closedB (l + 1)).1.1 = 0 from rfl)] at e₂
      rw [G.wedgeIntegral_eq_add θ.1.2.1 α.1.2.1]
      linarith
    obtain ⟨⟨lam, hlam⟩, hdlam⟩ := (Submodule.Quotient.mk_eq_zero _ (x := θ)).1 h0
    have hlam₂ := pullback_mem_relativeForms P₂.smooth_incl P₂.incl_spec.2.1 P₂.incl_spec.2.2
      P₂.incl_spec.1.injective P₂.isClopen_aPart.compl.isOpen P.smooth_incl
      P.incl_spec.2.1.subset P.incl_spec.2.2 G.contMDiff_fold_inr G.fold_inr_mem_bPart hlam
    have hmem₂ : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) lam + μ ∈
        relativeForms (𝓡∂ (n + 1)) P₂.M (𝓡 n) P₂.incl P₂.bPart l := by
      refine Submodule.add_mem _ hlam₂ ⟨hμ, fun z hz => hμ0 z (Or.inr ?_)⟩
      obtain ⟨w, hw, -⟩ := G.exists_outer_eq_inr fun h => hz (G.seam₂_spec.2.2.2.2 h)
      refine ⟨w, fun hwa => ?_, hw⟩
      rw [G.outer_spec.2.2.2.2, mem_preimage, hw] at hwa
      rcases hwa with ⟨z', -, he⟩ | ⟨z', hz', he⟩
      · exact absurd he (by simp)
      · exact hz (Sum.inr_injective he ▸ hz')
    have hd₂ : Manifold.extDeriv (𝓡∂ (n + 1))
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) lam + μ) = 0 := by
      rw [extDeriv_add (hlam.1.pullback G.contMDiff_fold_inr) hμ,
        extDeriv_pullback hlam.1 G.contMDiff_fold_inr,
        show Manifold.extDeriv (𝓡∂ (n + 1)) lam = θ.1.1 from hdlam]
      exact hζ.symm
    have hS := hα l hdim ⟨⟨_, hmem₂⟩, LinearMap.mem_ker.2 hd₂⟩
    have h₁ := G.stokes_seam₁ hdim ((hlam.1.pullback G.contMDiff_fold_inl).add hν) α₁.1.2.1
      fun z hz => by
        by_cases ha : z ∈ P₁.aPart
        · exact Or.inr (α₁.1.2.2 z ha)
        · obtain ⟨w, hw, -⟩ := G.exists_outer_eq_inl hz
          refine Or.inl ?_
          rw [pullback_add, Pi.add_apply, G.pullback_inl_bPart_eq_zero hlam ha hz,
            hν0 z (Or.inr ⟨w, fun hwa => ?_, hw⟩), add_zero]
          rw [G.outer_spec.2.2.2.2, mem_preimage, hw] at hwa
          rcases hwa with ⟨z', hz', he⟩ | ⟨z', -, he⟩
          · exact ha (Sum.inl_injective he ▸ hz')
          · exact absurd he (by simp)
    have hdy : Manifold.extDeriv (𝓡∂ (n + 1))
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) lam + ν) = y.1.1 := by
      rw [extDeriv_add (hlam.1.pullback G.contMDiff_fold_inl) hν,
        extDeriv_pullback hlam.1 G.contMDiff_fold_inl,
        show Manifold.extDeriv (𝓡∂ (n + 1)) lam = θ.1.1 from hdlam, hη]
    have hres : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁)
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) lam + ν) =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂)
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) lam + μ) := by
      rw [pullback_add, pullback_add, G.pullback_seam₁, G.pullback_seam₂]
      congr 1
      rw [pullback_comp (P₁.smooth_incl.mdifferentiable (by simp))
          (G.seam₁_spec.1.mdifferentiable (by simp)),
        pullback_comp (P₂.smooth_incl.mdifferentiable (by simp))
          (G.seam₂_spec.1.mdifferentiable (by simp))]
      funext x
      ext v
      refine Eq.trans (b := (0 : ℝ)) ?_ ?_
      · rw [pullback_apply, hν0 _ (Or.inl (mem_range_self x))]
        rfl
      · symm
        rw [pullback_apply, hμ0 _ (Or.inl (mem_range_self x))]
        rfl
    rw [hdy, hres, hS, P₁.wedgeIntegral_eq_zero_right _ (P₁.extDeriv_eq_zero α₁), mul_zero,
      add_zero] at h₁
    exact h₁.symm

/-- A point of the outer part of `∂₁M₂` comes from `∂₁M`, and the same for the first piece. -/
theorem exists_outer_of_mem_aPart :
    (∀ z ∈ P₁.aPart, ∃ w ∈ P.aPart, G.outer w = Sum.inl z) ∧
      ∀ z ∈ P₂.aPart, z ∉ range G.seam₂ → ∃ w ∈ P.aPart, G.outer w = Sum.inr z := by
  refine ⟨fun z hz => ?_, fun z hz hzs => ?_⟩
  · obtain ⟨w, hw, -⟩ := G.exists_outer_eq_inl fun h => G.seam₁_spec.2.2.2.2 h hz
    exact ⟨w, by rw [G.outer_spec.2.2.2.2, mem_preimage, hw]; exact Or.inl (mem_image_of_mem _ hz),
      hw⟩
  · obtain ⟨w, hw, -⟩ := G.exists_outer_eq_inr hzs
    exact ⟨w, by rw [G.outer_spec.2.2.2.2, mem_preimage, hw]; exact Or.inr (mem_image_of_mem _ hz),
      hw⟩

/-- The points of `∂₁M` come from `∂₁M₁` and `∂₁M₂`. -/
theorem mem_aPart_of_outer :
    (∀ z w, G.outer w = Sum.inl z → w ∈ P.aPart → z ∈ P₁.aPart) ∧
      ∀ z w, G.outer w = Sum.inr z → w ∈ P.aPart → z ∈ P₂.aPart := by
  refine ⟨fun z w hw hwa => ?_, fun z w hw hwa => ?_⟩ <;>
    rw [G.outer_spec.2.2.2.2, mem_preimage, hw] at hwa
  · rcases hwa with ⟨z', hz', he⟩ | ⟨z', -, he⟩
    · exact Sum.inl_injective he ▸ hz'
    · exact absurd he (by simp)
  · rcases hwa with ⟨z', -, he⟩ | ⟨z', hz', he⟩
    · exact absurd he (by simp)
    · exact Sum.inr_injective he ▸ hz'

/-- A class on the second piece relative to `∂₁M₂` has zero restriction to the seam. -/
theorem pullback_seam₂_closedA (y : P₂.closedA p) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) y.1.1 = 0 := by
  rw [pullback_comp (P₂.smooth_incl.mdifferentiable (by simp))
    (G.seam₂_spec.1.mdifferentiable (by simp))]
  funext x
  ext v
  rw [pullback_apply, y.1.2.2 _ (G.seam₂_spec.2.2.2.2 (mem_range_self x))]
  rfl

/-- **Extension by zero to the glued manifold.**  A closed form on the second piece relative to
`∂₁M₂` and zero on the first make, up to differentials, a closed form relative to `∂₁M`, whose
pairing with `H(M, ∂₂M)` is that of the form with the restrictions. -/
theorem exists_extension₂_succ {l : ℕ} (hdim : q + l = n) (y : P₂.closedA (l + 1)) :
    ∃ (θ : P.closedA (l + 1)) (ν : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin l]→L[ℝ] ℝ)
      (μ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin l]→L[ℝ] ℝ),
      IsSmoothForm (𝓡∂ (n + 1)) ν ∧ IsSmoothForm (𝓡∂ (n + 1)) μ ∧
      (∀ z ∈ P₁.aPart, pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl ν z = 0) ∧
      (∀ z ∈ P₂.aPart, pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl μ z = 0) ∧
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) ν = 0 ∧
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) μ = 0 ∧
      (0 : P₁.closedA (l + 1)).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1 +
        Manifold.extDeriv (𝓡∂ (n + 1)) ν ∧
      y.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) θ.1.1 +
        Manifold.extDeriv (𝓡∂ (n + 1)) μ ∧
      ∀ β : P.closedB q, P.wedgeIntegral β.1.1 θ.1.1 = P₂.wedgeIntegral
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1) y.1.1 := by
  obtain ⟨hA₁, hA₂⟩ := G.exists_outer_of_mem_aPart
  obtain ⟨θ, ν, μ, hν, hμ, hν0, hμ0, hη, hζ⟩ :=
    G.exists_glue_part P.isClopen_aPart G.mem_aPart_of_outer.1 G.mem_aPart_of_outer.2 0 y
      ((pullback_zero _).trans (G.pullback_seam₂_closedA y).symm)
  have hνS : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) ν = 0 := by
    rw [pullback_comp (P₁.smooth_incl.mdifferentiable (by simp))
      (G.seam₁_spec.1.mdifferentiable (by simp))]
    funext x
    ext v
    rw [pullback_apply, hν0 _ (Or.inl (mem_range_self x))]
    rfl
  have hμS : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) μ = 0 := by
    rw [pullback_comp (P₂.smooth_incl.mdifferentiable (by simp))
      (G.seam₂_spec.1.mdifferentiable (by simp))]
    funext x
    ext v
    rw [pullback_apply, hμ0 _ (Or.inl (mem_range_self x))]
    rfl
  refine ⟨θ, ν, μ, hν, hμ, fun z hz => hν0 z (Or.inr (hA₁ z hz)), fun z hz => ?_, hνS, hμS, hη,
    hζ, fun β => ?_⟩
  · by_cases hzs : z ∈ range G.seam₂
    · exact hμ0 z (Or.inl hzs)
    · exact hμ0 z (Or.inr (hA₂ z hz hzs))
  · have hβd₁ : Manifold.extDeriv (𝓡∂ (n + 1))
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1) = 0 := by
      rw [extDeriv_pullback β.1.2.1 G.contMDiff_fold_inl, P.extDeriv_eq_zero β, pullback_zero]
    have hβd₂ : Manifold.extDeriv (𝓡∂ (n + 1))
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1) = 0 := by
      rw [extDeriv_pullback β.1.2.1 G.contMDiff_fold_inr, P.extDeriv_eq_zero β, pullback_zero]
    have h₁ := G.stokes_seam₁ hdim (β.1.2.1.pullback G.contMDiff_fold_inl) hν fun z hz => by
      by_cases ha : z ∈ P₁.aPart
      · exact Or.inr (hν0 z (Or.inr (hA₁ z ha)))
      · exact Or.inl (G.pullback_inl_bPart_eq_zero β.1.2 ha hz)
    have h₂ := G.stokes_seam₂ hdim (β.1.2.1.pullback G.contMDiff_fold_inr) hμ fun z hz => by
      by_cases ha : z ∈ P₂.aPart
      · exact Or.inr (hμ0 z (Or.inr (hA₂ z ha hz)))
      · exact Or.inl ((pullback_mem_relativeForms P₂.smooth_incl P₂.incl_spec.2.1
          P₂.incl_spec.2.2 P₂.incl_spec.1.injective P₂.isClopen_aPart.compl.isOpen
          P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 G.contMDiff_fold_inr
          G.fold_inr_mem_bPart β.1.2).2 z ha)
    rw [integral_eq_zero _ fun x => wedgeForms_eq_zero_right (congrFun hνS x),
      P₁.wedgeIntegral_eq_zero_left _ hβd₁, zero_add, eq_comm, mul_eq_zero] at h₁
    rw [integral_eq_zero _ fun x => wedgeForms_eq_zero_right (congrFun hμS x),
      P₂.wedgeIntegral_eq_zero_left _ hβd₂, zero_add, eq_comm, neg_eq_zero, mul_eq_zero] at h₂
    have h₁' := h₁.resolve_left (pow_ne_zero _ (by norm_num))
    have h₂' := h₂.resolve_left (pow_ne_zero _ (by norm_num))
    have e₁ : P₁.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1)
        (0 : P₁.closedA (l + 1)).1.1 = _ :=
      (congrArg (fun a => P₁.wedgeIntegral _ a) hη).trans
        (P₁.wedgeIntegral_add_right (β.1.2.1.pullback G.contMDiff_fold_inl)
          (θ.1.2.1.pullback G.contMDiff_fold_inl) hν.extDeriv)
    have e₂ : P₂.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
        y.1.1 = _ :=
      (congrArg (fun a => P₂.wedgeIntegral _ a) hζ).trans
        (P₂.wedgeIntegral_add_right (β.1.2.1.pullback G.contMDiff_fold_inr)
          (θ.1.2.1.pullback G.contMDiff_fold_inr) hμ.extDeriv)
    rw [P₁.wedgeIntegral_eq_zero_right _ (show (0 : P₁.closedA (l + 1)).1.1 = 0 from rfl)] at e₁
    rw [G.wedgeIntegral_eq_add β.1.2.1 θ.1.2.1]
    linarith

/-- **Extension by zero of classes.**  Every class of `H(M₂, ∂₁M₂)` gives a class of `H(M, ∂₁M)`
which dies on the first piece and pairs as the given one does with the restrictions. -/
theorem exists_extension₂ (hpq : q + p = n + 1) (y : P₂.closedA p) :
    ∃ θ : P.closedA p,
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1 ∈
        relativeExactForms (𝓡∂ (n + 1)) P₁.M (𝓡 n) P₁.incl P₁.aPart p ∧
      ∀ β : P.closedB q, P.wedgeIntegral β.1.1 θ.1.1 = P₂.wedgeIntegral
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1) y.1.1 := by
  cases p with
  | zero =>
    obtain ⟨θ, hθ₁, hθ₂⟩ := G.exists_glue_part_zero P.isClopen_aPart G.mem_aPart_of_outer.1
      G.mem_aPart_of_outer.2 0 y ((pullback_zero _).trans (G.pullback_seam₂_closedA y).symm)
    refine ⟨θ, (Submodule.mem_bot ℝ).2 (hθ₁.symm.trans rfl), fun β => ?_⟩
    rw [G.wedgeIntegral_eq_add β.1.2.1 θ.1.2.1, ← hθ₂,
      P₁.wedgeIntegral_eq_zero_right _ (hθ₁.symm.trans rfl), zero_add]
  | succ l =>
    obtain ⟨θ, ν, μ, hν, -, hν0, -, -, -, hη, -, h⟩ :=
      G.exists_extension₂_succ (show q + l = n by omega) y
    refine ⟨θ, ⟨-⟨ν, hν, hν0⟩, ?_⟩, h⟩
    have e : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1 =
        -Manifold.extDeriv (𝓡∂ (n + 1)) ν := eq_neg_of_add_eq_zero_left hη.symm
    rw [e, map_neg]
    rfl

/-- **Exactness at the second piece.**  If a class of `H(M₂, ∂₁M₂)` is orthogonal to the
restrictions from the glued manifold, and a class of `H(M₂, ∂₂M₂)` is orthogonal on the seam to
the classes of the first piece, then they are orthogonal. -/
theorem orthogonal_of_seam₂ (β₂ : P₂.closedB q) (y : P₂.closedA p) (hpq : q + p = n + 1)
    (hy : ∀ β : P.closedB q, P₂.wedgeIntegral
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1) y.1.1 = 0)
    (hβ : ∀ l, q + l = n → ∀ α₁ : P₁.closedA l, integral (𝓡 n) G.seamOrientation
      (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β₂.1.1)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α₁.1.1)) = 0) :
    P₂.wedgeIntegral β₂.1.1 y.1.1 = 0 := by
  cases p with
  | zero =>
    obtain ⟨θ, hθ₁, hθ₂⟩ := G.exists_glue_part_zero P.isClopen_aPart G.mem_aPart_of_outer.1
      G.mem_aPart_of_outer.2 0 y ((pullback_zero _).trans (G.pullback_seam₂_closedA y).symm)
    have h0 : P.classA 0 θ = 0 := P.eq_zero_of_wedgeIntegral_left hpq θ fun β => by
      rw [G.wedgeIntegral_eq_add β.1.2.1 θ.1.2.1, ← hθ₂, hy β, add_zero]
      exact P₁.wedgeIntegral_eq_zero_right _ (hθ₁.symm.trans rfl)
    have hθ0 : θ.1.1 = 0 :=
      (Submodule.mem_bot ℝ).1 ((Submodule.Quotient.mk_eq_zero _ (x := θ)).1 h0)
    refine P₂.wedgeIntegral_eq_zero_right _ ?_
    rw [hθ₂, hθ0, pullback_zero]
  | succ l =>
    have hdim : q + l = n := by omega
    obtain ⟨θ, ν, μ, hν, hμ, hν0, hμ0, hνS, hμS, hη, hζ, hθ⟩ := G.exists_extension₂_succ hdim y
    have h0 : P.classA (l + 1) θ = 0 := P.eq_zero_of_wedgeIntegral_left hpq θ fun β =>
      (hθ β).trans (hy β)
    obtain ⟨⟨lam, hlam⟩, hdlam⟩ := (Submodule.Quotient.mk_eq_zero _ (x := θ)).1 h0
    have hlam₁ := pullback_mem_relativeForms P₁.smooth_incl P₁.incl_spec.2.1 P₁.incl_spec.2.2
      P₁.incl_spec.1.injective P₁.isClopen_aPart.isOpen P.smooth_incl
      P.incl_spec.2.1.subset P.incl_spec.2.2 G.contMDiff_fold_inl G.fold_inl_mem_aPart hlam
    have hmem₁ : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) lam + ν ∈
        relativeForms (𝓡∂ (n + 1)) P₁.M (𝓡 n) P₁.incl P₁.aPart l :=
      Submodule.add_mem _ hlam₁ ⟨hν, hν0⟩
    have hd₁ : Manifold.extDeriv (𝓡∂ (n + 1))
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) lam + ν) = 0 := by
      rw [extDeriv_add (hlam.1.pullback G.contMDiff_fold_inl) hν,
        extDeriv_pullback hlam.1 G.contMDiff_fold_inl,
        show Manifold.extDeriv (𝓡∂ (n + 1)) lam = θ.1.1 from hdlam]
      exact hη.symm
    have hS := hβ l hdim ⟨⟨_, hmem₁⟩, LinearMap.mem_ker.2 hd₁⟩
    have h₂ := G.stokes_seam₂ hdim β₂.1.2.1 ((hlam.1.pullback G.contMDiff_fold_inr).add hμ)
      fun z hz => by
        by_cases ha : z ∈ P₂.aPart
        · refine Or.inr ?_
          rw [pullback_add, Pi.add_apply, G.pullback_inr_aPart_eq_zero hlam ha hz,
            hμ0 z ha, add_zero]
        · exact Or.inl (β₂.1.2.2 z ha)
    have hdy : Manifold.extDeriv (𝓡∂ (n + 1))
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) lam + μ) = y.1.1 := by
      rw [extDeriv_add (hlam.1.pullback G.contMDiff_fold_inr) hμ,
        extDeriv_pullback hlam.1 G.contMDiff_fold_inr,
        show Manifold.extDeriv (𝓡∂ (n + 1)) lam = θ.1.1 from hdlam, hζ]
    have hres : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂)
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) lam + μ) =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁)
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) lam + ν) := by
      rw [pullback_add, pullback_add, G.pullback_seam₁, G.pullback_seam₂, hνS, hμS]
    rw [hdy, hres, hS, P₂.wedgeIntegral_eq_zero_left _ (P₂.extDeriv_eq_zero β₂), zero_add,
      eq_comm, neg_eq_zero, mul_eq_zero] at h₂
    exact h₂.resolve_left (pow_ne_zero _ (by norm_num))

end BoundaryGluing

end BVBFV
