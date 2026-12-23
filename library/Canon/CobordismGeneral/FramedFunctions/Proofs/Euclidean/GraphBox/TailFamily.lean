import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.GraphBox.Basic

/-!
# Families of the last coordinates

A family that only sees the last coordinates and the parameter has no derivatives whose first
argument lies in the span of the first coordinates, at any order; times a cut-off, its second
derivative on that span is its value times that of the cut-off.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.exists_fibreDeriv_comp_tailPoint`: derivatives of
  such families are such families and vanish on the first coordinates.
* `CobordismGeneral.FramedFunctions.Euclidean.hessian_tail_mul`: the product with a cut-off.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {m r l : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The last coordinates and the parameter of a point. -/
def tailPoint (m r : ℕ) (q : Point (m + r) l) : Point r l := (tailCoord m r q.1, q.2)

/-- The last coordinates of a point depend continuously on it. -/
theorem continuous_tailPoint : Continuous (tailPoint m r (l := l)) :=
  ((tailCoord m r).continuous.comp continuous_fst).prodMk continuous_snd

/-- A family of the last coordinates is smooth along the variables. -/
theorem isSmoothAlongFibres_comp_tailPoint {k : Point r l → F}
    (hk : IsSmoothAlongFibres k univ) :
    IsSmoothAlongFibres (fun q ↦ k (tailPoint m r q)) univ := by
  simpa [tailPoint] using hk.comp_right isOpen_univ (tailCoord m r)

/-- Its derivative. -/
theorem fibreDeriv_comp_tailPoint {k : Point r l → F} (hk : IsSmoothAlongFibres k univ)
    (q : Point (m + r) l) :
    fibreDeriv (fun p ↦ k (tailPoint m r p)) q =
      (fibreDeriv k (tailPoint m r q)).comp (tailCoord m r) :=
  (HasFDerivAt.comp (g := fun e ↦ k (e, q.2)) (f := tailCoord m r) q.1
    (hk.hasFDerivAt (q := tailPoint m r q) (mem_univ _)) (tailCoord m r).hasFDerivAt).fderiv

/-- **The derivative of a family of the last coordinates** is again one and vanishes on the
first coordinates. -/
theorem exists_fibreDeriv_comp_tailPoint {k : Point r l → F} (hk : IsSmoothAlongFibres k univ) :
    ∃ k' : Point r l → (Fin (m + r) → ℝ) →L[ℝ] F, IsSmoothAlongFibres k' univ ∧
      fibreDeriv (fun p ↦ k (tailPoint m r p)) = (fun p ↦ k' (tailPoint m r p)) ∧
      ∀ v, ∀ a ∈ flag (m + r) m, k' v a = 0 := by
  refine ⟨fun v ↦ (fibreDeriv k v).comp (tailCoord m r), ?_,
    funext (fibreDeriv_comp_tailPoint hk), fun v a ha ↦ ?_⟩
  · exact (hk.fibreDeriv isOpen_univ).comp_left
      (ContinuousLinearMap.precomp F (tailCoord m r))
  · simp [mem_flag_iff_tailCoord.1 ha]

/-- The derivative of a family of the last coordinates vanishes on the first ones. -/
theorem fibreDeriv_comp_tailPoint_apply {k : Point r l → F} (hk : IsSmoothAlongFibres k univ)
    (q : Point (m + r) l) {a : Fin (m + r) → ℝ} (ha : a ∈ flag (m + r) m) :
    fibreDeriv (fun p ↦ k (tailPoint m r p)) q a = 0 := by
  simp [fibreDeriv_comp_tailPoint hk, mem_flag_iff_tailCoord.1 ha]

/-- The second and third derivatives also vanish where the first argument is in the first
coordinates. -/
theorem higherDeriv_comp_tailPoint_apply {k : Point r l → F} (hk : IsSmoothAlongFibres k univ)
    (q : Point (m + r) l) {a : Fin (m + r) → ℝ} (ha : a ∈ flag (m + r) m) :
    fibreDeriv (fibreDeriv fun p ↦ k (tailPoint m r p)) q a = 0 ∧
      fibreDeriv (fibreDeriv (fibreDeriv fun p ↦ k (tailPoint m r p))) q a = 0 := by
  obtain ⟨k₁, hk₁, e₁, -⟩ := exists_fibreDeriv_comp_tailPoint (m := m) hk
  obtain ⟨k₂, hk₂, e₂, hz₂⟩ := exists_fibreDeriv_comp_tailPoint (m := m) hk₁
  exact ⟨by rw [e₁, e₂]; exact hz₂ _ a ha,
    by rw [e₁, e₂]; exact fibreDeriv_comp_tailPoint_apply hk₂ q ha⟩

variable {k : Point r l → ℝ} {χ : Point (m + r) l → ℝ}

/-- A family of the last coordinates times a cut-off is smooth along the variables. -/
theorem isSmoothAlongFibres_tail_mul (hk : IsSmoothAlongFibres k univ)
    (hχ : IsSmoothAlongFibres χ univ) :
    IsSmoothAlongFibres (fun q ↦ k (tailPoint m r q) * χ q) univ :=
  IsSmoothAlongFibres.comp_contDiff (g := fun x : ℝ × ℝ ↦ x.1 * x.2) (by fun_prop)
    ((isSmoothAlongFibres_comp_tailPoint hk).prodMk hχ) isOpen_univ

/-- The derivative of the product. -/
theorem fibreDeriv_tail_mul (hk : IsSmoothAlongFibres k univ)
    (hχ : IsSmoothAlongFibres χ univ) (q : Point (m + r) l) :
    fibreDeriv (fun p ↦ k (tailPoint m r p) * χ p) q =
      k (tailPoint m r q) • fibreDeriv χ q +
        χ q • fibreDeriv (fun p ↦ k (tailPoint m r p)) q :=
  (((isSmoothAlongFibres_comp_tailPoint hk).hasFDerivAt (mem_univ q)).mul
    (hχ.hasFDerivAt (mem_univ q))).fderiv

/-- On the first coordinates only the cut-off is differentiated. -/
theorem fibreDeriv_tail_mul_apply (hk : IsSmoothAlongFibres k univ)
    (hχ : IsSmoothAlongFibres χ univ) (q : Point (m + r) l) {a : Fin (m + r) → ℝ}
    (ha : a ∈ flag (m + r) m) :
    fibreDeriv (fun p ↦ k (tailPoint m r p) * χ p) q a =
      k (tailPoint m r q) * fibreDeriv χ q a := by
  rw [fibreDeriv_tail_mul hk hχ]
  simp [fibreDeriv_comp_tailPoint_apply hk q ha]

/-- **The second derivative of the product** on the first coordinates. -/
theorem hessian_tail_mul (hk : IsSmoothAlongFibres k univ) (hχ : IsSmoothAlongFibres χ univ)
    (q : Point (m + r) l) {a b : Fin (m + r) → ℝ} (ha : a ∈ flag (m + r) m)
    (hb : b ∈ flag (m + r) m) :
    fibreDeriv (fibreDeriv fun p ↦ k (tailPoint m r p) * χ p) q a b =
      k (tailPoint m r q) * fibreDeriv (fibreDeriv χ) q a b := by
  have h₁ := ((((isSmoothAlongFibres_tail_mul hk hχ).fibreDeriv isOpen_univ).hasFDerivAt
    (mem_univ q)).clm_apply (hasFDerivAt_const b q.1))
  have h₂ := ((isSmoothAlongFibres_comp_tailPoint hk).hasFDerivAt (mem_univ q)).mul
    (((hχ.fibreDeriv isOpen_univ).hasFDerivAt (mem_univ q)).clm_apply (hasFDerivAt_const b q.1))
  have h₃ := h₁.congr_of_eventuallyEq (f₁ := fun e ↦ k (tailPoint m r (e, q.2)) *
    fibreDeriv χ (e, q.2) b) (Eventually.of_forall fun e ↦
      (fibreDeriv_tail_mul_apply hk hχ (e, q.2) hb).symm)
  have h₄ := DFunLike.congr_fun (h₃.unique h₂) a
  simpa [fibreDeriv_comp_tailPoint_apply hk q ha] using h₄

end CobordismGeneral.FramedFunctions.Euclidean
