import Canon.Lemmas.CobordismGeneral.Sites.SaddleFunction
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Saddle functions of coordinates

A function of `N` coordinates with second derivative negative on the first `k` and positive on the
others is, in the two blocks of coordinates, a strict saddle function.  So it has at most one
critical point.

## Main definitions

* `CobordismGeneral.splitCoords hk`: the two blocks of coordinates.
* `CobordismGeneral.IsCoordSaddle f k`: the condition on the second derivative.

## Main results

* `CobordismGeneral.IsCoordSaddle.isSaddleFun`: the saddle function of the blocks.
* `CobordismGeneral.IsCoordSaddle.eq_of_critical`: at most one critical point.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral

variable {N k : ℕ}

/-- The first `k` coordinates and the others. -/
def splitCoords (hk : k ≤ N) : (Fin N → ℝ) ≃L[ℝ] (Fin k → ℝ) × (Fin (N - k) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (fun i ↦ v (Fin.castLE hk i), fun i ↦ v ⟨k + i, by omega⟩)
      invFun := fun z i ↦ if h : (i : ℕ) < k then z.1 ⟨i, h⟩ else z.2 ⟨i - k, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun i ↦ by
        dsimp only
        split_ifs with h
        · rfl
        · exact congrArg v (Fin.ext (Nat.add_sub_cancel' (not_lt.1 h)))
      right_inv := fun z ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · simp [i.2]
        · simp }

/-- The first block of coordinates. -/
theorem splitCoords_fst (hk : k ≤ N) (v : Fin N → ℝ) (i : Fin k) :
    (splitCoords hk v).1 i = v (Fin.castLE hk i) := rfl

/-- Its inverse is Mathlib's juxtaposition of two tuples. -/
theorem splitCoords_symm_eq_append (hk : k ≤ N) (v : Fin k → ℝ) (w : Fin (N - k) → ℝ) :
    (splitCoords hk).symm (v, w) = Fin.append v w ∘ Fin.cast (Nat.add_sub_cancel' hk).symm :=
  (splitCoords hk).symm_apply_eq.2 <| Prod.ext (funext fun i ↦ (Fin.append_left v w i).symm)
    (funext fun i ↦ (Fin.append_right v w i).symm)

/-- A vector of the first block is zero after it. -/
theorem splitCoords_symm_inl (hk : k ≤ N) (v : Fin k → ℝ) {i : Fin N} (hi : k ≤ (i : ℕ)) :
    (splitCoords hk).symm (v, 0) i = 0 := by
  show (if h : (i : ℕ) < k then _ else _) = _
  rw [dif_neg hi.not_gt]
  rfl

/-- A vector of the second block is zero before it. -/
theorem splitCoords_symm_inr (hk : k ≤ N) (w : Fin (N - k) → ℝ) {i : Fin N} (hi : (i : ℕ) < k) :
    (splitCoords hk).symm (0, w) i = 0 := by
  show (if h : (i : ℕ) < k then _ else _) = _
  rw [dif_pos hi]
  rfl

/-- Two derivatives, the second one negative definite on the first `k` coordinates and positive
definite on the others. -/
structure IsCoordSaddle (f : (Fin N → ℝ) → ℝ) (k : ℕ) : Prop where
  /-- Two continuous derivatives. -/
  contDiff : ContDiff ℝ 2 f
  /-- Negative on the first `k` coordinates. -/
  neg : ∀ x v, v ≠ 0 → (∀ i : Fin N, k ≤ (i : ℕ) → v i = 0) → fderiv ℝ (fderiv ℝ f) x v v < 0
  /-- Positive on the other coordinates. -/
  pos : ∀ x v, v ≠ 0 → (∀ i : Fin N, (i : ℕ) < k → v i = 0) → 0 < fderiv ℝ (fderiv ℝ f) x v v

namespace IsCoordSaddle

variable {f : (Fin N → ℝ) → ℝ} (h : IsCoordSaddle f k) (hk : k ≤ N)
include h

/-- **In the two blocks it is a strict saddle function.** -/
theorem isSaddleFun : IsSaddleFun (f ∘ (splitCoords hk).symm) univ univ := by
  set e := (splitCoords hk).symm
  have hd : ∀ z v w, fderiv ℝ (fderiv ℝ (f ∘ e)) z v w =
      fderiv ℝ (fderiv ℝ f) (e z) (e v) (e w) := fun z v w ↦ by
    have h1 : fderiv ℝ (f ∘ e) = fun y ↦ fderiv ℝ f (e y) ∘L (e : _ →L[ℝ] Fin N → ℝ) :=
      funext fun y ↦ e.comp_right_fderiv
    rw [h1]
    have h2 : DifferentiableAt ℝ (fderiv ℝ f) (e z) :=
      (h.contDiff.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero _
    set L : (Fin k → ℝ) × (Fin (N - k) → ℝ) →L[ℝ] Fin N → ℝ := e.toContinuousLinearMap
    set Φ := (ContinuousLinearMap.compL ℝ ((Fin k → ℝ) × (Fin (N - k) → ℝ)) (Fin N → ℝ) ℝ).flip L
    have h3 : HasFDerivAt (fun y ↦ fderiv ℝ f (e y) ∘L L)
        (Φ ∘L (fderiv ℝ (fderiv ℝ f) (e z) ∘L L)) z :=
      Φ.hasFDerivAt.comp z (h2.hasFDerivAt.comp z e.hasFDerivAt)
    rw [h3.fderiv]
    rfl
  refine ⟨convex_univ, convex_univ, isOpen_univ, isOpen_univ,
    (h.contDiff.comp e.contDiff).contDiffOn, fun z _ v hv ↦ ?_, fun z _ w hw ↦ ?_⟩ <;> rw [hd]
  · refine h.neg _ _ (e.map_ne_zero_iff.2 ?_) fun i hi ↦ splitCoords_symm_inl hk v hi
    simpa [Prod.ext_iff] using hv
  · refine h.pos _ _ (e.map_ne_zero_iff.2 ?_) fun i hi ↦ splitCoords_symm_inr hk w hi
    simpa [Prod.ext_iff] using hw

omit h in
/-- The derivative in the two blocks. -/
theorem fderiv_blocks (x : Fin N → ℝ) (z : (Fin k → ℝ) × (Fin (N - k) → ℝ)) :
    fderiv ℝ (f ∘ (splitCoords hk).symm) (splitCoords hk x) z =
      fderiv ℝ f x ((splitCoords hk).symm z) := by
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  simp

include hk in
/-- **At most one critical point.** -/
theorem eq_of_critical {c x : Fin N → ℝ} (hc : fderiv ℝ f c = 0) (hx : fderiv ℝ f x = 0) :
    x = c :=
  (splitCoords hk).injective <| (h.isSaddleFun hk).eq_of_critical ⟨trivial, trivial⟩
    (ContinuousLinearMap.ext fun z ↦ by rw [fderiv_blocks hk, hc]; rfl) ⟨trivial, trivial⟩
    (ContinuousLinearMap.ext fun z ↦ by rw [fderiv_blocks hk, hx]; rfl)

end IsCoordSaddle

end CobordismGeneral
