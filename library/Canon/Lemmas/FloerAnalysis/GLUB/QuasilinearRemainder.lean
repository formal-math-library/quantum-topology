/-
Pointwise bounds on the Taylor remainder of a quasilinear first order expression.
-/
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The remainder of a quasilinear expression

For maps `A : E → (H →L[ℝ] F)` and `B : E → F` with Lipschitz derivatives on a convex set, the
expression `(x, g, h) ↦ g + A x h + B x` is compared with its linearisation at a point
`(x, g, h)`.  The bounds are linear in `‖h‖` and in the increments of `g` and `h`, so they
integrate to bounds in `L^p` that need no bound on the supremum of the first derivatives.
-/

open Set Metric

namespace FloerAnalysis.GLUB

variable {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The quasilinear expression `g + A x h + B x`. -/
noncomputable def quasilinear (A : E → H →L[ℝ] F) (B : E → F) (x : E) (g : F) (h : H) : F :=
  g + A x h + B x

/-- The linearisation at `(x, g, h)` of `g + A x h + B x`, for given derivatives of `A` and `B`
at `x`. -/
noncomputable def quasilinearDeriv (A : E → H →L[ℝ] F) (DA : E → E →L[ℝ] H →L[ℝ] F) (DB : E → E →L[ℝ] F)
    (x : E) (h : H) (δ : E) (δg : F) (δh : H) : F :=
  δg + A x δh + DA x δ h + DB x δ

variable {S : Set E} {C : ℝ}

/-- A map with `C`-Lipschitz derivative on a convex set is, near `x`, within `C m ‖δ‖` of its
linearisation at `x` on increments between points within distance `m` of `x`. -/
theorem norm_sub_sub_deriv_le {f : E → F} {Df : E → E →L[ℝ] F} (hS : Convex ℝ S)
    (hf : ∀ z ∈ S, HasFDerivWithinAt f (Df z) S z) (hC : 0 ≤ C)
    (hLip : ∀ z ∈ S, ∀ z' ∈ S, ‖Df z - Df z'‖ ≤ C * ‖z - z'‖) {x e e' : E} {m : ℝ}
    (hx : x ∈ S) (he : x + e ∈ S) (he' : x + e' ∈ S) (hem : ‖e‖ ≤ m) (hem' : ‖e'‖ ≤ m) :
    ‖f (x + e) - f (x + e') - Df x (e - e')‖ ≤ C * m * ‖e - e'‖ := by
  have h := (hS.inter (convex_closedBall x m)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := Df) (φ := Df x) (C := C * m) (x := x + e') (y := x + e)
    (fun z hz => (hf z hz.1).mono inter_subset_left)
    (fun z hz => (hLip z hz.1 x hx).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz.2) hC))
    ⟨he', by simpa [mem_closedBall_iff_norm] using hem'⟩
    ⟨he, by simpa [mem_closedBall_iff_norm] using hem⟩
  simpa only [add_sub_add_left_eq_sub] using h

/-- A map with derivative bounded by `C` on a convex set is `C`-Lipschitz there, in the form
used for increments from a base point. -/
theorem norm_sub_le_of_deriv_le {f : E → F} {Df : E → E →L[ℝ] F} (hS : Convex ℝ S)
    (hf : ∀ z ∈ S, HasFDerivWithinAt f (Df z) S z) (hbd : ∀ z ∈ S, ‖Df z‖ ≤ C) {x e e' : E}
    (he : x + e ∈ S) (he' : x + e' ∈ S) :
    ‖f (x + e) - f (x + e')‖ ≤ C * ‖e - e'‖ := by
  simpa only [add_sub_add_left_eq_sub] using
    hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hf hbd he' he

variable {A : E → H →L[ℝ] F} {B : E → F} {DA : E → E →L[ℝ] H →L[ℝ] F} {DB : E → E →L[ℝ] F}

/-- The difference of the quasilinear expression at two increments, compared with the
linearisation at the base point: the bound is small times the difference, except for the term
in the increment `eh'` of `h`. -/
theorem norm_quasilinear_sub_sub_deriv_le (hS : Convex ℝ S) (hC : 0 ≤ C)
    (hA : ∀ z ∈ S, HasFDerivWithinAt A (DA z) S z) (hAbd : ∀ z ∈ S, ‖DA z‖ ≤ C)
    (hALip : ∀ z ∈ S, ∀ z' ∈ S, ‖DA z - DA z'‖ ≤ C * ‖z - z'‖)
    (hB : ∀ z ∈ S, HasFDerivWithinAt B (DB z) S z)
    (hBLip : ∀ z ∈ S, ∀ z' ∈ S, ‖DB z - DB z'‖ ≤ C * ‖z - z'‖) {x e e' : E} {m : ℝ}
    (hx : x ∈ S) (he : x + e ∈ S) (he' : x + e' ∈ S) (hem : ‖e‖ ≤ m) (hem' : ‖e'‖ ≤ m)
    (g eg eg' : F) (h eh eh' : H) :
    ‖quasilinear A B (x + e) (g + eg) (h + eh) - quasilinear A B (x + e') (g + eg') (h + eh') -
        quasilinearDeriv A DA DB x h (e - e') (eg - eg') (eh - eh')‖ ≤
      C * (m * ‖eh - eh'‖ + m * ‖e - e'‖ * (‖h‖ + 1) + ‖e - e'‖ * ‖eh'‖) := by
  have hsplit : quasilinear A B (x + e) (g + eg) (h + eh) -
      quasilinear A B (x + e') (g + eg') (h + eh') -
        quasilinearDeriv A DA DB x h (e - e') (eg - eg') (eh - eh') =
      (A (x + e) - A x) (eh - eh') + (A (x + e) - A (x + e') - DA x (e - e')) h +
        (A (x + e) - A (x + e')) eh' + (B (x + e) - B (x + e') - DB x (e - e')) := by
    simp only [quasilinear, quasilinearDeriv, sub_apply, map_add, map_sub]
    abel
  have h1 : ‖A (x + e) - A x‖ ≤ C * m := by
    have := norm_sub_le_of_deriv_le (e' := (0 : E)) hS hA hAbd he (by simpa using hx)
    simpa using this.trans (by simpa using mul_le_mul_of_nonneg_left hem hC)
  rw [hsplit]
  calc _ ≤ ‖(A (x + e) - A x) (eh - eh')‖ + ‖(A (x + e) - A (x + e') - DA x (e - e')) h‖ +
        ‖(A (x + e) - A (x + e')) eh'‖ + ‖B (x + e) - B (x + e') - DB x (e - e')‖ :=
        norm_add₄_le
    _ ≤ C * m * ‖eh - eh'‖ + C * m * ‖e - e'‖ * ‖h‖ + C * ‖e - e'‖ * ‖eh'‖ +
        C * m * ‖e - e'‖ := by
        gcongr
        · exact ContinuousLinearMap.le_of_opNorm_le _ h1 _
        · exact ContinuousLinearMap.le_of_opNorm_le _
            (norm_sub_sub_deriv_le hS hA hC hALip hx he he' hem hem') _
        · exact ContinuousLinearMap.le_of_opNorm_le _
            (norm_sub_le_of_deriv_le hS hA hAbd he he') _
        · exact norm_sub_sub_deriv_le hS hB hC hBLip hx he he' hem hem'
    _ = _ := by ring

/-- The linearisations at two base points differ by the distance of the points times the
increments, and by the difference of the values of `h` times the increment of `x`. -/
theorem norm_quasilinearDeriv_sub_le (hS : Convex ℝ S)
    (hA : ∀ z ∈ S, HasFDerivWithinAt A (DA z) S z) (hAbd : ∀ z ∈ S, ‖DA z‖ ≤ C)
    (hALip : ∀ z ∈ S, ∀ z' ∈ S, ‖DA z - DA z'‖ ≤ C * ‖z - z'‖)
    (hBLip : ∀ z ∈ S, ∀ z' ∈ S, ‖DB z - DB z'‖ ≤ C * ‖z - z'‖) {x x' : E}
    (hx : x ∈ S) (hx' : x' ∈ S) (h h' : H) (δ : E) (δg : F) (δh : H) :
    ‖quasilinearDeriv A DA DB x h δ δg δh - quasilinearDeriv A DA DB x' h' δ δg δh‖ ≤
      C * (‖x - x'‖ * ‖δh‖ + ‖x - x'‖ * ‖δ‖ * (‖h‖ + 1) + ‖δ‖ * ‖h - h'‖) := by
  have hsplit : quasilinearDeriv A DA DB x h δ δg δh - quasilinearDeriv A DA DB x' h' δ δg δh =
      (A x - A x') δh + (DA x - DA x') δ h + DA x' δ (h - h') + (DB x - DB x') δ := by
    simp only [quasilinearDeriv, sub_apply, map_sub]
    abel
  rw [hsplit]
  calc _ ≤ ‖(A x - A x') δh‖ + ‖(DA x - DA x') δ h‖ + ‖DA x' δ (h - h')‖ +
        ‖(DB x - DB x') δ‖ := norm_add₄_le
    _ ≤ C * ‖x - x'‖ * ‖δh‖ + C * ‖x - x'‖ * ‖δ‖ * ‖h‖ + C * ‖δ‖ * ‖h - h'‖ +
        C * ‖x - x'‖ * ‖δ‖ := by
        gcongr
        · exact ContinuousLinearMap.le_of_opNorm_le _
            (hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hA hAbd hx' hx) _
        · exact ContinuousLinearMap.le_of_opNorm_le _
            (ContinuousLinearMap.le_of_opNorm_le _ (hALip x hx x' hx') _) _
        · exact ContinuousLinearMap.le_of_opNorm_le _
            (ContinuousLinearMap.le_of_opNorm_le _ (hAbd x' hx') _) _
        · exact ContinuousLinearMap.le_of_opNorm_le _ (hBLip x hx x' hx') _
    _ = _ := by ring

/-- The quasilinear expression is bounded by the increments and by the inhomogeneous term at
the centre. -/
theorem norm_quasilinear_le (hS : Convex ℝ S) (hAn : ∀ z ∈ S, ‖A z‖ ≤ C)
    (hB : ∀ z ∈ S, HasFDerivWithinAt B (DB z) S z) (hBbd : ∀ z ∈ S, ‖DB z‖ ≤ C)
    {x : E} (h0 : (0 : E) ∈ S) (hx : x ∈ S) (g : F) (h : H) :
    ‖quasilinear A B x g h‖ ≤ ‖g‖ + C * ‖h‖ + C * ‖x‖ + ‖B 0‖ := by
  have hb := norm_le_norm_add_norm_sub' (B x) (B 0)
  have hb' := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hB hBbd h0 hx
  rw [sub_zero] at hb'
  calc ‖quasilinear A B x g h‖ ≤ ‖g‖ + ‖A x h‖ + ‖B x‖ := norm_add₃_le
    _ ≤ ‖g‖ + C * ‖h‖ + C * ‖x‖ + ‖B 0‖ := by
        have := ContinuousLinearMap.le_of_opNorm_le _ (hAn x hx) h
        linarith

end FloerAnalysis.GLUB
