import Canon.FiniteTypeFoundations.LMOFunctor.Normalization
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.CompositeIntegral
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianPairingLeft
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianProduct
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.MiddleIntegral
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BCHGaussian
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.OpenGaussian

/-!
# The kernel of the series `T(x₊, x₋)`

Before its Gaussian integration `T(x₊, x₋)` is the pairing of the two series `λ` with the clasp.
If the clasp is Gaussian with a matrix `Q`, this pairing is Gaussian in all its colours, with the
struts of `Q` between the `r±` and the struts `x±–r±`, and its integral along `r±` is
`T(x₊, x₋)`.

## Main results

* `FiniteTypeFoundations.TKernel.isGaussianAlong_kernel`.
* `FiniteTypeFoundations.TKernel.tSeries_eq_integral`.
-/

noncomputable section

namespace FiniteTypeFoundations.TKernel

open Jacobi Matrix StrandChord

/-- The linking matrix of the two arcs of the clasp. -/
def claspMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, -1; -1, 0]

/-- The struts between `r±` and `x₋`. -/
def minusStruts : Matrix (Fin 2) (Fin 1) ℚ :=
  Matrix.of fun i _ => if i = 1 then 1 else 0

/-- The struts between `r±` and `x₊`. -/
def plusStruts : Matrix (Fin 2) (Fin 1) ℚ :=
  Matrix.of fun i _ => if i = 0 then 1 else 0

/-- The matrix of the kernel on the colours `r±`, `x₋`, `x₊`, with `Q` between the `r±`. -/
def kernelMatrix (Q : Matrix (Fin 2) (Fin 2) ℚ) :
    Matrix ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) ℚ :=
  fromBlocks (fromBlocks Q minusStruts minusStrutsᵀ 0) (fromRows plusStruts 0)
    (fromRows plusStruts (0 : Matrix (Fin 1) (Fin 1) ℚ))ᵀ 0

/-- The struts between `r±`, `x∓` and `y±`. -/
def gluedStruts : Matrix ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) (Fin 2) ℚ :=
  fromRows (fromRows 1 0) 0

/-- The colours of the two series `λ` among those of the kernel and `y±`. -/
def bchColours : Colour 3 ⊕ Colour 3 ≃ ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 2 where
  toFun := Sum.elim ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inl (Sum.inl (Sum.inl 0))]
    ![Sum.inl (Sum.inl (Sum.inr 0)), Sum.inr 1, Sum.inl (Sum.inl (Sum.inl 1))]
  invFun := Sum.elim (Sum.elim (Sum.elim ![Sum.inl 2, Sum.inr 2] fun _ => Sum.inr 0)
    fun _ => Sum.inl 0) ![Sum.inl 1, Sum.inr 1]
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by rintro (((i | i) | i) | i) <;> fin_cases i <;> rfl

/-- The series `λ(x, y; r)` is Gaussian along its colours. -/
theorem isGaussianAlong_bchOpen {C : Type} :
    IsGaussianAlong bchMatrix
      (JacobiSeries.recolour ℚ (Sum.inr : Colour 3 → C ⊕ Colour 3) bchOpen) := by
  rw [bchOpen, ofOpenSeries_eq_hom 3 bchSeries _ fun _ => rfl]
  exact isGaussianAlong_of_isGaussian isGaussian_bchSeries

/-- The two series `λ` on the colours of the kernel and `y±`. -/
def bchKernel : JacobiSeries ℚ (Empty ⊕ (((Fin 2 ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 2)) :=
  JacobiSeries.recolour ℚ (Sum.map id bchColours)
    (JacobiSeries.recolour ℚ (Sum.map (id : Empty → Empty) Sum.inl)
        (JacobiSeries.recolour ℚ Sum.inr bchOpen) *
      JacobiSeries.recolour ℚ (Sum.map (id : Empty → Empty) Sum.inr)
        (JacobiSeries.recolour ℚ Sum.inr bchOpen))

/-- The two series `λ` are Gaussian with the struts `x±–r±` and `y±–r±`. -/
theorem isGaussianAlong_bchKernel :
    IsGaussianAlong (fromBlocks (kernelMatrix 0) gluedStruts gluedStrutsᵀ 0) bchKernel := by
  refine IsGaussianAlong.recolour id bchColours ?_
  have hsub : (fromBlocks (kernelMatrix 0) gluedStruts gluedStrutsᵀ 0).submatrix bchColours
      bchColours = fromBlocks bchMatrix 0 0 bchMatrix := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [bchColours, kernelMatrix, gluedStruts, minusStruts, plusStruts, bchMatrix]
  rw [hsub]
  exact IsGaussianAlong.mul _ _ isGaussianAlong_bchOpen isGaussianAlong_bchOpen

variable (Φ : CompletedChordAlgebra ℚ (Fin 3))

/-- The two series `λ` glued to the clasp along `y±`. -/
def glued : JacobiSeries ℚ (Empty ⊕ ((Fin 2 ⊕ Fin 1) ⊕ Fin 1)) :=
  JacobiSeries.recolour ℚ (Sum.map (Sum.elim id id) id)
    (JacobiSeries.recolour ℚ (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
        (Sum.inl ∘ Sum.inr))
      (JacobiSeries.pairing ℚ (Empty ⊕ ((Fin 2 ⊕ Fin 1) ⊕ Fin 1)) Empty (Fin 2)
        (JacobiSeries.recolour ℚ
          (Equiv.sumAssoc Empty ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) (Fin 2)).symm bchKernel)
        (claspSeries Φ)))

/-- The kernel: the normalising unknots times the glued series. -/
def kernel : JacobiSeries ℚ (Empty ⊕ ((Fin 2 ⊕ Fin 1) ⊕ Fin 1)) :=
  JacobiSeries.recolour ℚ Sum.inl
      (Ring.inverse (unknotFactor Φ 1) * Ring.inverse (unknotFactor Φ (-1))) * glued Φ

variable {Φ} {Q : Matrix (Fin 2) (Fin 2) ℚ} (hQ : IsGaussianAlong Q (claspSeries Φ))
include hQ

/-- The glued series is Gaussian in all its colours. -/
theorem isGaussianAlong_glued : IsGaussianAlong (kernelMatrix Q) (glued Φ) := by
  refine IsGaussianAlong.recolour _ (Equiv.refl _) ?_
  rw [Equiv.coe_refl, submatrix_id_id]
  have h := isGaussianAlong_pairing_left isGaussianAlong_bchKernel hQ
  have hm : kernelMatrix 0 + gluedStruts * Q * gluedStrutsᵀ = kernelMatrix Q := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp [kernelMatrix, gluedStruts, Matrix.mul_apply, Matrix.one_apply]
  rwa [hm] at h

/-- **The kernel is Gaussian in all its colours.** -/
theorem isGaussianAlong_kernel : IsGaussianAlong (kernelMatrix Q) (kernel Φ) :=
  (isGaussianAlong_glued hQ).recolour_inl_mul _

/-- The glued series is Gaussian along `r±`. -/
theorem isGaussianAlong_integratedColours :
    IsGaussianAlong Q (JacobiSeries.recolour ℚ MiddleIntegral.integratedColours (glued Φ)) := by
  have hK := CompositeIntegral.isGaussianAlong_linkColours
    (MiddleIntegral.isGaussianAlong_keptColours (isGaussianAlong_glued hQ))
  rw [JacobiSeries.recolour_recolour_apply] at hK
  refine (congrArg (fun f => IsGaussianAlong Q (JacobiSeries.recolour ℚ f (glued Φ)))
    (funext fun x => ?_)).mp hK
  rcases x with x | (x | x) | x <;> rfl

/-- **The integral of the kernel along `r±` is `T(x₊, x₋)`.** -/
theorem tSeries_eq_integral (hQc : Q = claspMatrix) :
    tSeries Φ = JacobiSeries.recolour ℚ (Sum.elim (Sum.elim Empty.elim Sum.inr) Sum.inl)
      (MiddleIntegral.integral claspMatrix (kernel Φ)) := by
  subst hQc
  set c := Ring.inverse (unknotFactor Φ 1) * Ring.inverse (unknotFactor Φ (-1)) with hc
  let g : (Empty ⊕ Fin 1) ⊕ Fin 1 → Fin 1 ⊕ Fin 1 :=
    Sum.elim (Sum.elim Empty.elim Sum.inr) Sum.inl
  let f : (Fin 1 ⊕ Fin 1) ⊕ Fin 2 → Empty ⊕ ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) :=
    Sum.inr ∘ Sum.elim (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) (Sum.inl ∘ Sum.inl)
  have hint := isGaussianAlong_integratedColours hQ
  have hbch : JacobiSeries.recolour ℚ
      (Equiv.sumAssoc Empty ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) (Fin 2)).symm bchKernel =
        JacobiSeries.recolour ℚ (Sum.map f id) bchPair := by
    rw [bchKernel, bchPair]
    simp only [map_mul, JacobiSeries.recolour_recolour_apply]
    refine congrArg₂ (· * ·) (congrArg (fun u => JacobiSeries.recolour ℚ u bchOpen) ?_)
      (congrArg (fun u => JacobiSeries.recolour ℚ u bchOpen) ?_) <;>
      funext i <;> fin_cases i <;> rfl
  have hmove := JacobiSeries.pairing_recolour_free (k := ℚ) (S := Fin 2) f (id : Empty → Empty)
    bchPair (claspSeries Φ)
  rw [Sum.map_id_id, JacobiSeries.recolour_id_apply] at hmove
  have hcolours : JacobiSeries.recolour ℚ (Sum.elim id Empty.elim)
      (JacobiSeries.pairing ℚ ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) Empty (Fin 2) bchPair (claspSeries Φ)) =
      JacobiSeries.recolour ℚ (Sum.map g id)
        (JacobiSeries.recolour ℚ MiddleIntegral.integratedColours (glued Φ)) := by
    rw [glued, hbch, hmove]
    simp only [JacobiSeries.recolour_recolour_apply]
    refine congrArg (fun u => JacobiSeries.recolour ℚ u _) (funext fun x => ?_)
    rcases x with ((x | x) | x) | x
    · rfl
    · rfl
    · rfl
    · exact x.elim
  have hsplit : JacobiSeries.recolour ℚ MiddleIntegral.integratedColours (kernel Φ) =
      JacobiSeries.recolour ℚ Sum.inl
          (JacobiSeries.recolour ℚ (Sum.inl ∘ Sum.inl) c) *
        JacobiSeries.recolour ℚ MiddleIntegral.integratedColours (glued Φ) := by
    rw [kernel, map_mul, JacobiSeries.recolour_recolour_apply,
      JacobiSeries.recolour_recolour_apply, ← hc]
    rfl
  have hg := gaussianIntegralAlong_recolour g (Equiv.refl (Fin 2))
    (show IsGaussianAlong (claspMatrix.submatrix (Equiv.refl _) (Equiv.refl _))
      (JacobiSeries.recolour ℚ MiddleIntegral.integratedColours (glued Φ)) by
        rw [Equiv.coe_refl, submatrix_id_id]; exact hint)
  rw [Equiv.coe_refl, submatrix_id_id, ← hcolours] at hg
  rw [MiddleIntegral.integral, hsplit, gaussianIntegralAlong_recolour_inl_mul _ hint, map_mul,
    JacobiSeries.recolour_recolour_apply, ← hg, tSeries, ← hc]
  exact congrArg (fun u => JacobiSeries.recolour ℚ u c * _) (funext fun x => x.elim)

end FiniteTypeFoundations.TKernel

end
