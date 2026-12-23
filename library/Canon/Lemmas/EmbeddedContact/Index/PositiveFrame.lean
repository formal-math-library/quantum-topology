/-
Positive frames of a symplectisation and signs of determinants.
-/
import Canon.Lemmas.EmbeddedContact.Index.Volume
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Positive frames

A frame of a contact manifold can be made positive.  After an injective linear map to an inner
product space the inner products with the images of a positive frame are coordinates of tangent
vectors of `ℝ × M`, which turn volumes into determinants of the same sign.

## Main definitions

* `EmbeddedContact.frameMap δ ν`: the coordinates.

## Main results

* `EmbeddedContact.exists_positive_frame`: positive frames.
* `EmbeddedContact.sign_det_frameMap`: volumes and determinants have the same sign.
* `EmbeddedContact.det_frameDifference`: the determinant of the difference of two linear maps.
-/

open Manifold3 Module Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- A frame of a contact manifold can be made positive. -/
theorem exists_positive_frame (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ f : Fin 3 → M → EuclideanSpace ℝ (Fin 3),
      (∀ i, ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, f i x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ x, 0 < volume α x ![(1, 0), (0, f 0 x), (0, f 1 x), (0, f 2 x)] := by
  have hes : ∀ i, ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle (𝓡 3) M) :=
    fun i => contMDiffOn_univ.1 (he.contMDiffOn i)
  let c : M → ℝ := fun x => volume α x ![(1, 0), (0, e 0 x), (0, e 1 x), (0, e 2 x)]
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c := by
    have hd := hα.1.extDeriv
    have h1 : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => α x ![e i x] := fun i =>
      hα.1.contMDiff_apply_vectorField (hes i)
    have h2 : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x =>
        Manifold.extDeriv (𝓡 3) α x ![e i x, e j x] := fun i j =>
      hd.contMDiff_apply_vectorFields (hes i) (hes j)
    refine (((h1 0).mul (h2 1 2)).sub ((h1 1).mul (h2 0 2))).add ((h1 2).mul (h2 0 1)) |>.congr
      fun x => ?_
    exact (volume_line x _ _ _).trans (Manifold.wedgeOne_apply_two (I := 𝓡 3) (M := M)
      (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) x (e 0 x) (e 1 x) (e 2 x))
  have hc0 : ∀ x, c x ≠ 0 := fun x => by
    refine (volume_ne_zero_iff hα x).2 ?_
    have h1 : LinearIndependent ℝ fun i => (show EuclideanSpace ℝ (Fin 3) from e i x) :=
      he.linearIndependent (mem_univ x)
    have h2 : (![(0, e 0 x), (0, e 1 x), (0, e 2 x)] : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 3)) =
        LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)) ∘ fun i => e i x := by
      funext i; fin_cases i <;> rfl
    refine linearIndependent_finCons.2 ⟨?_, fun h => ?_⟩
    · rw [h2]
      exact h1.map' _ (LinearMap.ker_eq_bot.2 LinearMap.inr_injective)
    · have h3 : Submodule.span ℝ (range (![(0, e 0 x), (0, e 1 x), (0, e 2 x)] :
          Fin 3 → ℝ × EuclideanSpace ℝ (Fin 3))) ≤ LinearMap.ker (LinearMap.fst ℝ ℝ _) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp
      simpa using h3 h
  refine ⟨![e 0, e 1, fun x => c x • e 2 x], fun i => ?_, fun x => ?_⟩
  · fin_cases i
    · exact hes 0
    · exact hes 1
    · exact hc.smul_section (hes 2)
  · let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => e i x
    let w : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3) := ![(1, 0), (0, v 0), (0, v 1), (0, v 2)]
    have h := (volumeForm α x).map_update_smul w 3 (c x) (w 3)
    have h1 : Function.update w 3 (c x • w 3) =
        ![(1, 0), (0, v 0), (0, v 1), (0, c x • v 2)] := by
      funext i; fin_cases i <;> simp [w]
    rw [Function.update_eq_self, h1, volumeForm_apply, volumeForm_apply] at h
    exact (mul_self_pos.2 (hc0 x)).trans_eq h.symm

/-- A positive frame is linearly independent. -/
theorem linearIndependent_of_volume_pos (hα : IsContactForm o α) {x : M}
    {f : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < volume α x ![(1, 0), (0, f 0), (0, f 1), (0, f 2)]) : LinearIndependent ℝ f := by
  have h := (linearIndependent_finCons.1 ((volume_ne_zero_iff hα x).1 hf.ne')).1
  rw [show (![(0, f 0), (0, f 1), (0, f 2)] : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 3)) =
    LinearMap.inr ℝ ℝ _ ∘ f by funext i; fin_cases i <;> rfl] at h
  exact h.of_comp _

/-- A vector whose image is orthogonal to the image of a frame is zero. -/
theorem eq_zero_of_inner_eq_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {δ : EuclideanSpace ℝ (Fin 3) →L[ℝ] F} (hδ : Function.Injective δ)
    {f : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hf : LinearIndependent ℝ f)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ∀ i, inner ℝ (δ (f i)) (δ v) = 0) : v = 0 := by
  have h1 : v ∈ Submodule.span ℝ (range f) := by
    rw [hf.span_eq_top_of_card_eq_finrank (by simp)]
    exact Submodule.mem_top
  have h2 : inner ℝ (δ v) (δ v) = 0 := by
    refine Submodule.span_induction (p := fun y _ => inner ℝ (δ y) (δ v) = 0) ?_ ?_ ?_ ?_ h1
    · rintro _ ⟨i, rfl⟩
      exact hv i
    · simp
    · intro x y _ _ hx hy
      rw [map_add, inner_add_left, hx, hy, add_zero]
    · intro a x _ hx
      rw [map_smul, real_inner_smul_left, hx, mul_zero]
  exact (map_eq_zero_iff δ hδ).1 (inner_self_eq_zero.1 h2)

/-- The standard basis of `ℂ × ℂ` over the reals. -/
def pairBasis : Basis (Fin 4) ℝ (ℂ × ℂ) :=
  (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv

/-- The four vectors of this basis. -/
theorem pairBasis_eq : ⇑pairBasis = ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] := by
  funext i
  fin_cases i <;> simp [pairBasis, finSumFinEquiv] <;> rfl

/-- The coordinates of a tangent vector of `ℝ × M` that are its inner products with the vectors `ν`
after the map `δ`, as two complex numbers. -/
def frameMap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (δ : EuclideanSpace ℝ (Fin 3) →L[ℝ] F) (ν : Fin 3 → F) :
    ℝ × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ × ℂ :=
  pairBasis.equivFun.symm.toLinearMap ∘ₗ LinearMap.pi (Fin.cons (LinearMap.fst ℝ ℝ _)
    fun i => (innerSL ℝ (ν i)).toLinearMap ∘ₗ δ.toLinearMap ∘ₗ LinearMap.snd ℝ ℝ _)

/-- In this way volumes keep their signs, if `ν` is the image of a positive frame. -/
theorem sign_det_frameMap (hα : IsContactForm o α) {x : M} {f : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < volume α x ![(1, 0), (0, f 0), (0, f 1), (0, f 2)])
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {δ : EuclideanSpace ℝ (Fin 3) →L[ℝ] F} (hδ : Function.Injective δ)
    (w : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) :
    SignType.sign (pairBasis.det (frameMap δ (fun i => δ (f i)) ∘ w)) =
      SignType.sign (volume α x w) := by
  set v : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3) := ![(1, 0), (0, f 0), (0, f 1), (0, f 2)]
  have hli := (volume_ne_zero_iff hα x).1 hf.ne'
  let c : Basis (Fin 4) ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hc : ⇑c = v := by simp [c]
  let β : (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 4]→ₗ[ℝ] ℝ :=
    pairBasis.det.compLinearMap (frameMap δ fun i => δ (f i))
  have h1 (η : (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 4]→ₗ[ℝ] ℝ) : η w = η v * c.det w := by
    have h := congrArg (fun η : (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 4]→ₗ[ℝ] ℝ => η w)
      (η.eq_smul_basis_det c)
    rwa [hc] at h
  have h2 : 0 < β v := by
    have hlf : LinearIndependent ℝ fun i => δ (f i) :=
      (linearIndependent_of_volume_pos hα hf).map' δ.toLinearMap (LinearMap.ker_eq_bot.2 hδ)
    have h4 := (Matrix.posDef_gram_of_linearIndependent hlf).det_pos
    refine h4.trans_eq ?_
    let A : Matrix (Fin 4) (Fin 4) ℝ := pairBasis.toMatrix (frameMap δ (fun i => δ (f i)) ∘ v)
    have hA : ∀ i j, A i j = (Fin.cons (v j).1 fun k => inner ℝ (δ (f k)) (δ (v j).2) :
        Fin 4 → ℝ) i := fun i j => by
      have h := congrFun (pairBasis.equivFun.apply_symm_apply
        (Fin.cons (v j).1 fun k => inner ℝ (δ (f k)) (δ (v j).2) : Fin 4 → ℝ)) i
      refine Eq.trans ?_ h
      refine congrArg (fun p => pairBasis.equivFun p i) ?_
      refine congrArg pairBasis.equivFun.symm (funext fun k => ?_)
      refine Fin.cases rfl (fun k => rfl) k
    have h5 : β v = A.det := rfl
    rw [h5, A.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_]
    · have h6 : A.submatrix (Fin.succAbove 0) Fin.succ = Matrix.gram ℝ fun i => δ (f i) := by
        ext i j
        rw [Matrix.submatrix_apply, hA]
        fin_cases i <;> fin_cases j <;> rfl
      rw [h6, hA]
      simp [v]
    · rw [hA]
      simp [v]
  have h3 : β w = pairBasis.det (frameMap δ (fun i => δ (f i)) ∘ w) := rfl
  have h4 : volume α x w = volume α x v * c.det w := by
    rw [← volumeForm_apply, ← volumeForm_apply]
    exact h1 (volumeForm α x).toAlternatingMap
  rw [← h3, h1 β, h4, sign_mul, sign_mul, sign_pos h2, sign_pos hf]

section Difference

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (δ : EuclideanSpace ℝ (Fin 3) →L[ℝ] F) (ν : Fin 3 → F)
  (γ γ' : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3))

/-- The coordinates of the difference of two linear maps. -/
def frameDifference : ℂ × ℂ →L[ℝ] Fin 4 → ℝ :=
  ContinuousLinearMap.pi (Fin.cons
    (((ContinuousLinearMap.fst ℝ _ _).comp γ').comp (ContinuousLinearMap.snd ℝ ℂ ℂ) -
      ((ContinuousLinearMap.fst ℝ _ _).comp γ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
    fun i => (innerSL ℝ (ν i)).comp
      ((δ.comp ((ContinuousLinearMap.snd ℝ _ _).comp γ')).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) -
        (δ.comp ((ContinuousLinearMap.snd ℝ _ _).comp γ)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))

/-- These coordinates are those of the difference. -/
theorem equivFun_symm_frameDifference (p : ℂ × ℂ) :
    pairBasis.equivFun.symm (frameDifference δ ν γ γ' p) = frameMap δ ν (γ' p.2 - γ p.1) := by
  refine congrArg pairBasis.equivFun.symm (funext fun i => ?_)
  refine Fin.cases rfl (fun i => ?_) i
  simp [frameDifference, inner_sub_right]

/-- The determinant of the difference of two linear maps. -/
theorem det_frameDifference :
    ((pairBasis.equivFunL.symm : (Fin 4 → ℝ) →L[ℝ] ℂ × ℂ).comp (frameDifference δ ν γ γ')).det =
      pairBasis.det (frameMap δ ν ∘ ![-γ 1, -γ Complex.I, γ' 1, γ' Complex.I]) := by
  have h := pairBasis.det_comp ((pairBasis.equivFunL.symm : (Fin 4 → ℝ) →L[ℝ] ℂ × ℂ).comp
    (frameDifference δ ν γ γ')).toLinearMap pairBasis
  rw [pairBasis.det_self, mul_one] at h
  refine h.symm.trans (congrArg pairBasis.det (funext fun j => ?_))
  refine (equivFun_symm_frameDifference δ ν γ γ' (pairBasis j)).trans ?_
  refine congrArg (frameMap δ ν) ?_
  rw [pairBasis_eq]
  fin_cases j <;> simp


end Difference

end EmbeddedContact
