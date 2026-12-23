/-
Change of variables on the cells of smooth data.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.CellPeriod
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.StraightTiling
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The integral over a cell

On the interior of the affine simplex the coordinates of a smooth lifted tetrahedron are
injective and their Jacobian has the sign of the tetrahedron. The signed integral of a function
against the Jacobian is therefore the integral of the function over the image, the cell.

## Main results

* `Hyperbolic.AdmissibleData.IsSmooth.sign_mul_det_pos`: the sign of the Jacobian.
* `Hyperbolic.AdmissibleData.IsSmooth.injOn_cell`: injectivity.
* `Hyperbolic.AdmissibleData.IsSmooth.setIntegral_cell`: the change of variables.
-/

noncomputable section

open MeasureTheory Set Topology Filter FiniteTypeFoundations FiniteTypeFoundations.LocalDegree
open Hyperbolic.UpperHalfSpace (coords)
open scoped ContDiff MatrixGroups

namespace FiniteTypeFoundations

/-- The coordinates on the axes preserve Lebesgue measure. -/
theorem measurePreserving_axisCoord_symm :
    MeasurePreserving (⇑axisCoord.symm : (Fin 3 → ℝ) → ℂ × ℝ) volume volume := by
  let ψ : (Fin 3 → ℝ) ≃ᵐ ℂ × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).trans
      (MeasurableEquiv.prodComm.trans
        (Complex.measurableEquivPi.symm.prodCongr (MeasurableEquiv.refl ℝ)))
  have h : MeasurePreserving ψ volume volume := by
    refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).trans ?_
    refine MeasurePreserving.trans (μb := volume) ?_ ?_
    · exact Measure.measurePreserving_swap
    · exact (Complex.volume_preserving_equiv_pi.symm _).prod (MeasurePreserving.id _)
  have e : (⇑axisCoord.symm : (Fin 3 → ℝ) → ℂ × ℝ) = ψ := by
    funext c
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
      simp [ψ, axisCoord, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm,
        MeasurableEquiv.prodCongr, Fin.removeNth]
    all_goals rfl
  rw [e]
  exact h

/-- **Change of variables** along an injective map of the open simplex. -/
theorem setIntegral_image_eq_abs_det {ψ : (Fin 3 → ℝ) → ℂ × ℝ} {s : Set (Fin 3 → ℝ)}
    (hs : MeasurableSet s) (hψ : ∀ x ∈ s, DifferentiableAt ℝ ψ x) (hinj : InjOn ψ s)
    (f : ℂ × ℝ → ℂ) :
    ∫ y in ψ '' s, f y = ∫ x in s, |(cellJacobian ψ x).det| • f (ψ x) := by
  let e : (ℂ × ℝ) ≃L[ℝ] (Fin 3 → ℝ) := axisCoord.toContinuousLinearEquiv
  have hd : ∀ x ∈ s, HasFDerivWithinAt (fun x => e (ψ x))
      ((e : (ℂ × ℝ) →L[ℝ] (Fin 3 → ℝ)).comp (fderiv ℝ ψ x)) s x := fun x hx =>
    (e.hasFDerivAt.comp x (hψ x hx).hasFDerivAt).hasFDerivWithinAt
  have key := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Fin 3 → ℝ)) hs hd
    (e.injective.comp_injOn hinj) fun c => f (axisCoord.symm c)
  have himg : (⇑axisCoord.symm : (Fin 3 → ℝ) → ℂ × ℝ) ⁻¹' (ψ '' s) =
      (fun x => e (ψ x)) '' s := by
    ext c
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, (congrArg axisCoord he).trans (axisCoord.apply_symm_apply c)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (axisCoord.symm_apply_apply (ψ x)).symm⟩
  rw [← measurePreserving_axisCoord_symm.setIntegral_preimage_emb
    e.symm.toHomeomorph.measurableEmbedding f (ψ '' s), himg, key]
  refine setIntegral_congr_fun hs fun x _ => ?_
  have hdet : ((e : (ℂ × ℝ) →L[ℝ] (Fin 3 → ℝ)).comp (fderiv ℝ ψ x)).det =
      (cellJacobian ψ x).det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3))]
    congr 1
  simp only [hdet]
  exact congrArg (_ • f ·) (axisCoord.symm_apply_apply (ψ x))

end FiniteTypeFoundations

namespace Hyperbolic.AdmissibleData.IsSmooth

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} {hΓ : S.IsOriented} {h : S.IsCuspCoordinates m l g a b}
  {D : AdmissibleData S.Γ} {Ω : Fin D.gluing.numTet → Set (Fin 4 → ℝ)}
  {Λ : Fin D.gluing.numTet → (Fin 4 → ℝ) → ℂ × ℝ}

/-- The point of affine space as a point of the open tetrahedron. -/
theorem toLp_mem_openSimplex {x : Fin 3 → ℝ} (hx : x ∈ interior (Manifold.affineSimplex 3)) :
    WithLp.toLp 2 x ∈ openSimplex ∧ (simplexRetract (WithLp.toLp 2 x) :
      stdSimplex ℝ (Fin 4)).1 = Manifold.barycentric x := by
  have hu : WithLp.toLp 2 x ∈ openSimplex :=
    mem_openSimplex_iff.2 fun k => pos_of_mem_interior_affineSimplex hx k
  exact ⟨hu, funext fun k => simplexRetract_apply (fun k => (mem_openSimplex_iff.1 hu k).le) k⟩

/-- A point of the open tetrahedron goes to the point of the coordinates. -/
theorem cell_eq_coords (hD : D.IsSmooth hΓ h Ω Λ) (t : Fin D.gluing.numTet)
    {x : Fin 3 → ℝ} (hx : x ∈ interior (Manifold.affineSimplex 3)) :
    Manifold.barycentric x ∈ Ω t ∧ Λ t (Manifold.barycentric x) =
      coords (D.idealization.lift t (simplexRetract (WithLp.toLp 2 x))) := by
  obtain ⟨hu, hb⟩ := toLp_mem_openSimplex hx
  rw [← hb]
  exact hD.eq_lift t _ _ (h.closedLift_eq hΓ _ _ t _ (simplexRetract_ne_vertex hu))

/-- The coordinates of the cell are differentiable. -/
theorem differentiableAt_cell (hD : D.IsSmooth hΓ h Ω Λ) (t : Fin D.gluing.numTet)
    {x : Fin 3 → ℝ} (hx : x ∈ interior (Manifold.affineSimplex 3)) :
    DifferentiableAt ℝ (Λ t ∘ Manifold.barycentric) x :=
  ((hD.contDiffOn t).contDiffAt ((hD.isOpen t).mem_nhds (hD.cell_eq_coords t hx).1)
    |>.differentiableAt (by simp)).comp x
      ((Manifold.contDiff_barycentric 3).differentiable (by simp) x)

/-- **The Jacobian has the sign of the tetrahedron.** -/
theorem sign_mul_det_pos (hD : D.IsSmooth hΓ h Ω Λ) (t : Fin D.gluing.numTet)
    {x : Fin 3 → ℝ} (hx : x ∈ interior (Manifold.affineSimplex 3)) :
    0 < (D.sign t : ℝ) * (cellJacobian (Λ t ∘ Manifold.barycentric) x).det := by
  obtain ⟨hu, -⟩ := toLp_mem_openSimplex hx
  obtain ⟨L, hL, hpos⟩ := hD.exists_fderiv t _ hu
  let ι : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hev : (fun y => D.coordLift t (ι y)) =ᶠ[𝓝 x]
      fun y => spaceCoords ((Λ t ∘ Manifold.barycentric) y) := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    rw [Function.comp_apply, (hD.cell_eq_coords t hy).2, spaceCoords_coords]
    rfl
  have h1 : HasFDerivAt (fun y => D.coordLift t (ι y)) (L.comp (ι : (Fin 3 → ℝ) →L[ℝ] E3)) x :=
    HasFDerivAt.comp (g := D.coordLift t) (f := ι) x hL ι.hasFDerivAt
  have h2 : HasFDerivAt (fun y => D.coordLift t (ι y))
      ((spaceCoords : (ℂ × ℝ) →L[ℝ] E3).comp (fderiv ℝ (Λ t ∘ Manifold.barycentric) x)) x :=
    (HasFDerivAt.comp (g := spaceCoords) x spaceCoords.hasFDerivAt
      (hD.differentiableAt_cell t hx).hasFDerivAt).congr_of_eventuallyEq hev
  have hJ : cellJacobian (Λ t ∘ Manifold.barycentric) x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap := by
    ext b a
    have e : L (EuclideanSpace.single a (1 : ℝ)) =
        spaceCoords (fderiv ℝ (Λ t ∘ Manifold.barycentric) x (Pi.single a 1)) :=
      DFunLike.congr_fun (h1.unique h2) (Pi.single a 1)
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, e]
    rfl
  rwa [hJ, LinearMap.det_toMatrix]

/-- **The open cell is embedded.** -/
theorem injOn_cell (hD : D.IsSmooth hΓ h Ω Λ) (t : Fin D.gluing.numTet) :
    InjOn (Λ t ∘ Manifold.barycentric) (interior (Manifold.affineSimplex 3)) := by
  intro x hx y hy he
  rw [Function.comp_apply, Function.comp_apply, (hD.cell_eq_coords t hx).2,
    (hD.cell_eq_coords t hy).2] at he
  exact congrArg WithLp.ofLp (D.injOn_coordLift t (toLp_mem_openSimplex hx).1
    (toLp_mem_openSimplex hy).1 (congrArg UpperHalfSpace.coordinates
      (UpperHalfSpace.isOpenEmbedding_coords.injective he)))

/-- **The signed integral over a tetrahedron is the integral over the cell.** -/
theorem setIntegral_cell (hD : D.IsSmooth hΓ h Ω Λ) (t : Fin D.gluing.numTet) (f : ℂ × ℝ → ℂ) :
    (D.sign t : ℂ) * ∫ x in interior (Manifold.affineSimplex 3),
        ((cellJacobian (Λ t ∘ Manifold.barycentric) x).det : ℂ) *
          f (Λ t (Manifold.barycentric x)) =
      ∫ y in (Λ t ∘ Manifold.barycentric) '' interior (Manifold.affineSimplex 3), f y := by
  rw [setIntegral_image_eq_abs_det isOpen_interior.measurableSet
    (fun x hx => hD.differentiableAt_cell t hx) (hD.injOn_cell t), ← integral_const_mul]
  refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx => ?_
  set d := (cellJacobian (Λ t ∘ Manifold.barycentric) x).det
  have hpos : 0 < (D.sign t : ℝ) * d := hD.sign_mul_det_pos t hx
  have habs : (D.sign t : ℝ) * d = |d| := by
    rcases (D.simplexSign_lift t).1 with h | h <;> rw [h] at hpos ⊢ <;> push_cast at hpos ⊢
    · rw [one_mul] at hpos ⊢
      exact (abs_of_pos hpos).symm
    · rw [neg_one_mul] at hpos ⊢
      exact (abs_of_neg (neg_pos.1 hpos)).symm
  rw [Complex.real_smul, ← habs, Function.comp_apply]
  push_cast
  ring

end Hyperbolic.AdmissibleData.IsSmooth

end
