/-
A boundary face that is continuous and not smooth.
-/
import Canon.FieldTheory.BVBFV.Collapse.Sanity
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# A boundary face that is continuous and not smooth

On the half plane with the open half line `0 < y` of the boundary in the `B`-representation the
face of `x₁ dx₁ A` is `y dy` there and zero elsewhere, a continuous form with a corner at `0`.

This file contains examples and lemmas only.
-/

noncomputable section

namespace BVBFV.CornerExample

open scoped Manifold ContDiff
open MeasureTheory CollapseSanity

/-- The form `x₁ dx₁` on the half plane. -/
def tangentialForm : (x : HalfPlane) → TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ := fun x =>
  show EuclideanSpace ℝ (Fin (1 + 1)) [⋀^Fin 1]→L[ℝ] ℝ from
    x.1 1 • ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
      (EuclideanSpace.proj (1 : Fin (1 + 1)))

/-- The interaction `x₁ dx₁ A` in dimension two. -/
@[reducible] def tangentialInteraction : Interaction 1 HalfPlane Unit where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 1
  field _ _ := Sum.inl ()
  coeffDegree _ := 1
  coeff _ := tangentialForm
  degree_eq _ := by simp [fieldDegree]
  isSmooth _ := (Manifold.isSmoothForm_modelSpace_iff (I := 𝓡∂ (1 + 1)) tangentialForm).2 <| by
    refine ContDiffOn.congr (f := fun z : EuclideanSpace ℝ (Fin (1 + 1)) =>
      z 1 • ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin (1 + 1))) ℝ (0 : Fin 1)
        (EuclideanSpace.proj (1 : Fin (1 + 1)))) (ContDiff.contDiffOn (by fun_prop)) fun z hz => ?_
    rw [range_modelWithCornersEuclideanHalfSpace] at hz
    show ((𝓡∂ (1 + 1)).symm z).1 1 • _ = _
    rw [symm_apply_plane hz]
  closed _ := by
    funext x
    rw [Manifold.extDeriv_modelSpace]
    have heq : ∀ z ∈ Set.range (𝓡∂ (1 + 1)), (tangentialForm ∘ (𝓡∂ (1 + 1)).symm) z =
        z 1 • ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin (1 + 1))) ℝ
          (0 : Fin 1) (EuclideanSpace.proj (1 : Fin (1 + 1))) := fun z hz => by
      rw [range_modelWithCornersEuclideanHalfSpace] at hz
      show ((𝓡∂ (1 + 1)).symm z).1 1 • _ = _
      rw [symm_apply_plane hz]
    let L : EuclideanSpace ℝ (Fin (1 + 1)) →L[ℝ]
        (EuclideanSpace ℝ (Fin (1 + 1)) [⋀^Fin 1]→L[ℝ] ℝ) :=
      (EuclideanSpace.proj (1 : Fin (1 + 1))).smulRight
        (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin (1 + 1))) ℝ (0 : Fin 1)
          (EuclideanSpace.proj (1 : Fin (1 + 1))))
    have heqL : Set.EqOn (tangentialForm ∘ (𝓡∂ (1 + 1)).symm) L (Set.range (𝓡∂ (1 + 1))) :=
      fun z hz => (heq z hz).trans rfl
    ext v
    simp only [extDerivWithin, Pi.zero_apply]
    erw [fderivWithin_congr heqL (heqL ⟨x, rfl⟩),
      L.hasFDerivWithinAt.fderivWithin ((𝓡∂ (1 + 1)).uniqueDiffOn _ ⟨x, rfl⟩)]
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
    simp only [L, ContinuousLinearMap.smulRight_apply]
    show (v 0) 1 * (v 1) 1 - (v 1) 1 * (v 0) 1 = 0
    ring

/-- The half plane whose boundary is in the `B`-representation on the open half line `0 < y`. -/
abbrev cornerData : GaugeData 1 HalfPlane Line := planeData {y | 0 < y 0}ᶜ

/-- A single vertex gives the restriction of its coefficient. -/
theorem boundaryFaceIntegrand_tangential (y v : Line) (t : ℝ) (ht : 0 < t)
    (u : ConfigurationVector 1 0 0) :
    boundaryFaceIntegrand tangentialInteraction cornerData [] (fun _ : Fin (0 + 1) => ())
      (fun _ => none) y (fun _ : Fin 1 => v) t u = y 0 * v 0 := by
  unfold boundaryFaceIntegrand
  erw [wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl, wedgeValue_nil]
  have hp : (collapseBulk cornerData y t 0 (EuclideanSpace.single 0 1)).1 =
      edgeMap y + t • EuclideanSpace.single 0 1 := by
    have h0 : horizontalPart (EuclideanSpace.single (0 : Fin (1 + 1)) (1 : ℝ)) = 0 := by
      ext i; simp [horizontalPart, Fin.ext_iff]
    unfold collapseBulk
    rw [h0, map_zero]
    simp only [collapseBase, extChartAt, chartAt_self_eq, mfld_simps, add_zero]
    rw [show (𝓡∂ (1 + 1)) (edgePoint y) = edgeMap y from symm_apply_plane (edgeMap_zero _).ge]
    refine (symm_apply_plane ?_).trans ?_
    · simp [edgeMap_zero, ht.le]
    · simp
  show (collapseBulk cornerData y t 0 (EuclideanSpace.single 0 1)).1 1 *
    (((show (Line × ConfigurationVector 1 0 0) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) from
      mfderiv 𝓘(ℝ, Line × ConfigurationVector 1 0 0) (𝓡∂ (1 + 1))
        (fun z : Line × ConfigurationVector 1 0 0 =>
          (collapsePoints cornerData y t z).1 0) (0, u)) (v, 0)) 1) * 1 = _
  rw [mfderiv_collapsePoints_first _ y t ht u, hp]
  simp [edgeMap]

/-- Continuity is not enough: on the open half line the face of `x₁ dx₁ A` is `y dy`, which
continues by zero to a form that is continuous and not smooth. -/
theorem not_boundaryFacesAreSmooth (oN : Manifold.Orientation (𝓡 1) Line) :
    ¬ BoundaryFacesAreSmooth tangentialInteraction cornerData oN := by
  intro h
  let τ : Fin (0 + 1) → tangentialInteraction.Monomial := fun _ => ()
  let P : HalfEdge tangentialInteraction cornerData τ [] →
      Option (HalfEdge tangentialInteraction cornerData τ []) := fun _ => none
  have hP : IsCollapsedGraph tangentialInteraction cornerData τ [] false P := by
    refine ⟨fun g g' e => by simp [P] at e, fun g _ => ⟨(), ?_⟩⟩
    rcases g with ⟨v, p⟩ | ⟨b, p⟩
    · rfl
    · exact Fin.elim0 (show Fin 0 from b)
  obtain ⟨hs, -⟩ := (h false 0 τ [] P (fun x hx => by simp at hx) hP).2
  have hq : boundaryFaceDegree tangentialInteraction cornerData [] τ P = 1 := by
    unfold boundaryFaceDegree internalDegree internalEdgeCount
    with_unfolding_all rfl
  set f := boundaryFaceForm tangentialInteraction cornerData [] τ P oN false with hf
  let v0 : Fin (boundaryFaceDegree tangentialInteraction cornerData [] τ P) → Line :=
    fun _ => EuclideanSpace.single 0 1
  have hval : ∀ y : Line, f y v0 =
      (((sortingSign (actionOrder tangentialInteraction cornerData τ []
        (collapsedRank tangentialInteraction cornerData τ [] P HalfEdge.position)) : ℤˣ) : ℤ) : ℝ) *
        max (y 0) 0 := by
    intro y
    rw [hf]
    unfold boundaryFaceForm
    by_cases hy : 0 < y 0
    swap
    · erw [if_neg fun e => hy (by simpa using e.1)]
      rw [max_eq_right (not_lt.1 hy), mul_zero]
      rfl
    erw [if_pos ⟨by simpa using hy, Nat.zero_le _⟩]
    refine (formOfValues_apply_one hq ((((sortingSign (actionOrder tangentialInteraction cornerData
        τ [] (collapsedRank tangentialInteraction cornerData τ [] P HalfEdge.position)) : ℤˣ) : ℤ) :
          ℝ) • y 0 • EuclideanSpace.proj (0 : Fin 1)) _ (fun w => ?_) v0).trans ?_
    · have hw : ∀ (q : ℕ) (hq : q = 1) (w : Fin q → Line) (u : ConfigurationVector 1 0 0),
          (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun t => boundaryFaceIntegrand
            tangentialInteraction cornerData [] τ P y w t u) = y 0 * w ⟨0, by omega⟩ 0 := by
        rintro q rfl w u
        obtain ⟨z, rfl⟩ : ∃ z, w = fun _ => z := ⟨w 0, funext fun j => by
          rw [Subsingleton.elim j 0]⟩
        exact limUnder_eq_of_eventually_eq (eventually_nhdsWithin_of_forall fun t ht =>
          boundaryFaceIntegrand_tangential y z t ht u)
      have hu : (volume : Measure (ConfigurationVector 1 0 0)).real (relativeDomain 0) = 1 := by
        rw [show relativeDomain (n := 1) (k' := 0) 0 = Set.univ from
          Set.eq_univ_of_forall fun u => ⟨fun v => v.elim0,
            fun a b _ => Subsingleton.elim (α := Fin 1) a b, Function.injective_of_subsingleton _⟩,
          Measure.real, Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod]
        simp [volume_pi]
      have hI : (∫ u in relativeDomain (n := 1) (k' := 0) 0, Filter.limUnder
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun t => boundaryFaceIntegrand
            tangentialInteraction cornerData [] τ P y w t u) = y 0 * w ⟨0, by omega⟩ 0 := by
        simp only [hw _ hq w]
        rw [setIntegral_const, hu, one_smul]
      erw [hI]
      rw [show internalParity tangentialInteraction cornerData [] τ P y = 1 from rfl]
      show _ * relativeSign oN y (0 + 0) * _ = _
      rw [relativeSign, pow_zero]
      simp
    · simp [v0, max_eq_left hy.le]
  have hdiff : DifferentiableAt ℝ (fun y => f y v0) 0 :=
    ((ContinuousAlternatingMap.apply ℝ Line ℝ v0).contDiff.comp
      ((Manifold.isSmoothForm_self_iff (E := Line) f).1 hs)).differentiable (by simp) 0
  simp only [hval] at hdiff
  have hsign : ((((sortingSign (actionOrder tangentialInteraction cornerData τ []
      (collapsedRank tangentialInteraction cornerData τ [] P HalfEdge.position)) : ℤˣ) : ℤ) : ℝ)) ≠
        0 := Int.cast_ne_zero.2 (Units.ne_zero _)
  have h2 : DifferentiableAt ℝ (fun y : Line => max (y 0) 0) 0 := by
    have e := hdiff.const_mul ((((sortingSign (actionOrder tangentialInteraction cornerData τ []
      (collapsedRank tangentialInteraction cornerData τ [] P HalfEdge.position)) : ℤˣ) : ℤ) : ℝ))⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hsign, one_mul] at e
    exact e
  have h3 : DifferentiableAt ℝ (fun s : ℝ => max s 0) 0 := by
    have hline : DifferentiableAt ℝ (fun s : ℝ => s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 :=
      by fun_prop
    have h2' : DifferentiableAt ℝ (fun y : Line => max (y 0) 0)
        ((fun s : ℝ => s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) := by simpa using h2
    have e := h2'.comp (0 : ℝ) hline
    simpa [Function.comp_def] using e
  have h4 : DifferentiableAt ℝ (fun s : ℝ => |s|) 0 := by
    have heq : (fun s : ℝ => |s|) = fun s => 2 * max s 0 - s := funext fun s => by
      rcases le_total 0 s with hs | hs
      · rw [abs_of_nonneg hs, max_eq_left hs]; ring
      · rw [abs_of_nonpos hs, max_eq_right hs]; ring
    rw [heq]
    exact (h3.const_mul 2).sub differentiableAt_id
  exact not_differentiableAt_abs_zero h4

end BVBFV.CornerExample

end
