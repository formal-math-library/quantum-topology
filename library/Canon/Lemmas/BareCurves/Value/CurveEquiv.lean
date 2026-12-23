/-
The signs of holomorphic curves that correspond by isomorphisms of the tangent spaces.
-/
import Canon.Lemmas.BareCurves.Linear.FieldEquiv
import Canon.Lemmas.BareCurves.Linear.Sign
import Canon.Lemmas.FurtherProofs.SkeinCount.NormalSpaces

/-!
# Corresponding curves

Two holomorphic curves with the same domain correspond when isomorphisms of the tangent spaces
along them carry the linearised equation, the threefold and its frames of one curve to those of the
other.  Such curves have the same sign.

## Main definition

* `BareCurves.IsCurveEquiv`: the isomorphisms.

## Main result

* `BareCurves.IsCurveEquiv.hasSignFor_iff`: the signs.
-/

open FarTopology.InstantonClosed (BorderEquiv)
open Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type*} [TopologicalSpace X']
  [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] {o' : Orientation (𝓡 3) M'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- Curves with a sign are smooth. -/
theorem HasSignFor.contMDiff {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {i : M → X} {closes : C(Circle, OrientedFrameBundle o) → Prop} {u : S → X} {σ : ℤˣ}
    (h : HasSignFor J i closes u σ) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u := by
  obtain ⟨-, I, f, c, -, -, -, ⟨-, -, ξ, hξ, -⟩, -⟩ := h
  exact fun p => (contMDiff_field_iff.1 hξ p).1

/-- The isomorphisms `A` of the tangent spaces along the curves `u'` and `u` carry the smooth fields
and forms, the linearised equation, and the threefold with its frames, from `u'` to `u`. -/
structure IsCurveEquiv (J' : ∀ x : X', TangentSpace 𝓘(ℝ, E') x →L[ℝ] TangentSpace 𝓘(ℝ, E') x)
    (i' : M' → X') (closes' : C(Circle, OrientedFrameBundle o') → Prop) (u' : S → X')
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (i : M → X)
    (closes : C(Circle, OrientedFrameBundle o) → Prop) (u : S → X) (A : S → E' ≃L[ℝ] E) : Prop where
  isSmoothAlong_iff (w : S → E') : IsSmoothAlong u (fun p => A p (w p)) ↔ IsSmoothAlong u' w
  contMDiff_iff (f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E') :
    ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun v : TangentBundle (𝓡∂ 2) S =>
      (⟨u v.1, A v.1 (f v.1 v.2)⟩ : TangentBundle 𝓘(ℝ, E) X)) ↔
    ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E').tangent ∞ (fun v : TangentBundle (𝓡∂ 2) S =>
      (⟨u' v.1, f v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E') X'))
  curveDeriv_eq (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (E := E) u p v = A p (curveDeriv u' p v)
  structure_eq (p : S) (e : E') : structureAt J (u p) (A p e) = A p (structureAt J' (u' p) e)
  linearisedEquation_eq (w : S → E') (hw : IsSmoothAlong u' w) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) :
    linearisedEquation J u (fun q => A q (w q)) p v = A p (linearisedEquation J' u' w p v)
  threefold_iff (p : S) (e : E') : (∃ m, i m = u p ∧ ∃ v, A p e = threefoldDeriv i m v) ↔
    ∃ m, i' m = u' p ∧ ∃ v, e = threefoldDeriv i' m v
  exists_frame (f' : C((𝓡∂ 2).boundary S, OrientedFrameBundle o')) (h : ∀ p, i' (f' p).1.1 = u' p) :
    ∃ f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o), (∀ p, i (f p).1.1 = u p) ∧
      (∀ p k, frameVector i (f p) k = A p (frameVector i' (f' p) k)) ∧
      ∀ γ : C(Circle, (𝓡∂ 2).boundary S), closes' (f'.comp γ) → closes (f.comp γ)
  exists_frame_symm (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)) (h : ∀ p, i (f p).1.1 = u p) :
    ∃ f' : C((𝓡∂ 2).boundary S, OrientedFrameBundle o'), (∀ p, i' (f' p).1.1 = u' p) ∧
      (∀ p k, frameVector i (f p) k = A p (frameVector i' (f' p) k)) ∧
      ∀ γ : C(Circle, (𝓡∂ 2).boundary S), closes (f.comp γ) → closes' (f'.comp γ)

namespace IsCurveEquiv

variable {J' : ∀ x : X', TangentSpace 𝓘(ℝ, E') x →L[ℝ] TangentSpace 𝓘(ℝ, E') x} {i' : M' → X'}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {u' : S → X'}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {u : S → X} {A : S → E' ≃L[ℝ] E}
  (h : IsCurveEquiv J' i' closes' u' J i closes u A)

include h

theorem symm : IsCurveEquiv J i closes u J' i' closes' u' fun p => (A p).symm where
  isSmoothAlong_iff w := by simpa using (h.isSmoothAlong_iff fun p => (A p).symm (w p)).symm
  contMDiff_iff f := (h.contMDiff_iff fun p => ((A p).symm : E →L[ℝ] E').comp (f p)).symm.trans
    (Iff.of_eq (congrArg _ (funext fun v => congrArg (Bundle.TotalSpace.mk (u v.1))
      ((A v.1).apply_symm_apply _))))
  curveDeriv_eq p v := by simp [h.curveDeriv_eq]
  structure_eq p e := by simpa using (congrArg (A p).symm (h.structure_eq p ((A p).symm e))).symm
  linearisedEquation_eq w hw p v := by
    have h1 := h.linearisedEquation_eq (fun q => (A q).symm (w q))
      ((h.isSmoothAlong_iff _).1 (by simpa using hw)) p v
    simpa using (congrArg (A p).symm h1).symm
  threefold_iff p e := by simpa using (h.threefold_iff p ((A p).symm e)).symm
  exists_frame f hf := by
    obtain ⟨f', h1, h2, h3⟩ := h.exists_frame_symm f hf
    exact ⟨f', h1, fun p k => by simp [h2], h3⟩
  exists_frame_symm f' hf' := by
    obtain ⟨f, h1, h2, h3⟩ := h.exists_frame f' hf'
    exact ⟨f, h1, fun p k => by simp [h2], h3⟩

omit h in
/-- A field of linear maps along `u'`, carried to `u`. -/
private def rot (A : S → E' ≃L[ℝ] E) (I : S → E' →L[ℝ] E') (p : S) : E →L[ℝ] E :=
  (A p : E' →L[ℝ] E).comp ((I p).comp ((A p).symm : E →L[ℝ] E'))

omit h [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] in
private theorem rot_apply (A : S → E' ≃L[ℝ] E) (I : S → E' →L[ℝ] E') (p : S) (e : E') :
    rot A I p (A p e) = A p (I p e) := by
  simp [rot]

private theorem isNormalRotation {I : S → E' →L[ℝ] E'} (hI : IsNormalRotation J' u' I) :
    IsNormalRotation J u (rot A I) := by
  refine ⟨fun w hw => ?_, fun p e => ?_⟩
  · exact (h.isSmoothAlong_iff fun p => I p ((A p).symm (w p))).2
      (hI.1 _ (h.symm.isSmoothAlong_iff w |>.2 hw))
  · obtain ⟨e, rfl⟩ := (A p).surjective e
    obtain ⟨h1, h2, h3⟩ := hI.2 p e
    simp only [rot_apply, h.structure_eq, h2, h3, map_neg, and_self, and_true]
    rw [EmbeddingLike.map_eq_zero_iff, h1]
    simp only [mem_range, h.curveDeriv_eq, (A p).injective.eq_iff]

private theorem normalOperator_eq {I : S → E' →L[ℝ] E'} (hI : IsNormalRotation J' u' I) (r : ℝ)
    {w : S → E'} (hw : IsSmoothAlong u' w) (p : S) : normalOperator J u (rot A I) r
      (fun p => A p (w p)) p = (A p : E' →L[ℝ] E).comp (normalOperator J' u' I r w p) := by
  ext v
  simp only [normalOperator, rot_apply, h.linearisedEquation_eq w hw,
    h.linearisedEquation_eq _ (hI.1 w hw), neg_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ← map_smul, ← map_add, ← map_neg, ContinuousLinearEquiv.coe_coe]

private theorem mem_normalSections_iff {I : S → E' →L[ℝ] E'} {w : S → E'} :
    (fun p => A p (w p)) ∈ normalSections u i (rot A I) ↔ w ∈ normalSections u' i' I := by
  refine and_congr (h.isSmoothAlong_iff w) (and_congr ?_ ?_)
  · simp only [rot_apply, ← map_neg, (A _).injective.eq_iff]
  · refine forall₂_congr fun p _ => ⟨?_, ?_⟩
    · rintro ⟨m, hm, v, hv⟩
      obtain ⟨m', hm', v', hv'⟩ := (h.threefold_iff p ((A p).symm (threefoldDeriv i m v))).1
        ⟨m, hm, v, (A p).apply_symm_apply _⟩
      refine ⟨m', hm', v', (A p).injective (hv.trans ?_)⟩
      rw [← hv', map_neg, ← rot_apply, ← rot_apply, (A p).apply_symm_apply]
    · rintro ⟨m', hm', v', hv'⟩
      obtain ⟨m, hm, v, hv⟩ := (h.threefold_iff p (threefoldDeriv i' m' v')).2 ⟨m', hm', v', rfl⟩
      refine ⟨m, hm, v, (congrArg (A p) hv').trans ?_⟩
      rw [map_neg, ← hv, rot_apply, rot_apply]

private theorem mem_normalForms_iff {I : S → E' →L[ℝ] E'}
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E'} :
    (fun p => (A p : E' →L[ℝ] E).comp (f p)) ∈ normalForms J u (rot A I) ↔
      f ∈ normalForms J' u' I := by
  refine and_congr (h.contMDiff_iff f) (and_congr ?_ ?_)
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, rot_apply,
      h.structure_eq, ← map_neg, (A _).injective.eq_iff]
  · refine Filter.eventually_congr (.of_forall fun p => ?_)
    simp [ContinuousLinearMap.ext_iff]

/-- The normal fields and the right-hand sides of corresponding curves. -/
private def borderEquiv (I : S → E' →L[ℝ] E') :
    BorderEquiv (normalSections u' i' I) (normalForms J' u' I) (pointForms S E')
      (normalSections u i (rot A I)) (normalForms J u (rot A I)) (pointForms S E) :=
  fieldEquiv A (fun _ => h.mem_normalSections_iff) fun _ => h.mem_normalForms_iff

/-- Corresponding curves have the same sign. -/
private theorem hasSignFor {σ : ℤˣ} (hs : HasSignFor J' i' closes' u' σ) :
    HasSignFor J i closes u σ := by
  have hs' := hs.contMDiff
  obtain ⟨hu, I, f', c, hI, hf, hf', hA, hc, ht⟩ := hs
  obtain ⟨T0, hT⟩ := exists_normalForms_eq (J := J') (I := I) hs'
  obtain ⟨f, h1, h2, h3⟩ := h.exists_frame f' fun p => (hf p).1
  have hD (r : ℝ) (w) (hw : w ∈ normalSections u' i' I) :
      normalOperator J u (rot A I) r ((h.borderEquiv I).unknown w) =
        (h.borderEquiv I).rhs (normalOperator J' u' I r w) :=
    funext fun p => h.normalOperator_eq hI r hw.1 p
  refine ⟨fun p v => ?_, rot A I, f, (h.borderEquiv I).push c, h.isNormalRotation hI,
    fun p => ⟨h1 p, ?_⟩, fun γ => h3 γ (hf' γ), ?_, ?_, ?_⟩
  · rw [h.curveDeriv_eq, hu, h.curveDeriv_eq, h.structure_eq]
  · obtain ⟨r, hr, h4⟩ := (hf p).2
    exact ⟨r, hr, by rw [h2, h4, h.curveDeriv_eq]⟩
  · obtain ⟨h4, h5, ξ, hξ, h6, h7⟩ := hA
    refine ⟨fun p hp v => ?_, fun p => ?_, fun p => A p (ξ p), (h.isSmoothAlong_iff ξ).2 hξ,
      fun p => ⟨by simpa using (h6 p).1, ?_⟩, fun p => ?_⟩
    · obtain ⟨v, rfl⟩ := (A p).surjective v
      rw [h.structure_eq, rot_apply, rot_apply, rot_apply, h4 p hp, map_neg]
    · rw [h2, h2, rot_apply, rot_apply, rot_apply, h5, map_neg]
    · rw [rot_apply, (h6 p).2, h.structure_eq]
    · refine (congrArg (A p) (h7 p)).trans ?_
      rw [h2, h2, h.structure_eq, ← map_sub, rot_apply, rot_apply, map_neg]
  · exact (h.borderEquiv I).isComplexFraming_push (hD 1)
      (fun w => funext fun p => rot_apply A I p _)
      (fun f => funext fun p => ContinuousLinearMap.ext fun v => rot_apply A I p _) hc
  · have h4 := (h.borderEquiv I).transportSign_push_on (by
      rw [← hT]
      exact fun w hw w' hw' => sub_mem hw hw') (by rw [← hT]; exact T0.zero_mem) hD ht
    rwa [show (h.borderEquiv I).push ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ = _ from
      push_noBorder _] at h4

/-- **Corresponding curves** have the same sign. -/
theorem hasSignFor_iff {σ : ℤˣ} : HasSignFor J i closes u σ ↔ HasSignFor J' i' closes' u' σ :=
  ⟨h.symm.hasSignFor, h.hasSignFor⟩

end IsCurveEquiv

end BareCurves
