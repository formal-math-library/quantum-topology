/-
Tangent data from trivialisations of the complexified tangent bundle.
-/
import Canon.Lemmas.Manifold.Pontryagin.DataTransfer
import Canon.Lemmas.FurtherNotions.P1Number.ComplexFrame

/-!
# Tangent data of complex trivialisations

A smooth map `Θ` of the tangent bundle into a space with a complex structure `j`, whose
complex-linear extension is bijective on each fibre, trivialises the complexified tangent bundle.
The map `Θ` and the real part of the inverse of the extension are tangent data of complex type, and
their Pontryagin form is zero.

## Main definitions

* `Manifold.complexExtension`: the complex-linear extension of a real-linear map.
* `Manifold.TangentData.ofComplex`: the data of a trivialisation.

## Main results

* `Manifold.TangentData.isComplexAt_ofComplex`: they are of complex type.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The complex-linear extension `(u, v) ↦ T u + j (T v)` of a real-linear map into a space with a
complex structure `j`. -/
def complexExtension (j : F →L[ℝ] F) (T : E →L[ℝ] F) : E × E →L[ℝ] F :=
  T.coprod (j.comp T)

/-- The real part of the inverse of the complex-linear extension is smooth near every point where
the extension is invertible. -/
theorem isSmoothFrameAt_fst_inverse [CompleteSpace E] {j : F →L[ℝ] F} {Θ : M → E →L[ℝ] F} {x : M}
    (hΘ : IsSmoothCoframeAt I Θ x) (hi : ∀ᶠ y in 𝓝 x, (complexExtension j (Θ y)).IsInvertible) :
    IsSmoothFrameAt I (fun y => (ContinuousLinearMap.fst ℝ E E).comp
      (complexExtension j (Θ y)).inverse) x := by
  have hs : ContMDiffAt I 𝓘(ℝ, E × E →L[ℝ] F) ∞ (fun y => complexExtension j
      ((Θ y).comp (tangentCoordChange I x y y))) x := by
    have h := hΘ
    unfold IsSmoothCoframeAt at h
    have h1 := (h.clm_comp (contMDiffAt_const (c := ContinuousLinearMap.fst ℝ E E))).add
      ((contMDiffAt_const (c := j)).clm_comp
        (h.clm_comp (contMDiffAt_const (c := ContinuousLinearMap.snd ℝ E E))))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    ext v <;> simp [complexExtension]
  have key : ∀ᶠ y in 𝓝 x, (complexExtension j
        ((Θ y).comp (tangentCoordChange I x y y))).IsInvertible ∧
      (ContinuousLinearMap.fst ℝ E E).comp (complexExtension j
          ((Θ y).comp (tangentCoordChange I x y y))).inverse =
        (tangentCoordChange I y x y).comp
          ((ContinuousLinearMap.fst ℝ E E).comp (complexExtension j (Θ y)).inverse) := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x, hi] with y hy hiy
    obtain ⟨B, hB, hB'⟩ := exists_coordChange_equiv (I := I) hy
    obtain ⟨e, he⟩ := hiy
    have h1 : complexExtension j ((Θ y).comp (tangentCoordChange I x y y)) =
        (((B.prodCongr B).trans e : (E × E) ≃L[ℝ] F) : E × E →L[ℝ] F) := by
      refine ContinuousLinearMap.ext fun w => ?_
      show _ = e (B w.1, B w.2)
      rw [← ContinuousLinearEquiv.coe_coe e, he, ← hB]
      rfl
    rw [h1, ← he, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv, ← hB']
    exact ⟨⟨_, rfl⟩, rfl⟩
  obtain ⟨e, he⟩ := key.self_of_nhds.1
  have hinv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (complexExtension j
      ((Θ x).comp (tangentCoordChange I x x x))) := by
    rw [← he]
    exact contDiffAt_map_inverse e
  refine ((contMDiffAt_const (c := ContinuousLinearMap.fst ℝ E E)).clm_comp
    (hinv.comp_contMDiffAt (f := fun y => complexExtension j
      ((Θ y).comp (tangentCoordChange I x y y))) hs)).congr_of_eventuallyEq ?_
  filter_upwards [key] with y hy
  exact hy.2.symm

/-- **The tangent data of a trivialisation of the complexified tangent bundle**: the injection is
the trivialisation on the real vectors, its left inverse the real part of the inverse. -/
def TangentData.ofComplex [CompleteSpace E] {j : F →L[ℝ] F} {Θ : M → E →L[ℝ] F}
    (hΘ : ∀ x, IsSmoothCoframeAt I Θ x) (hi : ∀ x, (complexExtension j (Θ x)).IsInvertible) :
    TangentData I M F where
  incl := Θ
  proj x := (ContinuousLinearMap.fst ℝ E E).comp (complexExtension j (Θ x)).inverse
  proj_incl x v := by
    have h : complexExtension j (Θ x) (v, 0) = Θ x v := by simp [complexExtension]
    show ((complexExtension j (Θ x)).inverse (Θ x v)).1 = v
    rw [← h, (hi x).inverse_apply_self]
  smooth_incl := hΘ
  smooth_proj x := isSmoothFrameAt_fst_inverse (hΘ x) (.of_forall hi)

/-- The data of a complex trivialisation are of complex type. -/
theorem TangentData.isComplexAt_ofComplex [CompleteSpace E] {j : F →L[ℝ] F} (hj : j * j = -1)
    {Θ : M → E →L[ℝ] F} (hΘ : ∀ x, IsSmoothCoframeAt I Θ x)
    (hi : ∀ x, (complexExtension j (Θ x)).IsInvertible) (x : M) :
    FurtherNotions.P1.IsComplexAt (TangentData.ofComplex hΘ hi) j x := by
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨⟨u, v⟩, rfl⟩ := (hi x).bijective.2 w
  have hjj : ∀ w, j (j w) = -w := fun w => DFunLike.congr_fun hj w
  have hp : ∀ u v, (TangentData.ofComplex hΘ hi).projector x (complexExtension j (Θ x) (u, v)) =
      Θ x u := fun u v => by
    show Θ x ((complexExtension j (Θ x)).inverse (complexExtension j (Θ x) (u, v))).1 = _
    rw [(hi x).inverse_apply_self]
  have h2 : j (complexExtension j (Θ x) (u, v)) = complexExtension j (Θ x) (-v, u) := by
    simp [complexExtension, hjj, add_comm]
  show (TangentData.ofComplex hΘ hi).projector x (complexExtension j (Θ x) (u, v)) -
    j ((TangentData.ofComplex hΘ hi).projector x (j (complexExtension j (Θ x) (u, v)))) = _
  rw [h2, hp, hp]
  simp [complexExtension]

/-- The data of two complex trivialisations agree after the pull-back along a local diffeomorphism
which carries one to the other. -/
theorem TangentData.agreeAt_comap_ofComplex [CompleteSpace E] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] {j : F →L[ℝ] F} {Θ : M → E →L[ℝ] F} {Θ' : N → E' →L[ℝ] F}
    {hΘ : ∀ x, IsSmoothCoframeAt I Θ x} {hi : ∀ x, (complexExtension j (Θ x)).IsInvertible}
    {hΘ' : ∀ x, IsSmoothCoframeAt J Θ' x} {hi' : ∀ x, (complexExtension j (Θ' x)).IsInvertible}
    {h : N → M} (hh : IsLocalDiffeomorph J I ∞ h) {x : N}
    (hx : ∀ v, Θ (h x) ((show E' →L[ℝ] E from mfderiv J I h x) v) = Θ' x v) :
    ((TangentData.ofComplex hΘ hi).comap hh).AgreeAt (TangentData.ofComplex hΘ' hi') x := by
  refine ⟨ContinuousLinearMap.ext hx, ContinuousLinearMap.ext fun w => ?_⟩
  obtain ⟨⟨u, v⟩, rfl⟩ := (hi' x).bijective.2 w
  have h1 : complexExtension j (Θ' x) (u, v) = complexExtension j (Θ (h x))
      ((show E' →L[ℝ] E from mfderiv J I h x) u, (show E' →L[ℝ] E from mfderiv J I h x) v) := by
    simp only [complexExtension, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
      hx]
  have h2 : (TangentData.ofComplex hΘ' hi').proj x (complexExtension j (Θ' x) (u, v)) = u :=
    congrArg Prod.fst ((hi' x).inverse_apply_self (u, v))
  have h3 : (TangentData.ofComplex hΘ hi).proj (h x) (complexExtension j (Θ' x) (u, v)) =
      (show E' →L[ℝ] E from mfderiv J I h x) u := by
    rw [h1]
    exact congrArg Prod.fst ((hi (h x)).inverse_apply_self _)
  rw [h2]
  exact (congrArg (show E' →L[ℝ] E from mfderiv J I h x).inverse h3).trans
    ((isInvertible_mfderiv (hh x)).inverse_apply_self u)

end Manifold

end
