/-
The normal bundle of a holomorphic curve with boundary.
-/
import Canon.Lemmas.BareCurves.Linear.BoundaryMap
import Canon.Lemmas.BareCurves.Linear.Leibniz

/-!
# The normal bundle of a curve with boundary

The planes of a rotation of the normal planes of a holomorphic curve are a complex vector bundle
along the curve, with the normal directions of the threefold as its real form, and the operators
that define the sign of the curve are Cauchy-Riemann operators of this bundle.

## Main results

* `BareCurves.isSubbundle_normal`: the normal bundle and its operators.
* `BareCurves.exists_normalPotential`: their terms of order zero.
-/

open SkeinCount Manifold.BoundaryStatement
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {I : S → E →L[ℝ] E}

/-- The normal parts of the tangent vectors of the threefold are totally real. -/
private theorem isTotallyReal_normal [IsManifold (𝓡∂ 2) ∞ S] (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) {m : M} (hm : i m = u p)
    {v w : EuclideanSpace ℝ (Fin 3)} (h : I p (I p (threefoldDeriv i m v)) =
      structureAt J (u p) (I p (I p (threefoldDeriv i m w)))) : I p (threefoldDeriv i m v) = 0 := by
  obtain ⟨b, -, hb⟩ := hu.exists_boundaryMap
  obtain rfl : b ⟨p, hp⟩ = m :=
    hu.isSmoothEmbedding.isEmbedding.injective ((hb ⟨p, hp⟩).1.trans hm.symm)
  obtain ⟨-, hI⟩ := hI
  set d := threefoldDeriv (E := E) i (b ⟨p, hp⟩)
  have h1 : I p (I p (d v - structureAt J (u p) (d w))) = 0 := by
    rw [map_sub, map_sub, (hI p _).2.2, (hI p _).2.2, h, sub_self]
  have h2 : I p (d v - structureAt J (u p) (d w)) = 0 := by
    rw [← neg_eq_zero, ← (hI p _).2.1, h1, map_zero]
  obtain ⟨a, ha⟩ := (hI p _).1.1 h2
  -- the direction of the boundary
  obtain ⟨t, ht⟩ : ∃ t, d t = curveDeriv u p (EuclideanSpace.single 1 1) := by
    refine ⟨_, ((hb ⟨p, hp⟩).2 (EuclideanSpace.single 0 1)).trans (congrArg _ ?_)⟩
    ext k
    fin_cases k <;> simp [insertZero]
  have h3 : a = a 1 • EuclideanSpace.single 1 1 + a 0 • turn (EuclideanSpace.single 1 1) := by
    ext k
    fin_cases k <;> simp [turn]
  have h4 := hu.isTotallyReal (b ⟨p, hp⟩) (v - a 1 • t) (w + a 0 • t) (by
    rw [h3, map_add, map_smul, map_smul, hu.isHolomorphic, ← ht] at ha
    rw [(hb _).1]
    simp only [map_sub, map_add, map_smul]
    linear_combination (norm := module) -ha)
  refine (hI p _).1.2 ⟨a 1 • EuclideanSpace.single 1 1, ?_⟩
  rw [map_smul, ← ht, ← map_smul, ← sub_eq_zero.1 h4]

/-- The normal operators differ by multiples of one term of order zero, which is given by the
commutator of the linearised equation and the rotation. -/
theorem exists_normalPotential [BorderedRiemannSurface S] [FiniteDimensional ℝ E]
    (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) :
    ∃ A ∈ bundlePotentials J u (fun p => -(I p).comp (I p)),
      (∀ w, IsSmoothAlong u w → ∀ p, A p (w p) = (-(1 / 2) : ℝ) • (I p).comp
        (linearisedEquation J u (fun q => I q (w q)) p - (I p).comp (linearisedEquation J u w p))) ∧
      ∀ r : ℝ, ∀ w ∈ normalSections u i I, normalOperator J u I r w =
        bundleOperator J u (fun p => -(I p).comp (I p)) (fun p => r • A p) w := by
  have hIJ (p : S) (e : E) : I p (structureAt J (u p) e) = structureAt J (u p) (I p e) :=
    (hI.2 p e).2.2
  obtain ⟨B, hB, hB'⟩ := exists_linearisedEquation_apply hu.isAlmostComplexStructure
    hu.isHolomorphic hu.contMDiff hI.1 hIJ
  refine ⟨fun p => (ContinuousLinearMap.compL ℝ _ E E (-(1 / 2 : ℝ) • I p)).comp (B p),
    fun w hw => ⟨?_, fun p v => ⟨?_, ?_⟩⟩, fun w hw p => ?_, fun r w hw => funext fun p =>
      ContinuousLinearMap.ext fun v => ?_⟩
  · exact contMDiff_field_smul (-(1 / 2))
      (contMDiff_field_apply hu.contMDiff hI.1 (Bundle.contMDiff_proj _) (hB w hw).1)
  · simp [(hI.2 p _).2.1]
  · simp [((hB w hw).2 p v).2, hIJ]
  · rw [hB' w hw, add_sub_cancel_left]
    rfl
  · simp only [normalOperator, bundleOperator, add_apply, smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, map_add, map_smul, hB' w hw.1,
      ContinuousLinearMap.compL_apply]
    module

/-- **The normal bundle.** The normal planes of a rotation are a subbundle, and the normal operators
are operators of this bundle. -/
theorem isSubbundle_normal [BorderedRiemannSurface S] [FiniteDimensional ℝ E]
    (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) :
    IsSubbundle J i u (fun p => -(I p).comp (I p)) ∧
      normalSections u i I = bundleSections i u (fun p => -(I p).comp (I p)) ∧
      ∃ A ∈ bundlePotentials J u (fun p => -(I p).comp (I p)), ∀ r : ℝ, ∀ w ∈ normalSections u i I,
        normalOperator J u I r w =
          bundleOperator J u (fun p => -(I p).comp (I p)) (fun p => r • A p) w := by
  have hI3 (p : S) (e : E) : I p (I p (I p e)) = -I p e := (hI.2 p e).2.1
  have hIJ (p : S) (e : E) : I p (structureAt J (u p) e) = structureAt J (u p) (I p e) :=
    (hI.2 p e).2.2
  refine ⟨⟨fun w hw => ?_, fun p e => ?_, fun p e => ?_, fun p hp m hm v w h => ?_⟩, ?_, ?_⟩
  · simpa [IsSmoothAlong] using contMDiff_field_smul (-1) (hI.1 _ (hI.1 w hw))
  · simp [hI3]
  · simp [hIJ]
  · simp only [neg_apply, ContinuousLinearMap.comp_apply, map_neg, neg_inj] at h
    simp [isTotallyReal_normal hu hI hp hm h]
  · ext w
    simp [normalSections, bundleSections, neg_eq_iff_eq_neg]
  obtain ⟨A, hA, -, hA'⟩ := exists_normalPotential hu hI
  exact ⟨A, hA, hA'⟩

end BareCurves

end
