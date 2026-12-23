/-
A surgery gluing along positive tubes is a surgery map of the 3-sphere.
-/
import Canon.Bridge.Proofs.Knot.SphereCarrier
import Canon.Bridge.Proofs.Surgery.Gluing
import Canon.Lemmas.Braid.ClosedBraidTube
import Canon.Lemmas.Braid.ClosedBraidTube.Core
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.PositiveTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique

/-!
# Surgery gluings as surgery maps

A gluing along tubes that respect the orientation of space turns into the data of a surgery map:
the new solid tori, read with their cores run backwards at the speed `1 / 2π`, preserve
orientation, and exchange the two angles of the punctured tubes.

## Main results

* `Canon.SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon.SpatialFramedLink

open SolidTorus (coverManifoldOrientation coverBasis coverOrientation)

private theorem coverOrientation_eq : coverOrientation = Manifold3.stdOrientationRealComplex := by
  rw [Manifold3.stdOrientationRealComplex_eq, coverOrientation]
  congr 2
  apply Module.Basis.eq_of_apply_eq
  intro i
  fin_cases i
  · simp [coverBasis, Manifold3.realComplexBasis_zero, Complex.ext_iff]
  · simp [coverBasis, Manifold3.realComplexBasis_one, Complex.ext_iff]
  · simp [coverBasis, Manifold3.realComplexBasis_two, Complex.ext_iff]

/-- Preserving the orientation of the cover of the solid torus, read for either kind of
orientation. -/
theorem preservesAt_cover_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (o' : _root_.Manifold.Orientation (𝓡 3) N) (f : ℝ × ℂ → N) (p : ℝ × ℂ) :
    (_root_.Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o' f p ↔
      PreservesOrientationAt coverManifoldOrientation o'.toOther f p := by
  rw [_root_.Manifold.Orientation.preservesAt_iff_other, coverManifoldOrientation,
    coverOrientation_eq]
  exact Iff.rfl

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {ψ : SphereThree → M} {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- The core run backwards at the speed `1 / 2π`. -/
private def backwards : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.smulLeft
    (Units.mk0 (-(2 * π)⁻¹) (neg_ne_zero.2 (by positivity)))).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℂ)

private theorem backwards_apply (p : ℝ × ℂ) : backwards p = (-(2 * π)⁻¹ * p.1, p.2) := rfl

private theorem det_backwards_neg :
    LinearMap.det (backwards : ℝ × ℂ →L[ℝ] ℝ × ℂ).toLinearMap < 0 := by
  rw [← LinearMap.det_toMatrix coverBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, coverBasis, backwards_apply, Real.pi_pos]

/-- **A surgery gluing along tubes that respect the orientation of space is a surgery map** for
the tube of period `2π` in the 3-sphere with the coefficients `0 / 1`. -/
theorem isSurgeryMap_of_isSurgeryGluing (g : F.toLink.IsSurgeryGluing o.toOther τ ψ σ)
    (hpos : ∀ i p,
      PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ i) p) :
    Manifold3.IsSurgeryMap (_root_.Manifold.sphereOrientation 3)
      (Knot.Tube.ofPeriodOne g.tubes (Equiv.refl _)).toSphere 0 1 o ψ := by
  set L := (Knot.Link.ofPeriodOne F.toLink (Equiv.refl _)).toSphere with hL
  set T := (Knot.Tube.ofPeriodOne g.tubes (Equiv.refl _)).toSphere with hT
  have himg : F.toLink.sphereImage = L.carrier :=
    Knot.sphereImage_eq_carrier_ofPeriodOne F.toLink (Equiv.refl _)
  have hmem : ∀ q, q ∈ L.complement ↔ q ∉ F.toLink.sphereImage := fun q => by
    rw [himg]
    rfl
  have hat : ∀ q ∈ L.complement, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ q := fun q hq =>
    g.exterior_localDiffeomorph q ((hmem q).1 hq)
  have hpres : ∀ q ∈ L.complement,
      (_root_.Manifold.sphereOrientation 3).PreservesAt o ψ q := fun q hq => by
    have h := g.preservesAt_exterior ((hmem q).1 hq)
    rwa [_root_.Manifold.Orientation.ofOther_toOther] at h
  have hsolid := fun i => g.isSurgeryExchange.target_tubes.isLocalDiffeomorph i
  let h : Fin F.numComponents → ℝ × ℂ → M := fun i p => σ i (backwards p)
  have hstereo : ∀ x, toSphereThree x = Knot.stereoInv x := fun x => by
    rw [Knot.toSphereThree_eq_stereoInv]
  refine ⟨inferInstance, (Knot.Tube.preservesOrientation_iff_forall_exists _ _).2 fun i => ?_,
    h, fun _ => -1, 0, ?_, ?_, ⟨(_root_.Manifold.sphereOrientation 3).restrictOpens L.complement,
      _root_.Manifold.Orientation.restrictOpens_preserves _ _, fun y => ?_⟩,
    fun i => ((hsolid i).contMDiff).comp backwards.toDiffeomorph.contMDiff, fun i p => ?_,
    ?_, fun i => by simp, fun i y t u θ hy => ?_, fun i j t t' w w' e => ?_, fun i t => ?_⟩
  · refine ((Knot.Tube.preservesOrientation_iff_forall_exists _ _).1
      (Knot.Tube.preservesOrientation_toSphere _ fun j => ⟨(0, 0), ?_⟩)) i
    rw [preservesAt_cover_iff, _root_.Manifold.Orientation.toOther_euclidean]
    let A : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
      (ContinuousLinearEquiv.smulLeft (Units.mk0 ((2 * π)⁻¹) (by positivity))).prodCongr
        (ContinuousLinearEquiv.refl ℝ ℂ)
    have hdA : 0 < LinearMap.det (A : ℝ × ℂ →L[ℝ] ℝ × ℂ).toLinearMap := by
      rw [← LinearMap.det_toMatrix coverBasis, Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, coverBasis, A, Real.pi_pos]
    have hA :
        PreservesOrientationAt coverManifoldOrientation coverManifoldOrientation A (0, 0) := by
      have hd : differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) A (0, 0) = (A : ℝ × ℂ →L[ℝ] ℝ × ℂ) :=
        mfderiv_eq_fderiv.trans A.fderiv
      show PreservesOrientation _ coverOrientation coverOrientation
      rw [hd]
      exact (preservesOrientation_self_iff_det_pos _ _).2 hdA
    exact (hpos j (A (0, 0))).comp hA
      ((g.tubes.smooth j).differentiable (by simp) _).mdifferentiableAt
      A.differentiableAt.mdifferentiableAt
  · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact continuous_iff_continuousAt.2 fun y =>
        (hat y y.2).contMDiffAt.continuousAt.comp continuous_subtype_val.continuousAt
    · exact fun a b e => Subtype.ext (g.exterior_injective ((hmem _).1 a.2) ((hmem _).1 b.2) e)
    · refine isOpenMap_iff_nhds_le.2 fun y => ?_
      rw [show (fun y : L.complement => ψ y) = ψ ∘ Subtype.val from rfl, ← Filter.map_map,
        map_nhds_subtype_val, L.complement.isOpen.nhdsWithin_eq y.2]
      obtain ⟨Φ, hy, hΦ⟩ := hat y y.2
      rw [Filter.map_congr (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hy))]
      exact ((Φ.toOpenPartialHomeomorph.map_nhds_eq hy).trans
        (congrArg nhds (hΦ hy).symm)).ge
  · exact fun y => (contMDiffAt_subtype_iff (U := L.complement)).2 (hat y y.2).contMDiffAt
  · exact (hpres y y.2).comp (_root_.Manifold.Orientation.restrictOpens_preserves _ _ y)
      ((hat y y.2).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  · rw [preservesAt_cover_iff]
    have h1 := preservesOrientationAt_neg_neg_iff.2
      (g.isSurgeryExchange.negative_of_positive (fun q ↦
        (preservesOrientationAt_toSphereThree _).comp (hpos i q)
          (contMDiff_toSphereThree.mdifferentiableAt (by simp))
          ((g.tubes.smooth i).differentiable (by simp) q).mdifferentiableAt) (backwards p))
    rw [neg_neg] at h1
    exact h1.comp (preservesOrientationAt_neg_cover det_backwards_neg _)
      ((hsolid i _).mdifferentiableAt (by simp)) backwards.differentiableAt.mdifferentiableAt
  · refine eq_univ_of_forall fun x => ?_
    rcases g.cover x with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
    · exact Or.inl ⟨⟨q, (hmem q).2 hq⟩, rfl⟩
    · refine Or.inr (mem_iUnion.2 ⟨i, (-(2 * π) * t, 0), ?_⟩)
      show σ i (-(2 * π)⁻¹ * (-(2 * π) * t), 0) = _
      rw [← mul_assoc, neg_mul_neg, inv_mul_cancel₀ (by positivity), one_mul]
  · have hexp : ∀ a : ℝ, Complex.exp ((u : ℂ) + (a : ℂ) * Complex.I) =
        (Real.exp u : ℂ) * unitPoint ((2 * π)⁻¹ * a) := fun a => by
      rw [Complex.exp_add, unitPoint, Circle.coe_exp, Complex.ofReal_exp,
        mul_inv_cancel_left₀ (by positivity)]
    simp only [Pi.zero_apply, Pi.one_apply, Int.cast_zero, Int.cast_one, zero_mul, zero_add,
      one_mul, add_zero, Int.cast_neg, neg_mul, hexp] at hy ⊢
    refine Eq.trans ?_ (g.gluing i (-(2 * π)⁻¹ * t) ((2 * π)⁻¹ * θ) _ (Real.exp_pos u)).symm
    rw [hy, hstereo]
    show ψ (Knot.stereoInv (τ i ((2 * π)⁻¹ * θ, _))) = _
    rw [show -(2 * π)⁻¹ * t = (2 * π)⁻¹ * -t by ring]
  · obtain ⟨hij, hw, k, hk⟩ := g.isSurgeryExchange.target_tubes.eq_imp i j _ _ e
    refine ⟨hij, hw, k, ?_⟩
    simp only [backwards_apply] at hk
    field_simp at hk
    linarith
  · rintro ⟨y, hy⟩
    exact g.core_notMem i _ ⟨y, (hmem _).1 y.2, hy⟩

end Canon.SpatialFramedLink

end
