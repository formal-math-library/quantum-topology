/-
Normal rotations that are adapted to frames of the threefold along the boundary.
-/
import Canon.Lemmas.BareCurves.Linear.NormalPlanes

/-!
# Adapted rotations

Let `f = (τ, ξ, ν)` be frames of the threefold along the boundary of a compact holomorphic curve
that begin with the direction of the boundary.  The normal part of `ξ - J ν` extends to a field
without zeros.  A field of complex lines complements it in the normal planes and contains `ξ + J ν`
at the boundary.  The rotation is `J` on the first line and `-J` on the second one.

## Main results

* `BareCurves.IsNormalProjection.exists_rotation`: rotations of given normal planes, for fields on a
  closed set that contains the boundary.
* `BareCurves.IsBorderedCurve.exists_adaptedRotation`: the rotation.
* `BareCurves.exists_isAdapted`: frames that close up in a spin structure, with their rotation.
-/

open Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}

/-- **Rotations of given normal planes.**  On a closed set that contains the boundary the normal
part of a field `x` is turned to that of `y`, and the normal part of `x - J y` extends to a field
without zeros on which the rotation is `J`.  On components that do not meet the set the rotation is
the normal part of `J`. -/
theorem IsNormalProjection.exists_rotation {N : S → E →L[ℝ] E} (hN : IsNormalProjection J u N)
    (hu : IsBorderedCurve J i u) {B : Set S} (hB : IsClosed B) (hBS : (𝓡∂ 2).boundary S ⊆ B)
    {x y : S → E} (hx : IsSmoothAlong u x) (hy : IsSmoothAlong u y)
    (hxy : ∀ p ∈ B, ∀ a b c d : ℝ, a • x p + b • y p + structureAt J (u p) (c • x p + d • y p) ∈
      range (curveDeriv (E := E) u p) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) :
    ∃ (I : S → E →L[ℝ] E) (e : S → E), IsNormalRotation J u I ∧ (∀ p v, I p (I p v) = -N p v) ∧
      (∀ p, Disjoint (connectedComponent p) B → ∀ v, I p v = N p (structureAt J (u p) v)) ∧
      IsSmoothAlong u e ∧ (∀ p, e p ≠ 0 ∧ I p (e p) = structureAt J (u p) (e p)) ∧
      ∀ p ∈ B, I p (x p) = N p (y p) ∧ e p = N p (x p - structureAt J (u p) (y p)) := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨n, a, b, ha, hb, hab, hbJ, -⟩ := exists_isSummand hu (hN.isSubbundle hu)
  have haba : ∀ p v, a p (b p (a p v)) = a p v := fun p v => by rw [(hab p v).1, (hab p v).2.1]
  -- the fields are independent in the normal planes
  have hind : ∀ p ∈ B, ∀ α β : ℂ, α • a p (x p) + β • a p (y p) = 0 → α = 0 ∧ β = 0 := fun p hp =>
    LinearIndependent.pair_iff.1 ((hN.linearIndependent_iff (hab p)).2 (hxy p hp))
  -- a section without zeros
  let z : S → Fin n → ℂ := fun p => a p (x p) - Complex.I • a p (y p)
  let z' : S → Fin n → ℂ := fun p => a p (x p) + Complex.I • a p (y p)
  have haI : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => Complex.I • a p (y p) := by
    simpa only [(hab _ _).2.2] using ha _ (isSmoothAlong_structureAt hu hy)
  have hz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z := (ha _ hx).sub haI
  have hz' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z' := (ha _ hx).add haI
  obtain ⟨χ, hχs, hχ, -⟩ := hB.isOpen_compl.exists_contMDiff_support_eq (n := ⊤) (𝓡∂ 2)
  have hχ0 : ∀ p, χ p ≠ 0 ↔ p ∉ B := fun p => Set.ext_iff.1 hχs p
  have hL : ∀ c, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => a p (b p c) := fun c =>
    ha _ (hb _ (contMDiff_const (c := c)))
  obtain ⟨c, hc⟩ := (dense_setOf_forall_add_smul_ne_zero (I := 𝓡∂ 2)
    (L := fun p => (a p).comp (b p)) (fun c => (hL c).of_le (by simp)) (hz.of_le (by simp))
    (hχ.of_le (by simp))
    (fun p hp => (𝓡∂ 2).compl_boundary (M := S) ▸ fun h => (hχ0 p).1 hp (hBS h)) fun p _ => by
      have h1 : LinearMap.range (a p).toLinearMap ≤
          LinearMap.range ((a p).comp (b p)).toLinearMap := by
        rintro _ ⟨v, rfl⟩
        exact ⟨a p v, haba p v⟩
      have h2 : LinearMap.ker (a p).toLinearMap ≤
          LinearMap.range (curveDeriv (E := E) u p).toLinearMap := fun v hv =>
        (hN.eq_zero_iff p v).1 (by
          rw [← (hab p v).1, show a p v = 0 from hv, map_zero])
      have h3 := (a p).toLinearMap.finrank_range_add_finrank_ker
      have h4 := (Submodule.finrank_mono h2).trans (LinearMap.finrank_range_le _)
      have h5 := Submodule.finrank_mono h1
      rw [hu.finrank_eq] at h3
      rw [finrank_euclideanSpace_fin] at h4 ⊢
      omega).nonempty
  let e : S → Fin n → ℂ := fun p => z p + χ p • a p (b p c)
  have he : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ e := hz.add (hχ.smul (hL c))
  have hez : ∀ p ∈ B, e p = z p := fun p hp => by
    have h : χ p = 0 := by
      by_contra h
      exact (hχ0 p).1 h hp
    simp [e, h]
  have he0 : ∀ p, e p ≠ 0 := fun p => by
    by_cases hp : p ∈ B
    · rw [hez p hp]
      intro h
      have h1 := (hind p hp 1 (-Complex.I) (by
        rw [one_smul, neg_smul, ← sub_eq_add_neg]
        exact h)).1
      exact one_ne_zero h1
    · exact hc p ((hχ0 p).2 hp)
  have hae : ∀ p, a p (b p (e p)) = e p := fun p => by
    simp only [e, z, map_add, map_sub, map_smul, ← (hab _ _).2.2, haba]
  obtain ⟨μ, hμ, hμe, hμz⟩ := exists_form_apply_eq_one he hz' he0 hB fun p hp => by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    rw [hez p hp] at h
    obtain ⟨h1, h2⟩ := hind p hp (s + t) (Complex.I * (t - s)) (by
      rw [← h]
      simp only [z, z']
      module)
    have h3 := (mul_eq_zero.1 h2).resolve_left Complex.I_ne_zero
    have h4 : t = 0 := by linear_combination (h1 + h3) / 2
    exact ⟨by linear_combination h1 - h4, h4⟩
  -- the projection to the section
  let P : S → E →L[ℝ] E := fun p =>
    (b p).comp ((((μ p).smulRight (e p)).restrictScalars ℝ).comp (a p))
  have hP : ∀ p v, P p v = b p (μ p (a p v) • e p) := fun _ _ => rfl
  have hPs : ∀ v, IsSmoothAlong u v → IsSmoothAlong u fun p => P p (v p) := fun v hv => by
    have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => μ p (a p (v p)) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℂ)).contDiff.restrict_scalars ℝ).contMDiff.comp
        (hμ.prodMk_space (ha v hv))
    exact hb _ ((contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ)).contMDiff.comp (h1.prodMk_space he))
  have hcs : ∀ p (c : ℂ) v, a p (b p (c • v)) = c • a p (b p v) := fun p c v => by
    have h1 : ∀ c : ℂ, ∀ x : Fin n → ℂ, c • x = c.re • x + c.im • Complex.I • x := fun c x => by
      conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
      rfl
    rw [h1, map_add, map_add, map_smul, map_smul, map_smul, map_smul, (hbJ p v).2, (hab p _).2.2,
      ← h1]
  have hPP : ∀ p v, P p (P p v) = P p v := fun p v => by
    rw [hP, hP, hcs, hae, ContinuousLinearMap.map_smul (μ p), hμe, smul_eq_mul, mul_one]
  have hPN : ∀ p v, P p (N p v) = P p v ∧ N p (P p v) = P p v := fun p v =>
    ⟨by rw [hP, (hab p v).2.1, hP], (hbJ p _).1⟩
  have hPJ : ∀ p v, P p (structureAt J (u p) v) = structureAt J (u p) (P p v) := fun p v => by
    rw [hP, (hab p v).2.2, ContinuousLinearMap.map_smul (μ p), smul_assoc, (hbJ p _).2, hP]
  have hPe : ∀ p, P p (b p (e p)) = b p (e p) := fun p => by
    rw [hP, hae, hμe, one_smul]
  -- components that meet the set
  let U : Set S := {p | ¬ Disjoint (connectedComponent p) B}
  have hU : ∀ p₀, ∀ᶠ p in 𝓝 p₀, (p ∈ U ↔ p₀ ∈ U) := fun p₀ => by
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := p₀))] with p hp
    show ¬ Disjoint (connectedComponent p) _ ↔ _
    rw [← connectedComponent_eq hp]
    rfl
  let K : S → E →L[ℝ] E := fun p => if p ∈ U then 2 • P p - N p else N p
  have hK1 : ∀ p ∈ U, ∀ v, K p v = 2 • P p v - N p v := fun p hp v => by simp [K, hp]
  have hK0 : ∀ p ∉ U, ∀ v, K p v = N p v := fun p hp v => by simp [K, hp]
  have hKs : ∀ v, IsSmoothAlong u v → IsSmoothAlong u fun p => K p (v p) := fun v hv p₀ => by
    by_cases hp₀ : p₀ ∈ U
    · have h1 := contMDiff_field_add (contMDiff_field_smul 2 (hPs v hv))
        (contMDiff_field_smul (-1) (hN.isSmoothAlong v hv))
      refine (h1 p₀).congr_of_eventuallyEq ((hU p₀).mono fun p hp => ?_)
      refine congrArg (fun x : E => (⟨u p, x⟩ : TangentBundle 𝓘(ℝ, E) X)) ?_
      refine (hK1 p (hp.2 hp₀) (v p)).trans ?_
      module
    · refine (hN.isSmoothAlong v hv p₀).congr_of_eventuallyEq ((hU p₀).mono fun p hp => ?_)
      exact congrArg (fun x : E => (⟨u p, x⟩ : TangentBundle 𝓘(ℝ, E) X))
        (hK0 p (fun h => hp₀ (hp.1 h)) (v p))
  obtain ⟨hI, hII⟩ := hN.isNormalRotation (K := K) hu hKs
    (fun p v => by
      by_cases hp : p ∈ U
      · rw [hK1 p hp, hK1 p hp, map_sub, map_sub, map_nsmul, map_nsmul, hPP, (hPN p v).1,
          (hPN p v).2, hN.apply_apply]
        module
      · rw [hK0 p hp, hK0 p hp, hN.apply_apply])
    (fun p v => by
      by_cases hp : p ∈ U
      · rw [hK1 p hp, hK1 p hp, (hPN p v).1, hN.apply_apply]
      · rw [hK0 p hp, hK0 p hp, hN.apply_apply])
    fun p v => by
      by_cases hp : p ∈ U
      · rw [hK1 p hp, hK1 p hp, hPJ, hN.map_structure, map_sub, map_nsmul]
      · rw [hK0 p hp, hK0 p hp, hN.map_structure]
  have hII' : ∀ p v, -(structureAt J (u p)).comp (K p) ((structureAt J (u p)).comp (K p) v) =
      N p v := fun p v => neg_eq_iff_eq_neg.2 (hII p v)
  have hbe : ∀ p ∈ B, b p (e p) = N p (x p) - structureAt J (u p) (N p (y p)) :=
    fun p hp => by
      rw [hez p hp, map_sub, (hbJ p _).2, (hab p _).1, (hab p _).1]
  refine ⟨_, fun p => b p (e p), hI, hII, fun p hp v => ?_, hb _ he, fun p => ⟨?_, ?_⟩,
    fun p hp => ⟨?_, ?_⟩⟩
  · rw [hN.map_structure]
    exact congrArg _ (hK0 p (not_not.2 hp) v)
  · intro h
    exact he0 p (by rw [← hae, show b p (e p) = 0 from h, map_zero])
  · refine congrArg (structureAt J (u p)) ?_
    show K p (b p (e p)) = b p (e p)
    by_cases hp : p ∈ U
    · rw [hK1 p hp, hPe, (hbJ p _).1, two_smul, add_sub_cancel_right]
    · rw [hK0 p hp, (hbJ p _).1]
  · have hpU : p ∈ U := fun h => Set.disjoint_left.1 h mem_connectedComponent hp
    show structureAt J (u p) (K p (x p)) = _
    have h1 : μ p (a p (x p)) - Complex.I * μ p (a p (y p)) = 1 := by
      rw [← hμe p, hez p hp, map_sub, ContinuousLinearMap.map_smul (μ p), smul_eq_mul]
    have h2 : μ p (a p (x p)) + Complex.I * μ p (a p (y p)) = 0 := by
      rw [← hμz p hp, map_add, ContinuousLinearMap.map_smul (μ p), smul_eq_mul]
    have h3 : 2 • P p (x p) = b p (e p) := by
      rw [hP, ← map_nsmul, ← smul_assoc, show 2 • μ p (a p (x p)) = 1 by
        rw [two_nsmul]
        linear_combination h1 + h2, one_smul]
    rw [hK1 p hpU, h3, hbe p hp, sub_sub_cancel_left, map_neg,
      structureAt_structureAt hu.isAlmostComplexStructure, neg_neg]
  · rw [map_sub, hN.map_structure]
    exact hbe p hp

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- **Adapted rotations** for frames that are restrictions of smooth fields. -/
theorem IsBorderedCurve.exists_adaptedRotation (hu : IsBorderedCurve J i u) {w : Fin 3 → S → E}
    (hw : ∀ k, IsSmoothAlong u (w k))
    (hw0 : ∀ p ∈ (𝓡∂ 2).boundary S, ∃ r > 0, w 0 p = curveDeriv u p (EuclideanSpace.single 1 r))
    {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)}
    (hf : ∀ p, i (f p).1.1 = u p ∧ ∀ k, frameVector i (f p) k = w k p) :
    ∃ I : S → E →L[ℝ] E, IsNormalRotation J u I ∧ IsAdapted J u i I f := by
  obtain ⟨N, hN⟩ := exists_isNormalProjection hu
  obtain ⟨I, e, hI, hII, hIN, he, heI, hB⟩ := hN.exists_rotation hu
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) subset_rfl (hw 1) (hw 2) fun p hp a b c d h => by
      obtain ⟨r, hr, hwr⟩ := hw0 p hp
      obtain ⟨h1, h2⟩ := hf ⟨p, hp⟩
      exact hu.eq_zero_of_frame_mem_range h1 hr.ne' ((h2 0).trans hwr) (by rwa [h2, h2])
  have hII' : ∀ p v, -I p (I p v) = N p v := fun p v => neg_eq_iff_eq_neg.2 (hII p v)
  refine ⟨I, hI, fun p hp v => ?_, fun p => ?_, e, he, heI, fun p => ?_⟩
  · rw [hII', hIN p hp]
  · rw [hII', (hf p).2, (hf p).2, (hB p p.2).1]
  · rw [hII', (hf p).2, (hf p).2, (hB p p.2).2]

/-- **Adapted rotations exist**, for frames along the boundary that close up. -/
theorem exists_isAdapted (hu : IsBorderedCurve J i u) (hc : IsSpinTest closes) :
    ∃ (I : S → E →L[ℝ] E) (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)),
      IsNormalRotation J u I ∧ (∀ p, i (f p).1.1 = u p ∧ ∃ r > 0,
        frameVector i (f p) 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r)) ∧
      (∀ γ : C(Circle, (𝓡∂ 2).boundary S), closes (f.comp γ)) ∧ IsAdapted J u i I f := by
  obtain ⟨w, f, hw, hw0, hf, hcl⟩ := hu.exists_closingFrames hc
  obtain ⟨I, hI, hA⟩ := hu.exists_adaptedRotation hw hw0 hf
  refine ⟨I, f, hI, fun p => ⟨(hf p).1, ?_⟩, hcl, hA⟩
  rw [(hf p).2]
  exact hw0 p p.2

end BareCurves
