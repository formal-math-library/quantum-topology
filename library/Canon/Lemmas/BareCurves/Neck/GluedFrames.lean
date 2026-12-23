/-
Adapted rotations of curves that are made of a part of another curve and a neck.
-/
import Canon.Lemmas.BareCurves.BoundaryDirection
import Canon.Lemmas.BareCurves.Neck.AdaptedSection
import Canon.Lemmas.BareCurves.Neck.CarriedFrames

/-!
# Gluing of adapted frames

Let a curve be made of a part of another curve and a neck.  Frames and sections that are carried
from the other curve, and continued over the neck, show that a rotation is adapted.

## Main results

* `BareCurves.exists_frames_of_fields`: frames from their last vectors.
* `BareCurves.IsCommonPart.exists_field`: fields that are given by coordinates over the neck.
* `BareCurves.IsCommonPart.continuousOn_frameVector`: fields that are carried from frames.
* `BareCurves.IsCommonPart.exists_boundaryMap`: the boundary in the common part.
* `BareCurves.IsCommonPart.isAdaptedWith`: adapted rotations.
-/

open Filter Manifold Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Frames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] {i : M → X} {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  [CompactSpace S] {u : S → X}

/-- Frames that begin with the direction of the boundary are given by their last vectors. -/
theorem exists_frames_of_fields (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {w w' : S → E}
    (hw : ContinuousOn (fun p => (⟨u p, w p⟩ : TangentBundle 𝓘(ℝ, E) X)) ((𝓡∂ 2).boundary S))
    (hw' : ContinuousOn (fun p => (⟨u p, w' p⟩ : TangentBundle 𝓘(ℝ, E) X)) ((𝓡∂ 2).boundary S))
    (hF : ∀ p ∈ (𝓡∂ 2).boundary S, ∃ F : OrientedFrameBundle o, i F.1.1 = u p ∧
      (∃ r > 0, frameVector i F 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r)) ∧
        frameVector i F 1 = w p ∧ frameVector i F 2 = w' p) :
    ∃ f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o), ∀ p, (i (f p).1.1 = u p ∧
      ∃ r > 0, frameVector i (f p) 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r)) ∧
        frameVector i (f p) 1 = w p ∧ frameVector i (f p) 2 = w' p := by
  obtain ⟨v, hv, hvb⟩ := exists_boundaryField (S := S)
  obtain ⟨f, hf⟩ := exists_frameMap (o := o) hi (b := fun p : (𝓡∂ 2).boundary S => u p)
    (w := ![fun p => curveDeriv u p (v p), fun p => w p, fun p => w' p]) (fun k => by
      fin_cases k
      · exact (isSmoothAlong_curveDeriv hu hv).continuous.comp continuous_subtype_val
      exacts [continuousOn_iff_continuous_domRestrict.1 hw,
        continuousOn_iff_continuous_domRestrict.1 hw'])
    fun p => by
      obtain ⟨F, hF, ⟨r, hr, h0⟩, h1, h2⟩ := hF p p.2
      obtain ⟨r', hr', h0'⟩ := hvb p p.2
      obtain ⟨F', hF', h3, h4⟩ := exists_frame_smul (E := E) i F (div_pos hr' hr)
      refine ⟨F', (congrArg i hF').trans hF, fun k => ?_⟩
      fin_cases k
      · refine h3.trans ?_
        rw [h0, ← map_smul]
        refine congrArg (curveDeriv u p) (Eq.trans ?_ h0'.symm)
        ext k
        fin_cases k <;> simp [hr.ne']
      exacts [(h4 1 (by simp)).trans h1, (h4 2 (by simp)).trans h2]
  refine ⟨f, fun p => ⟨⟨(hf p).1, ?_⟩, (hf p).2 1, (hf p).2 2⟩⟩
  obtain ⟨r, hr, h⟩ := hvb p p.2
  exact ⟨r, hr, ((hf p).2 0).trans (congrArg _ h)⟩

end Frames

/-- The direction of the boundary of a curve after a change of its domain. -/
theorem exists_curveDeriv_single_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
    [TopologicalSpace X] [ChartedSpace E X] {S S' : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [TopologicalSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] [BorderedRiemannSurface S'] {φ : S → S'} {p : S}
    (hφ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ p)
    (ho : (BorderedRiemannSurface.orientation S).PreservesAt
      (BorderedRiemannSurface.orientation S') φ p) (hb : φ p ∈ (𝓡∂ 2).boundary S') {v : S' → X}
    (hv : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) v (φ p)) {y : S → X} (hy : ∀ᶠ q in 𝓝 p, v (φ q) = y q)
    {r : ℝ} (hr : 0 < r) : ∃ r' > 0, curveDeriv (E := E) y p (EuclideanSpace.single 1 r) =
      curveDeriv v (φ p) (EuclideanSpace.single 1 r') := by
  obtain ⟨-, -, -, c, hc, -, h1⟩ := exists_mfderiv_boundary hφ ho hb
  refine ⟨r * c, mul_pos hr hc, ?_⟩
  have h2 : curveDeriv (E := E) y p = (curveDeriv v (φ p)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ p) :=
    (Filter.EventuallyEq.mfderiv_eq hy).symm.trans (mfderiv_comp p hv hφ)
  have h3 (r : ℝ) : (EuclideanSpace.single 1 r : EuclideanSpace ℝ (Fin 2)) =
      r • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  rw [h2, h3 r, h3 (r * c), mul_smul]
  exact congrArg (curveDeriv (E := E) v (φ p)) ((map_smul (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ p) r _).trans
    (congrArg (r • ·) h1))

namespace IsCommonPart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S S' : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] {J J' : EndoField E X} {i : M → X} {u : S → X}
  {u' : S' → X} {K : Set S} {φ : S → S'} {ψ : S' → S} {T T' I : S → E →L[ℝ] E}
  {I' : S' → E →L[ℝ] E} (h : IsCommonPart J J' i u u' K φ ψ T T' I I')
include h

/-- Components that do not meet the boundary are components in the common part. -/
theorem connectedComponent_subset (hK : IsClosed K) {A : Set S'}
    (hKA : ∀ x ∈ K, x ∈ interior K ∨ φ x ∈ A)
    (hA : ∀ q ∈ A, ¬ Disjoint (connectedComponent q) ((𝓡∂ 2).boundary S')) {x : S} (hx : x ∈ K)
    (hd : Disjoint (connectedComponent (φ x)) ((𝓡∂ 2).boundary S')) :
    connectedComponent x ⊆ K \ (𝓡∂ 2).boundary S := by
  have : LocallyConnectedSpace S' := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S'
  have hc : IsClopen (K ∩ φ ⁻¹' connectedComponent (φ x)) := by
    refine ⟨ContinuousOn.preimage_isClosed_of_isClosed
      (fun y hy => (h.contMDiffAt_map y hy).continuousAt.continuousWithinAt) hK
        isClosed_connectedComponent, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    refine inter_mem ?_ ((h.contMDiffAt_map y hy.1).continuousAt.preimage_mem_nhds
      (isOpen_connectedComponent.mem_nhds hy.2))
    refine mem_interior_iff_mem_nhds.1 ((hKA y hy.1).resolve_right fun hy' => hA _ hy' ?_)
    rwa [← connectedComponent_eq hy.2]
  intro y hy
  obtain ⟨hyK, hy⟩ := hc.connectedComponent_subset ⟨hx, mem_connectedComponent⟩ hy
  exact ⟨hyK, fun hyS => disjoint_left.1 hd hy ((h.mem_boundary_iff y hyK).2 hyS)⟩

/-- Fields that are carried from the other curve, and given by coordinates over the neck. -/
theorem exists_field {A : Set S'} {κ : X → Fin 3 → ℂ}
    (hA : ∀ q ∈ A, (chartVector (E := E) κ (u' q)).IsInvertible) {Q : Set S} (hQ : Q ⊆ K)
    {w : S → E} {c : S' → Fin 3 → ℂ}
    (hw : ∀ x ∈ Q, φ x ∈ A → chartVector κ (u' (φ x)) (T x (w x)) = c (φ x)) :
    ∃ w' : S' → E, (∀ x ∈ Q, w' (φ x) = T x (w x)) ∧
      ∀ q ∈ A, w' q = (chartVector (E := E) κ (u' q)).inverse (c q) := by
  classical
  refine ⟨fun q => if q ∈ A then (chartVector (E := E) κ (u' q)).inverse (c q) else
    T (ψ q) (w (ψ q)), fun x hx => ?_, fun q hq => if_pos hq⟩
  beta_reduce
  split_ifs with hxA
  · rw [← hw x hx hxA]
    exact (hA _ hxA).inverse_apply_self _
  · rw [h.inv_map x (hQ hx)]

/-- The boundary in the common part. -/
theorem exists_boundaryMap [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S'] (hK : IsClosed K)
    {A : Set S'} (hAK : ∀ q ∉ A, ∃ x ∈ interior K, φ x = q) :
    ∃ m : C({p : (𝓡∂ 2).boundary S // p.1 ∈ K}, (𝓡∂ 2).boundary S'), IsEmbedding m ∧
      (∀ p, (m p).1 = φ p.1) ∧ ∀ q : (𝓡∂ 2).boundary S', q.1 ∉ A → range m ∈ 𝓝 q := by
  have : CompactSpace {p : (𝓡∂ 2).boundary S // p.1 ∈ K} := isCompact_iff_compactSpace.1
    (((𝓡∂ 2).isClosed_boundary (M := S) (n := ∞) (by simp)).isClosedEmbedding_subtypeVal
      |>.isCompact_preimage hK.isCompact)
  have h1 : Continuous fun p : {p : (𝓡∂ 2).boundary S // p.1 ∈ K} => φ p.1 :=
    continuous_iff_continuousAt.2 fun p => (h.contMDiffAt_map _ p.2).continuousAt.comp
      (f := fun p : {p : (𝓡∂ 2).boundary S // p.1 ∈ K} => p.1.1) (by fun_prop)
  let m : C({p : (𝓡∂ 2).boundary S // p.1 ∈ K}, (𝓡∂ 2).boundary S') :=
    ⟨fun p => ⟨φ p.1, (h.mem_boundary_iff _ p.2).2 p.1.2⟩, h1.subtype_mk _⟩
  refine ⟨m, (m.continuous.isClosedEmbedding fun p p' hp => ?_).isEmbedding, fun p => rfl,
    fun ⟨q, hqS⟩ hq => ?_⟩
  · have h2 : φ p.1 = φ p'.1 := congrArg Subtype.val hp
    refine Subtype.ext (Subtype.ext ?_)
    rw [← h.inv_map _ p.2, h2, h.inv_map _ p'.2]
  · obtain ⟨x, hx, rfl⟩ := hAK q hq
    have hxK := interior_subset hx
    have h2 := (h.contMDiffAt_inv x hxK).continuousAt.preimage_mem_nhds
      ((h.inv_map x hxK).symm ▸ isOpen_interior.mem_nhds hx)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (h.map_inv x hxK),
      continuous_subtype_val.continuousAt.preimage_mem_nhds h2] with y hy hy'
    have hy' := interior_subset hy'
    refine ⟨⟨⟨ψ y, (h.mem_boundary_iff _ hy').1 ?_⟩, hy'⟩, Subtype.ext hy⟩
    rw [hy]
    exact y.2

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {Z : Set S}
  {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} {n : S → E}

/-- **Adapted frames and sections may be glued.** -/
theorem isAdaptedWith (hA : IsAdaptedWith J u i Z I f n) (hK : IsClosed K) (hZ : Disjoint Z K)
    {A : Set S'} (hKA : ∀ x ∈ K, x ∈ interior K ∨ φ x ∈ A)
    (hAK : ∀ q ∉ A, ∃ x ∈ interior K, φ x = q)
    (hAb : ∀ q ∈ A, ¬ Disjoint (connectedComponent q) ((𝓡∂ 2).boundary S'))
    {f' : C((𝓡∂ 2).boundary S', OrientedFrameBundle o)} {n' : S' → E}
    (hn : ∀ x ∈ K, n' (φ x) = T x (n x))
    (hf : ∀ x ∈ K, ∀ hx hx', frameVector i (f' ⟨φ x, hx'⟩) 1 = T x (frameVector i (f ⟨x, hx⟩) 1) ∧
      frameVector i (f' ⟨φ x, hx'⟩) 2 = T x (frameVector i (f ⟨x, hx⟩) 2))
    (hns : ∀ q ∈ A, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u' q, n' q⟩ : TangentBundle 𝓘(ℝ, E) X)) q)
    (hnt : ∀ q ∈ A, n' q ≠ 0 ∧ I' q (n' q) = structureAt J' (u' q) (n' q))
    (hfA : ∀ q : (𝓡∂ 2).boundary S', q.1 ∈ A →
      I' q (frameVector i (f' q) 1) = -I' q (I' q (frameVector i (f' q) 2)) ∧
      n' q = -I' q (I' q (frameVector i (f' q) 1 -
        structureAt J' (u' q) (frameVector i (f' q) 2)))) :
    IsAdaptedWith J' u' i ∅ I' f' n' := by
  have hxK {x} (hx : x ∈ interior K) : x ∈ K := interior_subset hx
  have hJ {x} (hx : x ∈ K) (v) : structureAt J' (u' (φ x)) (T x v) = T x (structureAt J (u x) v) :=
    (h.map_structure x hx v).symm
  have hI {x} (hx : x ∈ K) (v) : I' (φ x) (T x v) = T x (I x v) := h.turn_map x hx v
  refine ⟨fun q hq w => ?_, fun ⟨q, hq⟩ => ?_, fun q => ?_, fun q => ?_, fun ⟨q, hq⟩ => ?_⟩
  · rw [union_empty] at hq
    obtain ⟨x, hx, rfl⟩ := hAK q fun hqA => hAb q hqA hq
    have h1 := h.connectedComponent_subset hK hKA hAb (hxK hx) hq
    have h2 := hA.closed x (disjoint_left.2 fun y hy hy' => hy'.elim (h1 hy).2
      fun hyZ => disjoint_left.1 hZ hyZ (h1 hy).1)
    rw [← (h.symm_apply x (hxK hx) w).2, hI (hxK hx), h2, hJ (hxK hx), hI (hxK hx), hI (hxK hx),
      map_neg]
  · by_cases hqA : q ∈ A
    · exact (hfA ⟨q, hq⟩ hqA).1
    · obtain ⟨x, hx, rfl⟩ := hAK q hqA
      have hxS := (h.mem_boundary_iff x (hxK hx)).1 hq
      obtain ⟨h1, h2⟩ := hf x (hxK hx) hxS hq
      have h3 := hA.turn_frame ⟨x, hxS⟩
      rw [h1, h2, hI (hxK hx), hI (hxK hx), hI (hxK hx), h3, map_neg]
  · by_cases hqA : q ∈ A
    · exact hns q hqA
    · obtain ⟨x, hx, rfl⟩ := hAK q hqA
      have h1 := h.inv_map x (hxK hx)
      have h2 := h.contMDiffAt_inv x (hxK hx)
      refine (ContMDiffAt.comp (φ x)
        (g := fun q => (⟨u' (φ q), T q (n q)⟩ : TangentBundle 𝓘(ℝ, E) X))
        (h1.symm ▸ h.contMDiffAt x (hxK hx) n (hA.isSmoothAlong x)) h2).congr_of_eventuallyEq ?_
      filter_upwards [h.map_inv x (hxK hx), h2.continuousAt.preimage_mem_nhds
        (h1.symm ▸ isOpen_interior.mem_nhds hx)] with q hq hqK
      have h3 := hn _ (hxK hqK)
      rw [hq] at h3
      rw [h3, Function.comp_apply, hq]
  · by_cases hqA : q ∈ A
    · exact hnt q hqA
    · obtain ⟨x, hx, rfl⟩ := hAK q hqA
      obtain ⟨h1, h2⟩ := hA.turn_section x
      rw [hn x (hxK hx), hI (hxK hx), hJ (hxK hx), h2]
      exact ⟨fun h0 => h1 (h.injective (hxK hx) (h0.trans (map_zero _).symm)), rfl⟩
  · by_cases hqA : q ∈ A
    · exact (hfA ⟨q, hq⟩ hqA).2
    · obtain ⟨x, hx, rfl⟩ := hAK q hqA
      have hxS := (h.mem_boundary_iff x (hxK hx)).1 hq
      obtain ⟨h1, h2⟩ := hf x (hxK hx) hxS hq
      have h3 := hA.boundary ⟨x, hxS⟩
      rw [h1, h2, hn x (hxK hx), h3, hJ (hxK hx), ← map_sub, hI (hxK hx), hI (hxK hx), map_neg]

/-- Fields along the boundary that are carried from frames along the boundary of the other curve are
continuous. -/
theorem continuousOn_frameVector [FiniteDimensional ℝ E] (hi : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hf : ∀ p, i (f p).1.1 = u p) {A : Set S'}
    (hAK : ∀ q ∉ A, ∃ x ∈ interior K, φ x = q) {w : S' → E} {k : Fin 3}
    (hwK : ∀ x ∈ K, ∀ hx, w (φ x) = T x (frameVector i (f ⟨x, hx⟩) k))
    (hwA : ∀ q ∈ A, ContinuousAt (fun q => (⟨u' q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) q) :
    ContinuousOn (fun q => (⟨u' q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) ((𝓡∂ 2).boundary S') := by
  intro q hq
  by_cases hqA : q ∈ A
  · exact (hwA q hqA).continuousWithinAt
  obtain ⟨x, hx, rfl⟩ := hAK q hqA
  have hxK : x ∈ K := interior_subset hx
  have h1 := h.inv_map x hxK
  have h2 := (h.contMDiffAt_inv x hxK).continuousAt
  have hxS := (h.mem_boundary_iff x hxK).1 hq
  let F : S → E := Function.extend Subtype.val (fun p => frameVector i (f p) k) 0
  have hF (p) (hp) : F p = frameVector i (f ⟨p, hp⟩) k :=
    Subtype.val_injective.extend_apply _ _ (⟨p, hp⟩ : (𝓡∂ 2).boundary S)
  have hFc : ContinuousOn (fun p => (⟨u p, F p⟩ : TangentBundle 𝓘(ℝ, E) X))
      ((𝓡∂ 2).boundary S) := by
    refine continuousOn_iff_continuous_domRestrict.2
      (((continuous_frameVector hi k).comp f.continuous).congr fun p => ?_)
    exact congrArg₂ (fun x v => (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) X)) (hf p) (hF p p.2).symm
  have h3 : ∀ᶠ y : (𝓡∂ 2).boundary S' in 𝓝 ⟨φ x, hq⟩, φ (ψ y) = y ∧ ψ y ∈ K := by
    have h3 : ∀ᶠ y in 𝓝 (φ x), φ (ψ y) = y ∧ ψ y ∈ K := by
      filter_upwards [h.map_inv x hxK, h2.preimage_mem_nhds (h1.symm ▸ isOpen_interior.mem_nhds hx)]
        with y hy hy' using ⟨hy, interior_subset hy'⟩
    have h4 : Tendsto ((↑) : (𝓡∂ 2).boundary S' → S') (𝓝 ⟨φ x, hq⟩) (𝓝 (φ x)) :=
      continuous_subtype_val.tendsto _
    exact h4.eventually h3
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hq]
  refine (continuousAt_field_apply (K := 𝓡∂ 2) (hu x) (h.contMDiffAt x hxK)
    (h := fun y : (𝓡∂ 2).boundary S' => ψ y) (w := fun y => F (ψ y)) (z := ⟨φ x, hq⟩)
    (ContinuousAt.comp h2 continuousAt_subtype_val) h1 ?_).congr ?_
  · have h5 : Tendsto (fun y : (𝓡∂ 2).boundary S' => ψ y) (𝓝 ⟨φ x, hq⟩)
        (𝓝[(𝓡∂ 2).boundary S] (ψ (φ x))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨ContinuousAt.comp h2 continuousAt_subtype_val, ?_⟩
      filter_upwards [h3] with y hy
      exact (h.mem_boundary_iff _ hy.2).1 (hy.1.symm ▸ y.2)
    exact (hFc (ψ (φ x)) (h1.symm ▸ hxS)).tendsto.comp h5
  · filter_upwards [h3] with y hy
    have hyS := (h.mem_boundary_iff _ hy.2).1 (hy.1.symm ▸ y.2)
    have h6 := hwK _ hy.2 hyS
    rw [hy.1, ← hF _ hyS] at h6
    change (⟨u' (φ (ψ y)), T (ψ y) (F (ψ y))⟩ : TangentBundle 𝓘(ℝ, E) X) = ⟨u' y, w y⟩
    rw [hy.1, h6]

end IsCommonPart

end BareCurves
