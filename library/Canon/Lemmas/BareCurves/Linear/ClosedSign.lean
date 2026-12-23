/-
The sign of a curve along a rotation that treats a closed component as one with boundary.
-/
import Canon.Lemmas.BareCurves.Linear.CommutingRotations
import Canon.Lemmas.BareCurves.Linear.ComponentIndex
import Canon.Lemmas.BareCurves.Linear.CurveSign
import Canon.Lemmas.BareCurves.Neck.Turns

/-!
# The sign of a curve with a closed component

The sign of a curve is read off rotations of its normal planes that are adapted to frames on the
components with boundary and given by `J` on the others.  Suppose that on one closed component `C` a
rotation is `J` on a section without zeros, but not on all of the normal planes.  Then the sign
along the rotation differs by `(-1) ^ (χ / 2)`, where `χ` is the Euler characteristic of `C`.

## Main results

* `BareCurves.exists_eq_of_apply_eq_structure`: the part of the planes where a rotation is `J`.
* `BareCurves.IsSubbundle.exists_eq_of_isPreconnected`: the rank of a bundle is constant.
* `BareCurves.HasSignFor.hasRotationSign_of_isAdaptedAt`: **the sign along such a rotation**.
-/

open Manifold Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {I I' : S → E →L[ℝ] E}

/-- The part of the normal planes where the rotation `I` is `J` is a complex line, unless `I` is `J`
on all of them. -/
theorem exists_eq_of_apply_eq_structure (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    {p : S} {e v w : E} (he : e ≠ 0) (heI : I p e = structureAt J (u p) e)
    (hw : I p w = structureAt J (u p) w)
    (hv : I p v ≠ -I p (I p (structureAt J (u p) v))) :
    ∃ x y : ℝ, w = x • e + y • structureAt J (u p) e := by
  set j := structureAt J (u p)
  have hJJ (v) : j (j v) = -v := structureAt_structureAt hu.isAlmostComplexStructure (u p) v
  have hIJ (v) : I p (j v) = j (I p v) := (hI.2 p v).2.2
  have h0 {e : E} (he : e ≠ 0) {a b : ℝ} (h : a • e + b • j e = 0) : a = 0 ∧ b = 0 := by
    have h1 := congrArg j h
    rw [map_add, map_smul, map_smul, hJJ, map_zero] at h1
    have h2 : (a * a + b * b) • e = 0 := by
      linear_combination (norm := module) a • h - b • h1
    have h3 := (smul_eq_zero.1 h2).resolve_right he
    constructor <;> nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  -- a vector on which the rotation is `-J`
  obtain ⟨n, hn, hIn⟩ : ∃ n, n ≠ 0 ∧ I p n = -j n := by
    refine ⟨j (I p v) - I p (I p v), fun h => hv ?_, ?_⟩
    · rw [hIJ, hIJ, ← sub_eq_zero.1 h, hJJ, neg_neg]
    · rw [map_sub, map_sub, hIJ, (hI.2 p v).2.1, hJJ]
      abel
  let L : EuclideanSpace ℝ (Fin 2) × (Fin 5 → ℝ) →ₗ[ℝ] E :=
    (curveDeriv u p).toLinearMap.coprod (Fintype.linearCombination ℝ ![n, j n, e, j e, w])
  obtain ⟨⟨x, c⟩, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by
      rw [hu.finrank_eq, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fin_fun]
      norm_num))
  have h1 : curveDeriv (E := E) u p x +
      (c 0 • n + c 1 • j n + (c 2 • e + c 3 • j e + c 4 • w)) = 0 := by
    simpa [L, Fintype.linearCombination_apply, Fin.sum_univ_five, add_assoc] using hx
  have h2 := congrArg (I p) h1
  simp only [map_add, map_smul, map_zero, (hI.2 p _).1.2 (mem_range_self x), zero_add, hIJ, hIn,
    heI, hw, map_neg, hJJ] at h2
  have h3 := congrArg (I p) h2
  simp only [map_add, map_smul, map_zero, map_neg, hIJ, hIn, heI, hw, hJJ] at h3
  have h4 := congrArg j h2
  simp only [map_add, map_smul, map_zero, map_neg, hJJ] at h4
  have h5 : c 0 • n + c 1 • j n = 0 := by
    linear_combination (norm := module) (1 / 2 : ℝ) • h4 - (1 / 2 : ℝ) • h3
  have h6 : c 2 • e + c 3 • j e + c 4 • w = 0 := by
    linear_combination (norm := module) -(1 / 2 : ℝ) • h4 - (1 / 2 : ℝ) • h3
  have h7 : c 4 ≠ 0 := fun h7 => hx0 (by
    rw [h7, zero_smul, add_zero] at h6
    rw [h5, h7, h6, zero_smul, add_zero, add_zero, add_zero, ← map_zero (curveDeriv u p)] at h1
    refine Prod.ext (hu.injective p h1) (funext fun k => ?_)
    fin_cases k
    exacts [(h0 hn h5).1, (h0 hn h5).2, (h0 he h6).1, (h0 he h6).2, h7])
  have h8 := congrArg ((c 4)⁻¹ • ·) h6
  simp only [smul_add, smul_zero, inv_smul_smul₀ h7] at h8
  refine ⟨-((c 4)⁻¹ * c 2), -((c 4)⁻¹ * c 3), ?_⟩
  linear_combination (norm := module) h8

variable [BorderedRiemannSurface S] [CompactSpace S]

/-- A bundle with a section without zeros on a connected set is a line bundle there if it is one at
one point. -/
theorem IsSubbundle.exists_eq_of_isPreconnected {π : S → E →L[ℝ] E} (hπ : IsSubbundle J i u π)
    (hu : IsBorderedCurve J i u) {C : Set S} (hC : IsPreconnected C) {e : S → E}
    (he : ∀ p ∈ C, e p ≠ 0 ∧ π p (e p) = e p) {p₀ : S} (hp₀ : p₀ ∈ C)
    (h : ∀ v, ∃ x y : ℝ, π p₀ v = x • e p₀ + y • structureAt J (u p₀) (e p₀)) {p : S} (hp : p ∈ C)
    (v : E) : ∃ x y : ℝ, π p v = x • e p + y • structureAt J (u p) (e p) := by
  obtain ⟨n, a, b, hab⟩ := exists_isSplitting hu hπ
  obtain ⟨T, hT, hTa⟩ := hab.exists_coordinates (L := fun _ => .id ℝ E) (fun w hw => hw)
    fun _ _ => rfl
  replace hTa (p x) : T p x = a p (b p x) := hTa p x
  have h1 := finrank_range_eq_of_isPreconnected hT.continuous (fun p x => by
    rw [hTa, hTa, hab.apply_apply_apply]) hC hp₀ hp
  have h2 : LinearMap.range (T p₀).toLinearMap ≤ Submodule.span ℂ {a p₀ (e p₀)} := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨s, t, hst⟩ := h (b p₀ x)
    refine Submodule.mem_span_singleton.2 ⟨⟨s, t⟩, Eq.symm ((hTa p₀ x).trans ?_)⟩
    rw [← hab.apply_proj, hst, map_add, map_smul, map_smul, hab.apply_structure]
    funext k
    apply Complex.ext <;> simp [sub_eq_add_neg]
  have hz (p) (hp : p ∈ C) : a p (e p) ≠ 0 := fun h0 => (he p hp).1 (by
    rw [← (he p hp).2, ← hab.apply_apply, h0, map_zero])
  have h3 := (Submodule.finrank_mono h2).trans_eq (finrank_span_singleton (hz p₀ hp₀))
  rw [h1] at h3
  have h4 : Submodule.span ℂ {a p (e p)} ≤ LinearMap.range (T p).toLinearMap :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (LinearMap.mem_range.2 ⟨a p (e p),
      (hTa p _).trans (hab.apply_apply_apply p _)⟩)
  have h5 := Submodule.eq_of_le_of_finrank_le h4
    (h3.trans_eq (finrank_span_singleton (hz p hp)).symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (h5 ▸ LinearMap.mem_range.2 ⟨a p v, rfl⟩ : T p (a p v) ∈ Submodule.span ℂ {a p (e p)})
  have h6 : a p v = c.re • a p (e p) + c.im • Complex.I • a p (e p) := by
    rw [← hab.apply_apply_apply, ← hTa, ← hc]
    funext k
    apply Complex.ext <;> simp [sub_eq_add_neg]
  refine ⟨c.re, c.im, ?_⟩
  rw [← hab.apply_apply p v, h6, map_add, map_smul, map_smul, hab.apply_I_smul, hab.apply_apply,
    (he p hp).2]

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] [CompactSpace S] in
/-- A rotation that is given separately on an open and closed set. -/
theorem isNormalRotation_piecewise (hI : IsNormalRotation J u I) (hI' : IsNormalRotation J u I')
    {C : Set S} [∀ p, Decidable (p ∈ C)] (hC : IsClopen C) :
    IsNormalRotation J u (C.piecewise I I') := by
  refine ⟨fun w hw p => ?_, fun p e => ?_⟩
  · by_cases hp : p ∈ C
    · refine (hI.1 w hw p).congr_of_eventuallyEq ?_
      filter_upwards [hC.2.mem_nhds hp] with q hq
      rw [piecewise_eq_of_mem _ _ _ hq]
    · refine (hI'.1 w hw p).congr_of_eventuallyEq ?_
      filter_upwards [hC.1.isOpen_compl.mem_nhds hp] with q hq
      rw [piecewise_eq_of_notMem _ _ _ hq]
  · by_cases hp : p ∈ C
    · rw [piecewise_eq_of_mem _ _ _ hp]
      exact hI.2 p e
    · rw [piecewise_eq_of_notMem _ _ _ hp]
      exact hI'.2 p e

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] [CompactSpace S] in
/-- The complex structure of the normal planes of a rotation. -/
theorem isNormalRotation_structure (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) :
    IsNormalRotation J u fun p => -(I p).comp ((I p).comp (structureAt J (u p))) := by
  have hJJ (p v) := structureAt_structureAt hu.isAlmostComplexStructure (u p) v
  have hIJ (p v) := (hI.2 p v).2.2
  have hI3 (p v) := (hI.2 p v).2.1
  refine ⟨fun w hw => ?_, fun p e => ⟨?_, ?_, ?_⟩⟩
  · simpa [IsSmoothAlong] using contMDiff_field_smul (-1)
      (hI.1 _ (hI.1 _ (isSmoothAlong_structureAt hu hw)))
  · rw [← (hI.2 p e).1]
    refine ⟨fun h => ?_, fun h => by simp [hIJ, h]⟩
    have h1 := congrArg (fun x => structureAt J (u p) (I p x)) h
    simpa [hIJ, hI3, hJJ] using h1
  · simp [hIJ, hI3, hJJ]
  · simp [hIJ]

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- **The sign of a curve** along a rotation that on the component of `p₀` is adapted to frames as
on the components with boundary. -/
theorem HasSignFor.hasRotationSign_of_isAdaptedAt (hu : IsBorderedCurve J i u)
    (hc : IsSpinTest closes) {σ : ℤˣ} (hσ : HasSignFor J i closes u σ) {p₀ : S}
    (hI : IsNormalRotation J u I) {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)}
    (hf : IsFrameFor (E := E) i closes u f) (hA : IsAdaptedAt J u i p₀ I f) {v : E}
    (hv : I p₀ v ≠ -I p₀ (I p₀ (structureAt J (u p₀) v))) :
    HasRotationSign J i u I (closedSign p₀ * σ : ℤˣ) := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨hA1, hA2, e, he, heI, heb⟩ := hA
  by_cases hb : (connectedComponent p₀ ∩ (𝓡∂ 2).boundary S).Nonempty
  · rw [closedSign, if_pos hb, one_mul]
    refine hσ.hasRotationSign hu hc hI hf ⟨fun p hp => hA1 p ?_, hA2, e, he, heI, heb⟩
    refine disjoint_union_right.2 ⟨hp, disjoint_singleton_right.2 fun h => ?_⟩
    rw [connectedComponent_eq h] at hp
    exact hb.not_disjoint hp
  rw [closedSign, if_neg hb]
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hb
  have hC : IsClopen (connectedComponent p₀) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hN := isNormalRotation_structure hu hI
  have hJJ (p v) := structureAt_structureAt hu.isAlmostComplexStructure (u p) v
  have hIJ (p v) := (hI.2 p v).2.2
  have hI3 (p v) := (hI.2 p v).2.1
  -- the rotations that are the complex structure or its opposite on the component
  let N (p : S) : E →L[ℝ] E := -(I p).comp ((I p).comp (structureAt J (u p)))
  let K := (connectedComponent p₀).piecewise N I
  let K' := (connectedComponent p₀).piecewise (fun p => -N p) I
  have hK : IsNormalRotation J u K := isNormalRotation_piecewise hN hI hC
  have hK' : IsNormalRotation J u K' := isNormalRotation_piecewise (isNormalRotation_neg hN) hI hC
  have hN1 (p v) : N p v = -I p (I p (structureAt J (u p) v)) := rfl
  have hN2 (p v) : N p (N p v) = I p (I p v) := by
    simp [hN1, hIJ, hI3, hJJ]
  have hKC (p) (hp : p ∈ connectedComponent p₀) : K p = N p ∧ K' p = -N p :=
    ⟨piecewise_eq_of_mem _ _ _ hp, piecewise_eq_of_mem _ _ _ hp⟩
  have hKD (p) (hp : p ∉ connectedComponent p₀) : K p = I p ∧ K' p = I p :=
    ⟨piecewise_eq_of_notMem _ _ _ hp, piecewise_eq_of_notMem _ _ _ hp⟩
  have h1 : IsRotationPair J u K K' := by
    refine ⟨hK, hK', fun p v => ?_, fun p v => ?_, fun p hp =>
      .inl ((hKD p (disjoint_right.1 hb hp)).2.trans (hKD p (disjoint_right.1 hb hp)).1.symm)⟩
    · by_cases hp : p ∈ connectedComponent p₀
      · simp [hKC p hp]
      · simp [hKD p hp]
    · by_cases hp : p ∈ connectedComponent p₀
      · simp [hKC p hp]
      · simp [hKD p hp]
  have h2 : IsRotationPair J u K' I := by
    refine ⟨hK', hI, fun p v => ?_, fun p v => ?_, fun p hp =>
      .inl (hKD p (disjoint_right.1 hb hp)).2.symm⟩
    · by_cases hp : p ∈ connectedComponent p₀
      · simp [hKC p hp, hN2]
      · simp [hKD p hp]
    · by_cases hp : p ∈ connectedComponent p₀
      · simp [hKC p hp, hN1, hIJ]
      · simp [hKD p hp]
  have hKS (p : (𝓡∂ 2).boundary S) : K p = I p := (hKD p (disjoint_right.1 hb p.2)).1
  have heN (p) : N p (e p) = structureAt J (u p) (e p) := by
    simp [hN1, hIJ, (heI p).2, hJJ]
  have hAK : IsAdapted J u i K f := by
    refine ⟨fun p hp v => ?_, fun p => ?_, e, he, fun p => ⟨(heI p).1, ?_⟩, fun p => ?_⟩
    · by_cases h : p ∈ connectedComponent p₀
      · rw [(hKC p h).1, hN2]
        rfl
      · rw [(hKD p h).1]
        refine hA1 p (disjoint_union_right.2 ⟨hp, disjoint_singleton_right.2 fun h' => h ?_⟩) v
        rw [← connectedComponent_eq h']
        exact mem_connectedComponent
    · rw [hKS, hA2]
    · by_cases h : p ∈ connectedComponent p₀
      · rw [(hKC p h).1, heN]
      · rw [(hKD p h).1, (heI p).2]
    · rw [hKS, heb]
  have hKb := hf.isBoundaryRotation hu.isSmoothEmbedding.isEmbedding.injective hK hAK
  have h3 := hσ.hasRotationSign hu hc hK hf hAK
  have hz (π : S → E →L[ℝ] E) :
      (0 : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ∈ bundlePotentials J u π :=
    fun _ _ => (formSpace hu π).zero_mem
  have h4 := h3.of_pair hu hKb h1 (hz _)
  have h5 := h4.of_pair hu (h1.isBoundaryRotation hKb) h2 (hz _)
  -- the part where the second pair is opposite
  have h6 (p) (hp : p ∈ connectedComponent p₀) (v) : I p (agreement K' (fun p => -I p) p v) =
      structureAt J (u p) (agreement K' (fun p => -I p) p v) := by
    set x := agreement K' (fun p => -I p) p v
    have h3 : -I p x = K' p x := h2.neg.right_agreement p v
    have h4 : I p (I p x) = -x := (h2.apply_apply p x).trans (h2.neg.left_left_agreement p v)
    rw [(hKC p hp).2, neg_apply, neg_inj] at h3
    rw [h3, hN1, hIJ, hIJ, h4, map_neg, neg_neg]
  have h7 (p) (hp : p ∈ connectedComponent p₀) :
      e p ≠ 0 ∧ agreement K' (fun p => -I p) p (e p) = e p := by
    have h3 : I p (I p (e p)) = -e p := by rw [(heI p).2, hIJ, (heI p).2, hJJ]
    have h4 : K' p (K' p (e p)) = -e p := (h2.apply_apply p _).symm.trans h3
    have h5 : K' p (-I p (e p)) = -e p := by
      rw [(hKC p hp).2, (heI p).2, neg_apply, map_neg, neg_neg, ← heN, hN2, h3]
    refine ⟨(heI p).1, (agreement_apply p _).trans ?_⟩
    rw [h4, neg_apply, h5]
    module
  have h8 (p) (hp : p ∈ connectedComponent p₀) (v) : ∃ x y : ℝ,
      agreement K' (fun p => -I p) p v = x • e p + y • structureAt J (u p) (e p) :=
    (h2.neg.isSubbundle hu).exists_eq_of_isPreconnected hu isPreconnected_connectedComponent h7
      mem_connectedComponent (fun v => exists_eq_of_apply_eq_structure hu hI (heI p₀).1 (heI p₀).2
        (h6 p₀ mem_connectedComponent v) hv) hp v
  have h9 (p) (hp : p ∉ connectedComponent p₀) : agreement K (fun p => -K' p) p = 0 ∧
      agreement K' (fun p => -I p) p = 0 := by
    simp [agreement, hKD p hp]
  have h10 (p) (hp : p ∈ connectedComponent p₀) (v) :
      agreement K (fun p => -K' p) p v = -K p (K p v) := by
    rw [agreement_apply]
    simp only [hKC p hp, neg_neg]
    module
  rw [index_eq_zero_of_isFraming hu hK h3.isFraming (h1.neg.isSubbundle hu) hC hb
      (fun p hp => (h9 p hp).1) h10 (hz _),
    index_eq_eulerCharacteristic hu (h2.neg.isSubbundle hu) hb he (fun p hp => (h9 p hp).2)
      (fun p hp => ⟨(h7 p hp).1, (h7 p hp).2, h8 p hp⟩) (hz _)] at h5
  rwa [Int.zero_ediv, zpow_zero, mul_one, mul_comm] at h5

end BareCurves
