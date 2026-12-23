/-
Rotations of the normal planes that are adapted to frames, in coordinates.
-/
import Canon.Lemmas.BareCurves.Linear.LineTurns
import Canon.Lemmas.BareCurves.Linear.Splitting

/-!
# Adapted rotations in coordinates

A rotation of the normal planes of a curve that is adapted to frames `(τ, ξ, ν)` of the threefold is
multiplication by `i` on a field of complex lines with a section `z` without zeros, and by `-i` on a
complement.  At the boundary `z` is `ξ - i ν` and the complement contains `ξ + i ν`.

## Main definition

* `BareCurves.IsAdaptedLine i u I a b f z μ`: the section and the form that define the rotation.

## Main results

* `BareCurves.finrank_range_eq_of_isPreconnected`: ranks of continuous families of projections.
* `BareCurves.IsBorderedCurve.exists_isAdaptedLine`: the section and the form.
* `BareCurves.IsAdaptedLine.exists_eq`: the tangent vectors of the threefold.
-/

open Filter Function Manifold Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The ranks of projections that depend continuously on a point are locally constant. -/
theorem finrank_range_eq_of_isPreconnected {Y : Type*} [TopologicalSpace Y] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {A : Y → V →L[ℂ] V}
    (hA : Continuous A) (hAA : ∀ y x, A y (A y x) = A y x) {s : Set Y} (hs : IsPreconnected s)
    {y y' : Y} (hy : y ∈ s) (hy' : y' ∈ s) : finrank ℂ (LinearMap.range (A y).toLinearMap) =
      finrank ℂ (LinearMap.range (A y').toLinearMap) := by
  have h1 : ∀ y, LinearMap.trace ℂ V (A y).toLinearMap =
      finrank ℂ (LinearMap.range (A y).toLinearMap) := fun y =>
    (LinearMap.IsIdempotentElem.isProj_range (A y).toLinearMap (LinearMap.ext (hAA y))).trace
  have h2 : Continuous fun y => LinearMap.trace ℂ V (A y).toLinearMap :=
    ((LinearMap.trace ℂ V ∘ₗ ContinuousLinearMap.coeLM ℂ).continuous_of_finiteDimensional).comp hA
  simp only [h1] at h2
  have h3 : Continuous fun y => finrank ℂ (LinearMap.range (A y).toLinearMap) :=
    Nat.isClosedEmbedding_coe_real.continuous_iff.2 ((Complex.continuous_re.comp h2).congr
      fun y => Complex.natCast_re _)
  exact hs.constant h3.continuousOn hy hy'

/-- A field of complex linear maps on `ℂ ^ n` is smooth if its values on the basis are. -/
theorem contMDiff_clm_of_single {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {F : N → (Fin n → ℂ) →L[ℂ] W}
    (hF : ∀ k, ContMDiff K 𝓘(ℝ, W) ∞ fun q => F q (Pi.single k 1)) :
    ContMDiff K 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] W) ∞ F := by
  have h1 : F = fun q => ∑ k, ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) W
      (ContinuousLinearMap.proj k) (F q (Pi.single k 1)) := funext fun q => by
    refine ContinuousLinearMap.ext fun x => ?_
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_one (x k), ← smul_eq_mul, Pi.single_smul, map_smul]
    simp
  rw [h1]
  exact ContMDiff.sum fun k _ => ((ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) W
    (ContinuousLinearMap.proj k)).restrictScalars ℝ).contDiff.contMDiff.comp (hF k)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {π : S → E →L[ℝ] E} {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E}

/-- Complex linear fields along the curve in coordinates. -/
theorem IsSplitting.exists_coordinates (h : IsSplitting J i u π a b) {L : S → E →L[ℝ] E}
    (hL : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => L p (w p))
    (hLJ : ∀ p v, L p (structureAt J (u p) v) = structureAt J (u p) (L p v)) :
    ∃ T : S → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ∞ T ∧
        ∀ p x, T p x = a p (L p (b p x)) := by
  let T : S → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := fun p =>
    { toFun := fun x => a p (L p (b p x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun c x => by
        have h1 : ∀ x : Fin n → ℂ, c • x = c.re • x + c.im • Complex.I • x := fun x => by
          conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
          rfl
        simp only [h1, map_add, map_smul, h.apply_I_smul, hLJ, h.apply_structure, RingHom.id_apply]
      cont := (a p).continuous.comp ((L p).continuous.comp (b p).continuous) }
  exact ⟨T, contMDiff_clm_of_single fun k => h.contMDiff _ (hL _ (h.isSmoothAlong _
    contMDiff_const)), fun _ _ => rfl⟩

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Tangent vectors of the threefold are combinations of the vectors of a frame. -/
theorem exists_eq_sum_frameVector (i : M → X) (F : OrientedFrameBundle o)
    (v : EuclideanSpace ℝ (Fin 3)) : ∃ c : Fin 3 → ℝ,
      threefoldDeriv (E := E) i F.1.1 v = ∑ k, c k • frameVector i F k := by
  obtain ⟨b, -, hb⟩ := F.2
  let b' : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    b.reindex (finCongr finrank_euclideanSpace_fin)
  have h1 : ∀ k, threefoldDeriv (E := E) i F.1.1 (b' k) = frameVector i F k := fun k => by
    refine congrArg (threefoldDeriv (E := E) i F.1.1) ?_
    show b.reindex _ k = _
    rw [Basis.reindex_apply]
    exact (congrArg (fun t : TangentBundle (𝓡 3) M => (t.2 : EuclideanSpace ℝ (Fin 3)))
      (hb _)).symm
  refine ⟨fun k => b'.repr v k, ?_⟩
  conv_lhs => rw [← b'.sum_repr v, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, h1]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The tangent vectors of the threefold span the tangent spaces of the manifold. -/
theorem IsBorderedCurve.exists_eq_add_structure [FiniteDimensional ℝ E] (hu : IsBorderedCurve J i u)
    (m : M) (v : E) : ∃ w w', v = threefoldDeriv (E := E) i m w +
      structureAt J (i m) (threefoldDeriv i m w') := by
  let d := (threefoldDeriv (E := E) i m).toLinearMap
  let L : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E :=
    d.coprod ((structureAt J (i m)).toLinearMap ∘ₗ d)
  have h1 : Injective L := (injective_iff_map_eq_zero L).2 fun x hx => by
    have h2 : threefoldDeriv (E := E) i m x.1 =
        structureAt J (i m) (threefoldDeriv i m (-x.2)) := by
      rw [map_neg, map_neg]
      exact eq_neg_of_add_eq_zero_left hx
    have h3 := hu.isTotallyReal m _ _ h2
    have h4 := congrArg (structureAt J (i m)) h2.symm
    rw [structureAt_structureAt hu.isAlmostComplexStructure, h3, map_zero, map_zero, neg_eq_zero,
      ← map_zero (threefoldDeriv (E := E) i m)] at h4
    exact Prod.ext h3 (neg_eq_zero.1 (hu.injective_threefoldDeriv m h4))
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [hu.finrank_eq, finrank_prod, finrank_euclideanSpace_fin])).1 h1 v
  exact ⟨x.1, x.2, hx.symm⟩

variable {I : S → E →L[ℝ] E} {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- The first vectors of the frames are tangent to the curve. -/
theorem IsFrameFor.apply_frameVector_zero (hf : IsFrameFor (E := E) i closes u f)
    (hI : IsNormalRotation J u I) (h : IsSplitting J i u (fun p => -(I p).comp (I p)) a b)
    (p : (𝓡∂ 2).boundary S) : a p (frameVector i (f p) 0) = 0 := by
  obtain ⟨-, r, -, hr⟩ := hf.1 p
  have h1 : I p (frameVector i (f p) 0) = 0 := (hI.2 p _).1.2 ⟨_, hr.symm⟩
  rw [← h.apply_proj]
  show a p (-I p (I p _)) = 0
  rw [h1, map_zero, neg_zero, map_zero]

/-- In coordinates the rotation `I` is multiplication by `i` on the line of `z` and by `-i` on the
kernel of `μ`, on components with boundary.  For the frames `f = (τ, ξ, ν)` along the boundary the
vector `z` is `ξ - i ν` there, and its conjugate is in the kernel of `μ`. -/
structure IsAdaptedLine (i : M → X) (I : S → E →L[ℝ] E) (a : S → E →L[ℝ] (Fin n → ℂ))
    (b : S → (Fin n → ℂ) →L[ℝ] E) (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o))
    (z : S → Fin n → ℂ) (μ : S → (Fin n → ℂ) →L[ℂ] ℂ) : Prop where
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z
  contMDiff_form : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] ℂ) ∞ μ
  apply_apply : ∀ p, a p (b p (z p)) = z p
  form_apply : ∀ p, μ p (z p) = 1
  eq_bundleMap : ∀ p, ¬ Disjoint (connectedComponent p) ((𝓡∂ 2).boundary S) →
    ∀ v, I p v = bundleMap a b (lineTurn (z p) (μ p)) p v
  form_star : ∀ p : (𝓡∂ 2).boundary S, μ p (star (z p)) = 0
  eq_sub : ∀ p : (𝓡∂ 2).boundary S,
    z p = a p (frameVector i (f p) 1) - Complex.I • a p (frameVector i (f p) 2)

namespace IsAdaptedLine

variable {z : S → Fin n → ℂ} {μ : S → (Fin n → ℂ) →L[ℂ] ℂ}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
theorem ne_zero (hz : IsAdaptedLine i I a b f z μ) (p : S) : z p ≠ 0 := fun h => by
  have h1 := hz.form_apply p
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The conjugate vector at the boundary. -/
theorem star_eq (hz : IsAdaptedLine i I a b f z μ) (h : IsSplitting J i u π a b)
    (hf : IsFrameFor (E := E) i closes u f) (p : (𝓡∂ 2).boundary S) : star (z p) =
      a p (frameVector i (f p) 1) + Complex.I • a p (frameVector i (f p) 2) := by
  have h1 : ∀ k, star (a p (frameVector i (f p) k)) = a p (frameVector i (f p) k) := fun k =>
    h.star_apply p p.2 _ (hf.1 p).1 _
  rw [hz.eq_sub, star_sub, star_smul, h1, h1, Complex.star_def, Complex.conj_I]
  module

/-- Combinations of the last vectors of the frames. -/
theorem smul_add_smul (hz : IsAdaptedLine i I a b f z μ) (h : IsSplitting J i u π a b)
    (hf : IsFrameFor (E := E) i closes u f) (p : (𝓡∂ 2).boundary S) (s t : ℝ) :
    s • a p (frameVector i (f p) 1) + t • a p (frameVector i (f p) 2) =
      (⟨s / 2, t / 2⟩ : ℂ) • z p + star ((⟨s / 2, t / 2⟩ : ℂ) • z p) := by
  rw [star_smul, hz.star_eq h hf, hz.eq_sub]
  funext k
  apply Complex.ext <;> simp <;> ring

/-- **The tangent vectors of the threefold** in coordinates. -/
theorem exists_eq (hz : IsAdaptedLine i I a b f z μ) (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) (h : IsSplitting J i u (fun p => -(I p).comp (I p)) a b)
    (hf : IsFrameFor (E := E) i closes u f) (p : (𝓡∂ 2).boundary S) {m : M} (hm : i m = u p)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ c : ℂ, a p (threefoldDeriv i m v) = c • z p + star (c • z p) := by
  obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective (hm.trans (hf.1 p).1.symm)
  obtain ⟨c, hc⟩ := exists_eq_sum_frameVector (E := E) i (f p) v
  refine ⟨_, Eq.trans ?_ (hz.smul_add_smul h hf p (c 1) (c 2))⟩
  rw [hc, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
    hf.apply_frameVector_zero hI h, smul_zero, zero_add]

end IsAdaptedLine

variable [FiniteDimensional ℝ E] [BorderedRiemannSurface S] [CompactSpace S]

/-- **Adapted rotations in coordinates.** -/
theorem IsBorderedCurve.exists_isAdaptedLine (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) (hf : IsFrameFor (E := E) i closes u f)
    (hA : IsAdapted J u i I f) (h : IsSplitting J i u (fun p => -(I p).comp (I p)) a b) :
    ∃ z μ, IsAdaptedLine i I a b f z μ := by
  obtain ⟨hA0, hA1, e, he, heI, heb⟩ := hA
  have hJJ : ∀ p v, structureAt J (u p) (structureAt J (u p) v) = -v := fun p v =>
    structureAt_structureAt hu.isAlmostComplexStructure _ v
  have hbe : ∀ p, b p (a p (e p)) = e p := fun p => by
    rw [h.apply_apply]
    show -I p (I p (e p)) = e p
    rw [(heI p).2, (hI.2 p _).2.2, (heI p).2, hJJ, neg_neg]
  -- the projection to the line
  let L : S → E →L[ℝ] E := fun p =>
    (1 / 2 : ℝ) • (-(I p).comp (I p) - (structureAt J (u p)).comp (I p))
  have hL : ∀ p v, L p v = (1 / 2 : ℝ) • (-I p (I p v) - structureAt J (u p) (I p v)) :=
    fun p v => rfl
  have hLs : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => L p (w p) := fun w hw => by
    have h1 := contMDiff_field_smul (1 / 2) (contMDiff_field_add
      (contMDiff_field_smul (-1) (hI.1 _ (hI.1 w hw)))
      (contMDiff_field_smul (-1) (isSmoothAlong_structureAt hu (hI.1 w hw))))
    simp only [neg_one_smul, ← sub_eq_add_neg] at h1
    exact h1
  have hLJ : ∀ p v, L p (structureAt J (u p) v) = structureAt J (u p) (L p v) := fun p v => by
    rw [hL, hL, (hI.2 p _).2.2, (hI.2 p _).2.2, map_smul, map_sub, map_neg]
  have hIL : ∀ p v, I p (I p (L p v)) = -L p v ∧ structureAt J (u p) (I p (L p v)) = -L p v :=
    fun p v => by
      simp only [hL, map_smul, map_sub, map_neg, (hI.2 p _).2.2, (hI.2 p _).2.1, hJJ]
      constructor <;> module
  have hLπ : ∀ p v, L p (-I p (I p v)) = L p v := fun p v => by
    rw [hL, hL, map_neg, (hI.2 p v).2.1, neg_neg]
  have hLe : ∀ p, L p (e p) = e p := fun p => by
    rw [hL, (heI p).2, (hI.2 p _).2.2, (heI p).2, hJJ]
    module
  obtain ⟨A, hA, hAa⟩ := h.exists_coordinates hLs hLJ
  have hAv : ∀ p v, A p (a p v) = a p (L p v) := fun p v => by
    rw [hAa, h.apply_apply]
    exact congrArg (a p) (hLπ p v)
  have hAz : ∀ p, A p (a p (e p)) = a p (e p) := fun p => by rw [hAv, hLe]
  have hAA : ∀ p x, A p (A p x) = A p x := fun p x => by
    rw [hAa p x, hAv, hL, (hIL p _).1, (hIL p _).2]
    congr 1
    module
  have hz0 : ∀ p, a p (e p) ≠ 0 := fun p h0 => (heI p).1 (by rw [← hbe, h0, map_zero])
  -- the boundary
  have hbd : ∀ p : (𝓡∂ 2).boundary S, L p (frameVector i (f p) 0) = 0 ∧
      L p (frameVector i (f p) 1) = (1 / 2 : ℝ) • e p ∧
      L p (frameVector i (f p) 2) = (1 / 2 : ℝ) • structureAt J (u p) (e p) := fun p => by
    obtain ⟨-, r, -, hr⟩ := hf.1 p
    have h1 : I p (frameVector i (f p) 0) = 0 := (hI.2 p _).1.2 ⟨_, hr.symm⟩
    have h2 := hA1 p
    have h3 : I p (frameVector i (f p) 2) = I p (I p (frameVector i (f p) 1)) := by
      rw [h2, map_neg, (hI.2 p _).2.1, neg_neg]
    have h4 : I p (I p (frameVector i (f p) 2)) = -I p (frameVector i (f p) 1) := by
      rw [h2, neg_neg]
    have h5 : e p = -I p (I p (frameVector i (f p) 1)) -
        structureAt J (u p) (I p (frameVector i (f p) 1)) := by
      rw [heb, map_sub, map_sub, (hI.2 p _).2.2, (hI.2 p _).2.2, h4, map_neg]
      abel
    refine ⟨by rw [hL, h1, map_zero, map_zero, neg_zero, sub_zero, smul_zero], by rw [hL, h5], ?_⟩
    rw [hL, h4, h3, h5, map_sub, map_neg, hJJ]
    module
  have hLv : ∀ (p : (𝓡∂ 2).boundary S) (v : EuclideanSpace ℝ (Fin 3)), ∃ c : ℂ,
      a p (L p (threefoldDeriv i (f p).1.1 v)) = c • a p (e p) := fun p v => by
    obtain ⟨c, hc⟩ := exists_eq_sum_frameVector (E := E) i (f p) v
    obtain ⟨h0, h1, h2⟩ := hbd p
    refine ⟨⟨c 1 / 2, c 2 / 2⟩, ?_⟩
    simp only [hc, Fin.sum_univ_three, map_add, map_smul, h0, h1, h2, smul_zero, zero_add,
      h.apply_structure]
    funext k
    apply Complex.ext <;> simp <;> ring
  have hbA : ∀ (p : (𝓡∂ 2).boundary S) (x : Fin n → ℂ), ∃ c : ℂ, A p x = c • a p (e p) :=
    fun p x => by
      obtain ⟨w, w', hw⟩ := hu.exists_eq_add_structure (f p).1.1 (b p x)
      obtain ⟨c, hc⟩ := hLv p w
      obtain ⟨c', hc'⟩ := hLv p w'
      refine ⟨c + Complex.I * c', ?_⟩
      rw [hAa, hw, (hf.1 p).1, map_add, map_add, hLJ, h.apply_structure, hc, hc', add_smul,
        mul_smul]
  have hUA : ∀ p, ¬ Disjoint (connectedComponent p) ((𝓡∂ 2).boundary S) → ∀ x, ∃ c : ℂ,
      c • a p (e p) = A p x := fun p hp x => by
    obtain ⟨q, hq, hqS⟩ := not_disjoint_iff.1 hp
    have h1 := finrank_range_eq_of_isPreconnected hA.continuous hAA
      isPreconnected_connectedComponent (mem_connectedComponent (x := p)) hq
    have h2 : LinearMap.range (A q).toLinearMap ≤ Submodule.span ℂ {a q (e q)} := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨c, hc⟩ := hbA ⟨q, hqS⟩ y
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
    have h3 := (Submodule.finrank_mono h2).trans_eq (finrank_span_singleton (hz0 q))
    rw [← h1] at h3
    have h4 : Submodule.span ℂ {a p (e p)} ≤ LinearMap.range (A p).toLinearMap :=
      (Submodule.span_singleton_le_iff_mem _ _).2 (LinearMap.mem_range.2 ⟨_, hAz p⟩)
    have h5 := Submodule.eq_of_le_of_finrank_le h4
      (h3.trans_eq (finrank_span_singleton (hz0 p)).symm)
    exact Submodule.mem_span_singleton.1 (h5 ▸ LinearMap.mem_range.2 ⟨x, rfl⟩)
  have hzs := h.contMDiff e he
  have hzf : ∀ p : (𝓡∂ 2).boundary S, a p (e p) =
      a p (frameVector i (f p) 1) - Complex.I • a p (frameVector i (f p) 2) := fun p => by
    rw [heb, ← h.apply_structure, ← map_sub]
    exact h.apply_proj p _
  obtain ⟨θ, hθ, hθz, -⟩ := exists_form_apply_eq_one hzs hzs hz0 isClosed_empty fun _ => False.elim
  refine ⟨fun p => a p (e p), fun p => (θ p).comp (A p), hzs,
    ((isBoundedBilinearMap_comp (𝕜 := ℂ)).contDiff.restrict_scalars ℝ).contMDiff.comp
      (hθ.prodMk_space hA), fun p => by rw [hbe], fun p => ?_, fun p hp v => ?_, fun p => ?_, hzf⟩
  · exact (congrArg (θ p) (hAz p)).trans (hθz p)
  · obtain ⟨c, hc⟩ := hUA p hp (a p v)
    have h1 : θ p (A p (a p v)) • a p (e p) = A p (a p v) := by
      rw [← hc, map_smul, hθz, smul_eq_mul, mul_one]
    show _ = b p (lineTurn _ _ _)
    rw [lineTurn_apply, h.apply_I_smul]
    show I p v = structureAt J (u p) (b p ((2 * θ p (A p (a p v))) • a p (e p) - a p v))
    rw [mul_smul, h1, two_smul, map_sub, map_add, hAv, h.apply_apply, h.apply_apply]
    show I p v = structureAt J (u p) (-I p (I p (L p v)) + -I p (I p (L p v)) - -I p (I p v))
    rw [(hIL p v).1, neg_neg, hL]
    simp only [map_add, map_smul, map_sub, map_neg, hJJ]
    module
  · have hm : ∀ k, star (a p (frameVector i (f p) k)) = a p (frameVector i (f p) k) := fun k =>
      h.star_apply p p.2 _ (hf.1 p).1 _
    have h1 : star (a p (e p)) =
        a p (frameVector i (f p) 1) + Complex.I • a p (frameVector i (f p) 2) := by
      rw [hzf, star_sub, star_smul, hm, hm]
      simp
    obtain ⟨-, h2, h3⟩ := hbd p
    show θ p (A p (star (a p (e p)))) = 0
    rw [h1, map_add, map_smul, hAv, hAv, h2, h3, map_smul, map_smul, h.apply_structure,
      smul_comm, smul_smul, Complex.I_mul_I, ← smul_add, neg_one_smul, add_neg_cancel, smul_zero,
      map_zero]

end BareCurves
