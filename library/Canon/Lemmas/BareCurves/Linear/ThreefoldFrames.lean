/-
Frames of a threefold along the boundary of a holomorphic curve.
-/
import Canon.Lemmas.BareCurves.Linear.Curve
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.Manifold.FrameShearHomotopy
import Canon.Lemmas.Manifold.FrameSignFlip
import Canon.Lemmas.Manifold.FrameVectorHomotopy
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Frames of a threefold along a curve

Let a holomorphic curve have its boundary on an embedded oriented threefold.  Smooth fields along
the curve that are tangent to the threefold at the boundary give continuous tangent vectors of the
threefold, and positive frames are an open condition on them.

## Main results

* `BareCurves.isInducing_tangentMap`: the differential of an immersion that is an embedding.
* `BareCurves.eventually_isOrientedFrame`: positive frames are an open condition.
* `BareCurves.exists_frameMap`, `BareCurves.isOpen_setOf_frame`,
  `BareCurves.exists_frame_of_preconnectedSpace`: frames that are given by continuous fields.
* `BareCurves.IsBorderedCurve.exists_frames`: frames that are given by smooth fields.
* `BareCurves.IsBorderedCurve.eventually_exists_frame`,
  `BareCurves.IsBorderedCurve.convex_setOf_frame`, `BareCurves.exists_frame`: the last vectors of
  positive frames.
-/

open Filter Function Manifold Module Set SkeinCount Topology
open scoped ContDiff

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {e : M → M'}

/-- The differential of an immersion that is an embedding is an embedding of the tangent bundles. -/
theorem isInducing_tangentMap (he : IsInducing e)
    (hc : ContMDiff I I' 1 e) (hinj : ∀ x, Injective (mfderiv I I' e x)) :
    IsInducing (tangentMap I I' e) := by
  refine isInducing_iff_nhds.2 fun v => le_antisymm
    (map_le_iff_le_comap.1 (hc.continuous_tangentMap le_rfl).continuousAt) ?_
  have hT : Tendsto (tangentMap I I' e)
      (comap (tangentMap I I' e) (𝓝 (tangentMap I I' e v))) (𝓝 (tangentMap I I' e v)) :=
    tendsto_comap
  obtain ⟨hT1, hT2⟩ := ((trivializationAt E' (TangentSpace I') (e v.1)).tendsto_nhds_iff
    (FiberBundle.mem_trivializationAt_proj_source (x := tangentMap I I' e v))).1 hT
  have hproj : Tendsto (fun u : TangentBundle I M => u.1)
      (comap (tangentMap I I' e) (𝓝 (tangentMap I I' e v))) (𝓝 v.1) := by
    rw [he.nhds_eq_comap, tendsto_comap_iff]
    exact hT1
  refine tendsto_id'.1 (((trivializationAt E (TangentSpace I) v.1).tendsto_nhds_iff
    (FiberBundle.mem_trivializationAt_proj_source (x := v))).2 ⟨hproj, ?_⟩)
  let L : M → E →L[ℝ] E' := inTangentCoordinates I I' id e (mfderiv I I' e) v.1
  have hL : ContinuousAt L v.1 := ((hc v.1).mfderiv_const (m := 0) (by simp)).continuousAt
  have hval : ∀ u : TangentBundle I M, u.1 ∈ (chartAt H v.1).source →
      e u.1 ∈ (chartAt H' (e v.1)).source →
      L u.1 ((trivializationAt E (TangentSpace I) v.1) u).2 =
        ((trivializationAt E' (TangentSpace I') (e v.1)) (tangentMap I I' e u)).2 := by
    intro u hu hu'
    show inTangentCoordinates I I' id e (mfderiv I I' e) v.1 u.1 _ = _
    rw [inTangentCoordinates_eq id e (fun x => mfderiv I I' e x) hu hu']
    show tangentCoordChange I' (e u.1) (e v.1) (e u.1) (mfderiv I I' e u.1
      (tangentCoordChange I v.1 u.1 u.1 (tangentCoordChange I u.1 v.1 u.1 u.2))) =
        tangentCoordChange I' (e u.1) (e v.1) (e u.1) (mfderiv I I' e u.1 u.2)
    refine congrArg (fun a : E => tangentCoordChange I' (e u.1) (e v.1) (e u.1)
      (mfderiv I I' e u.1 a)) ?_
    refine (tangentCoordChange_comp (z := u.1) ⟨⟨mem_extChartAt_source _, ?_⟩,
      mem_extChartAt_source _⟩).trans (tangentCoordChange_self (mem_extChartAt_source _))
    rw [extChartAt_source]
    exact hu
  have hL0 : L v.1 = (mfderiv I I' e v.1 : E →L[ℝ] E') := by
    refine ContinuousLinearMap.ext fun w => ?_
    show inTangentCoordinates I I' id e (mfderiv I I' e) v.1 v.1 w = _
    rw [inTangentCoordinates_eq id e (fun x => mfderiv I I' e x) (mem_chart_source H v.1)
      (mem_chart_source H' (e v.1))]
    show tangentCoordChange I' (e v.1) (e v.1) (e v.1) (mfderiv I I' e v.1
      (tangentCoordChange I v.1 v.1 v.1 w)) = mfderiv I I' e v.1 w
    rw [tangentCoordChange_self (mem_extChartAt_source _)]
    exact tangentCoordChange_self (mem_extChartAt_source _)
  -- a left inverse of the differential at the point inverts it up to a unit nearby
  obtain ⟨B, hB⟩ := (L v.1 : E →ₗ[ℝ] E').exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (by
      rw [hL0]
      exact hinj v.1))
  let B' : E' →L[ℝ] E := LinearMap.toContinuousLinearMap B
  have hG : ContinuousAt (fun x => B'.comp (L x)) v.1 := continuousAt_const.clm_comp hL
  have hG0 : B'.comp (L v.1) = 1 := ContinuousLinearMap.ext fun v => LinearMap.congr_fun hB v
  have hunit : ∀ᶠ x in 𝓝 v.1, IsUnit (B'.comp (L x)) := hG.eventually
    (Units.isOpen.mem_nhds (hG0 ▸ isUnit_one : IsUnit (B'.comp (L v.1))))
  have hinv : ContinuousAt (fun x => Ring.inverse (B'.comp (L x))) v.1 := by
    refine ContinuousAt.comp (g := Ring.inverse) ?_ hG
    rw [hG0]
    exact (contDiffAt_ringInverse ℝ (n := 0) (1 : (E →L[ℝ] E)ˣ)).continuousAt
  have hev : ∀ᶠ u in comap (tangentMap I I' e) (𝓝 (tangentMap I I' e v)),
      ((trivializationAt E (TangentSpace I) v.1) u).2 =
        Ring.inverse (B'.comp (L u.1)) (B' ((trivializationAt E' (TangentSpace I') (e v.1))
          (tangentMap I I' e u)).2) := by
    filter_upwards [hproj.eventually (chart_source_mem_nhds H v.1),
      hproj.eventually (hc.continuous.continuousAt.preimage_mem_nhds
        (chart_source_mem_nhds H' (e v.1))), hproj.eventually hunit] with u hu hu' hLu
    rw [← hval u hu hu']
    exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ hLu) _).symm
  have hlim := (hinv.tendsto.comp hproj).prodMk_nhds ((B'.continuous.tendsto _).comp hT2)
  have happ : Continuous fun z : (E →L[ℝ] E) × E => z.1 z.2 := isBoundedBilinearMap_apply.continuous
  refine Tendsto.congr' (hev.mono fun u hu => hu.symm) ?_
  have hv : ((trivializationAt E (TangentSpace I) v.1) v).2 = Ring.inverse (B'.comp (L v.1))
      (B' ((trivializationAt E' (TangentSpace I') (e v.1)) (tangentMap I I' e v)).2) := by
    rw [← hval v (mem_chart_source H v.1) (mem_chart_source H' (e v.1))]
    exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ hunit.self_of_nhds) _).symm
  show Tendsto _ _ (𝓝 ((trivializationAt E (TangentSpace I) v.1) v).2)
  rw [hv]
  exact (happ.tendsto _).comp hlim

/-- **Positive frames are an open condition.** -/
theorem eventually_isOrientedFrame {Y : Type*} [TopologicalSpace Y] {o : Manifold.Orientation I M}
    {y₀ : Y} {m : Y → M} (hm : ContinuousAt m y₀)
    {F : ∀ y, Fin (finrank ℝ E) → TangentSpace I (m y)}
    (hF : ∀ k, ContinuousAt (fun y => (⟨m y, F y k⟩ : TangentBundle I M)) y₀)
    (h : IsOrientedFrame o (m y₀, fun k => ⟨m y₀, F y₀ k⟩)) :
    ∀ᶠ y in 𝓝 y₀, IsOrientedFrame o (m y, fun k => ⟨m y, F y k⟩) := by
  obtain ⟨b, hb, hbF⟩ := h
  let b₁ : Basis (Fin (finrank ℝ E)) ℝ E := b
  let c : Y → Fin (finrank ℝ E) → E := fun y k =>
    tangentCoordChange I (m y) (m y₀) (m y) (F y k)
  have hc : ∀ k, ContinuousAt (fun y => c y k) y₀ := fun k => by
    have h1 := ((trivializationAt E (TangentSpace I) (m y₀)).tendsto_nhds_iff
      (FiberBundle.mem_trivializationAt_proj_source
        (x := (⟨m y₀, F y₀ k⟩ : TangentBundle I M)))).1 (hF k)
    exact h1.2
  have hc0 : c y₀ = b₁ := funext fun k =>
    (tangentCoordChange_self (mem_extChartAt_source _)).trans
      (eq_of_heq (Bundle.TotalSpace.mk.inj (hbF k)).2)
  have hdet : ∀ᶠ y in 𝓝 y₀, 0 < b₁.det (c y) := by
    have h1 : Continuous fun v : Fin (finrank ℝ E) → E => b₁.det v := by
      simp only [Basis.det_apply]
      exact Continuous.matrix_det (continuous_matrix fun i j =>
        (b₁.coord i).continuous_of_finiteDimensional.comp (continuous_apply j))
    have h2 : ContinuousAt (fun y => b₁.det (c y)) y₀ :=
      h1.continuousAt.comp (continuousAt_pi.2 hc)
    refine h2.eventually (lt_mem_nhds ?_)
    show 0 < b₁.det (c y₀)
    rw [hc0, b₁.det_self]
    exact one_pos
  filter_upwards [hdet, hm.eventually (o.locally_const (m y₀))] with y hy hA
  obtain ⟨A, hA, hAo⟩ := hA
  obtain ⟨b', hb', hb''⟩ := b₁.exists_basis_of_det_pos hy
  let B : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (m y₀)) := b'
  refine ⟨B.map A.symm, ?_, fun k => congrArg (Bundle.TotalSpace.mk (m y)) ?_⟩
  · have h1 : B.orientation = b.orientation := hb'
    rw [Basis.orientation_map, h1, hb, ← hAo, ← Orientation.map_symm, Equiv.symm_apply_apply]
  · rw [Basis.map_apply, LinearEquiv.eq_symm_apply, hA]
    exact (congrFun hb'' k).symm

omit [FiniteDimensional ℝ E] in
/-- All but one of the vectors of a basis of a tangent space are vectors of a positive frame. -/
theorem exists_frame_eq_off (o : Manifold.Orientation I M) {x : M}
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (k₀ : Fin (finrank ℝ E)) :
    ∃ F : OrientedFrameBundle o, F.1.1 = x ∧ ∀ k ≠ k₀, F.1.2 k = ⟨x, b k⟩ := by
  rcases b.orientation_eq_or_eq_neg (o.toFun x) with h | h
  · exact ⟨⟨(x, fun k => ⟨x, b k⟩), b, h.symm, fun _ => rfl⟩, rfl, fun _ _ => rfl⟩
  · refine ⟨⟨(x, fun k => ⟨x, b.unitsSMul (Function.update 1 k₀ (-1)) k⟩), _, ?_, fun _ => rfl⟩,
      rfl, fun k hk => ?_⟩
    · exact (b.orientation_neg_single k₀).trans h.symm
    · show (⟨x, _⟩ : TangentBundle I M) = _
      rw [Basis.unitsSMul_apply, Function.update_of_ne hk, Pi.one_apply, one_smul]

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
include hi

omit [FiniteDimensional ℝ E] in
/-- The differential of the threefold is injective. -/
theorem injective_threefoldDeriv (m : M) : Injective (threefoldDeriv (E := E) i m) :=
  (hi.isImmersion.isImmersionAt m).injective_mfderiv (by simp)

omit [FiniteDimensional ℝ E] in
/-- A frame of the threefold is determined by its vectors in the manifold. -/
theorem frame_eq {o : Manifold.Orientation (𝓡 3) M} (F : OrientedFrameBundle o) {m : M}
    (hm : i F.1.1 = i m) {v : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ k, frameVector (E := E) i F k = threefoldDeriv i m (v k)) :
    F.1 = (m, fun k => ⟨m, v (finCongr finrank_euclideanSpace_fin k)⟩) := by
  obtain ⟨⟨x, w⟩, b, hb, hw⟩ := F
  obtain rfl : x = m := hi.isEmbedding.injective hm
  refine Prod.ext rfl (funext fun k => (hw k).trans (congrArg (Bundle.TotalSpace.mk x) ?_))
  exact injective_threefoldDeriv hi x ((congrArg (fun t : TangentBundle (𝓡 3) M =>
    threefoldDeriv (E := E) i x (t.2 : EuclideanSpace ℝ (Fin 3))) (hw k)).symm.trans
      (hv (finCongr finrank_euclideanSpace_fin k)))

variable {Y : Type*} [TopologicalSpace Y]

/-- Continuous fields that are tangent to the threefold are continuous there. -/
theorem continuous_threefoldVector {m : Y → M} {v : Y → EuclideanSpace ℝ (Fin 3)}
    (h : Continuous fun y =>
      (⟨i (m y), threefoldDeriv (E := E) i (m y) (v y)⟩ : TangentBundle 𝓘(ℝ, E) X)) :
    Continuous fun y => (⟨m y, v y⟩ : TangentBundle (𝓡 3) M) :=
  (isInducing_tangentMap hi.isEmbedding.isInducing (hi.contMDiff.of_le (by simp))
    (injective_threefoldDeriv hi)).continuous_iff.2 h

variable {o : Manifold.Orientation (𝓡 3) M} {b : Y → X} {w : Fin 3 → Y → E}
  (hw : ∀ k, Continuous fun y => (⟨b y, w k y⟩ : TangentBundle 𝓘(ℝ, E) X))
include hw

/-- **Positive frames** are continuous if their vectors are. -/
theorem exists_frameMap (h : ∀ y, ∃ F : OrientedFrameBundle o,
      i F.1.1 = b y ∧ ∀ k, frameVector i F k = w k y) :
    ∃ f : C(Y, OrientedFrameBundle o), ∀ y, i (f y).1.1 = b y ∧
      ∀ k, frameVector i (f y) k = w k y := by
  choose F hF hFw using h
  have hc : ∀ k : Fin 3, Continuous fun y => (⟨(F y).1.1, (F y).vec
      (finCongr finrank_euclideanSpace_fin.symm k)⟩ : TangentBundle (𝓡 3) M) := fun k =>
    continuous_threefoldVector hi ((hw k).congr fun y => (congrArg₂ _ (hF y) (hFw y k)).symm)
  refine ⟨⟨F, continuous_induced_rng.2 (?_ : Continuous fun y => (F y).1)⟩,
    fun y => ⟨hF y, hFw y⟩⟩
  refine ((FiberBundle.continuous_proj _ _).comp (hc 0)).prodMk (continuous_pi fun k => ?_)
  exact (hc (finCongr finrank_euclideanSpace_fin k)).congr fun y =>
    OrientedFrameBundle.totalSpaceMk_vec (F y) k

/-- **Positive frames are an open condition.** -/
theorem isOpen_setOf_frame (hT : ∀ y, ∃ m, i m = b y ∧
      ∀ k, w k y ∈ range (threefoldDeriv (E := E) i m)) :
    IsOpen {y | ∃ F : OrientedFrameBundle o, i F.1.1 = b y ∧ ∀ k, frameVector i F k = w k y} := by
  choose m hm v hv using hT
  refine isOpen_iff_mem_nhds.2 fun y₀ ⟨F, hF, hFw⟩ => ?_
  have h1 := frame_eq hi F (hF.trans (hm y₀).symm) (v := v y₀) fun k => (hFw k).trans (hv y₀ k).symm
  have hc : ∀ k, Continuous fun y => (⟨m y, v y k⟩ : TangentBundle (𝓡 3) M) := fun k =>
    continuous_threefoldVector hi ((hw k).congr fun y => (congrArg₂ _ (hm y) (hv y k)).symm)
  filter_upwards [eventually_isOrientedFrame (o := o) (y₀ := y₀) (m := m)
    (F := fun y k => v y (finCongr finrank_euclideanSpace_fin k))
    ((FiberBundle.continuous_proj _ _).comp (hc 0)).continuousAt (fun k => (hc _).continuousAt)
    (h1 ▸ F.2)] with y hy
  exact ⟨⟨_, hy⟩, hm _, fun k => hv _ k⟩

omit hw [TopologicalSpace Y] [FiniteDimensional ℝ E] in
/-- Of two frames that differ by the sign of the first vector one is positive. -/
theorem exists_frame_iff_not_neg {x : X} {v : Fin 3 → E} (hv : LinearIndependent ℝ v)
    (hT : ∃ m, i m = x ∧ ∀ k, v k ∈ range (threefoldDeriv (E := E) i m)) :
    (∃ F : OrientedFrameBundle o, i F.1.1 = x ∧ ∀ k, frameVector i F k = v k) ↔
      ¬ ∃ F : OrientedFrameBundle o, i F.1.1 = x ∧
        ∀ k, frameVector i F k = (![-v 0, v 1, v 2] : Fin 3 → E) k := by
  obtain ⟨m, rfl, hm⟩ := hT
  choose a ha using hm
  set e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) with he
  have ha' : LinearIndependent ℝ a :=
    .of_comp (threefoldDeriv (E := E) i m).toLinearMap (by convert hv using 1; exact funext ha)
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (basisOfLinearIndependentOfCardEqFinrank ha' (by simp)).reindex e.symm
  have hb (k : Fin 3) : b₀ (e.symm k) = a k := by
    rw [Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) m) := b₀
  constructor
  · rintro ⟨F, hF, hFv⟩ ⟨F', hF', hFv'⟩
    have h1 := frame_eq hi F hF (v := a) fun k => (hFv k).trans (ha k).symm
    have h2 := frame_eq hi F' hF' (v := ![-a 0, a 1, a 2]) fun k => (hFv' k).trans (by
      fin_cases k
      exacts [((map_neg _ _).trans (congrArg Neg.neg (ha 0))).symm, (ha 1).symm, (ha 2).symm])
    refine OrientedFrameBundle.ne_of_vec_eq_neg F F' (e.symm 0) ?_ (fun k hk => ?_)
      (hi.isEmbedding.injective (hF'.trans hF.symm))
    · rw [h1, h2]
      rfl
    · rw [h1, h2]
      obtain ⟨k, rfl⟩ := e.symm.surjective k
      rw [Ne, e.symm.injective.eq_iff] at hk
      change (![-a 0, a 1, a 2] : Fin 3 → EuclideanSpace ℝ (Fin 3)) k = a k
      fin_cases k
      exacts [absurd rfl hk, rfl, rfl]
  · intro h
    rcases b.orientation_eq_or_eq_neg (o.toFun m) with h' | h'
    · refine ⟨⟨(m, fun k => ⟨m, b k⟩), b, h'.symm, fun _ => rfl⟩, rfl, fun k => ?_⟩
      exact (congrArg (threefoldDeriv (E := E) i m) (hb k)).trans (ha k)
    · refine absurd ⟨⟨(m, fun k => ⟨m, b.unitsSMul (Function.update 1 (e.symm 0) (-1)) k⟩), _,
        (b.orientation_neg_single _).trans h'.symm, fun _ => rfl⟩, rfl, fun k => ?_⟩ h
      change threefoldDeriv (E := E) i m (b₀.unitsSMul _ (e.symm k)) = _
      rw [Basis.unitsSMul_apply, hb]
      by_cases hk : k = 0
      · subst hk
        rw [Function.update_self, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul,
          map_neg, ha]
        rfl
      · rw [Function.update_of_ne (e.symm.injective.ne hk), Pi.one_apply, one_smul, ha]
        fin_cases k
        exacts [absurd rfl hk, rfl, rfl]

/-- Independent vectors over a connected space are positive frames at all points or at none. -/
theorem exists_frame_of_preconnectedSpace [PreconnectedSpace Y] (hT : ∀ y, ∃ m, i m = b y ∧
      ∀ k, w k y ∈ range (threefoldDeriv (E := E) i m))
    (hl : ∀ y, LinearIndependent ℝ fun k => w k y) {y₀ : Y}
    (h : ∃ F : OrientedFrameBundle o, i F.1.1 = b y₀ ∧ ∀ k, frameVector i F k = w k y₀) (y : Y) :
    ∃ F : OrientedFrameBundle o, i F.1.1 = b y ∧ ∀ k, frameVector i F k = w k y := by
  let w' : Fin 3 → Y → E := ![fun y => -w 0 y, w 1, w 2]
  have hb : Continuous b := (FiberBundle.continuous_proj _ _).comp (hw 0)
  have hw' (k) : Continuous fun y => (⟨b y, w' k y⟩ : TangentBundle 𝓘(ℝ, E) X) := by
    have h0 := Bundle.continuous_totalSpace_smul_add_smul (F := E) (E := TangentSpace 𝓘(ℝ, E)) hb
      (continuous_const (y := (-1 : ℝ))) (continuous_const (y := (0 : ℝ))) (hw 0) (hw 0)
    fin_cases k
    · refine h0.congr fun y => congrArg (Bundle.TotalSpace.mk (b y)) ?_
      change (-1 : ℝ) • w 0 y + (0 : ℝ) • w 0 y = -w 0 y
      module
    exacts [hw 1, hw 2]
  have h1 := isOpen_setOf_frame (o := o) hi hw hT
  have h2 := isOpen_setOf_frame (o := o) hi hw' fun y => by
    obtain ⟨m, hm, h⟩ := hT y
    refine ⟨m, hm, fun k => ?_⟩
    fin_cases k
    · obtain ⟨a, ha⟩ := h 0
      exact ⟨-a, (map_neg _ _).trans (congrArg Neg.neg ha)⟩
    exacts [h 1, h 2]
  have h3 : {y | ∃ F : OrientedFrameBundle o, i F.1.1 = b y ∧ ∀ k, frameVector i F k = w' k y}ᶜ =
      {y | ∃ F : OrientedFrameBundle o, i F.1.1 = b y ∧ ∀ k, frameVector i F k = w k y} := by
    ext y
    refine Iff.trans (not_congr (exists_congr fun F => and_congr_right fun _ =>
      forall_congr' fun k => ?_)) (exists_frame_iff_not_neg hi (hl y) (hT y)).symm
    fin_cases k <;> rfl
  exact (IsClopen.eq_univ ⟨h3 ▸ h2.isClosed_compl, h1⟩ ⟨y₀, h⟩).ge (mem_univ y)

end Maps

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}

/-- The differential of the threefold is injective. -/
theorem IsBorderedCurve.injective_threefoldDeriv (hu : IsBorderedCurve J i u) (m : M) :
    Injective (threefoldDeriv (E := E) i m) :=
  (injective_iff_map_eq_zero _).2 fun v hv => hu.isTotallyReal m v 0 (by
    rw [hv, map_zero, map_zero])

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A frame of the threefold is determined by its vectors in the manifold. -/
theorem IsBorderedCurve.frame_eq (hu : IsBorderedCurve J i u) (F : OrientedFrameBundle o) {m : M}
    (hm : i F.1.1 = i m) {v : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ k, frameVector (E := E) i F k = threefoldDeriv i m (v k)) :
    F.1 = (m, fun k => ⟨m, v (finCongr finrank_euclideanSpace_fin k)⟩) :=
  BareCurves.frame_eq hu.isSmoothEmbedding F hm hv

variable [FiniteDimensional ℝ E]

/-- **Frames along the boundary** are continuous if their vectors are. -/
theorem IsBorderedCurve.exists_frames (hu : IsBorderedCurve J i u) {w : Fin 3 → S → E}
    (hw : ∀ k, IsSmoothAlong u (w k)) (h : ∀ p ∈ (𝓡∂ 2).boundary S, ∃ F : OrientedFrameBundle o,
      i F.1.1 = u p ∧ ∀ k, frameVector i F k = w k p) :
    ∃ f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o), ∀ p, i (f p).1.1 = u p ∧
      ∀ k, frameVector i (f p) k = w k p :=
  exists_frameMap hu.isSmoothEmbedding (fun k => (hw k).continuous.comp continuous_subtype_val)
    fun p => h p p.2

/-- **Positive frames along the boundary** are an open condition. -/
theorem IsBorderedCurve.eventually_exists_frame (hu : IsBorderedCurve J i u) {w : Fin 3 → S → E}
    (hw : ∀ k, IsSmoothAlong u (w k)) (hT : ∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧
      ∀ k, w k p ∈ range (threefoldDeriv (E := E) i m)) {p₀ : S} (hp₀ : p₀ ∈ (𝓡∂ 2).boundary S)
    (h : ∃ F : OrientedFrameBundle o, i F.1.1 = u p₀ ∧ ∀ k, frameVector i F k = w k p₀) :
    ∀ᶠ p in 𝓝 p₀, p ∈ (𝓡∂ 2).boundary S → ∃ F : OrientedFrameBundle o,
      i F.1.1 = u p ∧ ∀ k, frameVector i F k = w k p := by
  have h1 := (isOpen_setOf_frame (o := o) hu.isSmoothEmbedding
    (fun k => (hw k).continuous.comp continuous_subtype_val) fun p => hT p p.2).mem_nhds
      (x := ⟨p₀, hp₀⟩) h
  rw [nhds_subtype_eq_comap, mem_comap] at h1
  obtain ⟨t, ht, h1⟩ := h1
  filter_upwards [ht] with p hp hpS
  exact h1 (show (⟨p, hpS⟩ : (𝓡∂ 2).boundary S).1 ∈ t from hp)

omit [FiniteDimensional ℝ E] in
/-- The last vectors of positive frames with given first vectors are a convex set. -/
theorem IsBorderedCurve.convex_setOf_frame (hu : IsBorderedCurve J i u) (x : X) (e₀ e₁ : E) :
    Convex ℝ {e : E | ∃ F : OrientedFrameBundle o, i F.1.1 = x ∧
      ∀ k, frameVector i F k = (![e₀, e₁, e] : Fin 3 → E) k} := by
  rintro e ⟨F, hF, hFe⟩ e' ⟨F', hF', hFe'⟩ s t hs ht hst
  have hb : F'.1.1 = F.1.1 := hu.isSmoothEmbedding.isEmbedding.injective (hF'.trans hF.symm)
  let v' : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k =>
    F'.vec (finCongr finrank_euclideanSpace_fin.symm k)
  have hv' : ∀ k, frameVector (E := E) i F' k = threefoldDeriv i F.1.1 (v' k) := fun k =>
    congrArg (fun m => threefoldDeriv (E := E) i m (v' k)) hb
  have h1 := congrArg Prod.snd (hu.frame_eq F' (congrArg i hb) hv')
  set k₂ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 2 with hk₂
  have h0 : ∀ k : Fin 3, k ≠ 2 → ∀ a b : E, (![e₀, e₁, a] : Fin 3 → E) k = ![e₀, e₁, b] k :=
    fun k hk a b => by fin_cases k <;> simp at hk ⊢
  have h2 := OrientedFrameBundle.isOrientedFrame_update_segment F F' k₂ (fun k hk => ?_)
    (w := v' 2) (congrFun h1 k₂).symm ht (by linarith)
  · refine ⟨⟨_, h2⟩, hF, fun k => ?_⟩
    show threefoldDeriv (E := E) i F.1.1 ((Function.update F.1.2 k₂ _
      (finCongr finrank_euclideanSpace_fin.symm k)).2 : EuclideanSpace ℝ (Fin 3)) = _
    by_cases hk : k = 2
    · rw [hk, ← hk₂, Function.update_self]
      refine (map_add (threefoldDeriv (E := E) i F.1.1) _ _).trans ?_
      obtain rfl : s = 1 - t := by linarith
      exact congrArg₂ (· + ·) ((map_smul (threefoldDeriv (E := E) i F.1.1) _ _).trans
        (congrArg ((1 - t) • ·) (hFe 2))) ((map_smul (threefoldDeriv (E := E) i F.1.1) _ _).trans
        (congrArg (t • ·) ((hv' 2).symm.trans (hFe' 2))))
    · rw [Function.update_of_ne fun h => hk ((finCongr
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm).injective h)]
      exact (hFe k).trans (h0 k hk _ _)
  · rw [congrFun h1 k, ← OrientedFrameBundle.totalSpaceMk_vec F k]
    refine congrArg (Bundle.TotalSpace.mk F.1.1) (hu.injective_threefoldDeriv F.1.1 ?_)
    refine (hFe (finCongr finrank_euclideanSpace_fin k)).trans (Eq.trans ?_
      ((hv' (finCongr finrank_euclideanSpace_fin k)).symm.trans (hFe' _)).symm)
    exact h0 _ (fun h => hk ((finCongr
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))).injective h)) _ _

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] in
/-- Two independent vectors of the threefold are the first vectors of a positive frame. -/
theorem exists_frame (i : M → X) (o : Manifold.Orientation (𝓡 3) M)
    {m : M} {v₀ v₁ : EuclideanSpace ℝ (Fin 3)} (h : LinearIndependent ℝ ![v₀, v₁]) :
    ∃ (v₂ : EuclideanSpace ℝ (Fin 3)) (F : OrientedFrameBundle o), F.1.1 = m ∧
      ∀ k, frameVector (E := E) i F k = threefoldDeriv i m ((![v₀, v₁, v₂] : Fin 3 → _) k) := by
  have h2 : 2 < finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  obtain ⟨w, hw⟩ := exists_linearIndependent_snoc_of_lt_finrank h h2
  let b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hw (by simp)
  obtain ⟨F, rfl, hF⟩ := exists_frame_eq_off o (x := m) (b.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm))
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 2)
  refine ⟨F.vec (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 2), F, rfl,
    fun k => ?_⟩
  by_cases hk : k = 2
  · rw [hk]
    rfl
  · have h3 := hF (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm k) fun h =>
      hk ((finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm).injective h)
    refine (congrArg (fun t : TangentBundle (𝓡 3) M =>
      threefoldDeriv (E := E) i F.1.1 (t.2 : EuclideanSpace ℝ (Fin 3))) h3).trans
        (congrArg (threefoldDeriv (E := E) i F.1.1) ?_)
    show b.reindex _ (finCongr _ k) = _
    rw [Basis.reindex_apply]
    show b k = _
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    fin_cases k
    · rfl
    · rfl
    · simp at hk

end Boundary

end BareCurves
