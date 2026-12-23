/-
The velocity of the curves that branch off at a node, after a change of the term of order zero.
-/
import Canon.Lemmas.BareCurves.Linear.BundleRealisation
import Canon.Lemmas.BareCurves.Linear.Continuation
import Canon.Lemmas.BareCurves.Linear.FieldGerms
import Canon.Lemmas.BareCurves.Linear.PointRange
import Canon.Lemmas.BareCurves.Linear.Rigid
import Canon.Lemmas.BareCurves.Linear.RotationPath
import Canon.Lemmas.BareCurves.Node.Poles
import Canon.Lemmas.BareCurves.Node.Velocity

/-!
# The correction of a node

## Main result

* `BareCurves.exists_potential_of_isNodeField`: a small term of order zero makes all fields of
  velocities with the given poles disappear.
-/

open Filter Manifold Metric Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J J' : EndoField E X} {i : M → X} {u : S → X} {I : S → E →L[ℝ] E} {P : Set S}

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] [CompactSpace S] in
/-- The tangent vectors of the curve are those without normal part. -/
theorem mem_range_curveDeriv_iff (hI : IsNormalRotation J u I) {p : S} {e : E} :
    e ∈ range (curveDeriv (E := E) u p) ↔ I p (I p e) = 0 := by
  rw [← (hI.2 p e).1]
  refine ⟨fun h => by rw [h, map_zero], fun h => ?_⟩
  rw [← neg_eq_zero, ← (hI.2 p e).2.1, h, map_zero]

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] [CompactSpace S] in
/-- The normal operator as an operator of the normal bundle. -/
theorem normalOperator_zero_eq (w : S → E) :
    normalOperator J u I 0 w = bundleOperator J u (fun p => -(I p).comp (I p)) 0 w := by
  funext p
  ext v
  simp [normalOperator, bundleOperator]

omit [CompactSpace S] in
/-- The normal part of the linearised equation is linear and depends on the normal part of the
field, also for fields with singular points. -/
theorem normal_linearisedEquation (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    (hP : IsClosed P) {w : Fin 3 → S → E} (hw : ∀ k, ∀ q ∉ P, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, w k q⟩ : TangentBundle 𝓘(ℝ, E) X)) q) (c : ℝ)
    (h : ∀ q ∉ P, w 0 q - c • w 1 q - w 2 q ∈ range (curveDeriv (E := E) u q)) {p : S} (hp : p ∉ P)
    (v : EuclideanSpace ℝ (Fin 2)) : I p (I p (linearisedEquation J u (w 0) p v)) =
      c • I p (I p (linearisedEquation J u (w 1) p v)) +
        I p (I p (linearisedEquation J u (w 2) p v)) := by
  obtain ⟨f, hf, hf0, hf'⟩ := exists_fieldCutoff hu.contMDiff hP hp
  have h1 (k) : linearisedEquation J u (w k) p = linearisedEquation J u (fun q => f q • w k q) p :=
    linearisedEquation_congr (hf.mono fun q hq => by simp [hq])
  have h2 (k) := hf' (w k) (hw k)
  have h3 (a : ℝ) (k) : IsSmoothAlong u (a • fun q => f q • w k q) := contMDiff_field_smul a (h2 k)
  have h4 : IsSmoothAlong u ((-c) • (fun q => f q • w 1 q) + (-1 : ℝ) • fun q => f q • w 2 q) :=
    contMDiff_field_add (h3 _ 1) (h3 _ 2)
  have h5 := (mem_range_curveDeriv_iff hI).1 (linearisedEquation_mem_range
    hu.isAlmostComplexStructure hu.isHolomorphic hu.injective (contMDiff_field_add (h2 0) h4)
      (fun q => ?_) p v)
  · have h6 := linearisedEquation_add (J := J) (h2 0) h4 p
    rw [linearisedEquation_add (h3 _ 1) (h3 _ 2), linearisedEquation_smul (h2 1),
      linearisedEquation_smul (h2 2), ← h1, ← h1, ← h1] at h6
    replace h6 := h5.symm.trans (congrArg (fun L => I p (I p (L v))) h6)
    simp only [add_apply, smul_apply, map_add, map_smul] at h6
    linear_combination (norm := module) -h6
  · by_cases hq : q ∈ P
    · exact ⟨0, by simp [hf0 q hq]⟩
    · obtain ⟨a, ha⟩ := h q hq
      refine ⟨f q • a, ?_⟩
      rw [map_smul, ha]
      simp only [Pi.add_apply, Pi.smul_apply]
      module

omit [FiniteDimensional ℝ E] [CompactSpace S] in
/-- Fields of linear maps carry fields with singular points to such fields. -/
theorem contMDiffAt_apply_off (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hI : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => I p (w p)) (hP : IsClosed P) {w : S → E}
    (hw : ∀ q ∉ P, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) q) {p : S} (hp : p ∉ P) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, I q (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) p := by
  obtain ⟨f, hf, -, hf'⟩ := exists_fieldCutoff hu hP hp
  exact contMDiffAt_field_congr (hI _ (hf' w hw) p) (hf.mono fun q hq => by simp [hq])

omit [CompactSpace S] in
/-- The normal part of a field of velocities solves the normal equation. -/
theorem IsNodeField.normal {n : S → E} (hn : IsNodeField J i u P n) (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) (hP : IsClosed P) :
    (∀ p ∉ P, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, -I q (I q (n q))⟩ : TangentBundle 𝓘(ℝ, E) X)) p) ∧
    ∀ p ∉ P,
      bundleOperator J u (fun p => -(I p).comp (I p)) 0 (fun q => -I q (I q (n q))) p = 0 := by
  have h1 (p) (hp : p ∉ P) := contMDiffAt_apply_off hu.contMDiff
    (isSubbundle_normal hu hI).1.isSmoothAlong hP hn.1 hp
  refine ⟨h1, fun p hp => ContinuousLinearMap.ext fun v => ?_⟩
  have h2 := normal_linearisedEquation (w := ![fun q => -I q (I q (n q)), n, n]) hu hI hP
    (fun k => by
      fin_cases k
      exacts [h1, hn.1, hn.1]) 0 (fun q _ => (mem_range_curveDeriv_iff hI).2 (by
        simp [(hI.2 q _).2.1])) hp v
  have h3 := (mem_range_curveDeriv_iff hI).1 (hn.2.2 p hp v)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h3, smul_zero,
    add_zero] at h2
  simp [bundleOperator, h2]

/-- **Corrections.**  Some field has given values at the singular points of a field of velocities,
and its normal equation fails at interior points only where the latter has a normal part. -/
theorem exists_section_of_isNodeField (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    (hP : P.Finite) {n : S → E} (hn : IsNodeField J i u P n)
    (hn' : ∀ p ∈ P, ∀ᶠ q in 𝓝[≠] p, n q ∉ range (curveDeriv (E := E) u q)) {O : Set S}
    (hO : IsOpen O) (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) {w₀ : S → E}
    (hw₀ : w₀ ∈ normalSections u i I) :
    ∃ w ∈ normalSections u i I, (∀ p ∈ P, w p = w₀ p) ∧
      tsupport (bundleOperator J u (fun p => -(I p).comp (I p)) 0 w) ⊆
        {p ∈ O | p ∉ P ∧ I p (I p (n p)) ≠ 0} := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have h0 : (0 : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ∈
      bundlePotentials J u fun p => -(I p).comp (I p) := fun w _ => (formSpace hu _).zero_mem
  obtain ⟨hv, hv0⟩ := hn.normal hu hI hP.isClosed
  set C : Set S := ⋃ p ∈ P, connectedComponent p
  have hCo : IsOpen C := isOpen_biUnion fun p _ => isOpen_connectedComponent
  have hCc : IsClosed C := hP.isClosed_biUnion fun p _ => isClosed_connectedComponent
  set O' : Set S := {p ∈ O | p ∉ P ∧ (p ∈ C → I p (I p (n p)) ≠ 0)}
  have hO' : IsOpen O' := by
    refine isOpen_iff_mem_nhds.2 fun p ⟨h1, h2, h3⟩ => ?_
    have h4 : ∀ᶠ q in 𝓝 p, q ∈ C → I q (I q (n q)) ≠ 0 := by
      by_cases h : p ∈ C
      · exact (eventually_field_ne_zero (hv p h2) (neg_ne_zero.2 (h3 h))).mono fun q hq _ =>
          neg_ne_zero.1 hq
      · exact (hCc.isOpen_compl.eventually_mem h).mono fun q hq hq' => absurd hq' hq
    filter_upwards [hO.mem_nhds h1, hP.isClosed.isOpen_compl.mem_nhds h2, h4] with q h5 h6 h7
    exact ⟨h5, h6, h7⟩
  have hne' (p : S) : (connectedComponent p ∩ O').Nonempty := by
    by_contra he
    have := BorderedFloer.CurvePunctures.neBot_punctured (X := S)
    have h1 : IsOpen (connectedComponent p ∩ O) := isOpen_connectedComponent.inter hO
    obtain ⟨q, hq, hqP⟩ := (compl_eq_univ_sdiff P ▸ dense_univ.sdiff_finite hP :
      Dense Pᶜ).inter_open_nonempty _ h1 (hne p)
    have h2 : ∀ r ∈ connectedComponent p ∩ O, r ∉ P → r ∈ C ∧ I r (I r (n r)) = 0 := by
      intro r hr hrP
      by_contra h
      exact he ⟨r, hr.1, hr.2, hrP, fun h3 h4 => h ⟨h3, h4⟩⟩
    have h3 := eq_zero_of_eventually_eq_zero hu hπ h0 hP hv
      (fun r _ => by simp [(hI.2 r _).2.1]) hv0
      ((h1.eventually_mem hq).mono fun r hr hrP => neg_eq_zero.2 (h2 r hr hrP).2)
    obtain ⟨p₀, hp₀, hqp⟩ := mem_iUnion₂.1 (h2 q hq hqP).1
    rw [← connectedComponent_eq hqp] at h3
    have h4 : ∀ᶠ r in 𝓝[≠] p₀, r ∉ P := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hP.subset sdiff_subset : (P \ {p₀}).Finite).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 rfl)] with r h5 h6 h7
      exact h6 ⟨h7, h5⟩
    obtain ⟨r, hr, hrP, hrC⟩ := ((hn' p₀ hp₀).and (h4.and (mem_nhdsWithin_of_mem_nhds
      (isOpen_connectedComponent.mem_nhds mem_connectedComponent)))).exists
    exact hr ((mem_range_curveDeriv_iff hI).2 (neg_eq_zero.1 (h3 r hrC hrP)))
  obtain ⟨w', hw', hwP, h, hh, hhO, hD⟩ := exists_bundleOperator_add_eq_of_finite hu hπ h0 hO' hne'
    hP (bundleOperator_mem hu hπ h0 hw₀.1)
  set d : S → E := w₀ + (-1 : ℝ) • w'
  have hd : d ∈ bundleSections i u fun p => -(I p).comp (I p) :=
    (sectionSpace hu _).add_mem (hsec.le hw₀) ((sectionSpace hu _).smul_mem _ hw')
  have h1 (p) (hp : p ∈ C) : C.indicator d =ᶠ[𝓝 p] d :=
    (hCo.eventually_mem hp).mono fun q hq => indicator_of_mem hq d
  have h2 (p) (hp : p ∉ C) : C.indicator d =ᶠ[𝓝 p] (0 : ℝ) • w₀ :=
    (hCc.isOpen_compl.eventually_mem hp).mono fun q hq => by simp [indicator_of_notMem hq d]
  refine ⟨C.indicator d, hsec ▸ ⟨fun p => ?_, fun p => ?_, fun p hp => ?_⟩, fun p hp => ?_, ?_⟩
  · by_cases hp : p ∈ C
    exacts [contMDiffAt_field_congr (hd.1 p) (h1 p hp),
      contMDiffAt_field_congr (contMDiff_field_smul 0 hw₀.1 p) (h2 p hp)]
  · by_cases hp : p ∈ C
    · rw [indicator_of_mem hp, hd.2.1]
    · rw [indicator_of_notMem hp, map_zero]
  · by_cases hpC : p ∈ C
    · rw [indicator_of_mem hpC]
      exact hd.2.2 p hp
    · obtain ⟨m, hm⟩ := hu.mapsTo hp
      exact ⟨m, hm, 0, by simp [indicator_of_notMem hpC]⟩
  · rw [indicator_of_mem (mem_iUnion₂.2 ⟨p, hp, mem_connectedComponent⟩)]
    simp [d, hwP p hp]
  · refine (closure_minimal (t := C ∩ tsupport h) (fun p hp => ?_)
      (hCc.inter (isClosed_tsupport h))).trans fun p hp => ?_
    · by_contra hp'
      refine hp ?_
      by_cases hpC : p ∈ C
      · have h3 : h p = 0 := by_contra fun h => hp' ⟨hpC, subset_tsupport _ h⟩
        have h4 := bundleOperator_add_smul (J := J) (π := fun p => -(I p).comp (I p)) (A := 0) hw₀.1
          hw'.1 (-1) p
        rw [← hD p, h3, add_zero] at h4
        exact (congrArg (fun L => (-(I p).comp (I p)).comp L + 0)
          (linearisedEquation_congr (h1 p hpC))).trans (h4.trans (by module))
      · have h3 := linearisedEquation_congr (J := J) (u := u) (h2 p hpC)
        rw [linearisedEquation_smul hw₀.1, zero_smul] at h3
        simp [bundleOperator, h3]
    · obtain ⟨h3, h4, h5⟩ := hhO hp.2
      exact ⟨h3, h4, h5 hp.1⟩

/-- **Equations without solutions stay without solutions** when one moves the term of order zero. -/
theorem eventually_forall_eq_zero (hu : IsBorderedCurve J i u) {π : S → E →L[ℝ] E}
    (hπ : IsSubbundle J i u π) {Θ : Type} [TopologicalSpace Θ] (A : Θ → bundlePotentials J u π)
    (hA : ∀ w, IsSmoothAlong u w → Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S =>
      (⟨u q.2.1, (A q.1).1 q.2.1 (w q.2.1) q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) {τ₀ : Θ}
    (h : ∀ w ∈ bundleSections i u π, bundleOperator J u π (A τ₀).1 w = 0 → w = 0) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ w ∈ bundleSections i u π, bundleOperator J u π (A τ).1 w = 0 → w = 0 := by
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU0, -, hL, hLc, -⟩ :=
    exists_bundleRealisation hu hπ
  obtain ⟨c, hc⟩ := (L (A τ₀)).antilipschitz_of_injective_of_isClosed_range
    ((injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨w, rfl⟩ := (hL (A τ₀)).1.regular x 0 (hx.trans (map_zero _).symm)
      rw [(hL (A τ₀)).1.comm, map_eq_zero_iff _ R.tgt_injective] at hx
      rw [(Subtype.ext (h w (hU0.le w.2) (congrArg Subtype.val hx)) : w = 0), map_zero])
    (by simpa [LinearMap.coe_range] using (hL (A τ₀)).2.isClosed_range)
  have h1 : ∀ᶠ τ in 𝓝 τ₀, ‖L (A τ) - L (A τ₀)‖ * c < 1 := by
    refine ((((hLc A hA).tendsto τ₀).sub_const (L (A τ₀))).norm.mul_const
      (c : ℝ)).eventually_lt_const ?_
    simp
  filter_upwards [h1] with τ hτ w hw hw0
  have h2 := (hL (A τ)).1.comm ⟨w, hU0.ge hw⟩
  rw [map_eq_zero_iff _ R.tgt_injective |>.2 (Subtype.ext hw0)] at h2
  have h3 := (L (A τ₀)).bound_of_antilipschitz hc (R.emb ⟨w, hU0.ge hw⟩)
  have h4 := (L (A τ) - L (A τ₀)).le_opNorm (R.emb ⟨w, hU0.ge hw⟩)
  rw [sub_apply, h2, zero_sub, norm_neg] at h4
  have h5 : ‖R.emb ⟨w, hU0.ge hw⟩‖ = 0 := by
    by_contra h
    have h6 := (norm_nonneg _).lt_of_ne' h
    nlinarith [h3.trans (mul_le_mul_of_nonneg_left h4 c.coe_nonneg), mul_pos h6 (sub_pos.2 hτ)]
  exact congrArg Subtype.val ((map_eq_zero_iff _ R.emb_injective).1 (norm_eq_zero.1 h5))

variable {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}

omit [FiniteDimensional ℝ E] [CompactSpace S] in
/-- The linearised equation of a structure that differs by a term of order zero. -/
theorem normal_linearisedEquation_eq (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hA : A ∈ bundlePotentials J u fun p => -(I p).comp (I p))
    (hJ' : ∀ w p, linearisedEquation J' u w p = linearisedEquation J u w p - A p (I p (I p (w p))))
    (w : S → E) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    -I p (I p (linearisedEquation J' u w p v)) =
      -I p (I p (linearisedEquation J u w p v)) + A p (-I p (I p (w p))) v := by
  obtain ⟨e, he, hep⟩ := exists_isSmoothAlong hu p (I p (I p (w p)))
  have h1 := ((hA e he).2 p v).1
  simp only [neg_apply, ContinuousLinearMap.comp_apply, (hep.self_of_nhds.trans
    (tangentCoordChange_self (mem_extChartAt_source _)) : e p = _)] at h1
  rw [hJ', sub_apply, map_sub, map_sub, neg_sub, map_neg, neg_apply]
  linear_combination (norm := module) -h1

omit [CompactSpace S] in
/-- A curve is rigid when its normal equation has no solution but zero. -/
theorem isRigid_of_forall_eq_zero (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    (hA : A ∈ bundlePotentials J u fun p => -(I p).comp (I p))
    (h : ∀ w ∈ normalSections u i I,
      bundleOperator J u (fun p => -(I p).comp (I p)) A w = 0 → w = 0)
    (hJ' : ∀ w p,
      linearisedEquation J' u w p = linearisedEquation J u w p - A p (I p (I p (w p)))) :
    IsRigid J' i u := by
  intro w hw hwb hw0 p
  have hs := (isSubbundle_normal hu hI).1.isSmoothAlong w hw
  have h1 := h (fun q => -I q (I q (w q))) ⟨hs, fun q => by simp [(hI.2 q _).2.1], fun q hq => by
    obtain ⟨m, hm, v, hv⟩ := hwb q hq
    exact ⟨m, hm, v, congrArg (fun e => -I q (I q e)) hv⟩⟩
      (funext fun q => ContinuousLinearMap.ext fun v => ?_)
  · exact (mem_range_curveDeriv_iff hI).2 (neg_eq_zero.1 (congrFun h1 p))
  · have h2 := normal_linearisedEquation (w := ![fun q => -I q (I q (w q)), w, w]) hu hI
      isClosed_empty (fun k q _ => by
        fin_cases k
        exacts [hs q, hw q, hw q]) 0 (fun q _ => (mem_range_curveDeriv_iff hI).2 (by
          simp [(hI.2 q _).2.1])) (notMem_empty q) v
    have h3 := normal_linearisedEquation_eq hu.contMDiff hA hJ' w q v
    rw [(mem_range_curveDeriv_iff hI).1 (hw0 q v), neg_zero] at h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul,
      zero_add] at h2
    simp only [bundleOperator, add_apply, neg_apply, ContinuousLinearMap.comp_apply, h2]
    exact h3.symm

/-- **The correction of a node.**  A small term of order zero makes all fields of velocities with
the given poles disappear. -/
theorem exists_potential_of_isNodeField (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    (hr : IsRigid J i u) (hP : P.Finite) {n : S → E} (hn : IsNodeField J i u P n)
    (hn' : ∀ p ∈ P, ∀ᶠ q in 𝓝[≠] p, n q ∉ range (curveDeriv (E := E) u q)) {O : Set S}
    (hO : IsOpen O) (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) {w₀ : S → E}
    (hw₀ : w₀ ∈ normalSections u i I) (hw₀' : ¬∃ m v, ∀ p ∈ P, i m = u p ∧
      w₀ p - threefoldDeriv i m v ∈ range (curveDeriv (E := E) u p)) :
    ∃ A ∈ bundlePotentials J u (fun p => -(I p).comp (I p)), tsupport A ⊆ O \ P ∧
      ∀ J' : EndoField E X, (∀ w p,
        linearisedEquation J' u w p = linearisedEquation J u w p - A p (I p (I p (w p)))) →
      IsRigid J' i u ∧ ∀ n', IsNodeField J' i u P n' → ¬HaveSamePoles i u P n n' := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI
  obtain ⟨w, hw, hwP, hsupp⟩ := exists_section_of_isNodeField hu hI hP hn hn' hO hne hw₀
  have h0 : (0 : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ∈
      bundlePotentials J u fun p => -(I p).comp (I p) := fun w _ => (formSpace hu _).zero_mem
  have hh := bundleOperator_mem hu hπ h0 hw.1
  set h := bundleOperator J u (fun p => -(I p).comp (I p)) 0 w
  obtain ⟨k, a, b, ha, -, hab, -⟩ := exists_isSummand hu hπ
  have hz (p) (hp : p ∉ P) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin k → ℂ) ∞
      (fun q => a q (-I q (I q (n q)))) p := by
    obtain ⟨f, hf, -, hf'⟩ := exists_fieldCutoff hu.contMDiff hP.isClosed hp
    exact (ha _ (hf' _ (hn.normal hu hI hP.isClosed).1) p).congr_of_eventuallyEq
      (hf.mono fun q hq => by simp [hq])
  obtain ⟨θ, hθ, hθ1⟩ := exists_functional_eq_one (isClosed_tsupport h) fun p hp =>
    ⟨(hP.isClosed.isOpen_compl.eventually_mem (hsupp hp).2.1).mono hz, fun h1 => (hsupp hp).2.2 (by
      have h2 := (hab p (-I p (I p (n p)))).1
      rw [h1, map_zero] at h2
      simpa [(hI.2 p _).2.1] using h2.symm)⟩
  have hθa {s : S → E} (hs : IsSmoothAlong u s) :
      ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ fun p => θ p (a p (s p)) := hθ.clm_apply (ha s hs)
  let g (p : S) : ℝ := θ p (a p (w p))
  have hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ g := hθa hw.1
  let Θ := {τ : ℝ // ∀ p, 1 + τ * g p ≠ 0}
  let A (τ : Θ) (p : S) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    ((-τ.1 / (1 + τ.1 * g p)) • (θ p).comp (a p)).smulRight (h p)
  have hA (τ : Θ) : A τ ∈ bundlePotentials J u fun p => -(I p).comp (I p) := fun s hs =>
    smul_mem_bundleForms hh (((contMDiff_const.div₀ (contMDiff_const.add
      (contMDiff_const.mul hg)) τ.2)).mul (hθa hs))
  have h1 : ∀ᶠ τ : Θ in 𝓝 ⟨0, by simp⟩, ∀ w ∈ bundleSections i u (fun p => -(I p).comp (I p)),
      bundleOperator J u (fun p => -(I p).comp (I p)) (A τ) w = 0 → w = 0 := by
    refine eventually_forall_eq_zero hu hπ (fun τ : Θ => ⟨A τ, hA τ⟩) (fun s hs => ?_)
      fun s hs hs0 => hr.eq_zero hu hI (hsec.ge hs) (hs0 ▸ ?_)
    · refine continuous_field_smul (Continuous.mul (Continuous.div ?_ ?_ fun q => q.1.2 q.2.1)
        ((hθa hs).continuous.comp ?_)) (hh.1.continuous.comp continuous_snd)
      · exact (continuous_subtype_val.comp continuous_fst).neg
      · exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
          (hg.continuous.comp ((FiberBundle.continuous_proj _ _).comp continuous_snd)))
      · exact (FiberBundle.continuous_proj _ _).comp continuous_snd
    · refine (normalOperator_zero_eq s).trans
        (congrArg (bundleOperator J u _ · s) (funext fun p => ?_))
      simp [A]
  have h2 : ∃ τ : Θ, τ.1 ≠ 0 ∧ ∀ w ∈ bundleSections i u (fun p => -(I p).comp (I p)),
      bundleOperator J u (fun p => -(I p).comp (I p)) (A τ) w = 0 → w = 0 := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuous.continuousOn
    have h3 : ∀ᶠ τ in 𝓝 (0 : ℝ), |τ| * B < 1 :=
      (continuous_abs.mul continuous_const).continuousAt.eventually_lt_const (by simp)
    rw [nhds_subtype_eq_comap] at h1
    obtain ⟨t, ht, htA⟩ := mem_comap.1 h1
    have h4 : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), τ ∈ t ∧ |τ| * B < 1 :=
      mem_nhdsWithin_of_mem_nhds (inter_mem ht h3)
    obtain ⟨τ, ⟨h4, h5⟩, h6⟩ := (h4.and self_mem_nhdsWithin).exists
    refine ⟨⟨τ, fun p hp => h5.not_ge ?_⟩, h6, htA h4⟩
    rw [← abs_one, ← abs_neg, ← eq_neg_of_add_eq_zero_right hp, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB p (mem_univ p)) (abs_nonneg τ)
  obtain ⟨τ, hτ, hinj⟩ := h2
  refine ⟨A τ, hA τ, ?_, fun J' hJ' => ⟨isRigid_of_forall_eq_zero hu hI (hA τ)
    (fun w hw => hinj w (hsec.le hw)) hJ', ?_⟩⟩
  · refine (closure_minimal (s := Function.support (A τ)) (fun p hp => subset_tsupport h fun h1 =>
      hp ?_) (isClosed_tsupport h)).trans fun p hp => ⟨(hsupp hp).1, (hsupp hp).2.1⟩
    simp [A, h1]
  rintro n' hn'' ⟨-, c, s, hc, hs, hsb, hdiff, m, v, hval⟩
  have hs' := hπ.isSmoothAlong s hs
  set y : S → E := (fun q => -I q (I q (s q))) + (-(c * τ.1)) • w with hy
  have hy' : y ∈ bundleSections i u fun p => -(I p).comp (I p) :=
    (sectionSpace hu _).add_mem ⟨hs', fun q => by simp [(hI.2 q _).2.1], fun q hq => by
      obtain ⟨m, hm, v, hv⟩ := hsb q hq
      exact ⟨m, hm, v, congrArg (fun e => -I q (I q e)) hv⟩⟩
      ((sectionSpace hu _).smul_mem _ (hsec.le hw))
  have hy0 : y = 0 := hinj y hy' (bundleForms_eq_zero (bundleOperator_mem hu hπ (hA τ) hy'.1) hP
    fun p hp => ContinuousLinearMap.ext fun x => ?_)
  · refine hw₀' ⟨m, (c * τ.1)⁻¹ • v, fun p hp => ⟨(hval p hp).1, ?_⟩⟩
    have h3 := (mem_range_curveDeriv_iff hI).1 (hval p hp).2
    have h4 : -I p (I p (s p)) + -(c * τ.1) • w p = 0 := congrFun hy0 p
    have h5 : w p = (c * τ.1)⁻¹ • -I p (I p (s p)) :=
      (eq_inv_smul_iff₀ (mul_ne_zero hc hτ)).2 (by linear_combination (norm := module) -h4)
    rw [map_sub, map_sub] at h3
    rw [mem_range_curveDeriv_iff hI, ← hwP p hp, map_sub, map_sub, hw.2.1, h5, map_smul, map_smul,
      map_smul]
    linear_combination (norm := module) (c * τ.1)⁻¹ • h3
  · have h3 := normal_linearisedEquation (w := ![n', n, s]) hu hI hP.isClosed (fun k => by
      fin_cases k
      exacts [hn''.1, hn.1, fun q _ => hs q]) c hdiff hp x
    have h4 := normal_linearisedEquation_eq hu.contMDiff (hA τ) hJ' n' p x
    have h5 := normal_linearisedEquation (w := ![fun q => -I q (I q (s q)), s, s]) hu hI
      isClosed_empty (fun k q _ => by
        fin_cases k
        exacts [hs' q, hs q, hs q]) 0 (fun q _ => (mem_range_curveDeriv_iff hI).2 (by
          simp [(hI.2 q _).2.1])) (notMem_empty p) x
    have h6 := (mem_range_curveDeriv_iff hI).1 (hdiff p hp)
    have h7 : A τ p (-I p (I p (n p)) + τ.1 • w p) x = -τ.1 • h p x := by
      by_cases hp' : p ∈ tsupport h
      · have h8 : θ p (a p (-I p (I p (n p)) + τ.1 • w p)) = 1 + τ.1 * g p := by
          rw [map_add, map_add, hθ1 p hp', map_smul, map_smul, smul_eq_mul]
        change ((-τ.1 / (1 + τ.1 * g p)) * θ p (a p (-I p (I p (n p)) + τ.1 • w p))) • h p x = _
        rw [h8, div_mul_cancel₀ _ (τ.2 p)]
      · simp [A, image_eq_zero_of_notMem_tsupport hp']
    have h8 := congrArg (fun L => L x) (bundleOperator_add_smul (J := J)
      (π := fun p => -(I p).comp (I p)) (A := A τ) hs' hw.1 (-(c * τ.1)) p)
    refine h8.trans ?_
    have h9 : h p x = -I p (I p (linearisedEquation J u w p x)) := by simp [h, bundleOperator]
    have h10 : -I p (I p (n' p)) = c • -I p (I p (n p)) + -I p (I p (s p)) := by
      simp only [map_sub, map_smul] at h6
      linear_combination (norm := module) -h6
    rw [(mem_range_curveDeriv_iff hI).1 (hn''.2.2 p hp x), neg_zero, h10, map_add, map_smul,
      add_apply, smul_apply] at h4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      (mem_range_curveDeriv_iff hI).1 (hn.2.2 p hp x), smul_zero, zero_smul, zero_add] at h3 h5
    rw [map_add, map_smul, add_apply, smul_apply, h9] at h7
    simp only [bundleOperator, add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply, h5,
      zero_apply]
    rw [h3] at h4
    linear_combination (norm := module) -h4 - c • h7

end BareCurves
