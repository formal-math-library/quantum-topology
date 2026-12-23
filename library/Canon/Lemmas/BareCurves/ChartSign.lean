/-
The sign of a chart of holomorphic curves with boundary.
-/
import Canon.Lemmas.BareCurves.ChartDimension
import Canon.Lemmas.BareCurves.Linear.NearSign
import Canon.Lemmas.BareCurves.Linear.TangentSignChange

/-!
# Signs in charts

The curves near a holomorphic curve with boundary form a chart, on which the parameters of the
structure are a smooth function.  At the curves that have a sign its derivative is bijective; the
sign of its determinant is that of the curve, up to one factor for the whole chart.  Curves without
a sign may lie between them: the tangent vectors of the chart have a sign at every curve, and it is
locally constant.

## Main definition

* `BareCurves.HasCoordinateSign`: the sign of the coordinates of a chart at one of its curves.

## Main results

* `BareCurves.IsChart.exists_hasCoordinateSign`: **the sign of a chart** is the same everywhere.
* `BareCurves.IsChart.exists_forall_hasCoordinateSign`: oriented coordinates.
* `BareCurves.HasCoordinateSign.eq_mul_sign_det`: the signs of the curves.
* `BareCurves.HasCoordinateSign.eq_mul_sign_det_of_change`: two charts at the same curve.

This file contains a definition for lemmas only.
-/

open Filter Manifold Metric Module Set SingularInstanton SkeinCount Topology
open BorderedRiemannSurface (IsBiholomorphism)
open scoped ContDiff Matrix

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {V : Type}

section Forms

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {J' : P → EndoField E X} {i : M → X} {y : V → P} {z₀ : V} {Y : V → S → X}
  {Θ Θ' : V → S → E →L[ℝ] E} {I : S → E →L[ℝ] E}

/-- The forms that belong to a change of the parameters, carried back to the curve `Y z₀`. -/
private def carriedForm (J' : P → EndoField E X) (y : V → P) (z₀ : V) (Y : V → S → X)
    (Θ Θ' : V → S → E →L[ℝ] E) (I : S → E →L[ℝ] E) (c : P) (z : V) (p : S) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  (-(I p).comp (I p)).comp ((Θ' z p).comp
    ((fderiv ℝ (fun e => structureAt (J' e) (Y z p)) (y z) c : E →L[ℝ] E).comp
      ((Θ z p).comp ((curveDeriv (Y z₀) p).comp turn))))

/-- On a nearby curve these forms belong to the change of the parameters. -/
private theorem IsCommonPart.carryForm_carriedForm {S' : Type} [TopologicalSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] {z : V} {u' : S' → X} {φ : S → S'} {ψ : S' → S}
    {I' : S' → E →L[ℝ] E}
    (h : IsCommonPart (J' (y z₀)) (J' (y z)) i (Y z₀) u' univ φ ψ (Θ z) (Θ' z) I I')
    (hu : IsBorderedCurve (J' (y z₀)) i (Y z₀))
    (hi' : ∀ p, Function.Injective (curveDeriv (E := E) u' p))
    (hh' : ∀ p v, curveDeriv (E := E) u' p (turn v) =
      structureAt (J' (y z)) (u' p) (curveDeriv u' p v)) (hY : u' ∘ φ = Y z)
    (hφ : Function.Surjective φ) (c : P) :
    carryForm (Y z₀) u' φ ψ (Θ z) (Θ' z) univ (carriedForm J' y z₀ Y Θ Θ' I c z) = fun q =>
      (-(I' q).comp (I' q)).comp
        ((fderiv ℝ (fun e => structureAt (J' e) (u' q)) (y z) c : E →L[ℝ] E).comp
          ((curveDeriv u' q).comp turn)) := by
  funext q
  obtain ⟨p, rfl⟩ := hφ q
  refine ContinuousLinearMap.ext fun b => ?_
  obtain ⟨a, ha⟩ := h.exists_curveDeriv hu.injective hi' (mem_univ p) b
  rw [h.carryForm_apply hu.injective (D := univ) (fun p hp => (hp (mem_univ p)).elim) (mem_univ p)
    ha]
  simp only [carriedForm, ContinuousLinearMap.comp_apply, neg_apply, map_neg]
  rw [← h.turn_map p trivial, ← h.turn_map p trivial, (h.symm_apply p trivial _).2,
    hu.isHolomorphic, h.map_structure p trivial, ha, hh', ← hY]
  rfl

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives of a map in a direction are a smooth field along it. -/
theorem contMDiffAt_mfderiv_direction {f : V → X} {z : V} (hf : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ f z)
    (a : V) : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E).tangent ∞ (fun z' =>
      (⟨f z', (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f z' : V →L[ℝ] E) a⟩ : TangentBundle 𝓘(ℝ, E) X)) z := by
  refine contMDiffAt_field_iff.2 ⟨hf, ((hf.mfderiv_const (m := ∞) (by simp)).clm_apply
    (contMDiffAt_const (c := a))).congr_of_eventuallyEq ?_⟩
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    ((chartAt E (f z)).open_source.mem_nhds (mem_chart_source E (f z)))] with z' hz'
  have h := inTangentCoordinates_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, E)) (id : V → V) f
    (fun z' => (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f z' : V →L[ℝ] E)) (x₀ := z) (x := z')
    (mem_chart_source V z) hz'
  rw [tangentBundleCore_coordChange_model_space] at h
  exact (congrArg (fun L : V →L[ℝ] E => L a) h).symm

variable [FiniteDimensional ℝ E]

/-- Transport makes the motion of a point continuous. -/
theorem IsTransport.continuousAt_mfderiv {J : V → EndoField E X}
    (hΘ : IsTransport J i z₀ Y univ Θ Θ') {p : S}
    (hY : ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × S => Y q.1 q.2) (z₀, p))
    (a : V) : ContinuousAt (fun z => Θ' z p
      ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z' => Y z' p) z : V →L[ℝ] E) a)) z₀ := by
  have h1 : ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod (𝓡∂ 2)) ∞ (fun z => (z, p)) z₀ :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have h0 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun z => Y z p) z₀ := hY.comp z₀ h1
  have h2 := contMDiffAt_field_apply (I := fun q : V × S => Θ' q.1 q.2)
    (g := fun q : V × S => Y z₀ q.2) (f := fun q : V × S => Y q.1 q.2) hY
    (hΘ.contMDiffAt_symm p (mem_univ p)).self_of_nhds h1 rfl
    (contMDiffAt_mfderiv_direction h0 a)
  have h3 := (contMDiffAt_field_iff.1 h2).2.continuousAt
  simpa only [tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, E)) (Y z₀ p))] using h3

variable [BorderedRiemannSurface S]

/-- Linear maps that carry smooth fields along a curve to such fields carry fields over other
manifolds to fields that are smooth where the given ones are. -/
private theorem contMDiffAt_apply {u : S → X} {G H N : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N]
    [ChartedSpace H N] {h : N → S} {w : N → E} {n : N} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hI : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => I p (w p))
    (hh : ContMDiff K (𝓡∂ 2) ∞ h) (hw : ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u (h q), w q⟩ : TangentBundle 𝓘(ℝ, E) X)) n) :
    ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u (h q), I (h q) (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) n := by
  refine contMDiffAt_field_iff.2 ⟨(hu.comp hh) n, ?_⟩
  refine ((contMDiffAt_inChart_family (I := fun q => I (h q)) hu hh (fun w hw => (hI w hw).comp hh)
    n).clm_apply (contMDiffAt_field_iff.1 hw).2).congr_of_eventuallyEq ?_
  filter_upwards [(hu.comp hh n).continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u (h n)))] with r hr
  have hr' := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u (h r))
  simp only [ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp ⟨⟨hr', hr⟩, hr'⟩, tangentCoordChange_self hr']

/-- These forms are smooth. -/
private theorem IsTransport.exists_carriedForm_mem [CompactSpace S]
    (hΘ : IsTransport (fun z => J' (y z)) i z₀ Y univ Θ Θ') (hJ : IsSmoothFamily J' (y z₀))
    (hy : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ y z) (hu : IsBorderedCurve (J' (y z₀)) i (Y z₀))
    (hI : IsNormalRotation (J' (y z₀)) (Y z₀) I) (c : P) :
    ∃ O ∈ 𝓝 z₀, (∀ z ∈ O, carriedForm J' y z₀ Y Θ Θ' I c z ∈
        bundleForms (J' (y z₀)) (Y z₀) fun p => -(I p).comp (I p)) ∧
      ContinuousOn (fun q : V × TangentBundle (𝓡∂ 2) S => (⟨Y z₀ q.2.1,
        carriedForm J' y z₀ Y Θ Θ' I c q.1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
          (O ×ˢ univ) := by
  obtain ⟨hπ, -⟩ := isSubbundle_normal hu hI
  have hall {Q : V × S → Prop} (h : ∀ p ∈ (univ : Set S), ∀ᶠ q in 𝓝 (z₀, p), Q q) :
      ∀ᶠ z in 𝓝 z₀, ∀ p, Q (z, p) :=
    (isCompact_univ.eventually_forall_of_forall_eventually (P := fun z p => Q (z, p)) h).mono
      fun z h p => h p trivial
  have hJ' : ∀ᶠ e in 𝓝 (y z₀), IsSmoothFamily J' e := by
    obtain ⟨O, hO, h2, h3⟩ := hJ
    filter_upwards [eventually_mem_nhds_iff.2 hO] with e he using ⟨O, he, h2, h3⟩
  have hw : ContMDiff (𝓘(ℝ, V).prod (𝓡∂ 2).tangent) 𝓘(ℝ, E).tangent ∞
      fun q : V × TangentBundle (𝓡∂ 2) S =>
        (⟨Y z₀ q.2.1, curveDeriv (E := E) (Y z₀) q.2.1 (turn q.2.2)⟩ :
          TangentBundle 𝓘(ℝ, E) X) :=
    ((hu.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp contMDiff_turn).comp contMDiff_snd
  have hh : ContMDiff (𝓘(ℝ, V).prod (𝓡∂ 2).tangent) (𝓘(ℝ, V).prod (𝓡∂ 2)) ∞
      fun q : V × TangentBundle (𝓡∂ 2) S => (q.1, q.2.1) :=
    contMDiff_fst.prodMk ((Bundle.contMDiff_proj _).comp contMDiff_snd)
  obtain ⟨O, hO, h⟩ := ((hall hΘ.contMDiffAt).and ((hall hΘ.contMDiffAt_symm).and
    ((hall fun p hp => (hΘ.symm_apply p hp).and (hΘ.map_structure p hp)).and
      ((hall fun p hp => hΘ.eventually_contMDiffAt hu.contMDiff hp).and
        ((hy.self_of_nhds.continuousAt.eventually hJ').and hy))))).exists_mem
  have key (q : V × TangentBundle (𝓡∂ 2) S) (hq : q.1 ∈ O) :
      ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2).tangent) 𝓘(ℝ, E).tangent ∞ (fun q => (⟨Y z₀ q.2.1,
        carriedForm J' y z₀ Y Θ Θ' I c q.1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) q := by
    obtain ⟨h1, h2, -, h0, h3, h4⟩ := h q.1 hq
    have h5 := contMDiffAt_field_apply (I := fun q : V × S => Θ q.1 q.2)
      (f := fun q : V × S => Y z₀ q.2) (g := fun q : V × S => Y q.1 q.2)
      ((hu.contMDiff.comp contMDiff_snd) _) (h1 q.2.1) (hh q) rfl (hw q)
    have h6 := h3.contMDiffAt_fderiv (g := fun q : V × TangentBundle (𝓡∂ 2) S => y q.1) c
      (h4.contMDiffAt.comp q contMDiffAt_fst) h5
    have h7 := contMDiffAt_field_apply (I := fun q : V × S => Θ' q.1 q.2)
      (g := fun q : V × S => Y z₀ q.2) (f := fun q : V × S => Y q.1 q.2)
      (h0 q.2.1) (h2 q.2.1) (hh q) rfl h6
    exact contMDiffAt_apply hu.contMDiff hπ.isSmoothAlong
      ((Bundle.contMDiff_proj _).comp contMDiff_snd) h7
  refine ⟨O, hO, fun z hz => ⟨?_, fun p b => ⟨hπ.apply_apply p _, ?_⟩⟩, fun q hq =>
    (key q hq.1).continuousAt.continuousWithinAt⟩
  · exact fun b => (key (z, b) hz).comp b (contMDiffAt_const.prodMk contMDiffAt_id)
  · obtain ⟨-, -, h1, -, h2, -⟩ := h z hz
    have h3 (e : E) : Θ' z p (structureAt (J' (y z)) (Y z p) e) =
        structureAt (J' (y z₀)) (Y z₀ p) (Θ' z p e) := by
      conv_lhs => rw [← ((h1 p).1 e).2, ← (h1 p).2, ((h1 p).1 _).1]
    simp only [carriedForm, ContinuousLinearMap.comp_apply]
    rw [hu.isHolomorphic, (h1 p).2, h2.fderiv_structureAt_apply, map_neg, h3, map_neg]
    exact congrArg Neg.neg (hπ.map_structure p _)

end Forms

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E] {i : M → X}
  {u : BareMap (range i)} {r : ℝ} {y : V → P} {v : V → BareMap (range i)}
  {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier} {z : V} {J' : P → EndoField E X} {d : ℕ}
  (β : Basis (Fin d) ℝ V) (γ : Basis (Fin d) ℝ P) [IsManifold (𝓡 3) ∞ M]

/-- The form along the curve `w` that belongs to a change `c` of the parameter `e`. -/
private def paramForm (J' : P → EndoField E X) (e : P) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (w : S → X) (c : P) (q : S) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  (fderiv ℝ (fun e => structureAt (J' e) (w q)) e c : E →L[ℝ] E).comp ((curveDeriv w q).comp turn)

/-- The tangent fields of a chart. -/
private def fieldMap (θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier) (z : V)
    (q : (v z).carrier) : V →L[ℝ] E :=
  mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z' => (v z').toFun (θ z' ((θ z).symm q))) z

/-- The tangent vectors of a chart are a basis of solutions. -/
private theorem IsChart.isTangentFrame (h : IsChart i u (fun e _ => J' e) r y v θ)
    (hz : z ∈ ball 0 r) (hv : IsBorderedCurve (J' (y z)) i (v z).toFun) :
    IsTangentFrame (J' (y z)) i (v z).toFun (fun k => paramForm J' (y z) (v z).toFun (γ k))
      (fun j q => fieldMap θ z q (β j)) (LinearMap.toMatrix β γ (fderiv ℝ y z).toLinearMap) := by
  have hJ (q) : ∀ᶠ x in 𝓝 ((v z).toFun q), J' (y z) x = J' (y z) x := .of_forall fun _ => rfl
  have hS : IsSheetFamily (fun e _ => J' e) (y z) (v z).toFun :=
    ⟨fun p => (h.isSheetFamily z hz).1 ((θ z).symm p), fun p => .of_forall fun _ => rfl⟩
  obtain ⟨g, hg⟩ := hS.exists_form hv hJ
  have hg' (c) : paramForm J' (y z) (v z).toFun c = (g c).1 := by
    refine funext fun q => ContinuousLinearMap.ext fun b => ?_
    have h1 := ((hS.1 q).differentiableAt_structureAt ((v z).toFun q)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (curveDeriv (E := E) (v z).toFun q (turn b)) (y z))
    refine Eq.trans ?_ (add_left_cancel (hg c 0 q b))
    rw [h1.fderiv]
    simp [paramForm]
  have hsum (c : Fin d → ℝ) (q b) : ∑ k, c k • paramForm J' (y z) (v z).toFun (γ k) q b =
      (g (∑ k, c k • γ k)).1 q b := by
    simp only [hg', map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      sum_apply, Pi.smul_apply, smul_apply]
  set A := LinearMap.toMatrix β γ (fderiv ℝ y z).toLinearMap
  have hA (a : Fin d → ℝ) : ∑ k, (A *ᵥ a) k • γ k = fderiv ℝ y z (∑ j, a j • β j) := by
    have h1 := LinearMap.toMatrix_mulVec_repr β γ (fderiv ℝ y z).toLinearMap (∑ j, a j • β j)
    rw [β.repr_sum_self] at h1
    simp only [A, h1, γ.sum_repr]
    rfl
  have hA' (j) : ∑ k, A k j • γ k = fderiv ℝ y z (β j) := by
    simpa [Matrix.mulVec_single_one, Pi.single_apply] using hA (Pi.single j 1)
  have hD (a : Fin d → ℝ) (q) : ∑ j, a j • fieldMap (E := E) θ z q (β j) =
      fieldMap θ z q (∑ j, a j • β j) := by
    simp only [map_sum, map_smul]
  have hf (a : V) : (fun q => fieldMap θ z q a) ∈ bundleSections i (v z).toFun (fun _ => .id ℝ E) ∧
      ∀ q b, linearisedEquation (J' (y z)) (v z).toFun (fun q => fieldMap θ z q a) q b +
        (g (fderiv ℝ y z a)).1 q b ∈ range (curveDeriv (E := E) (v z).toFun q) :=
    ⟨(h.field_mem hz hJ hv a).1, fun q b => hg _ _ q b ▸ (h.field_mem hz hJ hv a).2 q b⟩
  have hex (c : P) {w} (hw : w ∈ bundleSections i (v z).toFun fun _ => .id ℝ E)
      (h1 : ∀ q b, linearisedEquation (J' (y z)) (v z).toFun w q b + (g c).1 q b ∈
        range (curveDeriv (E := E) (v z).toFun q)) : ∃! a, fderiv ℝ y z a = c ∧ ∀ q,
          w q - fieldMap θ z q a ∈ range (curveDeriv (E := E) (v z).toFun q) :=
    h.existsUnique_field hz hJ hv c hw fun q b => hg c w q b ▸ h1 q b
  refine ⟨fun k => hg' (γ k) ▸ (g (γ k)).2, fun j => (hf (β j)).1, fun j q b => ?_,
    fun a ha h1 => ?_, fun c w hw h1 => ?_⟩
  · rw [hsum, hA']
    exact (hf (β j)).2 q b
  · have h2 : fderiv ℝ y z (∑ j, a j • β j) = 0 := by rw [← hA, ha]; simp
    have h3 := (hex 0 (hf (∑ j, a j • β j)).1 (h2 ▸ (hf (∑ j, a j • β j)).2)).unique
      ⟨h2, fun q => ⟨0, by simp⟩⟩ ⟨map_zero _, fun q => by simpa [← hD] using h1 q⟩
    exact funext (Fintype.linearIndependent_iff.1 β.linearIndependent a h3)
  · obtain ⟨x, hx, hx'⟩ := (hex (∑ k, c k • γ k) hw fun q b => hsum c q b ▸ h1 q b).exists
    refine ⟨β.repr x, ?_, fun q => ?_⟩
    · have h2 := hA (β.repr x)
      rw [β.sum_repr, hx] at h2
      simpa only [γ.repr_sum_self] using congrArg (fun x => ⇑(γ.repr x)) h2
    · rw [hD, β.sum_repr]
      exact hx' q

variable {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- The sign `s` of the coordinates `β` of a chart at the curve `v z`, relative to the coordinates
`γ` of the parameters: that of the tangent vectors of the chart, as a basis of solutions of the
linearised equation. -/
def HasCoordinateSign (i : M → X) (closes : C(Circle, OrientedFrameBundle o) → Prop)
    (J' : P → EndoField E X) {u : BareMap (range i)} (y : V → P) (v : V → BareMap (range i))
    (θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier) (β : Basis (Fin d) ℝ V)
    (γ : Basis (Fin d) ℝ P) (z : V) (s : ℤˣ) : Prop :=
  HasTangentSign (J' (y z)) i (v z).toFun closes (fun k => paramForm J' (y z) (v z).toFun (γ k))
    (fun j q => fieldMap θ z q (β j)) (LinearMap.toMatrix β γ (fderiv ℝ y z).toLinearMap) s

/-- The sign of the tangent vectors of a chart is locally constant. -/
private theorem IsChart.eventually_hasCoordinateSign [Nonempty u.carrier]
    (h : IsChart i u (fun e _ => J' e) r y v θ) (hz : z ∈ ball 0 r) (hc : IsSpinTest closes)
    (hv : IsBorderedCurve (J' (y z)) i (v z).toFun)
    {Ω : (v z).carrier → E [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolume (J' (y z)) i (v z).toFun Ω) {s : ℤˣ}
    (hs : HasCoordinateSign i closes J' y v θ β γ z s) :
    ∀ᶠ z' in 𝓝 z, HasCoordinateSign i closes J' y v θ β γ z' s := by
  obtain ⟨I, f, hI, hf, hA, Q, M', σ, hσ, hs⟩ := hs
  have hball : ∀ᶠ z' in 𝓝 z, z' ∈ ball (0 : V) r := isOpen_ball.mem_nhds hz
  -- the curves near `v z` over its domain
  let φ (z' : V) : (v z).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z').carrier := (θ z).symm.trans (θ z')
  obtain ⟨Y, hY⟩ : ∃ Y : V → (v z).carrier → X, ∀ z', Y z' = (v z').toFun ∘ φ z' :=
    ⟨_, fun _ => rfl⟩
  have hYz : (v z).toFun = Y z := by
    rw [hY]
    exact funext fun p => congrArg _ ((θ z).apply_symm_apply p).symm
  have hJ' : IsSmoothFamily J' (y z) := (h.isSheetFamily z hz).1 (Classical.arbitrary _)
  have hJ : IsSmoothFamily (fun z' => J' (y z')) z := hJ'.comp hball h.contDiffOn
  have hYs (q : V × (v z).carrier) (hq : q.1 ∈ ball 0 r) :
      ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × (v z).carrier => Y q.1 q.2) q := by
    simp only [hY]
    exact (h.contMDiffOn.contMDiffAt (prod_mem_nhds (isOpen_ball.mem_nhds hq) univ_mem)).comp q
      (contMDiffAt_fst.prodMk ((θ z).symm.contMDiff.contMDiffAt.comp q contMDiffAt_snd))
  have hh : ∀ᶠ z' in 𝓝 z, ∃ v' : BareMap (range i), v'.IsHolomorphic (fun _ => J' (y z')) ∧
      ∃ φ : (v z).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v'.carrier, v'.toFun ∘ φ = Y z' :=
    hball.mono fun z' hz' => ⟨v z', h.isHolomorphic z' hz', φ z', (hY z').symm⟩
  rw [hYz] at hv hΩ hI hf hA hσ
  obtain ⟨Θ, Θ', hΘ⟩ := exists_isTransport_univ hJ hv
    (fun p => (continuousAt_fst.eventually hball).mono hYs) hh
  have hy : ∀ᶠ z' in 𝓝 z, ContDiffAt ℝ ∞ y z' :=
    hball.mono fun z' hz' => h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz')
  choose O hO hOη using fun k => hΘ.exists_carriedForm_mem hJ' hy hv hI (γ k)
  have hΘz (p) : Θ z p = .id ℝ E ∧ Θ' z p = .id ℝ E := by
    have h1 := (hΘ.apply_self p (mem_univ p)).self_of_nhds
    have h2 := (hΘ.symm_apply p (mem_univ p)).self_of_nhds
    rw [h1] at h2
    exact ⟨h1, ContinuousLinearMap.ext fun e => (h2 e).1⟩
  -- the values of the border on the tangent fields
  let G (z' : V) : Matrix (Fin d) (Fin d) ℝ := (Matrix.of fun k j => Q (fun p =>
    -I p (I p (Θ' z' p (fieldMap (E := E) θ z' (φ z' p) (β j))))) k) +
      M' * LinearMap.toMatrix β γ (fderiv ℝ y z').toLinearMap
  have hG : ∀ᶠ z' in 𝓝 z, (s : ℤ) = σ * SignType.sign (G z').det := by
    have h1 (k : Fin d) : (fun w => Q w k) ∈ pointForms (v z).carrier E := by
      obtain ⟨_, -, ht⟩ := id hσ
      exact (ht.isFraming σ.ne_zero).1.2.1 k
    have h2 (z' : V) (p : (v z).carrier) : fieldMap (E := E) θ z' (φ z' p) =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z'' => Y z'' p) z' := by
      have h3 : (θ z').symm (φ z' p) = (θ z).symm p := (θ z').symm_apply_apply _
      have h4 : (fun z'' => Y z'' p) = fun z'' => (v z'').toFun (θ z'' ((θ z).symm p)) :=
        funext fun z'' => congrFun (hY z'') p
      rw [fieldMap, h3, h4]
    have h3 : ContinuousAt (fun z' => (G z').det) z := by
      have h3 : ContinuousAt G z := by
        refine ContinuousAt.add (continuousAt_pi.2 fun k => continuousAt_pi.2 fun j => ?_) ?_
        · obtain ⟨p, a, hp⟩ := h1 k
          have h4 : ContinuousAt (fun z' => a (-I p (I p (Θ' z' p
              (fieldMap (E := E) θ z' (φ z' p) (β j)))))) z := by
            simp only [h2]
            exact (a.continuous.comp ((I p).continuous.comp (I p).continuous).neg).continuousAt.comp
              (hΘ.continuousAt_mfderiv (hYs (z, p) hz) (β j))
          exact h4.congr (.of_forall fun z' => (congrFun hp fun p => -I p (I p (Θ' z' p
            (fieldMap (E := E) θ z' (φ z' p) (β j))))).symm)
        · refine (continuous_const.matrix_mul continuous_id).continuousAt.comp
            (continuousAt_pi.2 fun k => continuousAt_pi.2 fun j => ?_)
          simp only [LinearMap.toMatrix_apply]
          have := γ.finiteDimensional_of_finite
          exact (γ.coord k).continuous_of_finiteDimensional.continuousAt.comp
            ((hy.self_of_nhds.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
      exact (Continuous.matrix_det continuous_id).continuousAt.comp h3
    have h4 : (s : ℤ) = σ * SignType.sign (G z).det := by
      have h5 (p) : φ z p = p := (θ z).apply_symm_apply p
      simpa only [G, (hΘz _).2, h5, ContinuousLinearMap.id_apply] using hs
    have h5 : (G z).det ≠ 0 := fun h => s.ne_zero (by rw [h4, h]; simp)
    have h6 : ContinuousAt (fun z' => SignType.sign (G z').det) z :=
      (continuousAt_sign_of_ne_zero h5).comp (f := fun z' => (G z').det) h3
    filter_upwards [h6.eventually_mem ((isOpen_discrete {SignType.sign (G z).det}).mem_nhds rfl)]
      with z' hz'
    rw [h4, ← show SignType.sign (G z').det = SignType.sign (G z).det from hz']
  have hη : (fun k => carriedForm J' y z Y Θ Θ' I (γ k) z) =
      fun k p => (-(I p).comp (I p)).comp (paramForm J' (y z) (Y z) (γ k) p) := by
    funext k p
    rw [carriedForm, (hΘz p).1, (hΘz p).2]
    rfl
  have hJO : ∀ᶠ z' in 𝓝 z, IsAlmostComplexStructure (J' (y z')) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact mem_of_superset hO hO'
  filter_upwards [hball, hG, hJO, hΘ.eventually_forall_injective hv,
    hΘ.eventually_exists_hasBorderSign hc hJ hv hΩ hh hI hf hA hσ
    (η := fun z' k => carriedForm J' y z Y Θ Θ' I (γ k) z') hη
    (iInter_mem.2 hO) fun k => ⟨fun z' hz' => (hOη k).1 z' (mem_iInter.1 hz' k), (hOη k).2.mono
      (prod_mono (iInter_subset _ k) subset_rfl)⟩] with z' hz' h1 h2 h3 h4
  have hz'' := h.isHolomorphic z' hz'
  obtain ⟨I', f', hcp, hI', hf', hA', h5⟩ := h4 (v z') hz'' (φ z') (hY z').symm
  refine ⟨I', f', hI', hf', hA', fun w => Q fun p => Θ' z' p (w (φ z' p)), M', σ, ?_, ?_⟩
  · have h6 (k) := hcp.carryForm_carriedForm hv (h3 (φ z') (hY z').symm)
      (fun p => hz''.curveDeriv_turn (h2.comp_self _)) (hY z').symm (φ z').surjective (γ k)
    simp only [h6] at h5
    exact h5
  · rw [h1]
    simp only [G, map_neg, hcp.symm_turn (mem_univ _)]

/-- **The sign of a chart**: it is the same at all its curves. -/
theorem IsChart.exists_hasCoordinateSign [Nonempty u.carrier]
    (h : IsChart i u (fun e _ => J' e) r y v θ) (hc : IsSpinTest closes)
    (hv : ∀ z ∈ ball (0 : V) r, IsBorderedCurve (J' (y z)) i (v z).toFun)
    (hΩ : ∀ z ∈ ball (0 : V) r, ∃ Ω, IsRealVolume (J' (y z)) i (v z).toFun Ω) :
    ∃ s, ∀ z ∈ ball (0 : V) r, HasCoordinateSign i closes J' y v θ β γ z s := by
  have hn (z) : Nonempty (v z).carrier := ⟨θ z (Classical.arbitrary _)⟩
  have hf {z} (hz : z ∈ ball 0 r) := h.isTangentFrame β γ hz (hv z hz)
  choose! s hs using fun z (hz : z ∈ ball (0 : V) r) =>
    let ⟨_, hΩ⟩ := hΩ z hz
    (hf hz).exists_hasTangentSign (closes := closes) (hv z hz) hc hΩ
  refine ⟨s 0, fun z hz => ?_⟩
  rw [(convex_ball (0 : V) r).isPreconnected.constant (f := s) (fun z hz => ?_)
    (mem_ball_self h.pos) hz]
  · exact hs z hz
  · obtain ⟨_, hΩ⟩ := hΩ z hz
    have h1 := (h.eventually_hasCoordinateSign β γ hz hc (hv z hz) hΩ (hs z hz)).and
      (isOpen_ball.mem_nhds hz)
    refine ((continuousAt_const (y := s z)).congr (h1.mono fun z' hz' => ?_)).continuousWithinAt
    exact hz'.1.unique (hs z' hz'.2) (hf hz'.2) (hv z' hz'.2) hc

omit [FiniteDimensional ℝ E] in
/-- The sign of other coordinates of a chart. -/
theorem HasCoordinateSign.mul_sign_det {β γ} {s s' : ℤˣ}
    (hs : HasCoordinateSign i closes J' y v θ β γ z s) (β' : Basis (Fin d) ℝ V)
    (hs' : (s' : ℤ) = s * SignType.sign (β.toMatrix β').det) :
    HasCoordinateSign i closes J' y v θ β' γ z s' := by
  have h1 := HasTangentSign.mul_sign_det hs (ξ' := fun j q => fieldMap θ z q (β' j))
    (fun j q => ?_) hs'
  · rwa [linearMap_toMatrix_mul_basis_toMatrix] at h1
  · refine ⟨0, (map_zero _).trans (sub_eq_zero.2 ?_).symm⟩
    simp only [← map_smul, ← map_sum, β.sum_toMatrix_smul_self]

include β in
/-- **A chart has oriented coordinates.** -/
theorem IsChart.exists_forall_hasCoordinateSign [Nonempty u.carrier] [Nonempty (Fin d)]
    (h : IsChart i u (fun e _ => J' e) r y v θ) (hc : IsSpinTest closes)
    (hv : ∀ z ∈ ball (0 : V) r, IsBorderedCurve (J' (y z)) i (v z).toFun)
    (hΩ : ∀ z ∈ ball (0 : V) r, ∃ Ω, IsRealVolume (J' (y z)) i (v z).toFun Ω) :
    ∃ β' : Basis (Fin d) ℝ V, ∀ z ∈ ball (0 : V) r,
      HasCoordinateSign i closes J' y v θ β' γ z 1 := by
  obtain ⟨s, hs⟩ := h.exists_hasCoordinateSign β γ hc hv hΩ
  obtain rfl | rfl := Int.units_eq_one_or s
  · exact ⟨β, hs⟩
  · obtain ⟨k⟩ := ‹Nonempty (Fin d)›
    refine ⟨β.unitsSMul (Function.update 1 k (-1)), fun z hz => (hs z hz).mul_sign_det _ ?_⟩
    rw [β.toMatrix_unitsSMul, Matrix.det_diagonal]
    simp [← Units.coe_prod, Finset.prod_update_of_mem]

/-- The sign of the coordinates of a chart, and that of the curve. -/
theorem HasCoordinateSign.eq_mul_sign_det [Nonempty u.carrier] {s s' : ℤˣ}
    (hs : HasCoordinateSign i closes J' y v θ β γ z s) (h : IsChart i u (fun e _ => J' e) r y v θ)
    (hz : z ∈ ball 0 r) (hc : IsSpinTest closes) (hv : IsBorderedCurve (J' (y z)) i (v z).toFun)
    {Ω : (v z).carrier → E [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolume (J' (y z)) i (v z).toFun Ω)
    (hs' : HasSignFor (J' (y z)) i closes (v z).toFun s') :
    (s : ℤ) = s' * SignType.sign (LinearMap.toMatrix β γ (fderiv ℝ y z).toLinearMap).det :=
  have : Nonempty (v z).carrier := ⟨θ z (Classical.arbitrary _)⟩
  HasTangentSign.eq_mul_sign_det hs hs' (h.isTangentFrame β γ hz hv) hv hc hΩ

/-- **The signs of the coordinates of two charts** at the same curve differ by the sign of the
determinant of the change of the coordinates. -/
theorem HasCoordinateSign.eq_mul_sign_det_of_change {u₁ u₂ : BareMap (range i)}
    {J₁ J₂ : P → EndoField E X} {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {r₁ : ℝ} {y₁ : V₁ → P} {y₂ : V₂ → P}
    {v₁ : V₁ → BareMap (range i)} {v₂ : V₂ → BareMap (range i)}
    {θ₁ : ∀ z, u₁.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v₁ z).carrier}
    {θ₂ : ∀ z, u₂.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v₂ z).carrier} {β₁ : Basis (Fin d) ℝ V₁}
    {β₂ : Basis (Fin d) ℝ V₂} {z₁ : V₁} {z₂ : V₂} {s₁ s₂ : ℤˣ}
    (hs₁ : HasCoordinateSign i closes J₁ y₁ v₁ θ₁ β₁ γ z₁ s₁)
    (hs₂ : HasCoordinateSign i closes J₂ y₂ v₂ θ₂ β₂ γ z₂ s₂)
    (h₁ : IsChart i u₁ (fun e _ => J₁ e) r₁ y₁ v₁ θ₁) (hz₁ : z₁ ∈ ball 0 r₁)
    (hJ : ∀ᶠ e in 𝓝 0, J₁ (y₁ z₁ + e) = J₂ (y₂ z₂ + e)) (hc : IsSpinTest closes)
    (hv₁ : IsBorderedCurve (J₁ (y₁ z₁)) i (v₁ z₁).toFun)
    (hv₂ : IsBorderedCurve (J₂ (y₂ z₂)) i (v₂ z₂).toFun)
    {Ω : (v₂ z₂).carrier → E [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolume (J₂ (y₂ z₂)) i (v₂ z₂).toFun Ω)
    {e : (v₁ z₁).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v₂ z₂).carrier} (he : IsBiholomorphism e)
    (hev : (v₂ z₂).toFun ∘ e = (v₁ z₁).toFun) {T : V₁ →L[ℝ] V₂}
    (hT : fderiv ℝ y₁ z₁ = (fderiv ℝ y₂ z₂).comp T)
    (hT' : ∀ a p₁ p₂, (v₂ z₂).toFun (θ₂ z₂ p₂) = (v₁ z₁).toFun (θ₁ z₁ p₁) →
      let D₁ : V₁ →L[ℝ] E := mfderiv 𝓘(ℝ, V₁) 𝓘(ℝ, E) (fun z => (v₁ z).toFun (θ₁ z p₁)) z₁
      let D₂ : V₂ →L[ℝ] E := mfderiv 𝓘(ℝ, V₂) 𝓘(ℝ, E) (fun z => (v₂ z).toFun (θ₂ z p₂)) z₂
      D₁ a - D₂ (T a) ∈ range (curveDeriv (E := E) (fun p => (v₁ z₁).toFun (θ₁ z₁ p)) p₁)) :
    (s₁ : ℤ) = s₂ * SignType.sign (LinearMap.toMatrix β₁ β₂ T.toLinearMap).det := by
  have hJ0 : J₁ (y₁ z₁) = J₂ (y₂ z₂) := by simpa using hJ.self_of_nhds
  have hframe := h₁.isTangentFrame β₁ γ hz₁ hv₁
  set B := LinearMap.toMatrix β₁ β₂ T.toLinearMap with hB
  have hD (a : V₁) (q) : fieldMap (E := E) θ₁ z₁ q a - fieldMap θ₂ z₂ (e q) (T a) ∈
      range (curveDeriv (E := E) (v₁ z₁).toFun q) := by
    have h1 := hT' a ((θ₁ z₁).symm q) ((θ₂ z₂).symm (e q)) (by
      rw [(θ₁ z₁).apply_symm_apply, (θ₂ z₂).apply_symm_apply, ← hev]
      rfl)
    have h2 := range_curveDeriv_comp (E := E) (u := (v₁ z₁).toFun) (e := θ₁ z₁) ((θ₁ z₁).symm q)
    rw [(θ₁ z₁).apply_symm_apply] at h2
    exact h2 ▸ h1
  have hA : LinearMap.toMatrix β₁ γ (fderiv ℝ y₁ z₁).toLinearMap =
      LinearMap.toMatrix β₂ γ (fderiv ℝ y₂ z₂).toLinearMap * B := by
    rw [hT, hB, ← LinearMap.toMatrix_comp]
    rfl
  have hdet : B.det ≠ 0 := by
    refine ((Matrix.isUnit_iff_isUnit_det B).1 (Matrix.mulVec_injective_iff_isUnit.1
      ((injective_iff_map_eq_zero B.mulVecLin).2 fun a ha => ?_))).ne_zero
    have h1 : T (∑ j, a j • β₁ j) = 0 := by
      have h1 := LinearMap.toMatrix_mulVec_repr β₁ β₂ T.toLinearMap (∑ j, a j • β₁ j)
      rw [β₁.repr_sum_self] at h1
      exact β₂.repr.map_eq_zero_iff.1 (DFunLike.coe_injective (h1.symm.trans ha))
    refine hframe.injective a ?_ fun q => ?_
    · rw [hA, ← Matrix.mulVec_mulVec]
      exact (congrArg _ ha).trans (Matrix.mulVec_zero _)
    · have h2 := hD (∑ j, a j • β₁ j) q
      rw [h1, map_zero, sub_zero, map_sum] at h2
      simpa only [map_smul] using h2
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, (s : ℤ) = s₂ * SignType.sign B.det := by
    rcases lt_or_gt_of_ne hdet with h | h
    · exact ⟨-s₂, by simp [h]⟩
    · exact ⟨s₂, by simp [h]⟩
  have h1 := HasTangentSign.comp hs₂ hc hv₂ hΩ (v := v₁ z₁) (hJ0 ▸ h₁.isHolomorphic z₁ hz₁) e hev
  have h2 := h1.mul_sign_det (B := B) (ξ' := fun j q => fieldMap θ₁ z₁ q (β₁ j)) (fun j q => ?_) hs
  · rw [← hs]
    refine congrArg _ (HasTangentSign.unique hs₁ ?_ hframe hv₁ hc)
    have h3 (k) : (fun q => (paramForm J₂ (y₂ z₂) (v₂ z₂).toFun (γ k) (e q)).comp
        (surfaceDeriv e q)) = paramForm J₁ (y₁ z₁) (v₁ z₁).toFun (γ k) := by
      refine funext fun q => ContinuousLinearMap.ext fun b => ?_
      have h4 : fderiv ℝ (fun e => structureAt (J₁ e) ((v₁ z₁).toFun q)) (y₁ z₁) =
          fderiv ℝ (fun e => structureAt (J₂ e) ((v₁ z₁).toFun q)) (y₂ z₂) := by
        rw [← add_zero (y₁ z₁), ← add_zero (y₂ z₂), ← fderiv_comp_add_left,
          ← fderiv_comp_add_left]
        exact Filter.EventuallyEq.fderiv_eq (hJ.mono fun e he => congrArg
          (fun J => structureAt J ((v₁ z₁).toFun q)) he)
      simp only [paramForm, ContinuousLinearMap.comp_apply]
      rw [h4, ← surfaceDeriv_turn he, ← hev, curveDeriv_comp]
      rfl
    rw [funext h3] at h2
    rw [hJ0, hA]
    exact h2
  · have h2 : ∑ k, B k j • β₂ k = T (β₁ j) := by
      simp only [hB, LinearMap.toMatrix_apply, β₂.sum_repr]
      rfl
    have h3 := hD (β₁ j) q
    rw [← h2, map_sum] at h3
    simpa only [map_smul] using h3

end BareCurves
