/-
Fields of endomorphisms that vanish on a holomorphic curve and have a given derivative there.
-/
import Canon.Lemmas.BareCurves.Linear.EndoFields
import Canon.Lemmas.BareCurves.Linear.MixedFields
import Canon.Lemmas.Manifold.AmbientFlow
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Fields of endomorphisms near a curve

The linearised equation of a holomorphic curve contains the derivative of the almost complex
structure.  Here are fields of endomorphisms near a point of the curve that vanish on the curve and
have a given derivative there.

## Main results

* `BareCurves.exists_retraction_of_immersion`: retractions onto immersed surfaces.
* `BareCurves.exists_localTubeField`: the fields.
-/

open Bundle Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {F H N : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace N]
  [ChartedSpace H N] {g : N → X} {w : N → E} {q : N} {x₀ : X}

/-- A smooth field along a map is smooth in all charts. -/
theorem contMDiffAt_tangentCoordChange_apply
    (h : ContMDiffAt I 𝓘(ℝ, E).tangent ∞ (fun q => (⟨g q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) q)
    (hx : g q ∈ (extChartAt 𝓘(ℝ, E) x₀).source) :
    ContMDiffAt I 𝓘(ℝ, E) ∞ (fun q => tangentCoordChange 𝓘(ℝ, E) (g q) x₀ (g q) (w q)) q :=
  (((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).contMDiffAt_iff
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).mem_source.2
      (by rwa [extChartAt_source] at hx))).1 h).2

/-- A function with values in a chart is a smooth field along a map. -/
theorem contMDiffAt_tangentCoordChange_of_function (hg : ContMDiffAt I 𝓘(ℝ, E) ∞ g q)
    (hw : ContMDiffAt I 𝓘(ℝ, E) ∞ w q) (hx : g q ∈ (extChartAt 𝓘(ℝ, E) x₀).source) :
    ContMDiffAt I 𝓘(ℝ, E).tangent ∞ (fun q =>
      (⟨g q, tangentCoordChange 𝓘(ℝ, E) x₀ (g q) (g q) (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) q := by
  refine ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).contMDiffAt_iff
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).mem_source.2
      (by rwa [extChartAt_source] at hx))).2 ⟨hg, hw.congr_of_eventuallyEq ?_⟩
  filter_upwards [hg.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x₀).mem_nhds hx)]
    with r hr
  exact (tangentCoordChange_comp ⟨⟨hr, mem_extChartAt_source _⟩, hr⟩).trans
    (tangentCoordChange_self hr)

end Fields

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A field of endomorphisms that carries smooth vector fields to smooth ones is smooth. -/
theorem isSmoothEndoAt_of_apply {K : EndoField E X} {x₀ : X} (h : ∀ w : X → E,
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, E) X)) x₀ →
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun x => (⟨x, K x (w x)⟩ : TangentBundle 𝓘(ℝ, E) X)) x₀) :
    IsSmoothEndoAt K x₀ := by
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, contMDiffAt_clm fun c => ?_⟩
  have h1 := (Bundle.contMDiffAt_totalSpace.1 (h _ (contMDiffAt_tangentCoordChange_of_function
    (g := id) (w := fun _ => c) contMDiffAt_id contMDiffAt_const (mem_extChartAt_source x₀)))).2
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)] with x hx
  exact congrArg (fun L : E →L[ℝ] E => L c) (inTangentCoordinates_eq (I := 𝓘(ℝ, E))
    (I' := 𝓘(ℝ, E)) id id K (x₀ := x₀) (x := x) hx hx)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {u : S → X}

/-- Near an interior point of an immersed surface there is a smooth retraction onto it. -/
theorem exists_retraction_of_immersion (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {p₀ : S}
    (hp₀ : p₀ ∈ (𝓡∂ 2).interior S) (hi : Function.Injective (curveDeriv (E := E) u p₀)) :
    ∃ (V : Set X) (ρ : X → S), IsOpen V ∧ u p₀ ∈ V ∧ ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 2) ∞ ρ V ∧
      ∀ᶠ p in 𝓝 p₀, ρ (u p) = p := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨L, hL⟩ := exists_leftInverse_clm (curveDeriv (E := E) u p₀) hi
  set φ := extChartAt 𝓘(ℝ, E) (u p₀)
  let f : S → EuclideanSpace ℝ (Fin 2) := fun p => L (φ (u p))
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u p₀)
  have hf : ∀ᶠ p in 𝓝 p₀, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ f p := by
    filter_upwards [(hu p₀).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (u p₀)).mem_nhds hx)] with p hp
    exact L.contMDiff.contMDiffAt.comp p
      ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E)])).comp p (hu p))
  have hd : Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f p₀) := by
    have h1 := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E))
      (mem_chart_source _ (u p₀))).hasMFDerivAt.comp p₀
        ((hu p₀).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h1
    have h2 := (L.hasMFDerivAt (x := φ (u p₀))).comp p₀ h1
    refine (congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
      Function.Bijective M) (h2.mfderiv.trans (ContinuousLinearMap.ext hL :
        _ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))).mpr Function.bijective_id
  obtain ⟨Φ, hΦ, hΦf⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hp₀ hf hd
  refine ⟨φ.source ∩ φ ⁻¹' (L ⁻¹' Φ.target), fun x => Φ.symm (L (φ x)),
    (continuousOn_extChartAt _).isOpen_inter_preimage (isOpen_extChartAt_source _)
      (Φ.open_target.preimage L.continuous), ⟨hx, ?_⟩, ?_, ?_⟩
  · show f p₀ ∈ Φ.target
    rw [hΦf hΦ]
    exact Φ.map_source hΦ
  · refine Φ.contMDiffOn_invFun.comp (L.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt.mono fun x hx => ?_)) fun x hx => hx.2
    rw [← extChartAt_source 𝓘(ℝ, E)]
    exact hx.1
  · filter_upwards [Φ.open_source.mem_nhds hΦ] with p hp
    exact (congrArg Φ.symm (hΦf hp)).trans (Φ.left_inv hp)

omit [FiniteDimensional ℝ E] in
/-- The values of a smooth map on smooth fields. -/
theorem contMDiffAt_mfderiv_field {V : Set X} (hV : IsOpen V) {ρ : X → S}
    (hρ : ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 2) ∞ ρ V) {w : X → E} {x : X} (hx : x ∈ V)
    (hw : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, E) X)) x) :
    ContMDiffAt 𝓘(ℝ, E) (𝓡∂ 2).tangent ∞
      (fun x => (⟨ρ x, mfderiv 𝓘(ℝ, E) (𝓡∂ 2) ρ x (w x)⟩ : TangentBundle (𝓡∂ 2) S)) x := by
  have h1 := hρ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hV.uniqueMDiffOn
  have h2 := ContMDiffAt.comp x (h1.contMDiffAt (x := ⟨x, w x⟩)
    ((hV.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E)))).mem_nhds hx)) hw
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hx] with y hy
  simp only [Function.comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hV hy]

/-- Near an interior point of a holomorphic curve there is a field of endomorphisms that vanishes on
the curve and has there a given derivative. -/
theorem exists_localTubeField [T2Space S] {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (huJ : ∀ p v, curveDeriv (E := E) u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : ∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞
      fun v : TangentBundle (𝓡∂ 2) S => (⟨u v.1, A v.1 (w v.1) v.2⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hAJ : ∀ p e v, A p e (turn v) = -structureAt J (u p) (A p e v))
    (hA0 : ∀ p v, A p (curveDeriv u p v) = 0) {p₀ : S} (hp₀ : p₀ ∈ (𝓡∂ 2).interior S)
    (hi : Function.Injective (curveDeriv (E := E) u p₀)) :
    ∃ (V : Set X) (K : EndoField E X), IsOpen V ∧ u p₀ ∈ V ∧ (∀ x ∈ V, IsSmoothEndoAt K x) ∧
      (∀ x v, K x (J x v) = -J x (K x v)) ∧ ∀ᶠ p in 𝓝 p₀, K (u p) = 0 ∧ ∀ e v,
        fderiv ℝ (structureInChart K (u p)) (extChartAt 𝓘(ℝ, E) (u p) (u p)) e
          (curveDeriv u p (turn v)) = A p e v := by
  obtain ⟨V₀, ρ, hV₀, hpV₀, hρ, hρu⟩ := exists_retraction_of_immersion hu hp₀ hi
  set x₀ := u p₀ with hx₀
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  set b := Module.finBasis ℝ E
  choose w hw hwb using fun j => exists_isSmoothAlong hu p₀ (b j)
  let T (x : X) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) x x₀ x
  let T' (x : X) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) x₀ x x
  let D (x : X) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, E) (𝓡∂ 2) ρ x
  let C (j) : EndoField E X := fun x => (T' x).comp (-(T (u (ρ x))).comp
    ((A (ρ x) (w j (ρ x))).comp ((D x).comp (structureAt J x))))
  let B (j) : EndoField E X := antilinearPart J (C j)
  let y (j) (x : X) : ℝ := b.coord j (φ x - φ (u (ρ x)))
  let V : Set X := V₀ ∩ φ.source ∩ (fun x => u (ρ x)) ⁻¹' φ.source
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) x₀
  have hV₁ : IsOpen (V₀ ∩ φ.source) := hV₀.inter (isOpen_extChartAt_source x₀)
  have hV : IsOpen V := (hu.continuous.comp_continuousOn (hρ.continuousOn.mono
    inter_subset_left)).isOpen_inter_preimage hV₁ (isOpen_extChartAt_source x₀)
  have hpV : x₀ ∈ V := by
    refine ⟨⟨hpV₀, hx⟩, ?_⟩
    show u (ρ (u p₀)) ∈ φ.source
    rwa [hρu.self_of_nhds]
  have hB (j) {x : X} (hx : x ∈ V) : IsSmoothEndoAt (B j) x := by
    refine .antilinearPart (isSmoothEndoAt_of_apply fun ξ hξ => ?_) (hJ.contMDiff x)
    have h1 := contMDiffAt_mfderiv_field hV₀ hρ hx.1.1 ((hJ.contMDiff x).clm_bundle_apply hξ)
    have h2 := ContMDiffAt.comp x (hA (w j) (hw j) _) h1
    have h3 := contMDiffAt_tangentCoordChange_apply h2 hx.2
    exact contMDiffAt_tangentCoordChange_of_function contMDiffAt_id h3.neg hx.1.2
  have hρx {x : X} (hx : x ∈ V) : ContMDiffAt 𝓘(ℝ, E) (𝓡∂ 2) ∞ ρ x :=
    hρ.contMDiffAt (hV₀.mem_nhds hx.1.1)
  have hy (j) {x : X} (hx : x ∈ V) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j) x := by
    have h1 {z : X} (hz : z ∈ φ.source) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ z :=
      contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E)])
    exact (b.coord j).toContinuousLinearMap.contMDiff.contMDiffAt.comp x
      ((h1 hx.1.2).sub ((h1 hx.2).comp x ((hu _).comp x (hρx hx))))
  refine ⟨V, fun x => ∑ j, y j x • B j x, hV, hpV,
    fun x hx => ContMDiffAt.sum_section fun j _ => (hB j hx).smul (hy j hx), fun x v => ?_, ?_⟩
  · simp only [sum_apply, smul_apply, map_sum, map_smul]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (congrArg (y j x • ·) (antilinearPart_apply hJ v)).trans (smul_neg _ _)
  filter_upwards [hρu.eventually_nhds, eventually_all.2 hwb,
    hu.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hpV)] with p hp hwp hpV
  have hpp : ρ (u p) = p := hp.self_of_nhds
  have hT (v : E) : T' (u p) (T (u p) v) = v :=
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hpV.1.2⟩, mem_extChartAt_source _⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source _))
  have hD (v : EuclideanSpace ℝ (Fin 2)) : D (u p) (curveDeriv u p v) = v :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
      (hasMFDerivAt_unique (((hρx hpV).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        ((hu p).mdifferentiableAt (by simp)).hasMFDerivAt)
        ((hasMFDerivAt_id p).congr_of_eventuallyEq hp))
  -- the normal coordinates
  let dy (j) : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (y j) (u p)
  have hdy (j) (e : E) : dy j e = b.coord j (T (u p) (e - curveDeriv u p (D (u p) e))) := by
    have h1 : ∀ q, q = p → HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E) u q (curveDeriv (E := E) u p) := by
      rintro _ rfl
      exact ((hu _).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : ∀ z, z = u p → HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ z (T (u p)) := by
      rintro _ rfl
      have h3 : u p ∈ (chartAt E x₀).source := by
        rw [← extChartAt_source 𝓘(ℝ, E)]
        exact hpV.1.2
      exact (hasMFDerivAt_extChartAt h3).congr_mfderiv (mfderiv_chartAt_eq_tangentCoordChange h3)
    have h4 := (h2 _ rfl).sub ((h2 _ (congrArg u hpp)).comp (u p) ((h1 _ hpp).comp (u p)
      ((hρx hpV).mdifferentiableAt (by simp)).hasMFDerivAt))
    have h5 := ((b.coord j).toContinuousLinearMap.hasMFDerivAt).comp (u p) h4
    refine (congrArg (fun L : E →L[ℝ] ℝ => L e) h5.mfderiv).trans ?_
    exact congrArg (b.coord j) (map_sub (T (u p)) _ _).symm
  have hy0 (j) : y j (u p) = 0 := by
    simp only [y, hpp, sub_self, map_zero]
  refine ⟨by simp [hy0], fun e v => ?_⟩
  have hCv (j) (v) : structureAt (C j) (u p) (curveDeriv u p (turn v)) = A p (w j p) v := by
    show T' (u p) (-T (u (ρ (u p))) (A (ρ (u p)) (w j (ρ (u p)))
      (D (u p) (structureAt J (u p) (curveDeriv u p (turn v)))))) = _
    rw [← huJ, turn_turn, hD, hpp]
    simp only [map_neg, neg_neg, hT]
  have hBv (j) : structureAt (B j) (u p) (curveDeriv u p (turn v)) = A p (w j p) v := by
    show (1 / 2 : ℝ) • (structureAt (C j) (u p) (curveDeriv u p (turn v)) + structureAt J (u p)
      (structureAt (C j) (u p) (structureAt J (u p) (curveDeriv u p (turn v))))) = _
    have h1 : structureAt J (u p) (structureAt J (u p) (A p (w j p) v)) = -A p (w j p) v :=
      congrArg (fun L : E →L[ℝ] E => L (A p (w j p) v)) (hJ.comp_self (u p))
    rw [← huJ, hCv, hCv, hAJ, map_neg, h1]
    module
  rw [(hasFDerivAt_structureInChart_sum (fun j => hB j hpV)
    (fun j => ((hy j hpV).mdifferentiableAt (by simp)).hasMFDerivAt) hy0).fderiv]
  have h1 : ∑ j, dy j e • w j p = e - curveDeriv u p (D (u p) e) := by
    have h2 := congrArg (T' (u p)) (b.sum_repr (T (u p) (e - curveDeriv u p (D (u p) e))))
    rw [hT, map_sum] at h2
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h2
    rw [hdy, hwp, map_smul]
    rfl
  have h2 : A p e v = A p (∑ j, dy j e • w j p) v := by
    rw [h1, map_sub, hA0, sub_zero]
  rw [h2]
  simp only [map_sum, map_smul, sum_apply, smul_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg (dy j e • ·) (hBv j)

end BareCurves
