/-
Operators along an open and closed part of a holomorphic curve with boundary.
-/
import Canon.Lemmas.BareCurves.Linear.BundleFunctions
import Canon.Lemmas.Manifold.FrameFamily

/-!
# Open and closed parts of a curve

A holomorphic curve with boundary is restricted to an open part `C` of its surface.  If `C` is
closed, too, then fields, forms and terms of order zero on `C` are extended by zero to the whole
surface.  So rotations of the normal planes and volume forms are restricted, too.

## Main results

* `BareCurves.IsBorderedCurve.restrict`, `BareCurves.isNormalRotation_restrict`,
  `BareCurves.IsRealVolume.restrict`: the restrictions.
* `BareCurves.bundleOperator_restrict`: the operators.
* `BareCurves.extend_mem_normalSections`, `BareCurves.extend_mem_bundlePotentials`: the extensions.
* `BareCurves.mem_bundlePotentials_of_isLocallyConstant`: terms of order zero on several parts.
-/

open Manifold Set SkeinCount Topology
open TopologicalSpace (Opens)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {π I : S → E →L[ℝ] E} {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ} {C : Opens S}

/-- The restriction of a normal field. -/
theorem restrict_mem_normalSections {w : S → E} (hw : w ∈ normalSections u i I) :
    (fun p : C => w p) ∈ normalSections (fun p : C => u p) i fun p => I p :=
  ⟨hw.1.comp contMDiff_subtype_val, fun p => hw.2.1 p, fun p hp =>
    hw.2.2 p (by rwa [ModelWithCorners.boundary_open] at hp)⟩

/-- Smooth fields are extended by zero. -/
theorem isSmoothAlong_extend (hu : IsBorderedCurve J i u) (hC : IsClosed (C : Set S)) {w : C → E}
    (hw : IsSmoothAlong (fun p : C => u p) w) :
    IsSmoothAlong u (Function.extend Subtype.val w 0) := fun p => by
  by_cases hp : p ∈ C
  · exact contMDiffAt_subtype_iff (x := ⟨p, hp⟩).1 ((hw ⟨p, hp⟩).congr_of_eventuallyEq
      (.of_forall fun q => by simp))
  · refine ((sectionSpace hu 0).zero_mem.1 p).congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hp] with q hq
    rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hq (ha ▸ a.2)]

/-- Normal fields are extended by zero. -/
theorem extend_mem_normalSections (hu : IsBorderedCurve J i u) (hC : IsClosed (C : Set S))
    {w : C → E} (hw : w ∈ normalSections (fun p : C => u p) i fun p => I p) :
    Function.extend Subtype.val w 0 ∈ normalSections u i I := by
  have h1 (p) (hp : p ∉ C) : Function.extend Subtype.val w 0 p = 0 :=
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hp (ha ▸ a.2)
  refine ⟨isSmoothAlong_extend hu hC hw.1, fun p => ?_, fun p hp => ?_⟩
  · by_cases h : p ∈ C
    · lift p to C using h
      simpa using hw.2.1 p
    · simp [h1 p h]
  · by_cases h : p ∈ C
    · lift p to C using h
      simpa using hw.2.2 p (by rwa [ModelWithCorners.boundary_open])
    · obtain ⟨m, hm⟩ := hu.mapsTo hp
      exact ⟨m, hm, 0, by simp [h1 p h]⟩

/-- The restriction of a volume form that is real on the threefold. -/
theorem IsRealVolume.restrict (hu : IsBorderedCurve J i u) (hC : IsClosed (C : Set S))
    (hΩ : IsRealVolume J i u Ω) : IsRealVolume J i (fun p : C => u p) fun p => Ω p where
  contMDiff a ha := by
    refine ((hΩ.contMDiff _ fun k => isSmoothAlong_extend hu hC (ha k)).comp
      contMDiff_subtype_val).congr fun p => ?_
    simp
  map_structure p := hΩ.map_structure p
  ne_zero p := hΩ.ne_zero p
  im_eq_zero p hp := hΩ.im_eq_zero p (by rwa [ModelWithCorners.boundary_open] at hp)

variable [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The differential of the restriction of a curve. -/
theorem curveDeriv_restrict (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (p : C) :
    curveDeriv (E := E) (fun q : C => u q) p = curveDeriv u p :=
  (hasMFDerivAt_restrict_opens (hu.mdifferentiable (by simp) p.1).hasMFDerivAt).mfderiv

/-- The operators along the restriction of a curve. -/
theorem bundleOperator_restrict (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) {w : S → E} (hw : IsSmoothAlong u w)
    (p : C) : bundleOperator J (fun q : C => u q) (fun q => π q) (fun q => A q) (fun q => w q) p =
      bundleOperator J u π A w p := by
  have h1 : alongDeriv (fun q : C => u q) (fun q : C => w q) p = alongDeriv u w p :=
    (hasMFDerivAt_restrict_opens (((contMDiff_field_iff.1 hw p.1).2.mdifferentiableAt
      (by simp)).hasMFDerivAt)).mfderiv
  simp only [bundleOperator, linearisedEquation, h1, curveDeriv_restrict hu]

/-- **The restriction of a curve** to an open part of the surface. -/
theorem IsBorderedCurve.restrict (hu : IsBorderedCurve J i u) (C : Opens S) :
    IsBorderedCurve J i fun p : C => u p where
  isAlmostComplexStructure := hu.isAlmostComplexStructure
  finrank_eq := hu.finrank_eq
  isSmoothEmbedding := hu.isSmoothEmbedding
  isTotallyReal := hu.isTotallyReal
  contMDiff := hu.contMDiff.comp contMDiff_subtype_val
  isHolomorphic p v := by simpa only [curveDeriv_restrict hu.contMDiff] using hu.isHolomorphic p v
  injective p := by simpa only [curveDeriv_restrict hu.contMDiff] using hu.injective p
  mapsTo p hp := hu.mapsTo (by rwa [ModelWithCorners.boundary_open] at hp)

/-- The restriction of a rotation of the normal planes. -/
theorem isNormalRotation_restrict (hu : IsBorderedCurve J i u) (hC : IsClosed (C : Set S))
    (hI : IsNormalRotation J u I) : IsNormalRotation J (fun p : C => u p) fun p => I p := by
  refine ⟨fun w hw => ?_, fun p e => ?_⟩
  · refine ((hI.1 _ (isSmoothAlong_extend hu hC hw)).comp contMDiff_subtype_val).congr fun p => ?_
    simp
  · rw [curveDeriv_restrict hu.contMDiff]
    exact hI.2 p e

/-- Smooth forms are extended by zero. -/
theorem contMDiff_form_extend (hu : IsBorderedCurve J i u) (hC : IsClosed (C : Set S))
    {f : C → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hf : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ fun v : TangentBundle (𝓡∂ 2) C =>
      (⟨u v.1, f v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) :
    ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ fun v : TangentBundle (𝓡∂ 2) S =>
      (⟨u v.1, Function.extend Subtype.val f 0 v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X) := by
  classical
  rintro ⟨p, a⟩
  by_cases hp : p ∈ C
  · let r (q : S) : C := if h : q ∈ C then ⟨q, h⟩ else ⟨p, hp⟩
    have hr (q : C) : r q = q := dif_pos q.2
    have hr' : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ r := fun q => by
      by_cases hq : q ∈ C
      · exact contMDiffAt_subtype_iff (x := ⟨q, hq⟩).1 (contMDiffAt_id.congr_of_eventuallyEq
          (.of_forall hr))
      · refine (contMDiffAt_const (c := ⟨p, hp⟩)).congr_of_eventuallyEq ?_
        filter_upwards [hC.isOpen_compl.mem_nhds hq] with q' hq'
        exact dif_neg hq'
    refine ((hf.comp (hr'.contMDiff_tangentMap le_rfl)) ⟨p, a⟩).congr_of_eventuallyEq ?_
    filter_upwards [(C.isOpen.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hp] with b hb
    obtain ⟨q, b⟩ := b
    lift q to C using hb
    have h1 : mfderiv (𝓡∂ 2) (𝓡∂ 2) r q = .id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← (hasMFDerivAt_restrict_opens
        (hr'.mdifferentiable (by simp) q.1).hasMFDerivAt).mfderiv, funext hr]
      exact mfderiv_id
    change _ = (⟨u (r q), f (r q) (mfderiv (𝓡∂ 2) (𝓡∂ 2) r q b)⟩ : TangentBundle 𝓘(ℝ, E) X)
    rw [h1, hr, Subtype.val_injective.extend_apply]
    rfl
  · refine ((sectionSpace hu 0).zero_mem.1.comp (Bundle.contMDiff_proj _)
      ⟨p, a⟩).congr_of_eventuallyEq ?_
    filter_upwards [(hC.isOpen_compl.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hp]
      with b hb
    rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hb (ha ▸ a.2)]
    rfl

/-- Terms of order zero are extended by zero. -/
theorem extend_mem_bundlePotentials (hu : IsBorderedCurve J i u) (hC : IsClosed (C : Set S))
    {A : C → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : A ∈ bundlePotentials J (fun p : C => u p) fun p => π p) :
    Function.extend Subtype.val A 0 ∈ bundlePotentials J u π := fun w hw => by
  have h1 := hA (fun p => w p) (hw.comp contMDiff_subtype_val)
  have h2 (p) (hp : p ∉ C) : ¬∃ a : C, a.1 = p := fun ⟨a, ha⟩ => hp (ha ▸ a.2)
  have h3 : (fun p => Function.extend Subtype.val A 0 p (w p)) =
      Function.extend Subtype.val (fun p : C => A p (w p)) 0 := funext fun p => by
    by_cases hp : p ∈ C
    · lift p to C using hp
      simp
    · rw [Function.extend_apply' _ _ _ (h2 p hp), Function.extend_apply' _ _ _ (h2 p hp)]
      rfl
  rw [h3]
  refine ⟨contMDiff_form_extend hu hC h1.1, fun p v => ?_⟩
  by_cases hp : p ∈ C
  · lift p to C using hp
    simpa using h1.2 p v
  · simp [Function.extend_apply' _ _ _ (h2 p hp)]

/-- Terms of order zero that are given on several parts of the surface. -/
theorem mem_bundlePotentials_of_isLocallyConstant {ι : Type*} {c : S → ι} (hc : IsLocallyConstant c)
    {A : ι → S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {O : Set S}
    (hA : ∀ k, A k ∈ bundlePotentials J u π ∧ tsupport (A k) ⊆ O) :
    (fun p => A (c p) p) ∈ bundlePotentials J u π ∧ tsupport (fun p => A (c p) p) ⊆ O := by
  have h1 (p : S) : (fun p => A (c p) p) =ᶠ[𝓝 p] A (c p) :=
    (hc.eventually_eq p).mono fun q hq => congrArg (A · q) hq
  refine ⟨fun w hw => ⟨fun v => (((hA (c v.1)).1 w hw).1 v).congr_of_eventuallyEq ?_,
    fun p => ((hA (c p)).1 w hw).2 p⟩, fun p hp => (hA (c p)).2 (by_contra fun h =>
      notMem_tsupport_iff_eventuallyEq.2 ((h1 p).trans (notMem_tsupport_iff_eventuallyEq.1 h)) hp)⟩
  filter_upwards [(FiberBundle.continuous_proj _ _).continuousAt (h1 v.1)] with v' hv'
  have h2 : A (c v'.1) v'.1 = A (c v.1) v'.1 := hv'
  rw [h2]

end BareCurves
