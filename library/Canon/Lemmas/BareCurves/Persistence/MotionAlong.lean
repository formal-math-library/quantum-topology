/-
Motions of a map with given velocities.
-/
import Canon.Lemmas.BareCurves.Linear.LinearisedEquation
import Canon.Lemmas.BareCurves.Linear.SpanningFields
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Motions with given velocities

A map from a compact manifold moves with given velocities, linear in a parameter.  Where the
velocities are tangent to a subset that is flat in charts, the moved points stay in it.

## Main definitions

* `BareCurves.IsMotionAlong`: motions with given velocities.
* `BareCurves.IsFlatChartAt`: charts in which the subset is flat.

## Main result

* `BareCurves.exists_isMotionAlong`: motions exist.

The definitions are for lemmas only.
-/

open Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {G H S : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G] [TopologicalSpace H] {I : ModelWithCorners ℝ G H}
  [TopologicalSpace S] [ChartedSpace H S] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {u : S → X} {b : S → V →L[ℝ] E} {L : Set X} {A : Set S} {K : Set V}

/-- The maps `F (·, v)` are motions of `u` with the velocities `r • b`, defined for small `v`; for
`v ∈ K` they carry `A` to `L`. -/
structure IsMotionAlong (I : ModelWithCorners ℝ G H) (u : S → X) (b : S → V →L[ℝ] E) (L : Set X)
    (A : Set S) (K : Set V) (F : S × V → X) (r : S → ℝ) : Prop where
  apply_zero : ∀ p, F (p, 0) = u p
  contMDiffAt : ∀ p, ∀ᶠ q in 𝓝 (p, 0), ContMDiffAt (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, E) ∞ F q
  hasMFDerivAt : ∀ p, HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) (fun v => F (p, v)) 0 (r p • b p)
  mem : ∀ p, ∀ᶠ q in 𝓝 (p, 0), q.1 ∈ A → q.2 ∈ K → F q ∈ L

/-- The chart `c` is flat at the points of `L` near `u p`, and `b` is tangent to `L`. -/
structure IsFlatChartAt (u : S → X) (b : S → V →L[ℝ] E) (L : Set X) (A : Set S) (K : Set V)
    (c : OpenPartialHomeomorph X E) (F : Submodule ℝ E) (p : S) : Prop where
  mem_source : u p ∈ c.source
  add_mem : ∀ᶠ q in 𝓝 (u p, (0 : E)), q.1 ∈ L → q.2 ∈ F → c.symm (c q.1 + q.2) ∈ L
  mfderiv_mem : ∀ᶠ q in 𝓝 p, q ∈ A → ∀ v ∈ K, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u q) (b q v) ∈ F

variable [FiniteDimensional ℝ V]
  (hb : ∀ v, ContMDiff I 𝓘(ℝ, E).tangent ∞ fun p => (⟨u p, b p v⟩ : TangentBundle 𝓘(ℝ, E) X))
include hb

/-- The fields in a chart. -/
private theorem contMDiffAt_mfderiv_apply {c : OpenPartialHomeomorph X E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {q : S × V} (hq : u q.1 ∈ c.source) :
    ContMDiffAt (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, E) ∞
      (fun q : S × V => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u q.1) (b q.1 q.2) : E)) q := by
  set e := Module.finBasis ℝ V
  have h1 (v : V) : ContMDiffAt (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, E) ∞
      (fun q : S × V => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u q.1) (b q.1 v) : E)) q :=
    (contMDiffAt_mfderiv (v := (⟨u q.1, b q.1 v⟩ : TangentBundle 𝓘(ℝ, E) X))
      (contMDiffAt_of_mem_maximalAtlas hc hq)).comp q ((hb v).comp contMDiff_fst q)
  refine (contMDiffAt_finsetSum (t := Finset.univ) fun j _ =>
    (((e.coord j).toContinuousLinearMap.contMDiff.comp contMDiff_snd) q).smul
      (h1 (e j))).congr_of_eventuallyEq (.of_forall fun q => ?_)
  let T : V →L[ℝ] E := (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u q.1)).comp (b q.1)
  change T q.2 = ∑ j, e.coord j q.2 • T (e j)
  conv_lhs => rw [← e.sum_repr q.2, map_sum]
  simp

open Classical in
/-- One more chart. -/
private theorem IsMotionAlong.exists_add {F : S × V → X} {r ρ : S → ℝ}
    (h : IsMotionAlong I u b L A K F r) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ)
    {c : OpenPartialHomeomorph X E} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {T : Submodule ℝ E} (hcρ : ∀ p ∈ tsupport ρ, IsFlatChartAt u b L A K c T p) :
    ∃ F', IsMotionAlong I u b L A K F' (r + ρ) := by
  let D (q : S × V) : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u q.1) (b q.1 q.2)
  let G (q : S × V) : X := c.symm (c (F q) + ρ q.1 • D q)
  let F' (q : S × V) : X := if q.1 ∈ tsupport ρ then G q else F q
  have hu := (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E) (M := X))).comp (hb 0)
  have h0 (p : S) : D (p, 0) = 0 :=
    (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u p)) (map_zero (b p))).trans (map_zero _)
  have hFc (p : S) : ContinuousAt F (p, 0) := (h.contMDiffAt p).self_of_nhds.continuousAt
  have hFs {p : S} (hp : p ∈ tsupport ρ) : ∀ᶠ q in 𝓝 (p, (0 : V)), F q ∈ c.source :=
    (hFc p).preimage_mem_nhds (c.open_source.mem_nhds
      ((h.apply_zero p).symm ▸ (hcρ p hp).mem_source))
  have hus {p : S} (hp : p ∈ tsupport ρ) : ∀ᶠ q in 𝓝 (p, (0 : V)), u q.1 ∈ c.source :=
    (hu.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds (hcρ p hp).mem_source)
  have hD {p : S} (hp : p ∈ tsupport ρ) : ContinuousAt (fun q => c (F q) + ρ q.1 • D q) (p, 0) :=
    (((c.continuousAt ((h.apply_zero p).symm ▸ (hcρ p hp).mem_source)).comp (hFc p)).add
      ((hρ.continuous.comp continuous_fst).continuousAt.smul
        (contMDiffAt_mfderiv_apply hb hc (q := (p, 0)) (hcρ p hp).mem_source).continuousAt))
  have hin {p : S} (hp : p ∈ tsupport ρ) : F' =ᶠ[𝓝 (p, 0)] G := by
    filter_upwards [hFs hp] with q hq
    by_cases hqρ : q.1 ∈ tsupport ρ
    · exact if_pos hqρ
    · have h1 : ρ q.1 = 0 := image_eq_zero_of_notMem_tsupport hqρ
      simp [F', G, hqρ, h1, c.left_inv hq]
  have hout {p : S} (hp : p ∉ tsupport ρ) : ∀ᶠ q in 𝓝 (p, (0 : V)), F' q = F q := by
    filter_upwards [(isClosed_tsupport ρ).isOpen_compl.preimage continuous_fst |>.mem_nhds
      (x := (p, (0 : V))) hp] with q hq
    exact if_neg hq
  refine ⟨F', fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · by_cases hp : p ∈ tsupport ρ
    · rw [(hin hp).self_of_nhds]
      simp [G, h0, h.apply_zero, c.left_inv (hcρ p hp).mem_source]
    · rw [(hout hp).self_of_nhds, h.apply_zero]
  · by_cases hp : p ∈ tsupport ρ
    · have h1 : c (F (p, 0)) + ρ p • D (p, 0) ∈ c.target := by
        rw [h0, smul_zero, add_zero, h.apply_zero]
        exact c.map_source (hcρ p hp).mem_source
      filter_upwards [(hin hp).eventually_nhds, hFs hp, hus hp, h.contMDiffAt p,
        (hD hp).preimage_mem_nhds (c.open_target.mem_nhds h1)] with q hq hqF hqu hqs hqt
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hq
      exact ((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
        (c.open_target.mem_nhds hqt)).comp q (((contMDiffAt_of_mem_maximalAtlas hc hqF).comp q
          hqs).add ((hρ.comp contMDiff_fst q).smul (contMDiffAt_mfderiv_apply hb hc hqu)))
    · filter_upwards [(hout hp).eventually_nhds, h.contMDiffAt p] with q hq hqs
      exact hqs.congr_of_eventuallyEq hq
  · by_cases hp : p ∈ tsupport ρ
    · have hs := (hcρ p hp).mem_source
      have hcd := FloerAnalysis.mdifferentiable_of_mem_maximalAtlas hc
      let C : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u p)
      have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (F (p, 0)) C := by
        rw [h.apply_zero]
        exact (hcd.mdifferentiableAt hs).hasMFDerivAt
      have h2 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) (fun v => c (F (p, v)) + ρ p • D (p, v)) 0
          (C.comp (r p • b p) + ρ p • C.comp (b p)) :=
        (h1.comp (0 : V) (h.hasMFDerivAt p)).add (ρ p • C.comp (b p)).hasMFDerivAt
      have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (F (p, 0)) + ρ p • D (p, 0))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (u p))) := by
        rw [h0, smul_zero, add_zero, h.apply_zero]
        exact (hcd.mdifferentiableAt_symm (c.map_source hs)).hasMFDerivAt
      have h4 := (h3.comp (0 : V) h2).congr_of_eventuallyEq
        ((Continuous.prodMk_right p).tendsto (0 : V) |>.eventually (hin hp))
      let C' : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (u p))
      have h5 (e : E) : C' (C e) = e :=
        congrArg (fun T : E →L[ℝ] E => T e) (hcd.symm_comp_deriv hs)
      have h6 : C'.comp (C.comp (r p • b p) + ρ p • C.comp (b p)) = (r + ρ) p • b p :=
        ContinuousLinearMap.ext fun v => by simp [h5, add_smul]
      exact h4.congr_mfderiv h6
    · have h1 : ρ p = 0 := image_eq_zero_of_notMem_tsupport hp
      rw [Pi.add_apply, h1, add_zero]
      exact (h.hasMFDerivAt p).congr_of_eventuallyEq
        ((Continuous.prodMk_right p).tendsto (0 : V) |>.eventually (hout hp))
  · by_cases hp : p ∈ tsupport ρ
    · have h1 : Tendsto (fun q : S × V => (F q, ρ q.1 • D q)) (𝓝 (p, 0)) (𝓝 (u p, 0)) := by
        refine Filter.Tendsto.prodMk_nhds (h.apply_zero p ▸ hFc p) ?_
        have h2 := ((hρ.continuous.comp continuous_fst).continuousAt.smul (contMDiffAt_mfderiv_apply
          hb hc (q := (p, 0)) (hcρ p hp).mem_source).continuousAt).tendsto
        have h3 : ρ p • D (p, 0) = 0 := by rw [h0, smul_zero]
        exact h3 ▸ h2
      filter_upwards [hin hp, h.mem p, h1.eventually (hcρ p hp).add_mem,
        (continuous_fst.tendsto (p, (0 : V))).eventually (hcρ p hp).mfderiv_mem]
        with q hq hqL hqc hqd hqA hqK
      rw [hq]
      exact hqc (hqL hqA hqK) (T.smul_mem _ (hqd hqA _ hqK))
    · filter_upwards [hout hp, h.mem p] with q hq hqL hqA hqK
      exact hq ▸ hqL hqA hqK

/-- **Motions with given velocities.** -/
theorem exists_isMotionAlong [CompactSpace S] [T2Space S] [FiniteDimensional ℝ G] [IsManifold I ∞ S]
    (hA : MapsTo u A L) (hL : ∀ p, ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X, ∃ T,
      ∀ᶠ q in 𝓝 p, IsFlatChartAt u b L A K c T q) :
    ∃ F, IsMotionAlong I u b L A K F 1 := by
  classical
  choose c hc T hT using hL
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun p => interior {q | IsFlatChartAt u b L A K (c p) (T p) q}) (fun p => isOpen_interior)
    fun p _ => mem_iUnion.2 ⟨p, mem_interior_iff_mem_nhds.2 (hT p)⟩
  have hfin := f.locallyFinite.finite_nonempty_of_compact
  have hu := (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E) (M := X))).comp (hb 0)
  have key (s : Finset S) : ∃ F, IsMotionAlong I u b L A K F (∑ p ∈ s, ⇑(f p)) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun q => u q.1, fun p => rfl, fun p => .of_forall fun q => hu.comp contMDiff_fst q,
        fun p => ?_, fun p => .of_forall fun q hq _ => hA hq⟩
      rw [Finset.sum_empty, Pi.zero_apply, zero_smul]
      exact hasMFDerivAt_const _ _
    | insert a s ha h =>
      obtain ⟨F, hF⟩ := h
      obtain ⟨F', hF'⟩ := hF.exists_add hb (f a).contMDiff (hc a) fun p hp =>
        interior_subset (hf a hp)
      exact ⟨F', by rwa [Finset.sum_insert ha, add_comm]⟩
  obtain ⟨F, hF⟩ := key hfin.toFinset
  refine ⟨F, ?_⟩
  convert hF using 1
  refine funext fun p => ?_
  rw [Finset.sum_apply, Pi.one_apply, ← f.sum_eq_one (mem_univ p)]
  exact finsum_eq_sum_of_support_subset _ fun q hq => hfin.mem_toFinset.2 ⟨p, hq⟩

end BareCurves
