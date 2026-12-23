/-
Positive smooth parametrisations inside an embedded oriented cobordism.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamOrientable
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Manifold.Orientation.Euclidean

/-!
# Positive patches of an embedded cobordism

A cobordism embedded in a closed smooth oriented 3-manifold contains a small smooth patch of the
manifold which is positive for the orientation of the cobordism, if need be after a reflection,
and positive for one of the two orientations of the manifold.

## Main results

* `FiniteTypeFoundations.carries_spaceClass_reflect`: the reflection reverses three-space.
* `FiniteTypeFoundations.Cobordism.exists_positive_patch`: the patch.
-/

open AlgebraicTopology Set Topology TopManifold Filter DoubleModels
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

/-- The reflection of three-space is smooth. -/
theorem contDiff_reflect_three : ContDiff ℝ ∞ (reflect 3) := by
  refine contDiff_euclidean.2 fun i => ?_
  by_cases hi : i = 0
  · subst hi
    simpa only [reflect_apply_zero] using (contDiff_piLp_apply (p := 2)).neg
  · simpa only [reflect_apply_of_ne 3 _ hi] using contDiff_piLp_apply (p := 2)

/-- **The reflection reverses three-space.** -/
theorem carries_spaceClass_reflect (x : Space) :
    Carries spaceClass (-spaceClass) (reflect 3) x := by
  have hloc : IsLocallyConsistent ℤ 3 spaceClass := fun q => by
    obtain ⟨U, hU, hqU, ζ, hζ⟩ := (hasSimplexClass_spaceClass q).exists_nhds (injOn_id _)
      fun V _ hV => by rwa [image_id]
    exact ⟨U, hU, hqU, ζ, fun y hy =>
      (hζ y hy).unique (hasSimplexClass_spaceClass y) isOpen_univ (injOn_id _)⟩
  exact Carries.intro (f := reflect 3) IsOpenEmbedding.id x (continuous_reflect 3)
    (reflect_injective 3) (spaceClass x)
    (homologyAlong.map_eq_of_eq_id ℤ id _ _ (fun _ => rfl) spaceClass x)
    (hloc.map_reflect x)

/-- **A positive patch of an embedded cobordism.** -/
theorem Cobordism.exists_positive_patch {g f : ℕ} (M : Cobordism g f) {N : Type}
    [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (o : Manifold.Orientation (𝓡 3) N) {i : C(M.carrier, N)} (hi : Function.Injective i) :
    ∃ (o' : Manifold.Orientation (𝓡 3) N) (U : Set Space) (ψ : Space → M.carrier)
      (hψ : ContinuousOn ψ U), IsOpen U ∧ U.Nonempty ∧ IsOpenEmbedding (U.domRestrict ψ) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (i ∘ ψ) U ∧
      (∀ q ∈ U, (Manifold.Orientation.euclidean 3).PreservesAt o' (i ∘ ψ) q) ∧
      ∀ q ∈ U, ∃ h : ψ q ∈ manifoldInterior 3 M.carrier,
        HasSimplexClass hψ (ψ q) spaceOrientation
          ((homologyAlong.map ℤ (Subtype.val : manifoldInterior 3 M.carrier → M.carrier)
            continuous_subtype_val Subtype.val_injective ⟨ψ q, h⟩ 3).hom
              (M.orientation.toFun ⟨ψ q, h⟩).val) := by
  have := M.compactSpace
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  have : Nonempty M.carrier := M.connectedSpace.toNonempty
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN : IsTopologicalManifold 3 N := .of_chartedSpace_euclideanSpace
  have hie : IsEmbedding i := (i.continuous.isClosedEmbedding hi).isEmbedding
  -- the interior of the cobordism is open in the manifold
  let I : Set M.carrier := manifoldInterior 3 M.carrier
  have hI : ∀ x : I, ∃ e : OpenPartialHomeomorph I (EuclideanSpace ℝ (Fin 3)), x ∈ e.source := by
    intro x
    have : Nonempty I := ⟨x⟩
    rcases hM.exists_chart (x : M.carrier) with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ, h0⟩
    · exact ⟨((LocalDegree.isOpen_manifoldInterior hM).isOpenEmbedding_subtypeVal
        |>.toOpenPartialHomeomorph
        _).trans Φ, trivial, hΦ⟩
    · exact absurd ⟨Φ, hΦ, h0⟩ x.2
  have hO : IsOpen (i '' I) := by
    rw [← range_domRestrict]
    exact (isOpenEmbedding_interior_of_injective hN hI (i.continuous.comp continuous_subtype_val)
      (hi.comp Subtype.val_injective)).1.isOpen_range
  have hinv : ∀ y ∈ i '' I, i (Function.invFun i y) = y ∧ Function.invFun i y ∈ I := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Function.leftInverse_invFun hi u]
    exact ⟨rfl, hu⟩
  -- a parametrisation which carries the classes gives the patch
  have key : ∀ (e : OpenPartialHomeomorph Space N), e.MDifferentiable (𝓡 3) (𝓡 3) →
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source → ∀ W, IsOpen W → W ⊆ e.source →
      MapsTo e W (i '' I) → ∀ q₀ ∈ W,
      (∀ q ∈ W, Carries spaceClass (localClass M.orientation) (Function.invFun i ∘ e) q) →
      ∃ (o' : Manifold.Orientation (𝓡 3) N) (U : Set Space) (ψ : Space → M.carrier)
        (hψ : ContinuousOn ψ U), IsOpen U ∧ U.Nonempty ∧ IsOpenEmbedding (U.domRestrict ψ) ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (i ∘ ψ) U ∧
        (∀ q ∈ U, (Manifold.Orientation.euclidean 3).PreservesAt o' (i ∘ ψ) q) ∧
        ∀ q ∈ U, ∃ h : ψ q ∈ manifoldInterior 3 M.carrier,
          HasSimplexClass hψ (ψ q) spaceOrientation
            ((homologyAlong.map ℤ (Subtype.val : manifoldInterior 3 M.carrier → M.carrier)
              continuous_subtype_val Subtype.val_injective ⟨ψ q, h⟩ 3).hom
                (M.orientation.toFun ⟨ψ q, h⟩).val) := by
    intro e he hsm W hW hWs hWO q₀ hq₀ hcar
    have hat : ContMDiffAt (𝓡 3) (𝓡 3) 1 e q₀ :=
      ((hsm q₀ (hWs hq₀)).contMDiffAt (e.open_source.mem_nhds (hWs hq₀))).of_le (by norm_num)
    obtain ⟨o', ho'⟩ : ∃ o' : Manifold.Orientation (𝓡 3) N,
        (Manifold.Orientation.euclidean 3).PreservesAt o' e q₀ := by
      rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o
        (he.mfderiv_bijective (hWs hq₀)) with h | h
      exacts [⟨o, h⟩, ⟨-o, h⟩]
    obtain ⟨V, hV, hVo, hqV⟩ := _root_.eventually_nhds_iff.1 (ho'.eventually hat)
    have heq : EqOn (i ∘ (Function.invFun i ∘ e)) e (W ∩ V) := fun q hq =>
      (hinv _ (hWO hq.1)).1
    have hU : IsOpen (W ∩ V) := hW.inter hVo
    have hc : ContinuousOn (Function.invFun i ∘ e) (W ∩ V) :=
      hie.isInducing.continuousOn_iff.2
        ((e.continuousOn.mono (inter_subset_left.trans hWs)).congr heq)
    have hinj : InjOn (Function.invFun i ∘ e) (W ∩ V) := fun p hp q hq hpq =>
      e.injOn (hWs hp.1) (hWs hq.1) (by rw [← heq hp, ← heq hq]; exact congrArg i hpq)
    have hmem : ∀ q ∈ W ∩ V, (Function.invFun i ∘ e) q ∈ manifoldInterior 3 M.carrier :=
      fun q hq => (hinv _ (hWO hq.1)).2
    refine ⟨o', W ∩ V, Function.invFun i ∘ e, hc, hU, ⟨q₀, hq₀, hqV⟩,
      (isOpenEmbedding_interior_of_injective hM (fun q => ?_) hc.domRestrict
        hinj.injective).1, (hsm.mono (inter_subset_left.trans hWs)).congr heq,
      fun q hq => (hV q hq.2).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU.mem_nhds hq) heq).symm,
      fun q hq => ⟨hmem q hq, ?_⟩⟩
    · have : Nonempty ↥(W ∩ V) := ⟨q⟩
      exact ⟨hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩
    · rw [localClass_eq M.orientation ⟨_, hmem q hq⟩]
      exact (hasSimplexClass_iff_carries hc hinj hU Subset.rfl hq _).2 (hcar q hq.1)
  -- a small ball in a chart
  let q₁ : Space := !₂[0, 3 / 4, 1 / 2]
  obtain ⟨ψ₁, _, -, -, hψ₁⟩ := M.preservesBoundaryOrientation
  have h0 : q₁ 0 = 0 := rfl
  have h1 : q₁ 1 = 3 / 4 := rfl
  have h2 : q₁ 2 = 1 / 2 := rfl
  obtain ⟨hp, -⟩ := hψ₁ q₁ (by norm_num [patchBox, h0, h1, h2]) (by norm_num [h2])
  let c : OpenPartialHomeomorph N Space := chartAt (EuclideanSpace ℝ (Fin 3)) (i (ψ₁ q₁))
  let e : OpenPartialHomeomorph Space N := c.symm
  have hy : i (ψ₁ q₁) ∈ c.source := mem_chart_source _ _
  have hq₀ : c (i (ψ₁ q₁)) ∈ e.source ∩ e ⁻¹' (i '' I) := by
    refine ⟨c.map_source hy, ?_⟩
    rw [mem_preimage, c.left_inv hy]
    exact ⟨_, hp, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage hO) _ hq₀
  set q₀ : Space := c (i (ψ₁ q₁))
  let W : Set Space := Metric.ball q₀ r
  have he : e.MDifferentiable (𝓡 3) (𝓡 3) := (mdifferentiable_chart _).symm
  have hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source := contMDiffOn_chart_symm
  have hWO : MapsTo e W (i '' I) := fun q hq => (hball hq).2
  have hWs : W ⊆ e.source := fun q hq => (hball hq).1
  have hc : ContinuousOn (Function.invFun i ∘ e) W := hie.isInducing.continuousOn_iff.2
    ((e.continuousOn.mono hWs).congr fun q hq => (hinv _ (hWO hq)).1)
  have hinj : InjOn (Function.invFun i ∘ e) W := fun p hp q hq hpq => e.injOn (hWs hp) (hWs hq) (by
    rw [← (hinv _ (hWO hp)).1, ← (hinv _ (hWO hq)).1]; exact congrArg i hpq)
  have hemb : IsOpenEmbedding (W.domRestrict (Function.invFun i ∘ e)) :=
    (isOpenEmbedding_interior_of_injective hM (fun q => by
      have : Nonempty W := ⟨q⟩
      exact ⟨Metric.isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
      hc.domRestrict hinj.injective).1
  rcases carries_or_carries_neg (isFamilyOn_spaceClass.mono Metric.isOpen_ball (subset_univ _))
      (isFamilyOn_localClass M.orientation hM) (convex_ball q₀ r).isPreconnected hemb
      (fun q hq => (hinv _ (hWO hq)).2) with h | h
  · exact key e he hsm W Metric.isOpen_ball hWs hWO q₀ (Metric.mem_ball_self hr) h
  · let R : OpenPartialHomeomorph Space Space := (reflectHomeomorph 3).toOpenPartialHomeomorph
    have hRd : R.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨(contDiff_reflect_three.contMDiff.mdifferentiable (by simp)).mdifferentiableOn,
        (contDiff_reflect_three.contMDiff.mdifferentiable (by simp)).mdifferentiableOn⟩
    refine key (R.trans e) (hRd.trans he)
      (hsm.comp (contDiff_reflect_three.contMDiff.contMDiffOn) fun q hq => hq.2)
      (reflect 3 ⁻¹' W) (Metric.isOpen_ball.preimage (continuous_reflect 3))
      (fun q hq => ⟨trivial, hWs hq⟩) (fun q hq => hWO hq) (reflect 3 q₀) ?_ fun q hq => ?_
    · rw [mem_preimage, reflect_reflect]
      exact Metric.mem_ball_self hr
    · have hn := (h (reflect 3 q) hq).neg
      rw [neg_neg] at hn
      exact (carries_spaceClass_reflect q).comp hn

end FiniteTypeFoundations

end
