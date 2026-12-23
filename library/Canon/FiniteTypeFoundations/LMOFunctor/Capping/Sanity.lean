/-
Tests for capping a cube with a ball.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Capping
import Canon.Bordism.Monoidal
import Canon.Lemmas.FiniteTypeFoundations.Capping.HomologySphere
import Canon.Lemmas.FiniteTypeFoundations.Capping.Unique
import Canon.Lemmas.FiniteTypeFoundations.Examples.CappedCube
import Canon.Lemmas.FiniteTypeFoundations.LocalDegree.Carries
import Canon.Lemmas.Knot.StereographicOrientation

/-!
# Tests for capping a cube with a ball

* Example: the cube capped with a ball is the standard oriented three-sphere.
* The inclusion of the cube in the sphere keeps the standard orientation and not the reversed one.
* A capped Lagrangian cobordism is a homology sphere, and all cappings of one cobordism agree by
  orientation-preserving homeomorphisms.
* Non-example: nothing capped with a ball is the disjoint union of two non-empty manifolds.
* Capping depends only on the class of the cobordism.
* The copy of the cobordism and the ball meet in a sphere, off which the ball misses the copy.
-/

noncomputable section

namespace FiniteTypeFoundations.CappingSanity

open Set Topology TopManifold LocalDegree
open scoped Manifold ContDiff

/-- **The inclusion of the cube in the sphere keeps the standard orientation.** -/
theorem isPositiveAlong_cubeInclusion :
    cubeCobordism.IsPositiveAlong roundThreeSphere cubeInclusion :=
  ⟨patchInterior, cubePatch, isPatch_cubePatch.continuousOn.mono patchInterior_subset,
    isOpen_patchInterior, ⟨_, patchInterior_nonempty⟩, isPatch_cubePatch.isOpenEmbedding_interior,
    fun q hq => (Knot.contMDiff_stereoInv.contMDiffAt.congr_of_eventuallyEq
      (cubeInclusion_comp_cubePatch hq)).contMDiffWithinAt,
    fun q hq => Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
      (Knot.preserves_stereoInv q) (cubeInclusion_comp_cubePatch hq).symm,
    fun q hq => hasSimplexClass_cubePatch cubeCobordism.preservesBoundaryOrientation hq⟩

/-- **An embedding of a cobordism keeps one orientation at most.** -/
theorem not_isPositiveAlong_neg {M : Cobordism 0 0} {N : BordismB.ClosedOrientedManifold 3}
    {i : C(M.carrier, N.carrier)} (hi : Function.Injective i) (h : M.IsPositiveAlong N i) :
    ¬ M.IsPositiveAlong { N with orientation := -N.orientation } i := by
  obtain ⟨U, ψ, hψ, hU, ⟨q, hq⟩, hemb, hsm, hp, hcl⟩ := h
  rintro ⟨U', ψ', hψ', hU', ⟨q', hq'⟩, hemb', hsm', hp', hcl'⟩
  have := M.isTopologicalManifold.t2Space
  have hinj : InjOn ψ U := injOn_iff_injective.2 hemb.injective
  have hinj' : InjOn ψ' U' := injOn_iff_injective.2 hemb'.injective
  obtain ⟨hm, hc⟩ := hcl q hq
  obtain ⟨hm', hc'⟩ := hcl' q' hq'
  rw [localClass_eq M.orientation ⟨ψ q, hm⟩] at hc
  rw [localClass_eq M.orientation ⟨ψ' q', hm'⟩] at hc'
  have hsign : ∀ {o : Manifold.Orientation (𝓡 3) N.carrier} {g : Space → N.carrier} {V : Set Space}
      {y : Space}, IsOpen V → y ∈ V → ContMDiffOn (𝓡 3) (𝓡 3) ∞ g V →
      (Manifold.Orientation.euclidean 3).PreservesAt o g y → o.HasLocalSign g y 1 :=
    fun {o g V y} hV hy hg hy' => hasLocalSign_of_preservesAt hy'
      ((hg.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp))
      (Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz =>
        hg.continuousOn.continuousAt (hV.mem_nhds hz))
  have h1 : N.orientation.HasLocalSign (i ∘ ψ') q' 1 :=
    M.hasLocalSign_of_carries hi hU hψ hinj hq hm
      ((hasSimplexClass_iff_carries hψ hinj hU Subset.rfl hq _).1 hc)
      (hsign hU hq hsm (hp q hq)) hU' hψ' hinj' hq' hm'
      ((hasSimplexClass_iff_carries hψ' hinj' hU' Subset.rfl hq' _).1 hc')
  have h2 : N.orientation.HasLocalSign (i ∘ ψ') q' (-1) :=
    hasLocalSign_neg_one_of_neg (hsign hU' hq' hsm' (hp' q' hq'))
  exact absurd (h1.unique hU' (i.continuous.comp_continuousOn hψ') (hi.comp_injOn hinj') hq' h2)
    (by norm_num)

/-- **The inclusion of the cube does not keep the reversed orientation of the sphere.** -/
theorem not_isPositiveAlong_reversed :
    ¬ cubeCobordism.IsPositiveAlong
      { roundThreeSphere with orientation := -roundThreeSphere.orientation } cubeInclusion := by
  obtain ⟨j, hi, -⟩ := exists_ball_compl_cube
  exact not_isPositiveAlong_neg hi.injective isPositiveAlong_cubeInclusion

/-- Example: the cube capped with a ball is the round three-sphere. -/
theorem isCappedBy_cube : cubeCobordism.IsCappedBy roundThreeSphere := by
  obtain ⟨j, hi, hj, hu, hsplit, hsphere⟩ := exists_ball_compl_cube
  exact ⟨cubeInclusion, j, hi, hj, hu, hsplit, hsphere, isPositiveAlong_cubeInclusion⟩

/-- **A capped Lagrangian cobordism is an integral homology sphere**, as in the source. -/
theorem isIntegralHomologySphere_of_isCappedBy {M : Cobordism 0 0}
    {N : BordismB.ClosedOrientedManifold 3} (h : M.IsCappedBy N) (hM : M.IsLagrangian) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier :=
  h.isIntegralHomologySphere hM

/-- **Capping is unique up to orientation-preserving homeomorphism.** -/
theorem exists_homeomorph_of_isCappedBy {M : Cobordism 0 0}
    {N N' : BordismB.ClosedOrientedManifold 3} (h : M.IsCappedBy N) (h' : M.IsCappedBy N') :
    ∃ e : N.carrier ≃ₜ N'.carrier, N.orientation.HomeomorphPreserves N'.orientation e :=
  h.exists_homeomorph h'

/-- A capped cobordism is connected: two connected sets which meet cover it. -/
theorem connectedSpace_of_isCappedBy {M : Cobordism 0 0} {N : BordismB.ClosedOrientedManifold 3}
    (h : M.IsCappedBy N) : ConnectedSpace N.carrier := by
  obtain ⟨i, j, -, -, hu, -, hs, -⟩ := h
  have := M.connectedSpace
  have : ConnectedSpace (Metric.closedBall (0 : Space) 1) := isConnected_iff_connectedSpace.1
    ((convex_closedBall (0 : Space) 1).isConnected ⟨0, by simp⟩)
  have hne : (range i ∩ range j).Nonempty := by
    rw [hs]
    exact ⟨_, ⟨EuclideanSpace.single 0 1, by simp⟩, by simp, rfl⟩
  rw [connectedSpace_iff_univ, ← hu]
  exact (isConnected_range i.continuous).union hne (isConnected_range j.continuous)

/-- Non-example: no capped cobordism is the disjoint union of two spheres. -/
theorem not_isCappedBy_sum (M : Cobordism 0 0) :
    ¬ M.IsCappedBy (roundThreeSphere.sum roundThreeSphere) := fun h => by
  have : ConnectedSpace (roundThreeSphere.carrier ⊕ roundThreeSphere.carrier) :=
    connectedSpace_of_isCappedBy h
  have hne : Nonempty roundThreeSphere.carrier := ⟨Knot.stereoInv 0⟩
  have hc : IsClopen (range (Sum.inl : roundThreeSphere.carrier →
      roundThreeSphere.carrier ⊕ roundThreeSphere.carrier)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  rcases isClopen_iff.1 hc with h0 | h1
  · exact (range_nonempty Sum.inl).ne_empty h0
  · obtain ⟨a, ha⟩ := h1.symm.subset (mem_univ (Sum.inr (Classical.arbitrary _)))
    exact Sum.inl_ne_inr ha

/-- The ball meets the copy of the cobordism exactly in its boundary, the copy of the boundary
sphere of the ball. -/
theorem exists_ball_meets_in_boundary {M : Cobordism 0 0}
    {N : BordismB.ClosedOrientedManifold 3} (h : M.IsCappedBy N) :
    ∃ (i : C(M.carrier, N.carrier)) (j : C(Metric.closedBall (0 : Space) 1, N.carrier)),
      IsEmbedding i ∧ IsEmbedding j ∧
        (∀ x, i x ∈ range j ↔ x ∈ TopManifold.manifoldBoundary 3 M.carrier) ∧
        ∀ y, j y ∈ range i ↔ ‖(y : Space)‖ = 1 := by
  obtain ⟨i, j, hi, hj, -, hb, hs, -⟩ := h
  refine ⟨i, j, hi, hj, fun x => ?_, fun y => ?_⟩
  · rw [← M.range_param]
    refine ⟨fun hx => ?_, fun hx => (hb.symm.subset ⟨x, hx, rfl⟩).2⟩
    obtain ⟨x', hx', e⟩ := hb.subset ⟨mem_range_self x, hx⟩
    exact hi.injective e ▸ hx'
  · refine ⟨fun hy => ?_, fun hy => (hs.symm.subset ⟨y, hy, rfl⟩).1⟩
    obtain ⟨y', hy', e⟩ := hs.subset ⟨hy, mem_range_self y⟩
    exact hj.injective e ▸ hy'

/-- Equivalent cobordisms are capped by the same manifolds. -/
theorem isCappedBy_of_equivalent {M M' : Cobordism 0 0} {N : BordismB.ClosedOrientedManifold 3}
    (e : M.Equivalent M') (h : M.IsCappedBy N) : M'.IsCappedBy N := by
  obtain ⟨F, hF, ho⟩ := e
  obtain ⟨i, j, hi, hj, hu, hb, hs, U, ψ, hψ, hU, hne, hemb, hsm, hp, hcl⟩ := h
  let i' : C(M'.carrier, N.carrier) := i.comp ⟨F.symm, F.symm.continuous⟩
  have hri : range i' = range i := F.symm.surjective.range_comp i
  have hrp : F.symm '' range M'.param = range M.param := by
    rw [← range_comp]
    exact congrArg range (funext fun p => F.symm_apply_eq.2 (hF p).symm)
  have hcomp : i' ∘ (F ∘ ψ) = i ∘ ψ := funext fun q => congrArg i (F.symm_apply_apply _)
  have hM := M.isTopologicalManifold
  have hM' := M'.isTopologicalManifold
  have := hM.t2Space
  have := hM'.t2Space
  have hid : IsOpenEmbedding ((univ : Set M.carrier).domRestrict F) :=
    F.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  refine ⟨i', j, hi.comp F.symm.isEmbedding, hj, by rw [hri, hu], ?_, by rw [hri, hs], U, F ∘ ψ,
    F.continuous.comp_continuousOn hψ, hU, hne, F.isOpenEmbedding.comp hemb,
    hcomp ▸ hsm, fun q hq => hcomp ▸ hp q hq, fun q hq => ?_⟩
  · rw [hri, hb, show ⇑i' = ⇑i ∘ ⇑F.symm from rfl, image_comp, hrp]
  · obtain ⟨hm, hc⟩ := hcl q hq
    have hc' := (preservesOn_iff hM hM' isOpen_univ hid).1 ho _ (mem_univ _) hm
    have hcarry : (F ∘ ψ) q ∈ manifoldInterior 3 M'.carrier :=
      (mem_manifoldInterior_iff_of_embedding (f := F ∘ ψ) hU (F.isOpenEmbedding.comp hemb) hq).2
        fun {_} => notMem_boundary_of_mem_source (OpenPartialHomeomorph.refl Space) (mem_univ q)
    refine ⟨hcarry, ?_⟩
    have hinj : InjOn ψ U := injOn_iff_injective.2 hemb.injective
    rw [localClass_eq M.orientation ⟨ψ q, hm⟩] at hc
    rw [localClass_eq M'.orientation ⟨(F ∘ ψ) q, hcarry⟩]
    exact (hasSimplexClass_iff_carries (F.continuous.comp_continuousOn hψ)
      (F.injective.comp_injOn hinj) hU Subset.rfl hq _).2
      (((hasSimplexClass_iff_carries hψ hinj hU Subset.rfl hq _).1 hc).comp hc')

end FiniteTypeFoundations.CappingSanity

end
