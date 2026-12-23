/-
The linking number of a curve with a Lagrangian is its number of hits with the four-chain.
-/
import Canon.Lemmas.BareCurves.HitNumber
import Canon.Lemmas.DiscEmbedding.Dual.SignChart
import Canon.Lemmas.FurtherProofs.SkeinCount.ChainHits
import Canon.Lemmas.TopologicalFour.Immersion.Signs

/-!
# The linking number as a number of hits

In an open subset of six-space the intersections of a surface `f` and a four-chain `g` are the zeros
of `f p - g w`, and their signs are those of the Jacobian determinants.

## Main results

* `BareCurves.jacobianSign_eq_intersectionSign`: the sign of an intersection.
* `BareCurves.hasHits_linkingNumber_of_totallyReal`, `BareCurves.hasHits_linkingNumber`: the linking
  number of a curve with a totally real threefold, and with a Lagrangian.
-/

open Filter Manifold Set SignedZeros SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

section Sign

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {f : S → Room} {g : W → Room}

/-- The determinant of the difference of two maps. -/
private theorem det_comp_fst_sub_comp_snd (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] Room)
    (B : EuclideanSpace ℝ (Fin 4) →L[ℝ] Room) :
    (A.comp (ContinuousLinearMap.fst ℝ _ _) - B.comp (ContinuousLinearMap.snd ℝ _ _)).det =
      LinearMap.det (LinearMap.coprod (A : _ →ₗ[ℝ] Room) (B : _ →ₗ[ℝ] Room)) := by
  have h : (A.comp (ContinuousLinearMap.fst ℝ _ _) - B.comp (ContinuousLinearMap.snd ℝ _ _) :
      Room →L[ℝ] Room).toLinearMap = (LinearMap.coprod (A : _ →ₗ[ℝ] Room) (B : _ →ₗ[ℝ] Room)).comp
        (LinearMap.prodMap LinearMap.id (-LinearMap.id)) :=
    LinearMap.ext fun x => by simp [sub_eq_add_neg]
  refine (congrArg LinearMap.det h).trans ?_
  rw [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, ← neg_one_smul ℝ,
    LinearMap.det_smul, LinearMap.det_id]
  norm_num

/-- The sign of an intersection is that of a Jacobian determinant. -/
theorem jacobianSign_eq_intersectionSign {κ κ'}
    (hκ : IsInsideAtlas (BorderedRiemannSurface.orientation S) κ) (hκ' : IsInsideAtlas o κ')
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Room) ∞ f) (hg : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Room) ∞ g)
    (r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W) (hr : f r.1 = g r.2) :
    jacobianSign (fun r => (κ r.1).prod (κ' r.2)) (fun r => f r.1 - g r.2) r =
      intersectionSign (BorderedRiemannSurface.orientation S) o roomOrientation f g r.1 r.2 := by
  have hx : κ r.1 r.1 ∈ (κ r.1).target := (κ r.1).map_source (hκ.isOrientedAtlas.mem_source r.1)
  have hy : κ' r.2 r.2 ∈ (κ' r.2).target :=
    (κ' r.2).map_source (hκ'.isOrientedAtlas.mem_source r.2)
  have h1 : (((κ r.1).symm (κ r.1 r.1) : (𝓡∂ 2).interior S) : S) = r.1 := by
    rw [(κ r.1).left_inv (hκ.isOrientedAtlas.mem_source r.1)]
  have h2 : (((κ' r.2).symm (κ' r.2 r.2) : (𝓡∂ 4).interior W) : W) = r.2 := by
    rw [(κ' r.2).left_inv (hκ'.isOrientedAtlas.mem_source r.2)]
  have hσ := (hκ.contMDiffOn r.1).contMDiffAt ((κ r.1).open_target.mem_nhds hx)
  have hτ := (hκ'.contMDiffOn r.2).contMDiffAt ((κ' r.2).open_target.mem_nhds hy)
  have h3 := DiscEmbedding.intersectionSign_comp roomOrientation (f := f) (g := g)
    (hκ.preservesAt r.1 _ hx) (hκ'.preservesAt r.2 _ hy) (hσ.mdifferentiableAt (by simp))
    (hτ.mdifferentiableAt (by simp)) ((hf _).mdifferentiableAt (by simp))
    ((hg _).mdifferentiableAt (by simp))
  rw [h1, h2] at h3
  have h4 := intersectionSign_model_prod
    (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) _ from
      (Manifold.Orientation.euclidean 2).toFun 0)
    (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4)) _ from
      (Manifold.Orientation.euclidean 4).toFun 0)
    (f ∘ fun x => ((κ r.1).symm x : S)) (g ∘ fun x => ((κ' r.2).symm x : W)) (κ r.1 r.1)
    (κ' r.2 r.2) (by rw [Function.comp_apply, Function.comp_apply, h1, h2, hr])
  refine Eq.trans ?_ (h4.symm.trans h3)
  have hfd : DifferentiableAt ℝ (f ∘ fun x => ((κ r.1).symm x : S)) (κ r.1 r.1) :=
    (((hf _).comp _ hσ).mdifferentiableAt (by simp)).differentiableAt
  have hgd : DifferentiableAt ℝ (g ∘ fun x => ((κ' r.2).symm x : W)) (κ' r.2 r.2) :=
    (((hg _).comp _ hτ).mdifferentiableAt (by simp)).differentiableAt
  rw [sumDeriv_model hfd.hasFDerivAt hgd.hasFDerivAt, ← det_comp_fst_sub_comp_snd]
  have h5 := (HasFDerivAt.comp (f := Prod.fst) (κ r.1 r.1, κ' r.2 r.2) hfd.hasFDerivAt
    hasFDerivAt_fst).sub (HasFDerivAt.comp (f := Prod.snd) (κ r.1 r.1, κ' r.2 r.2)
      hgd.hasFDerivAt hasFDerivAt_snd)
  rw [← h5.fderiv]
  rfl

end Sign

/-- **The linking number** of a curve with a totally real threefold is the number of its hits with
the four-chain, in coordinates on an open set that contains both. -/
theorem hasHits_linkingNumber_of_totallyReal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexStructure J) (hE : Module.finrank ℝ E = 6)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {i : M → X} (hi : IsEmbedding i)
    (hi' : ∀ (m : M) (a b : TangentSpace (𝓡 3) m),
      J (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m a) = mfderiv (𝓡 3) 𝓘(ℝ, E) i m b → a = 0)
    {o : Manifold.Orientation (𝓡 3) M} {v : ∀ m : M, TangentSpace (𝓡 3) m} (C : FourChain J i o v)
    {U : Set X} (hU : IsOpen U) (hCU : ∀ w, C.toFun w ∈ U) {Ψ : X → Room} (hΨ : InjOn Ψ U)
    (hΨs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ Ψ U)
    (hΨo : ∀ w, (almostComplexOrientation hJ).PreservesAt roomOrientation Ψ (C.toFun w))
    [CompactSpace S] {u : S → X} (huU : ∀ p, u p ∈ U) (hu : C.IsTransverse u)
    (hhol : ∀ p ∈ (𝓡∂ 2).boundary S,
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ))) =
      (show E from J (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))))) :
    HasHits C.orientation univ (Ψ ∘ u) (Ψ ∘ C.toFun) (C.linkingNumber hJ u) := by
  obtain ⟨s, hs, hs1, hs2⟩ := hu.exists_linkingNumber_eq_sum_of_totallyReal hJ hE hi hi' hhol
  obtain ⟨κ, hκ⟩ := exists_isInsideAtlas (BorderedRiemannSurface.orientation S)
  obtain ⟨κ', hκ'⟩ := exists_isInsideAtlas C.orientation
  have hΨs' {x : X} (hx : x ∈ U) := hΨs.contMDiffAt (hU.mem_nhds hx)
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Room) ∞ (Ψ ∘ u) := fun p =>
    (hΨs' (huU p)).comp p (hu.contMDiff p)
  have hg : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Room) ∞ (Ψ ∘ C.toFun) := fun w =>
    (hΨs' (hCU w)).comp w (C.isFourChain.contMDiff w)
  let μ := fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior C.carrier => (κ r.1).prod (κ' r.2)
  let F := fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior C.carrier =>
    (Ψ ∘ u) r.1 - (Ψ ∘ C.toFun) r.2
  let ι : (𝓡∂ 2).interior S × (𝓡∂ 4).interior C.carrier → S × C.carrier := fun r => (r.1, r.2)
  -- the signs
  have hsign : ∀ r, ι r ∈ s → jacobianSign μ F r = intersectionSign
      (BorderedRiemannSurface.orientation S) C.orientation (almostComplexOrientation hJ) u C.toFun
        r.1 r.2 := fun r hr => by
    have h1 := ((hs _).1 hr).2
    rw [jacobianSign_eq_intersectionSign hκ hκ' hf hg r (congrArg Ψ h1)]
    exact TopologicalFour.intersectionSign_eq_of_coordinates (α := id) (β := id) (q := Ψ)
      .rfl .rfl h1 (Manifold.Orientation.preservesAt_id _ _)
      (Manifold.Orientation.preservesAt_id _ _) (h1 ▸ hΨo r.2) mdifferentiableAt_id
      mdifferentiableAt_id ((hΨs' (huU _)).mdifferentiableAt (by simp))
      (hf.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _)
      (hu.contMDiff.mdifferentiable (by simp) _)
      (C.isFourChain.contMDiff.mdifferentiable (by simp) _)
  have hbij : BijOn ι (univ ∩ F ⁻¹' {0}) s := by
    refine ⟨fun r hr => (hs _).2 ⟨r.1.2, hΨ (huU _) (hCU _) (sub_eq_zero.1 hr.2)⟩,
      fun r _ r' _ h => ?_, fun x hx => ?_⟩
    · exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · obtain ⟨hx1, hx2⟩ := (hs x).1 hx
      have hx3 : x.2 ∈ (𝓡∂ 4).interior C.carrier := by
        refine ((𝓡∂ 4).compl_boundary (M := C.carrier)).subset fun h => ?_
        obtain ⟨m, hm⟩ := (C.isFourChain.isBoundary.2.2.1 ▸ h : x.2 ∈ range C.edge)
        exact hu.notMem_range x.1 hx1 ⟨_, (C.isFourChain.apply_edge m).symm.trans
          ((congrArg C.toFun hm).trans hx2.symm)⟩
      exact ⟨(⟨x.1, hx1⟩, ⟨x.2, hx3⟩), ⟨trivial, sub_eq_zero.2 (congrArg Ψ hx2)⟩, rfl⟩
  have h1 := (hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas).hasZeroNumber_of_regular
    (V := {r | (r.1 : S) ∈ (univ : Set S)}) (f := F) isOpen_univ ?_ ?_
  · refine ⟨κ, κ', hκ, hκ', ?_⟩
    rw [hs2]
    convert h1 using 1
    exact ((finsum_mem_eq_of_bijOn ι hbij fun r hr => hsign r (hbij.mapsTo hr)).trans
      (finsum_mem_coe_finset _ s)).symm
  · exact (hbij.finite_iff_finite.2 s.finite_toSet).isCompact
  · refine fun r _ hr => ⟨.of_forall fun r => ?_, ?_⟩
    · have hx := (κ r.1).map_source (hκ.isOrientedAtlas.mem_source r.1)
      have hy := (κ' r.2).map_source (hκ'.isOrientedAtlas.mem_source r.2)
      have h2 := (hf _).comp _ ((hκ.contMDiffOn r.1).contMDiffAt ((κ r.1).open_target.mem_nhds hx))
      have h3 := (hg _).comp _
        ((hκ'.contMDiffOn r.2).contMDiffAt ((κ' r.2).open_target.mem_nhds hy))
      exact (h2.contDiffAt.comp (κ r.1 r.1, κ' r.2 r.2) contDiffAt_fst).sub
        (h3.contDiffAt.comp (κ r.1 r.1, κ' r.2 r.2) contDiffAt_snd)
    · have h2 := hbij.mapsTo ⟨trivial, hr⟩
      rw [hsign r h2]
      rcases hs1 _ h2 with h3 | h3
      · exact h3.trans_ne one_ne_zero
      · exact h3.trans_ne (by norm_num)

/-- **The linking number** of a curve with a Lagrangian in six-space is the number of its hits with
the four-chain. -/
theorem hasHits_linkingNumber {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexStructure J) {σ : SymplecticForm 𝓘(ℝ, E) X} (hσ : σ.IsTamed J)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {i : M → X} (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    {o : Manifold.Orientation (𝓡 3) M} {v : ∀ m : M, TangentSpace (𝓡 3) m} (C : FourChain J i o v)
    {Ψ : X → Room} (hΨ : Function.Injective Ψ) (hΨs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ Ψ)
    (hΨo : (almostComplexOrientation hJ).Preserves roomOrientation Ψ) [CompactSpace S] {u : S → X}
    (hu : C.IsTransverse u)
    (hhol : ∀ p ∈ (𝓡∂ 2).boundary S,
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ))) =
      (show E from J (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))))) :
    HasHits C.orientation univ (Ψ ∘ u) (Ψ ∘ C.toFun) (C.linkingNumber hJ u) :=
  hasHits_linkingNumber_of_totallyReal hJ (hi.2.1.trans (by simp)) hi.1.isEmbedding
    (eq_zero_of_isLagrangianEmbedding hσ hi) C isOpen_univ (fun _ => trivial) hΨ.injOn
    hΨs.contMDiffOn (fun _ => hΨo _) (fun _ => trivial) hu hhol

end BareCurves
