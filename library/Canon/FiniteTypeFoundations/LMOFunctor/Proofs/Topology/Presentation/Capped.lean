/-
The capped exterior of a bottom-top tangle as a smooth manifold.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.CappedSpace
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.FiniteTypeFoundations.Topology.Presentation.StandardArcs
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Manifold3.RationalHomologySphere
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.SeifertTube

/-!
# The capped exterior

A bottom-top tangle sits in a closed oriented smooth 3-manifold in which the outside of the cube
and the standard tubes are those of the three-sphere; for a homology cube this manifold is a
rational homology sphere without torsion in the first homology.

## Main results

* `FiniteTypeFoundations.exists_cappedExterior`.
-/

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

private theorem isPreconnected_compl_openCube : IsPreconnected (openCubeᶜ : Set Space) := by
  have hA : ∀ (s : ℝ) (i : Fin 3), IsPreconnected {x : Space | 1 ≤ s * x i} := fun s i =>
    (convex_halfSpace_ge ((s • (EuclideanSpace.proj i : Space →L[ℝ] ℝ)).toLinearMap.isLinear)
      1).isPreconnected
  have hs : ∀ (s : ℝ) (p : Space), (∀ i, 1 ≤ s * p i) →
      IsPreconnected (⋃ i, {x : Space | 1 ≤ s * x i}) := fun s p hp =>
    isPreconnected_iUnion ⟨p, mem_iInter.2 hp⟩ (hA s)
  have e : (openCubeᶜ : Set Space) =
      (⋃ i, {x : Space | 1 ≤ 1 * x i}) ∪ ⋃ i, {x : Space | 1 ≤ (-1) * x i} := by
    ext x
    simp only [openCube, mem_compl_iff, mem_ofPred_eq, mem_union, mem_iUnion, Fin.exists_fin_succ,
      not_and_or, not_lt, le_abs, one_mul, neg_one_mul]
    simp only [IsEmpty.exists_iff, or_false]
    tauto
  rw [e]
  refine IsPreconnected.union (!₂[2, -2, 0] : Space) (mem_iUnion.2 ⟨0, ?_⟩)
    (mem_iUnion.2 ⟨1, ?_⟩) (hs 1 (!₂[2, 2, 2]) fun i => ?_) (hs (-1) (!₂[-2, -2, -2]) fun i => ?_)
  · simp
  · simp
  · fin_cases i <;> simp
  · fin_cases i <;> simp

private theorem isPreconnected_compl_image_openCube :
    IsPreconnected (Canon.toSphereThree '' openCube)ᶜ := by
  refine (isPreconnected_compl_openCube.image _
    Canon.continuous_toSphereThree.continuousOn).subset_closure ?_ fun q hq => ?_
  · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    exact hx (Canon.toSphereThree_injective e ▸ hy)
  · by_cases hn : q = Canon.SphereThree.northPole
    · subst hn
      refine mem_closure_of_tendsto Canon.tendsto_toSphereThree_cocompact ?_
      filter_upwards [(isCompact_iff_compactSpace.2 cubeCobordism.compactSpace :
        IsCompact standardCube).compl_mem_cocompact] with x hx
      exact ⟨x, fun h => hx ⟨h.1.le, h.2.1.le, h.2.2.le⟩, rfl⟩
    · obtain ⟨x, rfl⟩ := Canon.range_toSphereThree.symm.subset hn
      exact subset_closure ⟨x, fun h => hq ⟨x, h, rfl⟩, rfl⟩

/-- **A bottom-top tangle with its capped exterior.** -/
theorem exists_cappedExterior (T : BottomTopTangle g f) :
    ∃ (N : Canon.ClosedOrientedManifold 3) (_ : ConnectedSpace N.carrier)
      (P : Set Canon.SphereThree) (a : Canon.SphereThree → N.carrier) (j : C(T.carrier, N.carrier)),
      IsOpen P ∧ (Canon.toSphereThree '' openCube)ᶜ ⊆ P ∧
      (∀ (i : ArcIndex g f) (t : ℝ) (w : ℂ), t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 1 →
        Canon.toSphereThree (standardArc i (t, w)) ∈ P) ∧
      InjOn a P ∧ (∀ q ∈ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a q) ∧
      (∀ x, Canon.toSphereThree x ∈ P →
        Canon.IsPositiveFrame (N.orientation.orient (a (Canon.toSphereThree x)))
          fun i => Canon.differential 𝓘(ℝ, Space) (𝓡 3) (a ∘ Canon.toSphereThree) x
            (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)) ∧
      IsEmbedding j ∧ range j = (a '' (Canon.toSphereThree '' standardCube)ᶜ)ᶜ ∧
      (∀ q : modelSurface 0 0, j (T.param q) = a (Canon.toSphereThree q)) ∧
      (∀ (i : ArcIndex g f) (p : TubeDomain), ‖(p.2 : ℂ)‖ ≤ 1 →
        j (T.tube i p) = a (Canon.toSphereThree (standardArc i ((p.1 : ℝ), (p.2 : ℂ))))) ∧
      (T.toCobordism.IsHomologyCube → Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier ∧
        Manifold3.firstHomologyOrder N.carrier = 1) := by
  obtain ⟨X, _, P, a, j, hXc, hX2, hXconn, hchart, hor, hP, hout, htub, ha, hj, hrange, hparam,
    htube, hH⟩ := exists_cappedSpace T
  -- the set where the structure of the sphere is kept
  let tubes : ArcIndex g f → Set Canon.SphereThree := fun i =>
    (fun p : TubeDomain => Canon.toSphereThree (standardArcTube i p : Space)) ''
      {p | ‖(p.2 : ℂ)‖ ≤ 1}
  let K : Set Canon.SphereThree := (Canon.toSphereThree '' openCube)ᶜ ∪ ⋃ i, tubes i
  have hcube : IsOpen openCube := by
    rw [openCube, ← interior_standardCube]
    exact isOpen_interior
  have hKc : IsCompact K :=
    (Canon.isOpenEmbedding_toSphereThree.isOpenMap _ hcube).isClosed_compl.isCompact.union
      (isCompact_iUnion fun i => (isClosed_le (continuous_norm.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const).isCompact.image
          (Canon.continuous_toSphereThree.comp
            (continuous_subtype_val.comp (standardArcTube i).continuous)))
  have hKP : K ⊆ P := union_subset hout (iUnion_subset fun i => by
    rintro _ ⟨p, hp, rfl⟩
    exact htub i p hp)
  have htubes : ∀ i, IsPreconnected (tubes i) := fun i => by
    refine IsPreconnected.image ?_ _ (Canon.continuous_toSphereThree.comp
      (continuous_subtype_val.comp (standardArcTube i).continuous)).continuousOn
    refine (IsInducing.id.prodMap IsInducing.subtypeVal).isPreconnected_image.1 ?_
    have e : Prod.map id Subtype.val '' {p : TubeDomain | ‖(p.2 : ℂ)‖ ≤ 1} =
        univ ×ˢ Metric.closedBall (0 : ℂ) 1 := by
      ext ⟨t, w⟩
      refine ⟨?_, fun hw => ⟨(t, ⟨w, ?_⟩), mem_closedBall_zero_iff.1 hw.2, rfl⟩⟩
      · rintro ⟨p, hp, rfl, rfl⟩
        exact ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩
      · exact Metric.closedBall_subset_closedBall one_le_two hw.2
    rw [e]
    exact isPreconnected_univ.prod (convex_closedBall _ _).isPreconnected
  have hKconn : IsPreconnected K := by
    have e : K = ⋃ o : Option (ArcIndex g f), (Canon.toSphereThree '' openCube)ᶜ ∪
        o.elim ∅ tubes := by
      refine Subset.antisymm (union_subset (fun q h => mem_iUnion.2 ⟨none, Or.inl h⟩)
        (iUnion_subset fun i q h => mem_iUnion.2 ⟨some i, Or.inr h⟩)) (iUnion_subset fun o => ?_)
      cases o with
      | none => exact union_subset subset_union_left (empty_subset _)
      | some i => exact union_subset_union_right _ (subset_iUnion tubes i)
    rw [e]
    refine isPreconnected_iUnion ⟨Canon.SphereThree.northPole, mem_iInter.2 fun o =>
      Or.inl fun ⟨x, _, e⟩ => Canon.toSphereThree_ne_northPole x e⟩ fun o => ?_
    cases o with
    | none => simpa using isPreconnected_compl_image_openCube
    | some i =>
      let p₀ : TubeDomain := TubeDomain.of 0 0
      have hp₀ : ‖(p₀.2 : ℂ)‖ ≤ 1 := norm_zero.trans_le zero_le_one
      refine isPreconnected_compl_image_openCube.union (Canon.toSphereThree (standardArcTube i p₀))
        ?_ ⟨p₀, hp₀, rfl⟩ (htubes i)
      rintro ⟨x, hx, e⟩
      have hz : (standardArcTube i p₀ : Space) = endPoint i false p₀.2 := standardArc_zero
        (norm_zero.trans_le zero_le_two)
      rw [Canon.toSphereThree_injective e, hz] at hx
      exact (mem_modelSurface_zero.1 (endPoint i false _).2).2 hx
  -- the smooth structure
  let P₀ : Opens Canon.SphereThree := ⟨P, hP⟩
  obtain ⟨W, cs, hW, hWu, V, u, hKV, hu, hul⟩ :=
    Canon.Smoothing.exists_smoothNeighbourhood Canon.Smoothing.handleStraightens (P := P₀) ha
      (K := Subtype.val ⁻¹' K) (IsInducing.subtypeVal.isCompact_iff.2 (by
        show IsCompact ((Subtype.val : P → Canon.SphereThree) '' (Subtype.val ⁻¹' K))
        rw [Subtype.image_preimage_coe, inter_eq_right.2 hKP]
        exact hKc)) isCompact_univ fun x _ => hchart x
  let h : W ≃ₜ X := (Homeomorph.setCongr (univ_subset_iff.1 hWu)).trans (Homeomorph.Set.univ X)
  let cs' : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X :=
    h.isLocalHomeomorph.chartedSpace h.surjective
  have : IsManifold (𝓡 3) ∞ X := Manifold.isManifold_chartedSpace h.isLocalHomeomorph
    h.surjective (Manifold.hasContMDiffTransitions_of_injective h.injective)
  have hh : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ h := Manifold.isLocalDiffeomorph_chartedSpace
    h.isLocalHomeomorph h.surjective (Manifold.hasContMDiffTransitions_of_injective h.injective)
  have hloc : ∀ v : V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a (v : P₀) := fun v => by
    refine ((V.isLocalDiffeomorph_val v).comp _ _ (P₀.isLocalDiffeomorph_val _)).of_comp_right ?_
    rw [show a ∘ (Subtype.val ∘ Subtype.val : V → Canon.SphereThree) = h ∘ u from
      funext fun z => (hu z).symm]
    exact (hul v).comp _ _ (hh _)
  have hlocK : ∀ q ∈ K, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a q := fun q hq =>
    hloc ⟨⟨q, hKP hq⟩, hKV hq⟩
  -- the orientation
  obtain ⟨oX⟩ : Nonempty (Canon.ManifoldOrientation (𝓡 3) X) := by
    have ho := (Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 3) (M := X)).2
      (by rw [finrank_euclideanSpace_fin]; exact hor)
    exact ho.map Manifold.Orientation.toOther
  have hn : Canon.SphereThree.northPole ∈ K :=
    Or.inl fun ⟨x, _, e⟩ => Canon.toSphereThree_ne_northPole x e
  obtain ⟨o, ho⟩ : ∃ o : Canon.ManifoldOrientation (𝓡 3) X, ∀ q ∈ K,
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.sphere 3) o a q := by
    have hb : ∀ q ∈ K, Function.Bijective (Canon.differential (𝓡 3) (𝓡 3) a q) := fun q hq =>
      Canon.bijective_differential (hlocK q hq) (by simp)
    have key : ∀ o, Canon.PreservesOrientationAt (Canon.ManifoldOrientation.sphere 3) o a
        Canon.SphereThree.northPole → ∀ q ∈ K,
          Canon.PreservesOrientationAt (Canon.ManifoldOrientation.sphere 3) o a q :=
      fun o ho q hq =>
      Canon.PreservesOrientationAt.of_isPreconnected hKconn
        (fun y hy => ((hlocK y hy).contMDiffAt).of_le (by simp)) hb hn ho hq
    rcases Canon.preservesOrientationAt_or_neg (o := Canon.ManifoldOrientation.sphere 3) (o' := oX)
      (hb _ hn) with h₁ | h₁
    · exact ⟨oX, key oX h₁⟩
    · exact ⟨-oX, key (-oX) h₁⟩
  let N : Canon.ClosedOrientedManifold 3 := { carrier := X, orientation := o }
  let P' : Set Canon.SphereThree := {q | (∃ v : V, (v : P₀) = q) ∧
    ∀ᶠ z in 𝓝 q, Canon.PreservesOrientationAt (Canon.ManifoldOrientation.sphere 3) o a z}
  have hKP' : K ⊆ P' := fun q hq => ⟨⟨⟨⟨q, hKP hq⟩, hKV hq⟩, rfl⟩,
    (ho q hq).eventually ((hlocK q hq).contMDiffAt.of_le (by simp))⟩
  refine ⟨N, hXconn, P', a, j, ?_, fun q hq => hKP' (Or.inl hq), fun i t w ht hw => ?_, ?_, ?_,
    ?_, hj, hrange, hparam, htube, fun hT => ?_⟩
  · refine IsOpen.inter ?_ (isOpen_setOfPred_eventually_nhds
      (p := fun z => Canon.PreservesOrientationAt (Canon.ManifoldOrientation.sphere 3) o a z))
    exact (P₀.isOpen.isOpenEmbedding_subtypeVal.comp V.isOpen.isOpenEmbedding_subtypeVal
      ).isOpen_range
  · exact hKP' (Or.inr (mem_iUnion.2 ⟨i, (⟨t, ht⟩, ⟨w, mem_closedBall_zero_iff.2 (hw.trans
      one_le_two)⟩), hw, rfl⟩))
  · rintro q ⟨⟨v, rfl⟩, -⟩ q' ⟨⟨v', rfl⟩, -⟩ e
    exact congrArg Subtype.val (ha.injective (a₁ := (v : P₀)) (a₂ := (v' : P₀)) e)
  · rintro q ⟨⟨v, rfl⟩, -⟩
    exact hloc v
  · rintro x ⟨⟨v, hv⟩, hx⟩
    obtain ⟨_, hf⟩ := hx.self_of_nhds.comp (Canon.preservesOrientationAt_toSphereThree x)
      ((hv ▸ hloc v).mdifferentiableAt (by simp))
      ((Canon.isLocalDiffeomorphAt_toSphereThree x).mdifferentiableAt (by simp))
    exact (hf _).1 (Canon.UnknotTube.isPositiveFrame_standard_single x)
  · have := hH hT
    exact ⟨⟨finrank_euclideanSpace_fin, hX2, hXc, inferInstance, hXconn, Finite.of_subsingleton⟩,
      Nat.card_unique⟩

end FiniteTypeFoundations

end
