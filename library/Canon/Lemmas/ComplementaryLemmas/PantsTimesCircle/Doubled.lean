/-
The pair of pants times the circle with one interior point doubled.
-/
import Canon.Lemmas.ComplementaryLemmas.PantsTimesCircle
import Canon.Lemmas.Manifold.DoubledPoint
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Topology.FinitePuncture

/-!
# Doubling a point of the pair of pants times the circle

Doubling an interior point of a 3-manifold changes neither its boundary nor its fundamental group,
because loops can be moved off the second copy of the point.  So the pair of pants times the circle
with a doubled point has all the data of a marked pair of pants times the circle, but it is not
Hausdorff.

## Main results

* `ComplementaryLemmas.PantsTimesCircle.IsMarking.push`: a marking is carried by embeddings that respect
  the boundary and the fundamental group.
* `ComplementaryLemmas.PantsTimesCircle.bijective_map_copy`: the fundamental group with a doubled point.
* `ComplementaryLemmas.PantsTimesCircle.exists_isMarking_not_t2Space`: the space that is not Hausdorff.
-/

open Set Topology FundamentalGroup DijkgraafWitten
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.PantsTimesCircle

section Push

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace (EuclideanHalfSpace 3) N] {x₀ : M}
  {f : C(M, N)}

/-- The image of a based boundary component under an embedding that respects the boundary. -/
def pushComponent (hf : IsEmbedding f) (hb : (𝓡∂ 3).boundary N = f '' (𝓡∂ 3).boundary M)
    (B : BasedBoundaryComponent M x₀) : BasedBoundaryComponent N (f x₀) where
  carrier := B.carrier
  base := B.base
  incl := f.comp B.incl
  isEmbedding_incl := hf.comp B.isEmbedding_incl
  range_incl_subset := by
    rw [hb, ContinuousMap.coe_comp, range_comp]
    exact image_mono B.range_incl_subset
  range_incl_eq := by
    have hx : B.incl B.base ∈ (𝓡∂ 3).boundary M := B.range_incl_subset (mem_range_self _)
    rw [hb, ContinuousMap.coe_comp, range_comp, B.range_incl_eq]
    refine Subset.antisymm ((isPreconnected_connectedComponentIn.image f
      f.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem f (mem_connectedComponentIn hx))
          (image_mono (connectedComponentIn_subset _ _))) ?_
    have hs := connectedComponentIn_subset (f '' (𝓡∂ 3).boundary M) (f (B.incl B.base))
    have hi : f '' (f ⁻¹' connectedComponentIn (f '' (𝓡∂ 3).boundary M) (f (B.incl B.base))) = _ :=
      image_preimage_eq_of_subset (hs.trans (image_subset_range _ _))
    refine hi.ge.trans (image_mono (IsPreconnected.subset_connectedComponentIn ?_
      (mem_connectedComponentIn (mem_image_of_mem f hx)) fun y hy => ?_))
    · rw [← hf.isInducing.isPreconnected_image, hi]
      exact isPreconnected_connectedComponentIn
    · obtain ⟨z, hz, hzy⟩ := hs hy
      exact hf.injective hzy ▸ hz
  tail := B.tail.map f.continuous

/-- A loop on a boundary component is carried to a loop on its image. -/
theorem restrict_pushComponent (hf : IsEmbedding f)
    (hb : (𝓡∂ 3).boundary N = f '' (𝓡∂ 3).boundary M) (B : BasedBoundaryComponent M x₀)
    {y : FundamentalGroup.Concat M x₀} (hy : y ∈ B.restrict.range) :
    FundamentalGroup.Concat.map f rfl y ∈ (pushComponent hf hb B).restrict.range := by
  obtain ⟨⟨c⟩, rfl⟩ := hy
  refine mem_range_restrict (pushComponent hf hb B)
    (g := mapOfEq f rfl ((fundamentalGroupMulEquivOfPath B.tail).symm (mapOfEq B.incl rfl c)))
    (c := c) ?_
  rw [mapOfEq_rfl_apply, mapOfEq_rfl_apply]
  refine (map_fundamentalGroupMulEquivOfPath f B.tail _).symm.trans ?_
  rw [MulEquiv.apply_symm_apply]
  exact (map_comp_apply f B.incl B.base c).symm

/-- A marking is carried by an embedding that respects the boundary and the fundamental group. -/
theorem IsMarking.push {loop : FreeGroup (Fin 2) × Multiplicative ℤ →* FundamentalGroup.Concat M x₀}
    {B : Fin 3 → BasedBoundaryComponent M x₀} (h : IsMarking loop B) (hf : IsEmbedding f)
    (hb : (𝓡∂ 3).boundary N = f '' (𝓡∂ 3).boundary M) (hπ : Function.Bijective (map f x₀)) :
    IsMarking ((FundamentalGroup.Concat.map f rfl).comp loop)
      fun i => pushComponent hf hb (B i) where
  bijective := by
    have h' : Function.Bijective (mapOfEq f (rfl : f x₀ = f x₀)) :=
      (funext fun p => mapOfEq_rfl_apply f p) ▸ hπ
    exact (MulOpposite.op_bijective.comp (h'.comp MulOpposite.unop_bijective)).comp h.bijective
  disjoint i j hij := by
    show Disjoint (range (f ∘ (B i).incl)) (range (f ∘ (B j).incl))
    rw [range_comp, range_comp, disjoint_image_iff hf.injective]
    exact h.disjoint hij
  iUnion_range := by
    show ⋃ i, range (f ∘ (B i).incl) = _
    simp_rw [range_comp, ← image_iUnion, h.iUnion_range, hb]
  mem_range i := restrict_pushComponent hf hb (B i) (h.mem_range i)
  fibre_mem_range i := restrict_pushComponent hf hb (B i) (h.fibre_mem_range i)

end Push

section Double

variable {M : Type} [TopologicalSpace M] [T1Space M] [ChartedSpace (EuclideanHalfSpace 3) M] {p : M}

/-- Interior points of a manifold with a doubled point lie over interior points. -/
theorem isInteriorPoint_doubled (y : DoubledPoint M p) :
    (𝓡∂ 3).IsInteriorPoint y ↔ (𝓡∂ 3).IsInteriorPoint (DoubledPoint.proj y) := by
  have h := DoubledPoint.writtenInExtChartAt_proj (𝓡∂ 3) y (mem_extChartAt_target y)
  rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply, extChartAt_to_inv] at h
  rw [ModelWithCorners.IsInteriorPoint, ModelWithCorners.IsInteriorPoint, h]

/-- The boundary of a manifold with a doubled interior point. -/
theorem boundary_doubled (hp : (𝓡∂ 3).IsInteriorPoint p) :
    (𝓡∂ 3).boundary (DoubledPoint M p) = DoubledPoint.copy p false '' (𝓡∂ 3).boundary M := by
  ext y
  rw [← ModelWithCorners.compl_interior, mem_compl_iff]
  show ¬ (𝓡∂ 3).IsInteriorPoint y ↔ _
  rw [isInteriorPoint_doubled]
  obtain ⟨k, x, rfl⟩ := DoubledPoint.exists_copy_eq y
  rw [← ModelWithCorners.compl_interior]
  constructor
  · intro hx
    exact ⟨x, hx, DoubledPoint.copy_eq_copy_iff.2 ⟨rfl, .inr fun h => hx (h ▸ hp)⟩⟩
  · rintro ⟨x', hx', h⟩
    exact (DoubledPoint.copy_eq_copy_iff.1 h).1 ▸ hx'

omit [T1Space M] in
/-- An interior point has a simply connected neighbourhood that stays path connected without it. -/
theorem exists_nhd (hp : (𝓡∂ 3).IsInteriorPoint p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ IsSimplyConnected U ∧ IsPathConnected (U \ {p}) := by
  obtain ⟨U, hU, hpU, ⟨e⟩⟩ := Manifold.exists_homeomorph_euclideanSpace_of_isInteriorPoint
    (n := 3) (by simp) hp
  refine ⟨U, hU, hpU, e.toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance, ?_⟩
  have h : U \ {p} = (fun v => (e.symm v : M)) '' {e ⟨p, hpU⟩}ᶜ := by
    ext y
    constructor
    · rintro ⟨hy, hyp⟩
      exact ⟨e ⟨y, hy⟩, fun h => hyp (congrArg Subtype.val (e.injective h)),
        congrArg Subtype.val (e.symm_apply_apply _)⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(e.symm v).2, fun h => hv ((e.symm_apply_eq).1 (Subtype.ext h))⟩
  rw [h]
  refine (isPathConnected_compl_singleton_of_one_lt_rank ?_ _).image (by fun_prop)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- The first copy in a manifold with a doubled interior point has its fundamental group. -/
theorem bijective_map_copy (hp : (𝓡∂ 3).IsInteriorPoint p) (x₀ : M) :
    Function.Bijective
      (map (⟨_, DoubledPoint.continuous_copy false⟩ : C(M, DoubledPoint M p)) x₀) := by
  constructor
  · intro a b h
    have h' := congrArg (map (⟨_, DoubledPoint.continuous_proj⟩ : C(DoubledPoint M p, M)) _) h
    rw [← map_comp_apply, ← map_comp_apply] at h'
    exact (map_id_apply x₀ a).symm.trans (h'.trans (map_id_apply x₀ b))
  · intro c
    obtain ⟨L, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    obtain ⟨U, hU, hpU, hs, hc⟩ := exists_nhd hp
    have ho := DoubledPoint.isOpenEmbedding_copy (N := p) true
    have hf := DoubledPoint.isOpenEmbedding_copy (N := p) false
    have hr : ({DoubledPoint.copy p true p}ᶜ : Set (DoubledPoint M p)) =
        range (DoubledPoint.copy p false) := by
      ext y
      obtain ⟨k, x, rfl⟩ := DoubledPoint.exists_copy_eq y
      constructor
      · intro h
        refine ⟨x, DoubledPoint.copy_eq_copy_iff.2 ⟨rfl, ?_⟩⟩
        cases k
        · exact .inl rfl
        · exact .inr fun hx => h (congrArg _ hx)
      · rintro ⟨x', h⟩ h'
        have h2 := (DoubledPoint.copy_eq_copy_iff.1 (h.trans h')).2
        exact h2.elim Bool.false_ne_true fun hx => hx
          (DoubledPoint.copy_eq_copy_iff.1 (h.trans h')).1
    obtain ⟨L', hL, hL'⟩ := Path.exists_homotopic_avoid (D := {DoubledPoint.copy p true p})
      (V := fun _ => DoubledPoint.copy p true '' U) (isOpen_compl_iff.1 (hr ▸ hf.isOpen_range))
      (fun _ => ho.isOpenMap U hU) (fun d => ⟨p, hpU, d.2.symm⟩)
      (fun d d' h => absurd (Subsingleton.elim d d') h)
      (fun _ => ho.isEmbedding.isSimplyConnected_image.2 hs) (fun d => by
        have hd : {(d : DoubledPoint M p)} = DoubledPoint.copy p true '' {p} := by
          rw [image_singleton, d.2]
        rw [hd, ← image_sdiff ho.injective]
        exact hc.image ho.continuous) L (hr.ge (mem_range_self x₀)) (hr.ge (mem_range_self x₀))
    refine ⟨fromPath (.mk (L'.map DoubledPoint.continuous_proj)), Eq.trans ?_
      (Path.Homotopic.Quotient.eq.2 hL)⟩
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    obtain ⟨x, hx⟩ := hr.le (hL' t)
    show DoubledPoint.copy p false (DoubledPoint.proj (L' t)) = L' t
    rw [← hx]
    rfl

omit [T1Space M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A connected space with a doubled point is connected when it has another point. -/
theorem connectedSpace_doubled [ConnectedSpace M] {x : M} (hx : x ≠ p) :
    ConnectedSpace (DoubledPoint M p) := by
  have h : range (DoubledPoint.copy p false) ∪ range (DoubledPoint.copy p true) = univ :=
    eq_univ_of_forall fun y => by
      obtain ⟨k, z, rfl⟩ := DoubledPoint.exists_copy_eq y
      cases k
      exacts [.inl ⟨z, rfl⟩, .inr ⟨z, rfl⟩]
  exact connectedSpace_iff_univ.2 (h ▸
    (isConnected_range (DoubledPoint.continuous_copy false)).union
    ⟨_, ⟨x, rfl⟩, x, DoubledPoint.copy_eq_copy_iff.2 ⟨rfl, .inr hx⟩⟩
      (isConnected_range (DoubledPoint.continuous_copy true)))

end Double

/-- The pair of pants times the circle with one interior point doubled has all the data of a marked
pair of pants times the circle, and is not Hausdorff. -/
theorem exists_isMarking_not_t2Space : ∃ (p : Carrier) (x₀ : DoubledPoint Carrier p)
    (loop : FreeGroup (Fin 2) × Multiplicative ℤ →*
      FundamentalGroup.Concat (DoubledPoint Carrier p) x₀)
    (B : Fin 3 → BasedBoundaryComponent (DoubledPoint Carrier p) x₀), IsMarking loop B ∧
      ConnectedSpace (DoubledPoint Carrier p) ∧ ¬ T2Space (DoubledPoint Carrier p) := by
  obtain ⟨x, hx, hi⟩ := (𝓡∂ 3).exists_injective_mem_interior (M := Carrier) 2
  obtain ⟨x₀, loop, B, h⟩ := exists_isMarking
  have hne : x 1 ≠ x 0 := hx.ne (by decide)
  refine ⟨x 0, _, _, _, h.push (f := ⟨_, DoubledPoint.continuous_copy false⟩)
    (DoubledPoint.isOpenEmbedding_copy false).isEmbedding (boundary_doubled (hi 0))
      (bijective_map_copy (hi 0) x₀), connectedSpace_doubled hne,
        DoubledPoint.not_t2Space fun ho => ?_⟩
  rcases isClopen_iff.1 ⟨isClosed_singleton, ho⟩ with h0 | h0
  · exact singleton_ne_empty _ h0
  · exact hne (h0.ge (mem_univ (x 1)))

end ComplementaryLemmas.PantsTimesCircle
