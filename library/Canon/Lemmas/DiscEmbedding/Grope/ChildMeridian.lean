/-
The meridians of one family of stages die by the parallels of the other family of sockets.
-/
import Canon.Lemmas.DiscEmbedding.Grope.CollarParallels
import Canon.Lemmas.DiscEmbedding.Grope.StoreyMeridian

/-!
# The meridians of one family of children

Stages stand on the sockets of one kind of a family below. Near its socket each is the collar, so
when a parallel of the other socket dies off the stages and a closed set holding what is below,
the small loops round the stage die near the crossing, hence at all its points off that set.

## Main results

* `DiscEmbedding.TubedDiscs.hasNullMeridianAt_child`: the meridians die.
* `DiscEmbedding.TubedDiscs.isNegligible_child`: the stages are negligible.
* `DiscEmbedding.TubedDiscs.meetsInRealFibres_socket_child`: children along the sockets below.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- **The meridians of children die.** The stages of `T` stand on the sockets `s` of `P`; the
closed set `Z` holds the stages of `P`, meets those of `T` only in what `T` is built on and is
flat along the other sockets, whose small parallels die off both. Then the small loops round `T`
die off `Z`. -/
theorem TubedDiscs.hasNullMeridianAt_child (P : TubedDiscs J M ι) (s : Bool)
    (T : TubedDiscs J M {pq // pq ∈ P.pairs}) {X Z : Set M} (hX : T.StagesAttachedTo X)
    (hoff : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    (hcol : ∀ q, T.HasCollar q (P.socket s q)) (hPX : (⋃ j, P.stage j) ⊆ X)
    (hPZ : (⋃ j, P.stage j) ⊆ Z) (hZ : IsClosed Z) (hsub : Z ∩ (⋃ j, T.stage j) ⊆ X)
    (hflat : ∀ q, ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
      P.socket (!s) q (z, w) ∈ Z → w = 0 ∨ (z.im = 0 ∧ w.im = 0))
    (hnull : ∀ q, ∀ᶠ η : ℝ in 𝓝[≠] 0,
      IsNullIn (J.interior M \ (Z ∪ ⋃ j, T.stage j)) (P.socket (!s) q) 0 1 ((η : ℂ) * I))
    {y : M} (hy : y ∈ (J.interior M \ Z) ∩ ⋃ j, T.stage j) :
    HasNullMeridianAt (J.interior M \ Z) (⋃ j, T.stage j) y := by
  obtain ⟨q, hq⟩ := mem_iUnion.1 hy.2
  have hcore : ∀ (b : Bool) (p : {pq // pq ∈ P.pairs}),
      (range fun t : ℝ => P.socket b p ((t : ℂ), 0)) ⊆ ⋃ j, P.stage j := fun b p z hz =>
    mem_iUnion.2 ⟨_, P.mem_stage_iff.2
      (Or.inr ⟨_, p.2, rfl, Or.inr (P.core_socket_subset b p hz).1⟩)⟩
  have hrim : ∀ p, T.rim p ⊆ Z := fun p => (hcol p).rim_eq ▸ (hcore s p).trans hPZ
  obtain ⟨δ, hδ, hc⟩ := T.exists_mem_stage_diff_rim hX hoff (hcol q)
  obtain ⟨x, ρ, -, hρ, hρδ, h⟩ := P.exists_hasNullMeridianAt_socket s q hZ
    (isClosed_iUnion_of_finite fun j => T.isClosed_stage j)
    (T.exists_collar_stage hX hoff (P.isTube_socket s q) (hcol q)) (fun t ht => by
      obtain ⟨p, hp⟩ := mem_iUnion.1 ht
      have ht' := (P.core_socket_subset (!s) q ⟨t, rfl⟩).1
      have hr : P.socket (!s) q ((t : ℂ), 0) ∈ T.rim p := by
        rw [← T.stage_inter_eq_rim hX hoff p]
        exact ⟨hp, hPX (hcore (!s) q ⟨t, rfl⟩)⟩
      rw [(hcol p).rim_eq] at hr
      obtain rfl : p = q := Subtype.ext (P.eq_of_mem_tube_or_punctured p.2 q.2
        (Or.inr (P.core_socket_subset s p hr).1) (Or.inr ht'))
      exact P.socket_not_crossing s p hr) (hflat q) (hnull q) hδ
  obtain ⟨hy₀, -⟩ := hc x ρ hρ hρδ
  refine hasNullMeridianAt_of_isPreconnected (T.isPreconnected_stage_diff_rim q) (fun a ha => ?_)
    ((J.isOpen_interior (n := ∞) (by simp)).sdiff hZ) (fun a ha => T.isFlatAt_stage ha.1 ha.2)
    hy₀ h ⟨hq, fun hr => hy.1.2 (hrim q hr)⟩
  refine ⟨⟨T.stage_subset_interior q ha.1, fun haZ => ha.2 ?_⟩, mem_iUnion.2 ⟨q, ha.1⟩⟩
  rw [← T.stage_inter_eq_rim hX hoff q]
  exact ⟨ha.1, hsub ⟨haZ, mem_iUnion.2 ⟨q, ha.1⟩⟩⟩

/-- **Children are negligible**, off such a set. -/
theorem TubedDiscs.isNegligible_child [LocallyPathConnectedSpace M] (P : TubedDiscs J M ι)
    (s : Bool) (T : TubedDiscs J M {pq // pq ∈ P.pairs}) {X Z : Set M} (hX : T.StagesAttachedTo X)
    (hoff : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    (hcol : ∀ q, T.HasCollar q (P.socket s q)) (hPX : (⋃ j, P.stage j) ⊆ X)
    (hPZ : (⋃ j, P.stage j) ⊆ Z) (hZ : IsClosed Z) (hsub : Z ∩ (⋃ j, T.stage j) ⊆ X)
    (hflat : ∀ q, ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
      P.socket (!s) q (z, w) ∈ Z → w = 0 ∨ (z.im = 0 ∧ w.im = 0))
    (hnull : ∀ q, ∀ᶠ η : ℝ in 𝓝[≠] 0,
      IsNullIn (J.interior M \ (Z ∪ ⋃ j, T.stage j)) (P.socket (!s) q) 0 1 ((η : ℂ) * I)) :
    IsNegligible (J.interior M \ Z) (⋃ j, T.stage j) := by
  refine isNegligible_of_hasNullMeridianAt ((J.isOpen_interior (n := ∞) (by simp)).sdiff hZ)
    ((isClosed_iUnion_of_finite fun j => T.isClosed_stage j).preimage continuous_subtype_val)
    (fun a ha => ?_) fun a ha =>
      P.hasNullMeridianAt_child s T hX hoff hcol hPX hPZ hZ hsub hflat hnull ha
  obtain ⟨p, hp⟩ := mem_iUnion.1 ha.2
  refine T.isFlatAt_stage hp fun hr => ha.1.2 (hPZ ?_)
  rw [(hcol p).rim_eq] at hr
  exact mem_iUnion.2 ⟨_, P.mem_stage_iff.2
    (Or.inr ⟨_, p.2, rfl, Or.inr (P.core_socket_subset s p hr).1⟩)⟩

/-- **A child meets both sockets in real fibres.** -/
theorem TubedDiscs.meetsInRealFibres_socket_child [Finite ι] (P : TubedDiscs J M ι) (s s' : Bool)
    (T : TubedDiscs J M {pq // pq ∈ P.pairs}) {X : Set M} (hX : T.StagesAttachedTo X)
    (hoff : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    (hcol : ∀ q, T.HasCollar q (P.socket s q)) (hPX : (⋃ j, P.stage j) ⊆ X)
    (q : {pq // pq ∈ P.pairs}) : MeetsInRealFibres (P.socket s' q) (⋃ j, T.stage j) := by
  refine P.meetsInRealFibres_socket_of_torus s' q
    (isClosed_iUnion_of_finite fun j => T.isClosed_stage j) fun z hz hm => ?_
  obtain ⟨δ, hδ, hc⟩ := T.exists_collar_stage hX hoff (P.isTube_socket s q) (hcol q)
  obtain ⟨p, hp⟩ := mem_iUnion.1 hm
  have hr : P.torus q.1 (z, 0) ∈ T.rim p := by
    rw [← T.stage_inter_eq_rim hX hoff p]
    exact ⟨hp, hPX (mem_iUnion.2
      ⟨_, P.mem_stage_iff.2 (Or.inr ⟨_, q.2, rfl, Or.inr ⟨z, hz, rfl⟩⟩)⟩)⟩
  rw [(hcol p).rim_eq] at hr
  obtain rfl : p = q := Subtype.ext (P.eq_of_mem_tube_or_punctured p.2 q.2
    (Or.inr (P.core_socket_subset s p hr).1) (Or.inr ⟨z, hz, rfl⟩))
  exact ⟨s, hr, δ, hδ, fun a b ha hb hab => ((hc a b ha hb).1 hab).2.1⟩

end DiscEmbedding
