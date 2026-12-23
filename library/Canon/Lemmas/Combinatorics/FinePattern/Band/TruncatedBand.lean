/-
A surface cut off along the middle of its band, and stretched back.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Band.Shrink
import Canon.Lemmas.Combinatorics.FinePattern.Band.Spots

/-!
# The truncation along the band

The truncation of a finite flag surface at three quarters on the boundary has the spots as its
boundary, and the push off the boundary maps the surface onto it.  Read back along the push it
triangulates the surface with the boundary cut at the times of the spots.  Edges with one end at
most on the boundary, none of them before the chosen one in its fan, are cut into the truncated
edges and straight germs from the corners.

## Main definitions and results

* `FinePattern.Collar.stretch`: the truncation is the surface.
* `FinePattern.Collar.spotVertex`, `FinePattern.Collar.isBoundary_spotVertex`.
* `FinePattern.Collar.stretch_closedFace_spot`: the boundary edges stretched.
* `FinePattern.Collar.complexPart_eq_union`: **edges cut along the band**.
-/

noncomputable section

open Set Topology
open AbstractSimplicialComplex (closedFace crossPoint weightOn)

namespace FinePattern.Collar

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {X : Type} [Fintype X]
  {b : X → V} {σ : Equiv.Perm X} (B : Collar G b σ)

/-- The weight on the boundary of a point of the surface. -/
theorem weightOn_eq_boundaryWeight (b : X → V) (y : V → ℝ) :
    weightOn (Finset.univ.image b) y = boundaryWeight b y := by
  classical
  rw [boundaryWeight, finsum_eq_sum_of_fintype, weightOn]
  simp [indicator_apply, Finset.sum_ite, Finset.image]

omit [Fintype X] in
/-- The push of a point of the surface, as such. -/
theorem shrink_mem (z : (cliqueComplex G).stdRealization) :
    B.shrink z ∈ (cliqueComplex G).stdRealization := by
  exact (stdRealization_cliqueComplex G).symm.subset
    (B.mapsTo_shrink ((stdRealization_cliqueComplex G).subset z.2))

/-- The push as a map of the surface. -/
def shrinkPoint (z : (cliqueComplex G).stdRealization) : (cliqueComplex G).stdRealization :=
  ⟨B.shrink z, B.shrink_mem z⟩

omit [Fintype X] in
/-- It is continuous. -/
theorem continuous_shrinkPoint : Continuous B.shrinkPoint := by
  refine Continuous.subtype_mk ?_ _
  have h : ContinuousOn B.shrink (⋃ t : simplices (cliques G), weights (t : Finset V)) :=
    (locallyFinite_of_finite _).continuousOn_iUnion (fun t => isClosed_weights _) fun t =>
      B.continuousOn_comp_shrink (f := id) (fun _ _ => continuousOn_id) t.2
  exact h.comp_continuous continuous_subtype_val fun z => by
    obtain ⟨t, ht, hz⟩ := mem_iUnion₂.1 ((stdRealization_cliqueComplex G).subset z.2)
    exact mem_iUnion.2 ⟨⟨t, ht⟩, hz⟩

variable (T : AbstractSimplicialComplex.Truncation (cliqueComplex G) (Finset.univ.image b) (3 / 4))

/-- Each pushed point is in the truncation. -/
theorem exists_map_eq (z : (cliqueComplex G).stdRealization) :
    ∃ y, T.map y = B.shrinkPoint z :=
  T.range_eq.symm.subset (show weightOn _ (B.shrink z) ≤ 3 / 4 by
    rw [weightOn_eq_boundaryWeight]
    exact (B.image_shrink_body.subset
      (mem_image_of_mem _ ((stdRealization_cliqueComplex G).subset z.2))).2)

/-- The point of the truncation at a pushed point. -/
def unstretch (z : (cliqueComplex G).stdRealization) : T.complex.stdRealization :=
  (B.exists_map_eq T z).choose

/-- It lies at the pushed point. -/
theorem map_unstretch (z : (cliqueComplex G).stdRealization) :
    T.map (B.unstretch T z) = B.shrinkPoint z :=
  (B.exists_map_eq T z).choose_spec

/-- It depends continuously on the point. -/
theorem continuous_unstretch : Continuous (B.unstretch T) := by
  have : CompactSpace T.complex.stdRealization :=
    isCompact_iff_compactSpace.1 T.complex.isCompact_realization
  rw [(T.continuous.isClosedEmbedding T.injective).isInducing.continuous_iff]
  exact B.continuous_shrinkPoint.congr fun z => (B.map_unstretch T z).symm

/-- Each point of the truncation is one such once. -/
theorem bijective_unstretch : Function.Bijective (B.unstretch T) := by
  refine ⟨fun z z' h => ?_, fun y => ?_⟩
  · have h' := congrArg Subtype.val
      ((B.map_unstretch T z).symm.trans ((congrArg T.map h).trans (B.map_unstretch T z')))
    exact Subtype.ext (B.injOn_shrink ((stdRealization_cliqueComplex G).subset z.2)
      ((stdRealization_cliqueComplex G).subset z'.2) h')
  · have hy := T.range_eq.subset (mem_range_self y)
    have hy' : ((T.map y : V → ℝ)) ∈ B.shrink '' body (cliques G) := by
      rw [B.image_shrink_body]
      exact ⟨(stdRealization_cliqueComplex G).subset (T.map y).2,
        (weightOn_eq_boundaryWeight b _).symm.trans_le hy⟩
    obtain ⟨z, hz, hzy⟩ := hy'
    exact ⟨⟨z, (stdRealization_cliqueComplex G).symm.subset hz⟩,
      T.injective ((B.map_unstretch T _).trans (Subtype.ext hzy))⟩

/-- **The truncation stretched back over the surface.** -/
def stretch : T.complex.stdRealization ≃ₜ (cliqueComplex G).stdRealization :=
  haveI := isCompact_iff_compactSpace.1 (cliqueComplex G).isCompact_realization
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (B.bijective_unstretch T))
    (B.continuous_unstretch T)).symm

/-- **A point is pushed from where it is stretched to.** -/
theorem shrink_stretch (y : T.complex.stdRealization) :
    B.shrink (B.stretch T y) = (T.map y : V → ℝ) := by
  have h : B.unstretch T (B.stretch T y) = y := (B.stretch T).symm_apply_apply y
  conv_rhs => rw [← h, B.map_unstretch T]
  rfl

/-- Where a point is stretched to, from where it lies. -/
theorem stretch_eq {y : T.complex.stdRealization} {z : V → ℝ} (hz : z ∈ body (cliques G))
    (h : B.shrink z = (T.map y : V → ℝ)) : (B.stretch T y : V → ℝ) = z :=
  B.injOn_shrink ((stdRealization_cliqueComplex G).subset (B.stretch T y).2) hz
    ((B.shrink_stretch T y).trans h.symm)

omit [Fintype V] in
/-- A crossed edge of the band crosses. -/
theorem isCrossing_edgeAt {x : X} {i : ℕ} (hi : i ≤ B.topSteps x + 1) :
    (cliqueComplex G).IsCrossing (Finset.univ.image b) (B.edgeAt x i) := by
  have hadj := B.adj_edgeAt x hi
  refine ⟨?_, ?_, Finset.insert_nonempty _ _, pair_mem_cliques hadj⟩
  · obtain ⟨y, hy⟩ := B.edgeAt_fst x i
    exact hy ▸ Finset.mem_image_of_mem b (Finset.mem_univ y)
  · intro h
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 h
    exact B.edgeAt_snd x hi ⟨y, hy⟩

/-- The vertex at a spot. -/
def spotVertex (s : B.Spot) : T.Vertex :=
  (T.exists_crossing _ (B.isCrossing_edgeAt (i := s.2.1) s.2.2.le)).choose

/-- It lies at the spot. -/
theorem pos_spotVertex (s : B.Spot) :
    T.pos (B.spotVertex T s) = crossPoint (3 / 4) (B.spotEdge s) :=
  (T.exists_crossing _ (B.isCrossing_edgeAt (i := s.2.1) s.2.2.le)).choose_spec

/-- The vertex at a spot is stretched to the boundary at its time. -/
theorem stretch_spotVertex (s : B.Spot) :
    (B.stretch T (T.complex.vertex (B.spotVertex T s)) : V → ℝ) =
      B.square s.1 (B.spotTime s, 0) := by
  have hz : (B.spotTime s, (0 : ℝ)) ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨Ico_subset_Icc_self (B.spotTime_mem s), le_rfl, zero_le_one⟩
  refine B.stretch_eq T (B.square_mem_body _ hz) ?_
  rw [B.shrink_square hz]
  simp only [pushLevel, add_zero]
  exact (B.square_spot s).trans (B.pos_spotVertex T s).symm

/-- Different spots have different vertices. -/
theorem injective_spotVertex : Function.Injective (B.spotVertex T) := fun s s' h => by
  have hz : ∀ s : B.Spot, (B.spotTime s, (0 : ℝ)) ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1 := fun s =>
    ⟨Ico_subset_Icc_self (B.spotTime_mem s), le_rfl, zero_le_one⟩
  have h' := congrArg (fun k => (B.stretch T (T.complex.vertex k) : V → ℝ)) h
  simp only [B.stretch_spotVertex] at h'
  rcases (B.square_eq_iff _ (hz s) (hz s')).1 h' with ⟨e₁, e₂⟩ | ⟨-, e, -⟩ | ⟨-, -, e, -⟩
  · exact B.spot_ext e₁ (Prod.mk.inj e₂).1
  · exact absurd e (B.spotTime_mem s).2.ne
  · exact absurd e (B.spotTime_mem s').2.ne

/-- A point on two vertices is straight between them. -/
theorem map_segment {k k' : T.Vertex} (hne : k ≠ k') {y : T.complex.stdRealization}
    (hy : (y : T.Vertex → ℝ) ∈ closedFace ({k, k'} : Finset T.Vertex)) :
    (T.map y : V → ℝ) =
      (1 - (y : T.Vertex → ℝ) k') • T.pos k + (y : T.Vertex → ℝ) k' • T.pos k' := by
  have h1 : (y : T.Vertex → ℝ) k + (y : T.Vertex → ℝ) k' = 1 := by
    rw [← Finset.sum_pair hne,
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hy.2 i hi, hy.1.2]
  funext v
  rw [T.map_eq y v, ← Finset.sum_subset (Finset.subset_univ ({k, k'} : Finset T.Vertex))
    fun i _ hi => by rw [hy.2 i hi, zero_mul], Finset.sum_pair hne]
  simp [AbstractSimplicialComplex.Truncation.pos, ← h1]

/-- **Consecutive spots span an edge.** -/
theorem spot_pair_mem (s : B.Spot) :
    ({B.spotVertex T s, B.spotVertex T (B.spotNext s)} : Finset T.Vertex) ∈ T.complex.faces ∧
      B.spotVertex T s ≠ B.spotVertex T (B.spotNext s) := by
  have hne : s ≠ B.spotNext s := fun e => by
    rcases B.spotNext_cases s with ⟨-, h₂, -⟩ | ⟨-, h₂, -⟩
    · rw [← e] at h₂; exact (B.spotTime_lt_stop s).ne h₂
    · rw [← e] at h₂; exact B.induced.apply_ne s.1 h₂.symm
  have hne' := fun e => hne (B.injective_spotVertex T e)
  refine ⟨?_, hne'⟩
  set a := B.spotEdge s
  set c := B.edgeAt s.1 (s.2.1 + 1)
  have ha := B.isCrossing_edgeAt (x := s.1) (i := s.2.1) s.2.2.le
  have hc := B.isCrossing_edgeAt (x := s.1) (i := s.2.1 + 1) s.2.2
  obtain ⟨hcom, hu⟩ := B.edgeAt_succ s.1 (i := s.2.1) (Nat.lt_succ_iff.1 s.2.2)
  set u : Finset V := {a.1, a.2, c.1, c.2}
  have huK : u ∈ (cliqueComplex G).faces := ⟨Finset.insert_nonempty _ _, hu⟩
  have hk : T.pos (B.spotVertex T s) = crossPoint (3 / 4) a := B.pos_spotVertex T s
  have hk' : T.pos (B.spotVertex T (B.spotNext s)) = crossPoint (3 / 4) c :=
    (B.pos_spotVertex T _).trans (B.crossPoint_spotNext s)
  have hmem : ∀ e : V × V, e.1 ∈ u → e.2 ∈ u → crossPoint (3 / 4) e ∈ closedFace u :=
    fun e h₁ h₂ => AbstractSimplicialComplex.convex_closedFace u
      (AbstractSimplicialComplex.single_mem_closedFace h₁)
      (AbstractSimplicialComplex.single_mem_closedFace h₂) (by norm_num) (by norm_num)
      (by norm_num)
  have hka : T.pos (B.spotVertex T s) ∈ closedFace u :=
    hk ▸ hmem a (by simp [u]) (by simp [u])
  have hkc : T.pos (B.spotVertex T (B.spotNext s)) ∈ closedFace u :=
    hk' ▸ hmem c (by simp [u]) (by simp [u])
  have hwa : weightOn (Finset.univ.image b) (T.pos (B.spotVertex T s)) = 3 / 4 := by
    rw [hk]
    exact AbstractSimplicialComplex.weightOn_crossPoint _ ha.1 ha.2.1
  have hwc : weightOn (Finset.univ.image b) (T.pos (B.spotVertex T (B.spotNext s))) = 3 / 4 := by
    rw [hk']
    exact AbstractSimplicialComplex.weightOn_crossPoint _ hc.1 hc.2.1
  refine T.pair_mem_faces hne' huK hka hkc hwa.le hwc.le fun y hy j hj => ?_
  have hju : T.pos j ∈ closedFace u :=
    T.pos_mem_closedFace (hy ▸ AbstractSimplicialComplex.convex_closedFace u hka hkc
      (by norm_num) (by norm_num) (by norm_num)) hj
  have hjw : weightOn (Finset.univ.image b) (T.pos j) = 3 / 4 := by
    have h0 : ∀ i, 0 ≤ 3 / 4 - weightOn (Finset.univ.image b) (T.pos i) := fun i =>
      (T.weightOn_pos i).elim (fun h => by rw [h]; norm_num) fun h => by rw [h, sub_self]
    have hy0 := T.complex.realization_subset_stdSimplex y.2
    have hlev : weightOn (Finset.univ.image b) (T.map y : V → ℝ) = 3 / 4 := by
      simp only [weightOn] at hwa hwc ⊢
      simp only [hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hwa, hwc]
      ring
    have hsum : ∑ i, (y : T.Vertex → ℝ) i *
        (3 / 4 - weightOn (Finset.univ.image b) (T.pos i)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy0.2, one_mul]
      rw [← T.weightOn_map y, hlev, sub_self]
    linarith [AbstractSimplicialComplex.eq_zero_of_sum_eq_zero hy0.1 h0 hsum hj]
  rcases T.vertex_cases j with ⟨i, hi, h⟩ | ⟨e, he, h⟩
  · rw [AbstractSimplicialComplex.Truncation.pos, h, AbstractSimplicialComplex.coe_vertex,
      AbstractSimplicialComplex.weightOn_single, if_neg hi] at hjw
    norm_num at hjw
  change T.pos j = _ at h
  have hd : e.1 ≠ e.2 := fun hh => he.2.1 (hh ▸ he.1)
  have h₁ : e.1 ∈ u := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hju (by
    rw [h, AbstractSimplicialComplex.crossPoint_apply, if_pos rfl, if_neg hd]; norm_num)
  have h₂ : e.2 ∈ u := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hju (by
    rw [h, AbstractSimplicialComplex.crossPoint_apply, if_neg hd.symm, if_pos rfl]; norm_num)
  have hin : ∀ {v}, v ∈ Finset.univ.image b → v ∈ u → v = a.1 ∨ v = c.1 := fun {v} hv hvu => by
    simp only [u, Finset.mem_insert, Finset.mem_singleton] at hvu
    rcases hvu with rfl | rfl | rfl | rfl
    exacts [.inl rfl, absurd hv ha.2.1, .inr rfl, absurd hv hc.2.1]
  have hout : ∀ {v}, v ∉ Finset.univ.image b → v ∈ u → v = a.2 ∨ v = c.2 := fun {v} hv hvu => by
    simp only [u, Finset.mem_insert, Finset.mem_singleton] at hvu
    rcases hvu with rfl | rfl | rfl | rfl
    exacts [absurd ha.1 hv, .inl rfl, absurd hc.1 hv, .inr rfl]
  have hcom' : a.1 = c.1 ∨ a.2 = c.2 := hcom
  have : e = a ∨ e = c := by
    rcases hin he.1 h₁ with e₁ | e₁ <;> rcases hout he.2.1 h₂ with e₂ | e₂
    · exact .inl (Prod.ext e₁ e₂)
    · rcases hcom' with q | q
      · exact .inr (Prod.ext (e₁.trans q) e₂)
      · exact .inl (Prod.ext e₁ (e₂.trans q.symm))
    · rcases hcom' with q | q
      · exact .inl (Prod.ext (e₁.trans q.symm) e₂)
      · exact .inr (Prod.ext e₁ (e₂.trans q))
    · exact .inr (Prod.ext e₁ e₂)
  exact this.imp (fun e' => T.pos_injective (h.trans (by rw [e', hk])))
    fun e' => T.pos_injective (h.trans (by rw [e', hk']))

/-- The truncation has the spots as a boundary. -/
theorem isBoundary_spotVertex :
    IsBoundary (smallFaces T.complex) (B.spotVertex T) B.spotSucc where
  injective := B.injective_spotVertex T
  apply_ne s h := (B.spot_pair_mem T s).2 (by rw [← B.spotSucc_apply, h])
  apply_apply_ne s h := by
    simp only [spotSucc_apply] at h
    have hh := congrArg Sigma.fst h
    have ht := congrArg B.spotTime h
    rcases B.spotNext_cases s with ⟨h₁, h₂, -⟩ | ⟨-, h₁, h₂⟩ <;>
      rcases B.spotNext_cases (B.spotNext s) with ⟨h₁', h₂', -⟩ | ⟨-, h₁', h₂'⟩
    · rw [h₂'] at ht
      have := B.spotTime_lt_stop (B.spotNext s)
      rw [h₂] at this
      linarith [B.spotTime_lt_stop s]
    · exact B.induced.apply_ne s.1 ((congrArg σ h₁).symm.trans (h₁'.symm.trans hh))
    · exact B.induced.apply_ne s.1 (h₁.symm.trans (h₁'.symm.trans hh))
    · exact B.induced.apply_apply_ne s.1
        ((congrArg σ h₁).symm.trans (h₁'.symm.trans hh))
  edge_mem s := by
    obtain ⟨hf, hne⟩ := B.spot_pair_mem T s
    exact ⟨hf, .inl (Finset.card_pair hne)⟩

/-- **A boundary edge is stretched over its step of the bottom.** -/
theorem stretch_closedFace_spot (s : B.Spot) :
    (fun y => (B.stretch T y : V → ℝ)) '' {y | (y : T.Vertex → ℝ) ∈
        closedFace {B.spotVertex T s, B.spotVertex T (B.spotSucc s)}} =
      B.square s.1 '' (Icc (B.spotTime s) (B.spotStop s) ×ˢ {0}) := by
  obtain ⟨hf, hne⟩ := B.spot_pair_mem T s
  simp only [spotSucc_apply]
  set k := B.spotVertex T s
  set k' := B.spotVertex T (B.spotNext s)
  have hk : T.pos k = crossPoint (3 / 4) (B.edgeAt s.1 s.2.1) := B.pos_spotVertex T s
  have hk' : T.pos k' = crossPoint (3 / 4) (B.edgeAt s.1 (s.2.1 + 1)) :=
    (B.pos_spotVertex T _).trans (B.crossPoint_spotNext s)
  have hI : ∀ t ∈ Icc (B.spotTime s) (B.spotStop s),
      (t, (0 : ℝ)) ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨⟨(B.spotTime_mem s).1.trans ht.1, ht.2.trans (B.spotStop_mem s).2⟩, le_rfl, zero_le_one⟩
  have hstep : B.square s.1 '' (Icc (B.spotTime s) (B.spotStop s) ×ˢ {1 / 2}) =
      (fun r : ℝ => (1 - r) • T.pos k + r • T.pos k') '' Icc 0 1 := by
    rw [hk, hk']
    exact B.image_square_step s.1 (Nat.lt_succ_iff.1 s.2.2)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨⟨t, l⟩, ⟨ht, hl⟩, hty⟩ := hstep.symm.subset
      ⟨_, mem_Icc_of_mem_stdSimplex (T.complex.realization_subset_stdSimplex y.2) k',
        (map_segment T hne hy).symm⟩
    obtain rfl : l = 1 / 2 := hl
    refine ⟨(t, 0), ⟨ht, mem_singleton _⟩, (B.stretch_eq T (B.square_mem_body _ (hI t ht)) ?_).symm⟩
    rw [B.shrink_square (hI t ht)]
    simp only [pushLevel, add_zero]
    exact hty
  · rintro _ ⟨⟨t, l⟩, ⟨ht, hl⟩, rfl⟩
    obtain rfl : l = 0 := hl
    obtain ⟨r, hr, hrt⟩ := hstep.subset (mem_image_of_mem (B.square s.1)
      (show (t, (1 / 2 : ℝ)) ∈ _ from ⟨ht, mem_singleton _⟩))
    let y : T.Vertex → ℝ := fun j => if j = k then 1 - r else if j = k' then r else 0
    have hy : y ∈ closedFace ({k, k'} : Finset T.Vertex) := by
      refine ⟨⟨fun j => ?_, ?_⟩, fun j hj => ?_⟩
      · simp only [y]; split_ifs <;> linarith [hr.1, hr.2]
      · rw [← Finset.sum_subset (Finset.subset_univ ({k, k'} : Finset T.Vertex)) fun j _ hj => ?_,
          Finset.sum_pair hne]
        · simp [y, hne.symm]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [y, hj.1, hj.2]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [y, hj.1, hj.2]
    refine ⟨⟨y, AbstractSimplicialComplex.closedFace_subset_realization T.complex hf hy⟩, hy,
      B.stretch_eq T (B.square_mem_body _ (hI t ht)) ?_⟩
    rw [B.shrink_square (hI t ht)]
    simp only [pushLevel, add_zero]
    rw [map_segment T hne hy]
    show _ = (1 - y k') • T.pos k + y k' • T.pos k'
    rw [show y k' = r by simp [y, hne.symm]]
    exact hrt.symm

/-- **The stretched boundary edges are the bottoms of the squares.** -/
theorem stretch_boundary :
    (fun y => (B.stretch T y : V → ℝ)) '' {y | ∃ s, (y : T.Vertex → ℝ) ∈
        closedFace {B.spotVertex T s, B.spotVertex T (B.spotSucc s)}} =
      ⋃ x, weights {b x, b (σ x)} := by
  refine Subset.antisymm ?_ (iUnion_subset fun x z hz => ?_)
  · rintro _ ⟨y, ⟨s, hy⟩, rfl⟩
    obtain ⟨⟨t, l⟩, ⟨ht, hl⟩, hty⟩ :=
      (B.stretch_closedFace_spot T s).subset (mem_image_of_mem _ hy)
    obtain rfl : l = 0 := hl
    have ht' : t ∈ Icc (0 : ℝ) 1 :=
      ⟨(B.spotTime_mem s).1.trans ht.1, ht.2.trans (B.spotStop_mem s).2⟩
    refine mem_iUnion.2 ⟨s.1, ?_⟩
    show (B.stretch T y : V → ℝ) ∈ _
    rw [← show B.square s.1 (t, 0) = (B.stretch T y : V → ℝ) from hty, B.square_bottom _ ht']
    exact convex_weights _ (single_mem_weights (by simp)) (single_mem_weights (by simp))
      (by linarith [ht'.2]) ht'.1 (by ring)
  · have hne : b x ≠ b (σ x) := fun e => B.induced.apply_ne x (B.induced.injective e).symm
    have hsum := hz.2.2
    rw [Finset.sum_pair hne] at hsum
    have hr : z (b (σ x)) ∈ Icc (0 : ℝ) 1 := ⟨hz.1 _, by linarith [hz.1 (b x)]⟩
    have hzq : z = B.square x (z (b (σ x)), 0) := by
      rw [B.square_bottom x hr]
      funext v
      by_cases h₁ : v = b x
      · subst h₁; simp [hne]; linarith
      by_cases h₂ : v = b (σ x)
      · subst h₂; simp [hne.symm]
      · simp [h₁, h₂, hz.2.1 v (by simp [h₁, h₂])]
    obtain ⟨s, rfl, hs⟩ := B.exists_spot x hr
    obtain ⟨y, hy, hyz⟩ := (B.stretch_closedFace_spot T s).symm.subset
      ⟨(z (b (σ s.1)), 0), ⟨hs, mem_singleton _⟩, hzq.symm⟩
    exact ⟨y, ⟨s, hy⟩, hyz⟩

/-- Off the band nothing is stretched. -/
theorem stretch_vertex_of_notMem {k : T.Vertex} {v : V} (hv : v ∉ range b)
    (hk : T.map (T.complex.vertex k) = (cliqueComplex G).vertex v) :
    (B.stretch T (T.complex.vertex k) : V → ℝ) = Pi.single v 1 := by
  have hmem : (Pi.single v 1 : V → ℝ) ∈ body (cliques G) :=
    weights_subset_body (t := {v}) (.inr rfl) (single_mem_weights (by simp))
  refine B.stretch_eq T hmem ((B.shrink_of_le ?_).trans ?_)
  · rw [← weightOn_eq_boundaryWeight, AbstractSimplicialComplex.weightOn_single,
      if_neg fun h => ?_]
    · norm_num
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
      exact hv ⟨x, hx⟩
  · rw [hk, AbstractSimplicialComplex.coe_vertex]

variable {S : Set (Finset V)} (hS : ∀ u ∈ S, ∃ a d, G.Adj a d ∧ u = {a, d})
  (hend : ∀ u ∈ S, ∀ x x', b x ∈ u → b x' ∈ u → x = x')
  (hfirst : ∀ x, ∀ i ≤ (B.fan x).len, {b x, (B.fan x).vertex i} ∈ S → B.start x ≤ i)

omit [Fintype V] in
include hS in
/-- The members of the set are edges of the surface. -/
theorem edge_mem_faces {u : Finset V} (hu : u ∈ S) :
    u ∈ (cliqueComplex G).faces ∧ u.card = 2 := by
  obtain ⟨a, d, h, rfl⟩ := hS u hu
  exact ⟨⟨Finset.insert_nonempty _ _, pair_mem_cliques h⟩, Finset.card_pair h.ne⟩

omit [Fintype V] [Fintype X] in
include hfirst in
/-- An edge of the set crosses in the square after its corner, before the turn. -/
theorem le_turnStep_of_mem {s : B.Spot}
    (h : ({(B.spotEdge s).1, (B.spotEdge s).2} : Finset V) ∈ S) : s.2.1 ≤ B.turnStep s.1 := by
  by_contra hlt
  have hN := Nat.lt_succ_iff.1 s.2.2
  have hk := B.turnStep_le_topSteps s.1
  obtain ⟨h₀, h₁⟩ := B.start_mem (σ s.1)
  simp only [spotEdge, edgeAt, if_neg hlt] at h
  rw [B.topVertex_of_ge s.1 (show B.turnStep s.1 ≤ s.2.1 - 1 by omega)] at h
  have hj : 1 + (s.2.1 - 1 - B.turnStep s.1) < B.start (σ s.1) := by
    simp only [topSteps] at hN
    omega
  exact absurd (hfirst _ _ (hj.le.trans h₁.le) h) (not_le.2 hj)

include hS in
/-- The spots at the truncated edges are those of the edges. -/
theorem exists_mem_edgesWithin_iff (s : B.Spot) :
    (∃ t ∈ T.edgesWithin S, B.spotVertex T s ∈ t) ↔
      ({(B.spotEdge s).1, (B.spotEdge s).2} : Finset V) ∈ S := by
  have hcr : (cliqueComplex G).IsCrossing (Finset.univ.image b) (B.spotEdge s) :=
    B.isCrossing_edgeAt (i := s.2.1) s.2.2.le
  have hd : (B.spotEdge s).1 ≠ (B.spotEdge s).2 := fun hh => hcr.2.1 (hh ▸ hcr.1)
  constructor
  · rintro ⟨t, ⟨-, -, u, hu, htu⟩, hst⟩
    have hpos := htu _ hst
    rw [B.pos_spotVertex] at hpos
    have h₁ : (B.spotEdge s).1 ∈ u :=
      AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hpos (by
        rw [AbstractSimplicialComplex.crossPoint_apply, if_pos rfl, if_neg hd]; norm_num)
    have h₂ : (B.spotEdge s).2 ∈ u :=
      AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hpos (by
        rw [AbstractSimplicialComplex.crossPoint_apply, if_neg hd.symm, if_pos rfl]; norm_num)
    rwa [Finset.eq_of_subset_of_card_le
      (Finset.insert_subset h₁ (Finset.singleton_subset_iff.2 h₂))
      ((edge_mem_faces hS hu).2.trans (Finset.card_pair hd).symm).le]
  · intro hu
    have hy : (T.map (T.complex.vertex (B.spotVertex T s)) : V → ℝ) ∈
        closedFace ({(B.spotEdge s).1, (B.spotEdge s).2} : Finset V) := by
      rw [show (T.map _ : V → ℝ) = _ from B.pos_spotVertex T s]
      exact AbstractSimplicialComplex.convex_closedFace _
        (AbstractSimplicialComplex.single_mem_closedFace (by simp))
        (AbstractSimplicialComplex.single_mem_closedFace (by simp)) (by norm_num) (by norm_num)
        (by norm_num)
    obtain ⟨y, ⟨t, ht, hyt⟩, hyy⟩ := (T.image_edgesWithin (by norm_num) (by norm_num)
      fun u hu => edge_mem_faces hS hu).symm.subset
      ⟨T.range_eq.subset (mem_range_self _), _, hu, hy⟩
    obtain rfl := T.injective hyy
    exact ⟨t, ht, AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hyt
      (by simp [AbstractSimplicialComplex.coe_vertex])⟩

include hS hend in
/-- A boundary edge of the truncation is no truncated edge. -/
theorem spot_pair_notMem (s : B.Spot) :
    ({B.spotVertex T s, B.spotVertex T (B.spotSucc s)} : Finset T.Vertex) ∉ T.edgesWithin S := by
  intro h
  obtain ⟨-, -, w, hw, hsub⟩ := h
  have hw2 := (edge_mem_faces hS hw).2
  have key : ∀ s' : B.Spot, B.spotVertex T s' = B.spotVertex T s ∨
      B.spotVertex T s' = B.spotVertex T (B.spotSucc s) →
      (B.spotEdge s').1 ∈ w ∧ (B.spotEdge s').2 ∈ w := by
    intro s' hs'
    have hcr : (cliqueComplex G).IsCrossing (Finset.univ.image b) (B.spotEdge s') :=
      B.isCrossing_edgeAt (i := s'.2.1) s'.2.2.le
    have hd : (B.spotEdge s').1 ≠ (B.spotEdge s').2 := fun hh => hcr.2.1 (hh ▸ hcr.1)
    have hpos := hsub (B.spotVertex T s') (by rcases hs' with e | e <;> simp [e])
    rw [B.pos_spotVertex] at hpos
    exact ⟨AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hpos (by
        rw [AbstractSimplicialComplex.crossPoint_apply, if_pos rfl, if_neg hd]; norm_num),
      AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hpos (by
        rw [AbstractSimplicialComplex.crossPoint_apply, if_neg hd.symm, if_pos rfl]; norm_num)⟩
  obtain ⟨y, hy⟩ := B.edgeAt_fst s.1 s.2.1
  obtain ⟨y', hy'⟩ := B.edgeAt_fst (B.spotSucc s).1 (B.spotSucc s).2.1
  obtain ⟨k₁, k₂⟩ := key s (.inl rfl)
  obtain ⟨l₁, l₂⟩ := key _ (.inr rfl)
  obtain rfl := hend w hw y y' (hy ▸ k₁) (hy' ▸ l₁)
  have e₁ : (B.spotEdge s).1 = (B.spotEdge (B.spotSucc s)).1 := hy.symm.trans hy'
  have hcr : (cliqueComplex G).IsCrossing (Finset.univ.image b) (B.spotEdge s) :=
    B.isCrossing_edgeAt (i := s.2.1) s.2.2.le
  have hwp : w = {(B.spotEdge s).1, (B.spotEdge s).2} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset k₁ (Finset.singleton_subset_iff.2 k₂))
    (hw2.trans (Finset.card_pair (a := (B.spotEdge s).1) (b := (B.spotEdge s).2)
      fun hh => hcr.2.1 (hh ▸ hcr.1)).symm).le).symm
  have hcr' : (cliqueComplex G).IsCrossing (Finset.univ.image b) (B.spotEdge (B.spotSucc s)) :=
    B.isCrossing_edgeAt (i := (B.spotSucc s).2.1) (B.spotSucc s).2.2.le
  have e₂ : (B.spotEdge (B.spotSucc s)).2 = (B.spotEdge s).2 := by
    rw [hwp, Finset.mem_insert, Finset.mem_singleton] at l₂
    exact l₂.resolve_left fun hh => hcr'.2.1 (by rw [hh]; exact hcr.1)
  exact (B.spot_pair_mem T s).2 (T.pos_injective (by
    rw [← B.spotSucc_apply, B.pos_spotVertex, B.pos_spotVertex]
    exact congrArg _ (Prod.ext e₁ e₂.symm)))

include hS hend hfirst in
/-- **Edges cut along the band**: the truncated edges and the germs at the corners before them. -/
theorem complexPart_eq_union :
    {z : V → ℝ | ∃ u ∈ S, z ∈ weights u} =
      (fun y => (T.map y : V → ℝ)) ''
          {y | ∃ t ∈ T.edgesWithin S, (y : T.Vertex → ℝ) ∈ closedFace t} ∪
        ⋃ s ∈ {s : B.Spot | ∃ t ∈ T.edgesWithin S, B.spotVertex T s ∈ t},
          B.square s.1 '' ((fun t : ℝ => (t * B.spotTime s, t / 2)) '' Icc 0 1) := by
  have himg := T.image_edgesWithin (S := S) (by norm_num) (by norm_num)
    fun u hu => edge_mem_faces hS hu
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨u, hu, hz⟩
    have huK := edge_mem_faces hS hu
    have hzc : z ∈ closedFace u := (closedFace_eq_weights u).symm ▸ hz
    rcases le_or_gt (weightOn (Finset.univ.image b) z) (3 / 4) with hle | hgt
    · obtain ⟨y, hy, hyz⟩ := himg.symm.subset (show
        (⟨z, AbstractSimplicialComplex.closedFace_subset_realization _ huK.1 hzc⟩ :
          (cliqueComplex G).stdRealization) ∈ _ from ⟨hle, u, hu, hzc⟩)
      exact .inl ⟨y, hy, congrArg Subtype.val hyz⟩
    -- the part near a corner
    obtain ⟨v, hvu, hvb⟩ : ∃ v ∈ u, v ∈ Finset.univ.image b := by
      by_contra h
      push Not at h
      have : weightOn (Finset.univ.image b) z = 0 :=
        Finset.sum_eq_zero fun i hi => hz.2.1 i fun hiu => h i hiu hi
      linarith
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hvb
    obtain ⟨w, hwu, hwx⟩ := Finset.exists_mem_ne (by rw [huK.2]; norm_num) (b x)
    obtain rfl : u = {b x, w} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hvu (Finset.singleton_subset_iff.2 hwu))
      (by rw [huK.2, Finset.card_pair hwx.symm])).symm
    have hwb : w ∉ range b := fun ⟨x', hx'⟩ => hwx (by
      rw [← hx', hend _ hu x x' (by simp) (by simp [hx'])])
    have hadj : G.Adj (b x) w := adj_of_pair_mem_cliques huK.1.2 hwx.symm
    obtain ⟨j, hj, rfl⟩ := ((B.fan x).mem_iff w).1 hadj
    have hsj : B.start x ≤ j := hfirst x j hj hu
    have hjlen : j < (B.fan x).len := hj.lt_of_ne fun e => hwb ⟨σ x, by rw [e, (B.fan x).last]⟩
    have hi : j - B.start x ≤ B.turnStep x := by simp only [turnStep]; omega
    let s : B.Spot := ⟨x, ⟨j - B.start x, by have := B.turnStep_le_topSteps x; omega⟩⟩
    have hs : B.spotEdge s = (b x, (B.fan x).vertex j) := by
      show B.edgeAt x (j - B.start x) = _
      rw [edgeAt, if_pos hi, topVertex, if_pos hi, Nat.add_sub_cancel' hsj]
    have hsum := hz.2.2
    rw [Finset.sum_pair hwx.symm] at hsum
    have hbx : weightOn (Finset.univ.image b) z = z (b x) :=
      Finset.sum_eq_single (b x) (fun i hi' hne => hz.2.1 i (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hne, fun e => hwb ?_⟩
        obtain ⟨x', -, hx'⟩ := Finset.mem_image.1 hi'
        exact ⟨x', hx'.trans e⟩)) fun h => absurd hvb h
    refine .inr (mem_iUnion₂.2 ⟨s, (B.exists_mem_edgesWithin_iff T hS s).2 (by rw [hs]; exact hu),
      _, ⟨4 * (1 - z (b x)), ⟨by linarith [hz.1 ((B.fan x).vertex j)], by linarith⟩, rfl⟩, ?_⟩)
    have hg := B.square_germ x hi (t := 4 * (1 - z (b x)))
      ⟨by linarith [hz.1 ((B.fan x).vertex j)], by linarith⟩
    refine hg.trans ?_
    rw [topVertex, if_pos hi, Nat.add_sub_cancel' hsj]
    funext v
    rw [AbstractSimplicialComplex.crossPoint_apply]
    by_cases h₁ : v = b x
    · subst h₁; simp [hwx.symm]
    by_cases h₂ : v = (B.fan x).vertex j
    · subst h₂; simp [hwx]; linarith
    · simp [h₁, h₂, hz.2.1 v (by simp [h₁, h₂])]
  · rintro z (⟨y, hy, rfl⟩ | hz)
    · obtain ⟨-, u, hu, hyu⟩ := himg.subset (mem_image_of_mem _ hy)
      exact ⟨u, hu, closedFace_eq_weights u ▸ hyu⟩
    obtain ⟨s, hs, _, ⟨t, ht, rfl⟩, rfl⟩ := mem_iUnion₂.1 hz
    have hu := (B.exists_mem_edgesWithin_iff T hS s).1 hs
    have hi := B.le_turnStep_of_mem hfirst hu
    refine ⟨_, hu, ?_⟩
    show B.square s.1 (t * B.timeAt s.1 s.2.1, t / 2) ∈ _
    rw [B.square_germ s.1 hi ht, spotEdge, edgeAt, if_pos hi]
    exact convex_weights _ (single_mem_weights (by simp)) (single_mem_weights (by simp))
      (by linarith [ht.2]) (by linarith [ht.1]) (by ring)

end FinePattern.Collar

end
