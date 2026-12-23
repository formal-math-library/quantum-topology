/-
All stages of tubed discs at once.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.StoreyEmbedding

/-!
# All stages of tubed discs at once

The stages of tubed discs are apart, so their thin models are made stage by stage: in apart
neighbourhoods they are the models of separated families and meet the sockets only of their own
stage.

## Main results

* `DiscEmbedding.hasStageMaps_of_stages`: stage by stage.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open BingWhitehead (StageKind)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M]

/-- **Thin models stage by stage give thin models of all stages.** -/
theorem hasStageMaps_of_stages {ι : Type} [Finite ι] {T : TubedDiscs J M ι}
    {C : ι → ℂ × ℂ → M} (hC : ∀ k, IsTube J circlePeriods (C k))
    (hcore : ∀ k (t : ℝ), C k ((t : ℂ), 0) ∈ T.stage k)
    (h : ∀ k, HasChildModels StageKind.bing
      (fun _ ch => ∃ (n : ℕ) (f : Fin n × Bool ≃ {pq // pq ∈ T.pairs ∧ pq.1.1 = k} × Bool),
        ∀ x, ch (f x) = StageHandle.child n x)
      (fun _ : Unit => C k)
      (fun c : {pq // pq ∈ T.pairs ∧ pq.1.1 = k} × Bool => T.socket c.2 ⟨c.1.1, c.1.2.1⟩)
      (T.stage k)) : HasStageMaps T C := by
  obtain ⟨O, hO, hOd⟩ :=
    exists_pairwise_disjoint_nhds T.isCompact_stage fun _ _ h => T.disjoint_stage h
  choose κ₀ hκ₀ hmod using h
  have hsockS : ∀ (c : {pq // pq ∈ T.pairs} × Bool) (t : ℝ),
      T.socket c.2 c.1 ((t : ℂ), 0) ∈ T.stage c.1.1.1.1 := fun c t =>
    T.mem_stage_iff.2 (Or.inr ⟨_, c.1.2, rfl, Or.inr (T.core_socket_subset _ _ ⟨t, rfl⟩).1⟩)
  have hbox : ∀ {D : ℂ × ℂ → M}, IsTube J circlePeriods D → ∀ {U : Set M}, IsOpen U →
      (∀ t : ℝ, D ((t : ℂ), 0) ∈ U) → ∀ᶠ κ in 𝓝[>] (0 : ℝ), tubeBox D κ ⊆ U :=
    fun {D} hD {U} hU hm => by
      obtain ⟨δ, hδ, hin⟩ := hD.exists_circle_mem hU hm
      filter_upwards [Ioo_mem_nhdsGT hδ] with κ hκ
      rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
      exact hin p.1 p.2 (h1.trans_lt hκ.2) (h2.trans_lt hκ.2)
  have hev : ∀ᶠ κ in 𝓝[>] (0 : ℝ), (∀ k, κ ∈ Ioc 0 (κ₀ k) ∧ tubeBox (C k) κ ⊆ O k) ∧
      ∀ c : {pq // pq ∈ T.pairs} × Bool, tubeBox (T.socket c.2 c.1) κ ⊆ O c.1.1.1.1 :=
    (Filter.eventually_all.2 fun k => Filter.Eventually.and (Ioc_mem_nhdsGT (hκ₀ k))
      (hbox (hC k) (hO k).1 fun t => (hO k).2 (hcore k t))).and
      (Filter.eventually_all.2 fun c =>
        hbox (T.isTube_socket _ _) (hO _).1 fun t => (hO _).2 (hsockS c t))
  obtain ⟨κ₁, hκ₁, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨κ₁, hκ₁, fun κ hκ U hU hTU => ?_⟩
  obtain ⟨hroot, hsock⟩ := hsmall hκ
  choose η₀ hη₀ hη using fun k => hmod k κ (hroot k).1 (U ∩ O k) (hU.inter (hO k).1)
    fun y hy => ⟨hTU (mem_iUnion.2 ⟨k, hy⟩), (hO k).2 hy⟩
  have hev' : ∀ᶠ η in 𝓝[>] (0 : ℝ), (∀ k, η ∈ Ioc 0 (η₀ k)) ∧ 3 * η ≤ κ := by
    refine Filter.Eventually.and (Filter.eventually_all.2 fun k => Ioc_mem_nhdsGT (hη₀ k)) ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < κ / 3 by linarith [hκ.1])] with η hη'
    linarith [hη'.2]
  obtain ⟨η₁, hη₁, hηsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev'
  refine ⟨η₁, hη₁, fun η hη' σ hσ ν hν => ?_⟩
  obtain ⟨hη₀', hηκ⟩ := hηsmall hη'
  choose S ν' hν' hshape hallow hatt hlow hcover hray using fun k =>
    hη k η (hη₀' k) σ hσ (fun _ => ν k) fun _ => hν k
  choose n f hf using hshape
  -- the children of all stages
  let e : (Σ k, {pq // pq ∈ T.pairs ∧ pq.1.1 = k} × Bool) ≃ {pq // pq ∈ T.pairs} × Bool :=
    { toFun := fun x => (⟨x.2.1.1, x.2.1.2.1⟩, x.2.2)
      invFun := fun c => ⟨c.1.1.1.1, ⟨c.1.1, c.1.2, rfl⟩, c.2⟩
      left_inv := fun ⟨_, ⟨_, _, rfl⟩, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hlowO : ∀ k, lowBox (C k) κ σ ⊆ O k := fun k =>
    (lowBox_subset_tubeBox _ _ _).trans (hroot k).2
  obtain ⟨S', hS', -, hlow', -, hmap⟩ := exists_sigmaModels
    (U := U \ ⋃ k, lowBox (C k) κ σ)
    (V := fun k => (U ∩ O k) \ ⋃ _ : Unit, lowBox (C k) κ σ)
    (α := fun k (_ : Unit) => socketReading (C k) η σ (ν k))
    (β := fun k => socketReading (C k) η σ (ν k)) (Equiv.sigmaPUnit ι) e
    (fun k _ => eqOn_refl _ _)
    (fun k l hkl => (hOd hkl).mono (sdiff_subset.trans inter_subset_right)
      (sdiff_subset.trans inter_subset_right))
    (fun k y hy => ⟨hy.1.1, fun hm => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      obtain rfl : k = l := by_contra fun hne => disjoint_left.1 (hOd hne) hy.1.2 (hlowO l hl)
      exact hy.2 (mem_iUnion.2 ⟨(), hl⟩)⟩)
    (fun k l _ => disjoint_left.2 fun y ⟨z, hz, hzy⟩ hy => by
      have hl : y ∈ lowBox (C k) κ σ := hzy ▸ socketReading_mem_lowBox _ hσ hηκ (hν k) hz
      obtain rfl : k = l := by_contra fun hne => disjoint_left.1 (hOd hne) (hlowO k hl) hy.1.2
      exact hy.2 (mem_iUnion.2 ⟨(), hl⟩))
    S
  refine ⟨S', fun c => ν' _ (⟨c.1.1, c.1.2, rfl⟩, c.2), fun c => hν' _ _,
    ⟨n, (Equiv.sigmaCongrRight f).trans e, fun ⟨k, x⟩ => ⟨(hS' k (f k x)).1, ?_⟩⟩,
    fun c => ?_, fun c => ?_, fun k c => ?_, ?_, fun c t ρ hρ => ?_⟩
  · exact (hS' k (f k x)).2.1.trans (hf k x)
  · obtain ⟨⟨k, d⟩, rfl⟩ := e.surjective c
    obtain ⟨-, h2, h3, -⟩ := hS' k d
    rw [h2, h3]
    exact hallow k d
  · obtain ⟨⟨k, d⟩, rfl⟩ := e.surjective c
    rw [(hS' k d).2.2.2]
    obtain ⟨⟨pq, hpq, rfl⟩, b⟩ := d
    exact hatt _ (⟨pq, hpq, rfl⟩, b)
  · obtain ⟨h1, h2⟩ := hmap k ()
    rw [show S'.map k = _ from h1, show handleModel (S'.family k) = _ from h2]
    obtain ⟨⟨l, d⟩, rfl⟩ := e.surjective c
    rintro y ⟨hy, hyb⟩
    obtain ⟨z, hz, rfl⟩ := id hy
    obtain ⟨⟨pq, hpq, rfl⟩, b⟩ := d
    obtain rfl : k = pq.1.1 := by_contra fun hne => disjoint_left.1 (hOd hne)
      ((S k).mapsTo () hz).1.2 (hsock _ hyb)
    exact hlow _ () (⟨pq, hpq, rfl⟩, b) ⟨hy, hyb⟩
  · rintro y ⟨hy, hyl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    refine hlow' k (hcover k ⟨hk, fun hm => ?_⟩)
    obtain ⟨_, hl⟩ := mem_iUnion.1 hm
    exact hyl (mem_iUnion.2 ⟨k, hl⟩)
  · obtain ⟨⟨k, d⟩, rfl⟩ := e.surjective c
    exact hlow' k (hray k d t ρ hρ)

end DiscEmbedding
