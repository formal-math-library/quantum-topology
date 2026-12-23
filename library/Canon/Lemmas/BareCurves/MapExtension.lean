/-
Maps near a surface in a part of its domain are continued.
-/
import Canon.Lemmas.BareCurves.NearMaps
import Canon.Lemmas.BareCurves.SmoothLimits
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Target

/-!
# Continuation of maps near a surface

Let `u` be a map of a compact surface that takes the boundary to a closed submanifold.  Maps near
`u` in a neighbourhood of a closed set are continued to maps near `u` of the whole surface.  In a
chart in which the submanifold is a linear subspace, they are interpolated with `u`.

## Main results

* `BareCurves.TendsC1.comp_graph`: convergence with derivatives and smooth maps of two variables.
* `BareCurves.exists_extension_of_tendsC1`: the continuation.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Limits

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H H' H'' : Type*}
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H''] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''} {κ D Y Z : Type*}
  [TopologicalSpace D] [ChartedSpace H D] [IsManifold I 1 D] [TopologicalSpace Y]
  [ChartedSpace H' Y] [IsManifold I' 1 Y] [TopologicalSpace Z] [ChartedSpace H'' Z]
  [IsManifold I'' 1 Z] {l : Filter κ} {K : Set D} {f' : κ → D → Y} {f : D → Y}

/-- Convergence with derivatives depends on the late maps only, in an open set. -/
theorem TendsC1.congr_eqOn (h : TendsC1 I I' l f' f K) (hK : IsOpen K) {g' : κ → D → Y} {g : D → Y}
    (hg' : ∀ᶠ k in l, EqOn (g' k) (f' k) K) (hg : EqOn g f K) : TendsC1 I I' l g' g K := by
  have h1 {g g' : D → Y} (h : EqOn g g' K) {v : TangentBundle I D} (hv : v.1 ∈ K) :
      tangentMap I I' g v = tangentMap I I' g' v := by
    simp only [tangentMap]
    rw [(h.eventuallyEq_of_mem (hK.mem_nhds hv)).mfderiv_eq, h hv]
  intro ξ hξ
  rw [h1 hg hξ]
  refine (h ξ hξ).congr' ?_
  filter_upwards [tendsto_fst.eventually hg', tendsto_snd.eventually
    ((FiberBundle.continuous_proj E (TangentSpace I (M := D))).continuousAt.preimage_mem_nhds
      (hK.mem_nhds hξ))] with q hq hq' using (h1 hq hq').symm

/-- Convergence with derivatives and a smooth map of two variables. -/
theorem TendsC1.comp_graph (h : TendsC1 I I' l f' f K) (hK : IsOpen K)
    (hf' : ∀ᶠ k in l, MDifferentiableOn I I' (f' k) K) (hf : MDifferentiableOn I I' f K)
    {g : D × Y → Z} (hg : ∀ x ∈ K, ContMDiffAt (I.prod I') I'' 1 g (x, f x)) :
    TendsC1 I I'' l (fun k x => g (x, f' k x)) (fun x => g (x, f x)) K := by
  let Ψ (w : TangentBundle I D × TangentBundle I' Y) : TangentBundle (I.prod I') (D × Y) :=
    (equivTangentBundleProd I D I' Y).symm w
  have hΨ : Continuous Ψ := (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
  have h1 {f : D → Y} {v : TangentBundle I D} (hf : MDifferentiableAt I I' f v.1)
      (hg : MDifferentiableAt (I.prod I') I'' g (v.1, f v.1)) :
      tangentMap I I'' (fun x => g (x, f x)) v =
        tangentMap (I.prod I') I'' g (Ψ (v, tangentMap I I' f v)) := by
    refine (tangentMap_comp_at v hg (mdifferentiableAt_id.prodMk hf)).trans (congrArg _ ?_)
    rw [tangentMap, mfderiv_prodMk mdifferentiableAt_id hf, mfderiv_id]
    rfl
  intro ξ hξ
  have h2 {x : D} (hx : x ∈ K) := (hg x hx).mdifferentiableAt one_ne_zero
  rw [h1 ((hf _ hξ).mdifferentiableAt (hK.mem_nhds hξ)) (h2 hξ)]
  refine ((continuousAt_tangentMap (v := Ψ (ξ, tangentMap I I' f ξ)) (hg _ hξ)).tendsto.comp
    ((hΨ.tendsto _).comp (tendsto_snd.prodMk_nhds (h ξ hξ)))).congr' ?_
  have h3 : Tendsto (fun q : κ × TangentBundle I D => (q.2.1, f' q.1 q.2.1)) (l ×ˢ 𝓝 ξ)
      (𝓝 (ξ.1, f ξ.1)) := by
    have h4 := (FiberBundle.continuous_proj E (TangentSpace I (M := D))).tendsto ξ
    exact (h4.comp tendsto_snd).prodMk_nhds ((h.tendsto hξ).comp (tendsto_id.prodMap h4))
  filter_upwards [tendsto_fst.eventually hf', tendsto_snd.eventually
    ((FiberBundle.continuous_proj E (TangentSpace I (M := D))).continuousAt.preimage_mem_nhds
      (hK.mem_nhds hξ)), h3.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hg _ hξ))]
    with q hq hq' hq''
  exact (h1 ((hq _ hq').mdifferentiableAt (hK.mem_nhds hq'))
    (hq''.mdifferentiableAt one_ne_zero)).symm

end Limits

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X}

/-- Near a point of `X` there are weighted means of points, which stay on the threefold. -/
private theorem exists_mean (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hc : IsClosed (range i))
    (x : X) : ∃ (V : Set X) (μ : ℝ × X × X → X), IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V,
      (∀ z, μ (0, y, z) = y) ∧ (∀ t, μ (t, y, y) = y) ∧ ∀ z ∈ V, μ (1, y, z) = z ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) 𝓘(ℝ, E) ∞ μ
          (t, y, z) ∧ (y ∈ range i → z ∈ range i → μ (t, y, z) ∈ range i) := by
  obtain ⟨φ, hφ, hx, L, W, hL, hW, hxW, h1, h2⟩ : ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X,
      x ∈ φ.source ∧ ∃ (L : Set E) (W : Set X), Convex ℝ L ∧ IsOpen W ∧ x ∈ W ∧
        (∀ y ∈ φ.source ∩ W, y ∈ range i → φ y ∈ L) ∧
          ∀ v ∈ φ.target, v ∈ L → φ.symm v ∈ range i := by
    by_cases hx : x ∈ range i
    · obtain ⟨m, rfl⟩ := hx
      obtain ⟨φ, L, hm, -, ⟨hφ, hL⟩, -⟩ :=
        Symplectic.GromovCompactness.exists_isStraightened_range ⟨hi.isEmbedding, hi.contMDiff,
          fun m => (hi.isImmersion.isImmersionAt m).injective_mfderiv (by simp)⟩ m
      refine ⟨φ, hφ, hm, L, univ, L.convex, isOpen_univ, mem_univ _,
        fun y hy h => (hL y hy.1).1 h, fun v hv h => ?_⟩
      rw [hL _ (φ.map_target hv), φ.right_inv hv]
      exact h
    · exact ⟨chartAt E x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x, ∅, (range i)ᶜ,
        convex_empty, hc.isOpen_compl, hx, fun y hy h => absurd h hy.2, fun v _ h => h.elim⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hx)
  have h3 {y z : X} (hy : φ y ∈ ball (φ x) r) (hz : φ z ∈ ball (φ x) r) {t : ℝ}
      (ht : t ∈ Icc (0 : ℝ) 1) : t • φ z + (1 - t) • φ y ∈ φ.target :=
    hb (convex_ball (φ x) r hz hy ht.1 (sub_nonneg.2 ht.2) (by ring))
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ x) r ∩ W, fun q => φ.symm (q.1 • φ q.2.2 + (1 - q.1) • φ q.2.1),
    (φ.isOpen_inter_preimage isOpen_ball).inter hW, ⟨⟨hx, mem_ball_self hr⟩, hxW⟩,
    fun y hy => ⟨fun z => ?_, fun t => ?_, fun z hz => ⟨?_, fun t ht => ⟨?_, fun h h' => ?_⟩⟩⟩⟩
  · simp [φ.left_inv hy.1.1]
  · simp [← add_smul, φ.left_inv hy.1.1]
  · simp [φ.left_inv hz.1.1]
  · exact ContMDiffAt.comp (t, y, z) (contMDiffAt_symm_of_mem_maximalAtlas hφ
      (h3 hy.1.2 hz.1.2 ht)) ((contMDiffAt_fst.smul (ContMDiffAt.comp (t, y, z)
        (contMDiffAt_of_mem_maximalAtlas hφ hz.1.1) (contMDiffAt_snd.comp _ contMDiffAt_snd))).add
          ((contMDiffAt_const.sub contMDiffAt_fst).smul (ContMDiffAt.comp (t, y, z)
            (contMDiffAt_of_mem_maximalAtlas hφ hy.1.1) (contMDiffAt_fst.comp _ contMDiffAt_snd))))
  · exact h2 _ (h3 hy.1.2 hz.1.2 ht) (hL (h1 z ⟨hz.1.1, hz.2⟩ h') (h1 y ⟨hy.1.1, hy.2⟩ h) ht.1
      (sub_nonneg.2 ht.2) (by ring))

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S] {κ : Type*} {l : Filter κ} {u : S → X}

variable (E) in
/-- The maps `f k` tend to `u` in `Ω`, and take the boundary there to the threefold. -/
private def IsNearOn (i : M → X) (l : Filter κ) (u : S → X) (f : κ → S → X) (Ω : Set S) : Prop :=
  (∀ᶠ k in l, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E) ∞ (f k) Ω ∧
    MapsTo (f k) (Ω ∩ (𝓡∂ 2).boundary S) (range i)) ∧ TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l f u Ω

/-- Near each point of the surface maps are continued. -/
private theorem exists_extension_nhds (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hc : IsClosed (range i)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hub : MapsTo u ((𝓡∂ 2).boundary S) (range i)) (z : S) :
    ∃ K ∈ 𝓝 z, IsClosed K ∧ ∀ (f : κ → S → X) (A Ω : Set S), IsClosed A → IsOpen Ω → A ⊆ Ω →
      IsNearOn E i l u f Ω → ∃ (O O' : Set S) (w : κ → S → X), IsOpen O ∧ A ∪ K ⊆ O ∧
        IsNearOn E i l u w O ∧ IsOpen O' ∧ A ⊆ O' ∧ ∀ᶠ k in l, EqOn (w k) (f k) O' := by
  classical
  obtain ⟨V, μ, hV, hzV, hμ⟩ := exists_mean hi hc (u z)
  obtain ⟨C, hC, hCc, hCV⟩ := exists_mem_nhds_isClosed_subset
    (hu.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hzV))
  obtain ⟨K, hK, hKc, hKC⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hC)
  refine ⟨K, hK, hKc, fun f A Ω hA hΩ hAΩ hf => ?_⟩
  obtain ⟨t, ht, hAt, htΩ⟩ := normal_exists_closure_subset hA hΩ hAΩ
  obtain ⟨β, hβ1, hβ0, hβ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 2) (n := ⊤) hA
    (hAt.trans (ht.subset_interior_iff.2 subset_closure))
  set N := interior C
  set O' := interior {p | β p = 1}
  let w (k : κ) (p : S) : X := if p ∈ N then μ (β p, u p, f k p) else f k p
  have hNV {p : S} (hp : p ∈ N) : u p ∈ V := hCV (interior_subset hp)
  have hO' : O' ⊆ closure t := fun p hp => by_contra fun h =>
    zero_ne_one ((hβ0 p h).symm.trans (interior_subset hp : p ∈ {p | β p = 1}))
  -- late maps are near `u`
  have h1 : ∀ᶠ k in l, ∀ p ∈ C ∩ closure t, f k p ∈ V := by
    have h2 := (hCc.inter isClosed_closure).isCompact.mem_prod_nhdsSet_of_forall fun p hp =>
      (hf.2.tendsto (htΩ hp.2)).eventually_mem (hV.mem_nhds (hCV hp.1))
    exact eventually_prod_principal_iff.1 (prod_mono le_rfl principal_le_nhdsSet h2)
  have hw1 : ∀ᶠ k in l, EqOn (w k) (f k) O' := by
    filter_upwards [h1] with k hk p hp
    by_cases hpN : p ∈ N
    · have h2 : β p = 1 := interior_subset (s := {p | β p = 1}) hp
      simp only [w, if_pos hpN, h2]
      exact ((hμ _ (hNV hpN)).2.2 _ (hk p ⟨interior_subset hpN, hO' hp⟩)).1
    · exact if_neg hpN
  have hw2 (k : κ) : EqOn (w k) u (N \ closure t) := fun p hp => by
    simp only [w, if_pos hp.1, hβ0 p hp.2]
    exact (hμ _ (hNV hp.1)).1 _
  have hw3 (k : κ) : EqOn (w k) (fun p => μ (β p, u p, f k p)) (N ∩ Ω) := fun p hp => if_pos hp.1
  have ho : IsOpen O' := isOpen_interior
  have ho2 : IsOpen (N \ closure t) := isOpen_interior.sdiff isClosed_closure
  have ho3 : IsOpen (N ∩ Ω) := isOpen_interior.inter hΩ
  refine ⟨O' ∪ N, O', w, ho.union isOpen_interior, union_subset_union
    (subset_interior_iff_mem_nhdsSet.2 hβ1) hKC, ⟨?_, ?_⟩, ho,
      subset_interior_iff_mem_nhdsSet.2 hβ1, hw1⟩
  · filter_upwards [h1, hw1, hf.1] with k hk hk1 hk2
    constructor
    · rintro p (hp | hp)
      · exact ((hk2.1.contMDiffAt (hΩ.mem_nhds (htΩ (hO' hp)))).congr_of_eventuallyEq
          (hk1.eventuallyEq_of_mem (ho.mem_nhds hp))).contMDiffWithinAt
      by_cases hpt : p ∈ closure t
      · refine (ContMDiffAt.congr_of_eventuallyEq ?_
          ((hw3 k).eventuallyEq_of_mem (ho3.mem_nhds ⟨hp, htΩ hpt⟩))).contMDiffWithinAt
        exact ContMDiffAt.comp p
          (((hμ _ (hNV hp)).2.2 _ (hk p ⟨interior_subset hp, hpt⟩)).2 _ (hβ p)).1
            (β.contMDiff.contMDiffAt.prodMk (hu.contMDiffAt.prodMk
              (hk2.1.contMDiffAt (hΩ.mem_nhds (htΩ hpt)))))
      · exact (hu.contMDiffAt.congr_of_eventuallyEq
          ((hw2 k).eventuallyEq_of_mem (ho2.mem_nhds ⟨hp, hpt⟩))).contMDiffWithinAt
    · rintro p ⟨hp | hp, hpb⟩
      · rw [hk1 hp]
        exact hk2.2 ⟨htΩ (hO' hp), hpb⟩
      by_cases hpt : p ∈ closure t
      · rw [hw3 k ⟨hp, htΩ hpt⟩]
        exact (((hμ _ (hNV hp)).2.2 _ (hk p ⟨interior_subset hp, hpt⟩)).2 _ (hβ p)).2 (hub hpb)
          (hk2.2 ⟨htΩ hpt, hpb⟩)
      · rw [hw2 k ⟨hp, hpt⟩]
        exact hub hpb
  · rintro ξ (hξ | hξ)
    · exact TendsC1.congr_eqOn (K := O') (fun ξ hξ => hf.2 ξ (htΩ (hO' hξ))) ho hw1
        (fun _ _ => rfl) ξ hξ
    by_cases hξt : ξ.1 ∈ closure t
    · refine ((TendsC1.comp_graph (K := N ∩ Ω) (fun ξ hξ => hf.2 ξ hξ.2) ho3 (hf.1.mono fun k hk =>
        (hk.1.mdifferentiableOn (by simp)).mono inter_subset_right)
          (hu.mdifferentiable (by simp)).mdifferentiableOn
            (g := fun q => μ (β q.1, u q.1, q.2)) fun p hp => ?_).congr_eqOn ho3 (.of_forall hw3)
              fun p hp => ((hμ _ (hNV hp.1)).2.1 _).symm) ξ ⟨hξ, htΩ hξt⟩
      exact (ContMDiffAt.comp (p, u p) (((hμ _ (hNV hp.1)).2.2 _ (hNV hp.1)).2 _ (hβ p)).1
        ((β.contMDiff.comp contMDiff_fst).contMDiffAt.prodMk
          ((hu.comp contMDiff_fst).contMDiffAt.prodMk contMDiffAt_snd))).of_le (by simp)
    · exact TendsC1.congr_eqOn (f' := fun _ => u) (K := N \ closure t) (fun ξ _ =>
        ((hu.continuous_tangentMap (by simp)).tendsto ξ).comp tendsto_snd) ho2 (.of_forall hw2)
          (fun _ _ => rfl) ξ ⟨hξ, hξt⟩

/-- **Continuation of maps.** Maps near `u` in a neighbourhood of a closed set are continued to maps
near `u`. -/
theorem exists_extension_of_tendsC1 (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hc : IsClosed (range i)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hub : MapsTo u ((𝓡∂ 2).boundary S) (range i)) {f : κ → S → X}
    {A Ω : Set S} (hA : IsClosed A) (hΩ : IsOpen Ω) (hAΩ : A ⊆ Ω)
    (hf : ∀ᶠ k in l, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E) ∞ (f k) Ω ∧
      MapsTo (f k) (Ω ∩ (𝓡∂ 2).boundary S) (range i))
    (h : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l f u Ω) :
    ∃ (O : Set S) (w : κ → S → X), IsOpen O ∧ A ⊆ O ∧
      (∀ᶠ k in l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w k) ∧
        MapsTo (w k) ((𝓡∂ 2).boundary S) (range i) ∧ EqOn (w k) (f k) O) ∧
      TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l w u univ := by
  classical
  choose K hK hKc hKf using exists_extension_nhds (l := l) hi hc hu hub
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K fun z _ => hK z
  obtain ⟨O, O', w, hO, hAO, hw, hO', hAO', hwf⟩ : ∃ (O O' : Set S) (w : κ → S → X), IsOpen O ∧
      A ∪ ⋃ z ∈ t, K z ⊆ O ∧ IsNearOn E i l u w O ∧ IsOpen O' ∧ A ⊆ O' ∧
        ∀ᶠ k in l, EqOn (w k) (f k) O' := by
    clear ht
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨Ω, Ω, f, hΩ, by simpa using hAΩ, ⟨hf, h⟩, hΩ, hAΩ, .of_forall fun _ _ _ => rfl⟩
    | insert z t hz ih =>
      obtain ⟨O, O', w, hO, hAO, hw, hO', hAO', hwf⟩ := ih
      obtain ⟨O₁, O₁', w', hO₁, hAO₁, hw', hO₁', hAO₁', hwf'⟩ := hKf z w (A ∪ ⋃ z ∈ t, K z) O
        (hA.union (isClosed_biUnion_finset fun z _ => hKc z)) hO hAO hw
      refine ⟨O₁, O₁' ∩ O', w', hO₁, ?_, hw', hO₁'.inter hO',
        subset_inter (subset_union_left.trans hAO₁') hAO', ?_⟩
      · rwa [Finset.set_biUnion_insert, union_comm (K z), ← union_assoc]
      · filter_upwards [hwf, hwf'] with k hk hk' p hp using (hk' hp.1).trans (hk hp.2)
  obtain rfl : O = univ := univ_subset_iff.1 (ht.trans (subset_union_right.trans hAO))
  refine ⟨O', w, hO', hAO', ?_, hw.2⟩
  filter_upwards [hw.1, hwf] with k hk hk'
  exact ⟨contMDiffOn_univ.1 hk.1, by simpa using hk.2, hk'⟩

end BareCurves
