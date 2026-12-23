/-
Embeddings of surfaces whose holes are filled by discs.
-/
import Canon.Lemmas.BareCurves.AxisLimits

/-!
# Filled discs

An embedding of a surface with small holes into another surface, and maps that fill the holes.

## Main definition

* `BareCurves.FillsDisc`: a map of a small disc that fills a hole.

## Main result

* `BareCurves.exists_embedding_of_fillsDisc`: the maps are together an embedding.
-/

open Complex EuclideanHalfSpace Filter Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]

variable (E) in
/-- The map `d` of the disc of radius one at the axis is equal to `ψ` near its boundary, and closes
the hole `W` of `ψ`; there the curve `w` is close to the curve `u`, with the parameter `d`. -/
structure FillsDisc (Φ : OpenPartialHomeomorph X Along) (u : S → X) (W : Set S) (ψ : S → T)
    (w : T → X) (δ : ℝ) (d : S → T) : Prop where
  contMDiffOn : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ d (axisDisc Φ u 1)
  injOn : InjOn d (axisDisc Φ u 1)
  injective_mfderiv : ∀ p ∈ axisDisc Φ u 1, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) d p)
  isOpen_image : ∀ V ⊆ axisDisc Φ u 1, IsOpen V → IsOpen (d '' V)
  eq_of_lt : ∀ p ∈ axisDisc Φ u 1, 1 / 2 < ‖Φ (u p)‖ → d p = ψ p
  notMem_image : ∀ p ∉ W, p ∉ axisDisc Φ u 1 → ψ p ∉ d '' axisDisc Φ u 1
  mem_image : ∀ y, w y ∈ Φ.source → ‖Φ (w y)‖ < 2 → (∀ p ∉ W, ψ p = y → p ∈ axisDisc Φ u 1) →
    y ∈ d '' axisDisc Φ u 1
  mem_source : ∀ p ∈ axisDisc Φ u 1, w (d p) ∈ Φ.source ∧ ‖Φ (w (d p))‖ < 2
  isNearAxis : ∀ p ∈ axisDisc Φ u (3 / 4), IsNearAxis E Φ u δ (fun p => w (d p)) p

/-- **Filled discs.**  An embedding off some discs and maps that fill these discs are together an
embedding. -/
theorem exists_embedding_of_fillsDisc [T2Space X] {ι : Type*} [Finite ι]
    {Φ : ι → OpenPartialHomeomorph X Along} (hΦ : ∀ j, ball 0 4 ⊆ (Φ j).target)
    (hΦd : ∀ {j j' x}, x ∈ (Φ j).source ∧ ‖Φ j x‖ < 4 → x ∈ (Φ j').source ∧ ‖Φ j' x‖ < 4 → j = j')
    {u : S → X} (hu : Continuous u) {W : Set S} {ψ : S → T} {w : T → X} {δ : ℝ} {d : ι → S → T}
    (hd : ∀ j, FillsDisc E (Φ j) u W ψ w δ (d j)) {O₁ : Set S} (hO₁ : IsOpen O₁)
    (hO₁W : ∀ p ∈ O₁, p ∉ W) (hψ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ O₁) (hψi : InjOn ψ O₁)
    (hψd : ∀ p ∈ O₁, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ p))
    (hψo : ∀ V ⊆ O₁, IsOpen V → IsOpen (ψ '' V)) {O : Opens S}
    (hO : (O : Set S) = O₁ ∪ ⋃ j, axisDisc (Φ j) u 1) :
    ∃ e : S → T, (∀ j, ∀ p ∈ axisDisc (Φ j) u 1, e p = d j p) ∧
      (∀ p, (∀ j, p ∉ axisDisc (Φ j) u 1) → e p = ψ p) ∧ IsOpenEmbedding (fun p : O => e p) ∧
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ e O ∧
      ∀ p ∈ O, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) e p) := by
  classical
  let e (p : S) : T := if h : ∃ j, p ∈ axisDisc (Φ j) u 1 then d h.choose p else ψ p
  have h4 {j : ι} {p : S} (h : p ∈ axisDisc (Φ j) u 1) : u p ∈ (Φ j).source ∧ ‖Φ j (u p)‖ < 4 :=
    ⟨h.1, h.2.trans (by norm_num)⟩
  have he1 (j : ι) (p : S) (hp : p ∈ axisDisc (Φ j) u 1) : e p = d j p := by
    have h : ∃ j, p ∈ axisDisc (Φ j) u 1 := ⟨j, hp⟩
    have h1 : h.choose = j := hΦd (h4 h.choose_spec) (h4 hp)
    simp only [e, dif_pos h, h1]
  have he2 (p : S) (hp : ∀ j, p ∉ axisDisc (Φ j) u 1) : e p = ψ p :=
    dif_neg (not_exists.2 hp)
  -- off smaller discs the map is `ψ`
  let K : Set S := ⋃ j, {p | u p ∈ (Φ j).source ∧ ‖Φ j (u p)‖ ≤ 1 / 2}
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j => by
    simpa using isClosed_shell (hΦ j) hu 0 (b := 1 / 2) (by norm_num)
  have he3 (p : S) (hp : p ∉ K) : e p = ψ p := by
    by_cases h : ∃ j, p ∈ axisDisc (Φ j) u 1
    · obtain ⟨j, hj⟩ := h
      exact (he1 j p hj).trans ((hd j).eq_of_lt p hj (not_le.1 fun h => hp (mem_iUnion.2
        ⟨j, hj.1, h⟩)))
    · exact he2 p (not_exists.1 h)
  have hD (j : ι) : IsOpen (axisDisc (Φ j) u 1) := isOpen_axisDisc hu 1
  have hloc (p : S) (hp : p ∈ O) :
      (∃ j, p ∈ axisDisc (Φ j) u 1) ∨ p ∈ O₁ \ K ∧ ∀ j, p ∉ axisDisc (Φ j) u 1 := by
    by_cases h : ∃ j, p ∈ axisDisc (Φ j) u 1
    · exact .inl h
    · refine .inr ⟨⟨?_, fun hpK => ?_⟩, not_exists.1 h⟩
      · rw [← SetLike.mem_coe, hO] at hp
        exact hp.resolve_right fun h1 => h (mem_iUnion.1 h1)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hpK
        exact h ⟨j, hj.1, hj.2.trans_lt (by norm_num)⟩
  have heq1 {j : ι} {p : S} (hp : p ∈ axisDisc (Φ j) u 1) : e =ᶠ[𝓝 p] d j := by
    filter_upwards [(hD j).mem_nhds hp] with q hq using he1 j q hq
  have heq2 {p : S} (hp : p ∈ O₁ \ K) : e =ᶠ[𝓝 p] ψ := by
    filter_upwards [hK.isOpen_compl.mem_nhds hp.2] with q hq using he3 q hq
  have hinj (j : ι) (p : S) (hp : p ∈ axisDisc (Φ j) u 1) (q : S) (hq : q ∈ O) (h : e p = e q) :
      p = q := by
    rw [he1 j p hp] at h
    rcases hloc q hq with ⟨j', hq'⟩ | ⟨hq1, hq2⟩
    · rw [he1 j' q hq'] at h
      obtain ⟨h1, h2⟩ := (hd j).mem_source p hp
      obtain ⟨h3, h5⟩ := (hd j').mem_source q hq'
      rw [← h] at h3 h5
      obtain rfl := hΦd ⟨h1, h2.trans (by norm_num)⟩ ⟨h3, h5.trans (by norm_num)⟩
      exact (hd j).injOn hp hq' h
    · rw [he2 q hq2] at h
      exact absurd ⟨p, hp, h⟩ ((hd j).notMem_image q (hO₁W q hq1.1) (hq2 j))
  have hs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ e O := fun p hp => by
    rcases hloc p hp with ⟨j, hj⟩ | ⟨h, -⟩
    · exact (((hd j).contMDiffOn.contMDiffAt ((hD j).mem_nhds hj)).congr_of_eventuallyEq
        (heq1 hj)).contMDiffWithinAt
    · exact ((hψ.contMDiffAt (hO₁.mem_nhds h.1)).congr_of_eventuallyEq (heq2 h)).contMDiffWithinAt
  refine ⟨e, he1, he2, .of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1
    hs.continuousOn) (fun p q h => Subtype.ext ?_) (fun V hV => ?_), hs, fun p hp => ?_⟩
  · rcases hloc p p.2 with ⟨j, hj⟩ | ⟨hp1, hp2⟩
    · exact hinj j p hj q q.2 h
    · rcases hloc q q.2 with ⟨j, hj⟩ | ⟨hq1, hq2⟩
      · exact (hinj j q hj p p.2 h.symm).symm
      · exact hψi hp1.1 hq1.1 (by rw [← he2 p hp2, ← he2 q hq2]; exact h)
  · have hV' := O.isOpen.isOpenMap_subtype_val V hV
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    have h1 {V' : Set S} (hV' : V' ⊆ Subtype.val '' V) : e '' V' ⊆ (fun p : O => e p) '' V := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨q, hqV, rfl⟩ := hV' hq
      exact ⟨q, hqV, rfl⟩
    rcases hloc p p.2 with ⟨j, hj⟩ | ⟨hp1, -⟩
    · have h2 : EqOn e (d j) (Subtype.val '' V ∩ axisDisc (Φ j) u 1) := fun q hq => he1 j q hq.2
      exact ⟨_, h1 inter_subset_left, h2.image_eq ▸ (hd j).isOpen_image _ inter_subset_right
        (hV'.inter (hD j)), p, ⟨⟨p, hp, rfl⟩, hj⟩, rfl⟩
    · have h2 : EqOn e ψ (Subtype.val '' V ∩ (O₁ \ K)) := fun q hq => he3 q hq.2.2
      exact ⟨_, h1 inter_subset_left, h2.image_eq ▸ hψo _ (inter_subset_right.trans sdiff_subset)
        (hV'.inter (hO₁.sdiff hK)), p, ⟨⟨p, hp, rfl⟩, hp1⟩, rfl⟩
  · rcases hloc p hp with ⟨j, hj⟩ | ⟨h, -⟩
    · rw [(heq1 hj).mfderiv_eq]
      exact (hd j).injective_mfderiv p hj
    · rw [(heq2 h).mfderiv_eq]
      exact hψd p h.1

end BareCurves
