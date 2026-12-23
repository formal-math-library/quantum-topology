/-
Two colours of the complement through pushing, smoothing and compressing.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.PushedPieces
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.Minimal
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressStep

/-!
# Two colours of the complement

The two sides of a tubed surface pushed off the torus are two colours of its complement that meet
at each of its points.  A map that takes a level and its sides to those of a two-coloured one
carries the colours back, and a compression keeps them along the boundary of the manifold.

## Main results

* `CyclicSurgery.Split.pushedTube_subset_closure_inter`: the sides of the pushed surface.
* `CyclicSurgery.Compress.isTwoColoured_of_bicollar`: colours carried back to a smooth level.
* `CyclicSurgery.Compress.isTwoColoured_compressed`: one compression.
-/

open Set Metric Topology Filter Canon
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk mk_trans mk_symm trans_assoc symm_trans trans_refl)

noncomputable section

namespace CyclicSurgery

/-- The two sides of a pushed surface meet at each of its points. -/
theorem Split.pushedTube_subset_closure_inter {M : Type*} [TopologicalSpace M] [T2Space M]
    (S : Split M) {l : ℕ} (hl : Odd l)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0)) :
    S.pushedTube l ⊆ closure (S.pushedTwo l)ᶜ ∩ closure (S.pushedOne l)ᶜ := by
  intro x hx
  obtain ⟨c, hc, hcs⟩ := S.exists_pushed_chart hl hflat hx
  have hx0 : (c x).2 = 0 := le_antisymm ((hcs x hc).2.1 hx.2) ((hcs x hc).1.1 hx.1)
  set z : ℝ → EuclideanHalfSpace 2 × ℝ := fun t => ((c x).1, t)
  have hz : Continuous z := continuous_const.prodMk continuous_id
  have hz0 : z 0 = c x := Prod.ext rfl hx0.symm
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), z t ∈ c.target :=
    hz.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds (hz0 ▸ c.map_source hc))
  have hlim : Tendsto (fun t => c.symm (z t)) (𝓝 0) (𝓝 x) := by
    have h := (c.continuousAt_symm (hz0 ▸ c.map_source hc)).comp hz.continuousAt
    rw [ContinuousAt, Function.comp_apply, hz0, c.left_inv hc] at h
    exact h
  have hside : ∀ t, z t ∈ c.target → (c.symm (z t) ∈ S.pushedOne l ↔ 0 ≤ t) ∧
      (c.symm (z t) ∈ S.pushedTwo l ↔ t ≤ 0) := fun t ht => by
    simpa [c.right_inv ht, z] using hcs _ (c.map_target ht)
  refine ⟨mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (hlim.mono_left nhdsWithin_le_nhds) ?_,
    mem_closure_of_tendsto (b := 𝓝[<] (0 : ℝ)) (hlim.mono_left nhdsWithin_le_nhds) ?_⟩
  · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    exact fun h => ((hside t ht).2.1 h).not_gt ht0
  · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    exact fun h => ((hside t ht).1.1 h).not_gt ht0

namespace Compress

/-- **Colours carried back.**  If the complement of the middle level of a connected bicollar has
two colours that meet on it, and a map takes a set and both of its sides to the level and its
sides, that set is two-coloured. -/
theorem isTwoColoured_of_bicollar {M F : Type*} [TopologicalSpace M] [TopologicalSpace F]
    [PreconnectedSpace F] {e : F × ℝ → M} (he : IsOpenEmbedding e) {U V : Set M} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) (hcov : U ∪ V = (range fun x => e (x, 0))ᶜ)
    (hmeet : ∃ x, e (x, 0) ∈ closure U ∩ closure V) {T : Set M} {Q : C(M, M)}
    (hQ : Q ⁻¹' range (fun x => e (x, 0)) = T)
    (hsides : T ⊆ closure (Q ⁻¹' (e '' (univ ×ˢ Ioi 0))) ∩ closure (Q ⁻¹' (e '' (univ ×ˢ Iio 0))))
    (B : Set M) : IsTwoColoured T B := by
  have hside : ∀ A : Set ℝ, IsPreconnected A → (0 : ℝ) ∉ A →
      e '' (univ ×ˢ A) ⊆ U ∨ e '' (univ ×ˢ A) ⊆ V := fun A hA h0 => by
    refine ((isPreconnected_univ.prod hA).image e he.continuous.continuousOn).subset_or_subset
      hU hV hUV ?_
    rw [hcov]
    rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ ⟨y, hy⟩
    obtain rfl : (0 : ℝ) = t := congrArg Prod.snd (he.injective hy)
    exact h0 ht
  obtain ⟨x, hxU, hxV⟩ := hmeet
  -- every point near the level off it lies on one of the sides
  have hnear : ∀ A : Set M, e (x, 0) ∈ closure A → A ⊆ (range fun x => e (x, 0))ᶜ →
      ∃ t ≠ (0 : ℝ), ∃ y, e (y, t) ∈ A := fun A hxA hA => by
    obtain ⟨_, ⟨⟨y, t⟩, rfl⟩, hyA⟩ := mem_closure_iff.1 hxA _ he.isOpen_range ⟨(x, 0), rfl⟩
    exact ⟨t, fun ht => hA hyA ⟨y, by rw [ht]⟩, y, hyA⟩
  have key : e '' (univ ×ˢ Ioi 0) ⊆ U ∧ e '' (univ ×ˢ Iio 0) ⊆ V ∨
      e '' (univ ×ˢ Ioi 0) ⊆ V ∧ e '' (univ ×ˢ Iio 0) ⊆ U := by
    rcases hside (Ioi 0) isPreconnected_Ioi self_notMem_Ioi with hp | hp <;>
      rcases hside (Iio 0) isPreconnected_Iio self_notMem_Iio with hn | hn
    · obtain ⟨t, ht, y, hy⟩ := hnear V hxV (hcov ▸ subset_union_right)
      rcases ht.lt_or_gt with h | h
      · exact (disjoint_left.1 hUV (hn ⟨(y, t), ⟨trivial, h⟩, rfl⟩) hy).elim
      · exact (disjoint_left.1 hUV (hp ⟨(y, t), ⟨trivial, h⟩, rfl⟩) hy).elim
    · exact Or.inl ⟨hp, hn⟩
    · exact Or.inr ⟨hp, hn⟩
    · obtain ⟨t, ht, y, hy⟩ := hnear U hxU (hcov ▸ subset_union_left)
      rcases ht.lt_or_gt with h | h
      · exact (disjoint_left.1 hUV hy (hn ⟨(y, t), ⟨trivial, h⟩, rfl⟩)).elim
      · exact (disjoint_left.1 hUV hy (hp ⟨(y, t), ⟨trivial, h⟩, rfl⟩)).elim
  refine ⟨Q ⁻¹' U, Q ⁻¹' V, hU.preimage Q.continuous, hV.preimage Q.continuous,
    hUV.preimage Q, by rw [← preimage_union, hcov, preimage_compl, hQ], fun y hy => ?_⟩
  obtain ⟨hy₁, hy₂⟩ := hsides hy.1
  rcases key with ⟨hp, hn⟩ | ⟨hp, hn⟩
  · exact ⟨closure_mono (preimage_mono hp) hy₁, closure_mono (preimage_mono hn) hy₂⟩
  · exact ⟨closure_mono (preimage_mono hn) hy₂, closure_mono (preimage_mono hp) hy₁⟩

/-- **A compression keeps the colours** along the boundary, at points joined to one point. -/
theorem isTwoColoured_compressed {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] {T : Set M}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M} (he : IsCompressionChart T e)
    (hcl : IsClosed (Canon.compressed T e)) (x₀ : M)
    (hjoin : ∀ y ∈ T ∩ manifoldBoundary 3 M, Joined x₀ y)
    (hT : IsTwoColoured T (manifoldBoundary 3 M)) :
    IsTwoColoured (Canon.compressed T e) (manifoldBoundary 3 M) := by
  classical
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  obtain ⟨U, V, hU, hV, hUV, hcov, hbd⟩ := hT
  let L : Labelling (fun (_ : FundamentalGroup M x₀) (b : Bool) => b) Tᶜ :=
    { toFun := fun y _ _ => decide (y ∈ U)
      map_loop := fun _ _ _ _ => rfl
      map_path := fun y z _ _ _ η hη => by
        have hsub := (isPreconnected_range η.continuous).subset_or_subset hU hV hUV
          (hcov ▸ range_subset_iff.2 hη)
        refine decide_eq_decide.2 ?_
        rcases hsub with h | h
        · exact iff_of_true (h ⟨1, η.target⟩) (h ⟨0, η.source⟩)
        · exact iff_of_false (fun hz => disjoint_left.1 hUV hz (h ⟨1, η.target⟩))
            fun hy => disjoint_left.1 hUV hy (h ⟨0, η.source⟩) }
  obtain ⟨L', hL'⟩ := he.exists_labelling_compl L
  -- the label along a short path
  have hnhd : ∀ y ∈ (Canon.compressed T e)ᶜ, ∃ O ∈ 𝓝 y, O ⊆ (Canon.compressed T e)ᶜ ∧
      ∀ z ∈ O, ∃ η : Path y z, ∀ t, η t ∈ (Canon.compressed T e)ᶜ := fun y hy => by
    refine ⟨pathComponentIn (Canon.compressed T e)ᶜ y,
      (hcl.isOpen_compl.pathComponentIn y).mem_nhds (mem_pathComponentIn_self hy),
      pathComponentIn_subset, fun z hz => ⟨hz.somePath, hz.somePath_mem⟩⟩
  let U' : Set M := {y | ∃ hy : y ∈ (Canon.compressed T e)ᶜ, ∀ p, L'.toFun y hy p = true}
  let V' : Set M := {y | ∃ hy : y ∈ (Canon.compressed T e)ᶜ, ∃ p, L'.toFun y hy p = false}
  have hU' : IsOpen U' := isOpen_iff_mem_nhds.2 fun y ⟨hy, hp⟩ => by
    obtain ⟨O, hO, hOs, hη⟩ := hnhd y hy
    refine mem_of_superset hO fun z hz => ⟨hOs hz, fun p => ?_⟩
    obtain ⟨η, hηm⟩ := hη z hz
    rw [← L'.map_path z y (hOs hz) hy p η.symm fun t => hηm _]
    exact hp _
  have hV' : IsOpen V' := isOpen_iff_mem_nhds.2 fun y ⟨hy, p, hp⟩ => by
    obtain ⟨O, hO, hOs, hη⟩ := hnhd y hy
    refine mem_of_superset hO fun z hz => ⟨hOs hz, ?_⟩
    obtain ⟨η, hηm⟩ := hη z hz
    exact ⟨p.trans (mk η), (L'.map_path y z hy (hOs hz) p η hηm).trans hp⟩
  refine ⟨U', V', hU', hV', disjoint_left.2 fun y ⟨_, h⟩ ⟨_, p, hp⟩ => ?_, ?_, fun y hy => ?_⟩
  · exact Bool.noConfusion ((h p).symm.trans hp)
  · ext y
    refine ⟨fun h => h.elim (fun h => h.1) fun h => h.1, fun hy => ?_⟩
    by_cases h : ∀ p, L'.toFun y hy p = true
    · exact Or.inl ⟨hy, h⟩
    · push Not at h
      obtain ⟨p, hp⟩ := h
      exact Or.inr ⟨hy, p, by simpa using hp⟩
  have hyT : y ∈ T ∩ manifoldBoundary 3 M := he.compressed_inter_boundary ▸ hy
  set W := (e '' (closedBall 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)))ᶜ ∩ pathComponent x₀
  have hW : IsOpen W := he.isClosed_image_core.isOpen_compl.inter (IsOpen.pathComponent x₀)
  have hyW : y ∈ W := by
    refine ⟨fun h => ?_, hjoin y hyT⟩
    have hb := hy.2
    rw [manifoldBoundary_eq_boundary] at hb
    exact disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary
      (he.target_subset (he.image_core_subset h)) hb
  have hlab : ∀ z ∈ W, z ∈ Tᶜ → ∀ hz : z ∈ (Canon.compressed T e)ᶜ, ∀ p,
      L'.toFun z hz p = decide (z ∈ U) := fun z hz hzT hz' p => hL' z hz' hzT hz.1 p
  have hoff : ∀ z ∈ W, z ∈ Tᶜ → z ∈ (Canon.compressed T e)ᶜ := fun z hz hzT h =>
    hzT ((he.mem_compressed_iff_of_notMem_core hz.1).1 h)
  obtain ⟨hyU, hyV⟩ := hbd hyT
  refine ⟨closure_mono ?_ (hW.inter_closure ⟨hyW, hyU⟩),
    closure_mono ?_ (hW.inter_closure ⟨hyW, hyV⟩)⟩
  · rintro z ⟨hzW, hzU⟩
    have hzT : z ∈ Tᶜ := hcov ▸ Or.inl hzU
    exact ⟨hoff z hzW hzT, fun p => (hlab z hzW hzT _ p).trans (decide_eq_true hzU)⟩
  · rintro z ⟨hzW, hzV⟩
    have hzT : z ∈ Tᶜ := hcov ▸ Or.inr hzV
    refine ⟨hoff z hzW hzT, mk (hzW.2 : Joined x₀ z).somePath, ?_⟩
    exact (hlab z hzW hzT _ _).trans (decide_eq_false fun h => disjoint_left.1 hUV h hzV)

end Compress

end CyclicSurgery

end
