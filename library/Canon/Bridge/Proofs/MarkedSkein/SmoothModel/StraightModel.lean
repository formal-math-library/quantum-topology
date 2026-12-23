/-
A smooth model of a marked surface in which given curves are straight in charts.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Atlas
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Family
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# A smooth model in which the curves are straight

For finitely many irreducible curves in general position on a marked surface there is a
homeomorphic marked surface with a smooth structure in which each curve is, near each unmarked
point, a straight line in a chart and, near a marked point, finitely many straight rays, which
point into the surface at the boundary.

## Main results

* `Canon.exists_straightModel`: the model.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace Canon

variable {S : Type*} [TopologicalSpace S] {M : Set S} {n : ℕ} {C : Fin n → Set S}

/-- A curve without crossings is near each unmarked point a line in a chart of the extension. -/
theorem exists_lineChart_collarGraph
    (hline : ∀ i, ∀ p ∈ C i, p ∉ M → _root_.MarkedSurface.PlanarAt (C i) p {z | z.im = 0})
    (i : Fin n) (x : OpenCollarExtension 2 S) (hx : x ∈ (collarGraph M C).curve i)
    (hm : x ∉ (collarGraph M C).marks) :
    ∃ ℓ : OpenPartialHomeomorph (OpenCollarExtension 2 S) ℂ, x ∈ ℓ.source ∧ ℓ x = 0 ∧
      ∀ y ∈ ℓ.source, y ∈ (collarGraph M C).curve i ↔ (ℓ y).im = 0 := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨e, hea, he0, he⟩ := hline i a ha fun h => hm (mem_image_of_mem _ h)
  refine ⟨collarInteriorChart e, hea, he0, fun y hy => ?_⟩
  obtain ⟨hye, -⟩ := exists_eq_incl_of_mem_interiorChart hy
  rw [collarInteriorChart_apply, hye]
  exact incl_mem_image_iff.trans ((_root_.MarkedSurface.image_inter_source_eq_iff e).1 he _ hy)

/-- The plane coordinate carries a displacement to a multiple of the displaced vector. -/
theorem imFirstCoord_add_smul (a u : ℂ) (r : ℝ) (t : ℂ) :
    imFirstCoord (a + (r : ℂ) * u + t) = imFirstCoord (a + t) + r • imFirstCoord u := by
  rw [show a + (r : ℂ) * u + t = (a + t) + r • u by rw [Complex.real_smul]; ring, map_add,
    map_smul]

/-- **A smooth model in which the curves are straight.** -/
theorem exists_straightModel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    (hSM : _root_.MarkedSurface.IsMarkedSurface I S M)
    (hC : ∀ i, _root_.MarkedSurface.IsIrreducible M (C i))
    (hT : Pairwise fun i j => _root_.MarkedSurface.Transverse M (C i) (C j))
    (hK : _root_.MarkedSurface.IsCurveDiagram M (⋃ i, C i)) :
    ∃ (T : MarkedSurface) (h : T.carrier ≃ₜ S), h '' (T.marked : Set T.carrier) = M ∧
      ∀ i,
        _root_.MarkedSurface.IsIrreducible (T.marked : Set T.carrier) (h.symm '' C i) ∧
        (∀ p ∈ h.symm '' C i, p ∉ T.marked → (𝓡∂ 2).IsInteriorPoint p ∧
          ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier, ∃ w : EuclideanSpace ℝ (Fin 2),
            w ≠ 0 ∧ p ∈ c.source ∧ ∀ y ∈ c.source, y ∈ h.symm '' C i ↔
              ∃ r : ℝ, (𝓡∂ 2) (c y) = (𝓡∂ 2) (c p) + r • w) ∧
        ∀ p ∈ h.symm '' C i, p ∈ T.marked →
          ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier,
            ∃ D : Finset (EuclideanSpace ℝ (Fin 2)), p ∈ c.source ∧ (∀ u ∈ D, u ≠ 0) ∧
              ((𝓡∂ 2).IsBoundaryPoint p → ∀ u ∈ D, 0 < u 0) ∧
              ∀ y ∈ c.source, y ≠ p → (y ∈ h.symm '' C i ↔
                ∃ u ∈ D, ∃ r : ℝ, 0 < r ∧ (𝓡∂ 2) (c y) = (𝓡∂ 2) (c p) + r • u) := by
  classical
  have hE := hSM.finrank_eq_two
  have hB := isTopologicalManifoldWithBoundary_two_of_modelWithCorners I hE S
  have hG := isTame_collarGraph hB hSM.finite (fun i => (hC i).1) (fun i => (hC i).2.1) hT hK
  obtain ⟨𝒜, h𝒜, had, hcov, hshape⟩ :=
    hG.exists_graphFamily (exists_lineChart_collarGraph fun i => (hC i).2.1)
  obtain ⟨T, h, hmark, hchart⟩ := exists_markedSurface_of_isSmoothFamily o hE hSM.finite h𝒜
    hG.isCompact_graph hcov (collarGraph M C).rim_subset_graph fun x hx χ hχ hxχ => by
      rcases had χ hχ with hin | hhalf
      · exact absurd (mem_image_of_mem _ hx) (hin hxχ).2
      · filter_upwards [χ.open_source.mem_nhds hxχ] with p hp using (hhalf p hp).1
  refine ⟨T, h, hmark, fun i => ?_⟩
  have hMT : h.symm '' M = (T.marked : Set T.carrier) := by
    rw [← hmark, ← image_comp, h.symm_comp_self, image_id]
  have hirr := (hC i).image h.symm
  rw [hMT] at hirr
  -- the shape of the curve in a chart at one of its points
  have key : ∀ p ∈ h.symm '' C i, ∃ c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ T.carrier,
      p ∈ c.source ∧ ∃ D : Finset ℂ, (∀ u ∈ D, ‖u‖ = 1) ∧
        (h p ∈ manifoldBoundary 2 S → ∀ u ∈ D, 0 < u.im) ∧
        (p ∉ T.marked → ∃ u, D = {u, -u}) ∧
        ∀ y ∈ c.source, y ≠ p → (y ∈ h.symm '' C i ↔
          ∃ u ∈ D, ∃ r : ℝ, 0 < r ∧ (𝓡∂ 2) (c y) = (𝓡∂ 2) (c p) + r • imFirstCoord u) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxi : OpenCollarExtension.incl 2 S x ∈ (collarGraph M C).curve i := mem_image_of_mem _ hx
    have hxG := GraphData.curve_subset_graph _ i hxi
    obtain ⟨χ, hχ, hxχ⟩ := hcov _ hxG
    obtain ⟨D, hD⟩ := hshape χ hχ i _ hxi hxχ
    obtain ⟨c, hc, t, hpc, -, hcy⟩ := hchart x hxG χ hχ hxχ
    obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 hD.curve_iff
    set O := (fun y => OpenCollarExtension.incl 2 S (h y)) ⁻¹' U
    have hOo : IsOpen O :=
      hUo.preimage ((OpenCollarExtension.incl 2 S).continuous.comp h.continuous)
    have hpO : h.symm x ∈ O := by
      show OpenCollarExtension.incl 2 S (h (h.symm x)) ∈ U
      rwa [h.apply_symm_apply]
    refine ⟨c.restr O, restr_mem_maximalAtlas _ hc hOo, ?_, D, hD.norm_eq_one, ?_, ?_, ?_⟩
    · rw [c.restr_source' O hOo]
      exact ⟨hpc, hpO⟩
    · rw [h.apply_symm_apply]
      exact fun hb => hD.inward (mem_image_of_mem _ hb)
    · intro hm
      refine hD.line fun hm' => hm ?_
      rw [← Finset.mem_coe, ← hMT]
      exact mem_image_of_mem _ (incl_mem_image_iff.1 hm')
    intro y hy hne
    rw [c.restr_source' O hOo] at hy
    have hne' : OpenCollarExtension.incl 2 S (h y) ≠ OpenCollarExtension.incl 2 S x := fun he =>
      hne ((h.eq_symm_apply).2 (isClosedEmbedding_collarIncl.injective he))
    have hmem : y ∈ h.symm '' C i ↔
        OpenCollarExtension.incl 2 S (h y) ∈ (collarGraph M C).curve i := by
      rw [h.image_symm, mem_preimage]
      exact incl_mem_image_iff.symm
    show _ ↔ ∃ u ∈ D, ∃ r : ℝ, 0 < r ∧ (𝓡∂ 2) (c y) = (𝓡∂ 2) (c (h.symm x)) + r • imFirstCoord u
    rw [hmem, hU _ hy.2 hne', (hcy y hy.1).2, (hcy _ hpc).2, h.apply_symm_apply]
    refine exists_congr fun u => and_congr_right fun _ => exists_congr fun r =>
      and_congr_right fun _ => ?_
    rw [← imFirstCoord_add_smul]
    exact ⟨fun he => by rw [he], fun he => add_right_cancel (imFirstCoord.injective he)⟩
  refine ⟨hirr, fun p hp hpm => ?_, fun p hp hpm => ?_⟩
  · obtain ⟨c, hc, hpc, D, hn, -, hl, hiff⟩ := key p hp
    obtain ⟨u, rfl⟩ := hl hpm
    have hu : u ≠ 0 := fun h0 => by
      have := hn u (by simp)
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have hint : (𝓡∂ 2).IsInteriorPoint p := by
      obtain ⟨e, hpe, -, -⟩ := hirr.2.1 p hp hpm
      have := mem_manifoldInterior_two_of_chart e hpe
      rwa [TopManifold.other_manifoldInterior_eq_modelInterior] at this
    refine ⟨hint, c, hc, imFirstCoord u,
      fun h0 => hu (imFirstCoord.injective (h0.trans (map_zero _).symm)), hpc, fun y hy => ?_⟩
    by_cases hyp : y = p
    · subst hyp
      exact iff_of_true hp ⟨0, by rw [zero_smul, add_zero]⟩
    rw [hiff y hy hyp]
    constructor
    · rintro ⟨v, hv, r, -, hval⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨r, hval⟩
      · exact ⟨-r, by rw [hval, map_neg, smul_neg, neg_smul]⟩
    · rintro ⟨r, hval⟩
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · exact ⟨-u, by simp, -r, neg_pos.2 hr, by rw [hval, map_neg, smul_neg, neg_smul, neg_neg]⟩
      · rw [zero_smul, add_zero] at hval
        exact absurd (c.injOn hy hpc (Subtype.ext hval)) hyp
      · exact ⟨u, by simp, r, hr, hval⟩
  · obtain ⟨c, hc, hpc, D, hn, hin, -, hiff⟩ := key p hp
    refine ⟨c, hc, D.image imFirstCoord, hpc, ?_, ?_, fun y hy hne => ?_⟩
    · simp only [Finset.forall_mem_image]
      intro u hu h0
      have := hn u hu
      rw [imFirstCoord.injective (h0.trans (map_zero _).symm), norm_zero] at this
      exact zero_ne_one this
    · intro hb
      simp only [Finset.forall_mem_image]
      intro u hu
      rw [imFirstCoord_apply_zero]
      refine hin ?_ u hu
      have hb' : p ∈ manifoldBoundary 2 T.carrier := by
        rw [Canon.manifoldBoundary_eq_boundary]
        exact hb
      rw [← image_manifoldBoundary h]
      exact mem_image_of_mem h hb'
    · rw [hiff y hy hne]
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, r, hr, hval⟩
        exact ⟨imFirstCoord u, ⟨u, hu, rfl⟩, r, hr, hval⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, r, hr, hval⟩
        exact ⟨u, hu, r, hr, hval⟩

end Canon

end
