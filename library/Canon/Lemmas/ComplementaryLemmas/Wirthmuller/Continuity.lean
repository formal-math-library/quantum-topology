/-
The Wirthmüller map of a slice is continuous.
-/
import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller.Slice
import Canon.Topology.Constructions.SmashProduct

/-!
# Continuity of the Wirthmüller map

Let `H` be a closed subgroup of a compact Lie group `G`, with a slice, and let `A` be a based space
with a continuous action of `H`.  The Wirthmüller map `G ⋉_H A → A ∧ S^L`, which sends the class of
`(s(l) h, a)` to `ha ∧ l/(1 - |l|)` and the points outside the tube to the base point, is
continuous.

## Main results

* `ComplementaryLemmas.wirthmuller_tube`, `ComplementaryLemmas.wirthmuller_of_notMem`: the values.
* `ComplementaryLemmas.continuous_wirthmuller`: continuity, for the quotient of the product topology.
* `ComplementaryLemmas.continuous_wirthmuller_smashProduct`: the same for `SmashProduct`, with coordinates
  on `L`.
-/

open Set Topology Filter
open scoped Manifold ContDiff

universe u

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  {I : ModelWithCorners ℝ E M} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace M G]
  [LieGroup I ∞ G] {H : Subgroup G} {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {ρL : H →* (L ≃ₗᵢ[ℝ] L)} {T : TangentRepresentation I ρL} (S : H.Slice T)
  {A : Type u} [TopologicalSpace A] [MulAction H A] {a₀ : A} (ha : ∀ h : H, h • a₀ = a₀)

/-- The value of the Wirthmüller map on the tube. -/
theorem wirthmuller_tube {l : L} (hl : ‖l‖ < 1) (h : H) (a : A) :
    S.wirthmuller ha (Quot.mk _ (S.s l * h, a)) =
      Quotient.mk _ (h • a, (((1 - ‖l‖)⁻¹ • l : L) : OnePoint L)) := by
  classical
  have hp : ∃ q : L × H, ‖q.1‖ < 1 ∧ S.s l * h = S.s q.1 * q.2 := ⟨(l, h), hl, rfl⟩
  obtain ⟨e₁, e₂⟩ := S.injective _ _ _ _ hp.choose_spec.1.le hl.le hp.choose_spec.2.symm
  refine (dif_pos hp).trans ?_
  rw [e₁, e₂]

/-- Outside the tube the value of the Wirthmüller map is the base point. -/
theorem wirthmuller_of_notMem {g : G} (hg : ¬∃ q : L × H, ‖q.1‖ < 1 ∧ g = S.s q.1 * q.2) (a : A) :
    S.wirthmuller ha (Quot.mk _ (g, a)) = Quotient.mk _ (a₀, .infty) := by
  classical
  exact dif_neg hg

/-- The points `l/(1 - |l|)` leave every compact subset as `|l|` tends to one. -/
theorem exists_lt_one_forall_stretch_mem [FiniteDimensional ℝ L] {N : Set (OnePoint L)}
    (hN : N ∈ 𝓝 (OnePoint.infty : OnePoint L)) :
    ∃ r < (1 : ℝ), ∀ l : L, r < ‖l‖ → ‖l‖ < 1 → (((1 - ‖l‖)⁻¹ • l : L) : OnePoint L) ∈ N := by
  have : ProperSpace L := FiniteDimensional.proper ℝ L
  have h1 : ((↑) : L → OnePoint L) ⁻¹' N ∈ cocompact L := by
    rw [← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty hN
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop] at h1
  obtain ⟨U, hU, hUN⟩ := h1
  obtain ⟨R, hR⟩ := mem_atTop_sets.1 hU
  have hR0 : 0 < 1 + |R| := by positivity
  refine ⟨|R| / (1 + |R|), (div_lt_one hR0).2 (by linarith), fun l h2 h3 => ?_⟩
  refine hUN (hR _ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (sub_pos.2 h3)), inv_mul_eq_div,
    le_div_iff₀ (sub_pos.2 h3)]
  rw [div_lt_iff₀ hR0] at h2
  have h4 := mul_le_mul_of_nonneg_right (le_abs_self R) (sub_pos.2 h3).le
  linarith

/-- **Continuity of the Wirthmüller map.**  For a closed subgroup `H` of a compact Lie group and a
continuous action of `H` on `A`, the Wirthmüller map is continuous into `A ∧ S^L` with the quotient
topology, and so into every space in which the classes of `(a, v)` depend continuously on `a` and
`v`. -/
theorem continuous_wirthmuller [CompactSpace G] (hH : IsClosed (H : Set G))
    [FiniteDimensional ℝ L] [ContinuousSMul H A] {Z : Type*} [TopologicalSpace Z]
    {q : Quotient (TopCat.kSmashSetoid (X := TopCat.of A) (Y := TopCat.of (OnePoint L)) a₀
      .infty) → Z} (hq : Continuous fun p : A × OnePoint L => q (Quotient.mk _ p)) :
    Continuous fun x => q (S.wirthmuller ha x) := by
  have : ProperSpace L := FiniteDimensional.proper ℝ L
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T1Space G := I.t1Space G
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have : CompactSpace (Metric.closedBall (0 : L) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  -- the closed tube
  have hκ : IsClosedEmbedding fun p : Metric.closedBall (0 : L) 1 × H => S.s p.1 * (p.2 : G) := by
    refine Continuous.isClosedEmbedding ?_ fun p p' h => ?_
    · exact ((S.contMDiffOn_s.continuousOn.domRestrict).comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)
    · obtain ⟨h1, h2⟩ := S.injective _ _ _ _ (mem_closedBall_zero_iff.1 p.1.2)
        (mem_closedBall_zero_iff.1 p'.1.2) h
      exact Prod.ext (Subtype.ext h1) h2
  suffices h : Continuous fun p : G × A => q (S.wirthmuller ha (Quot.mk _ p)) from
    isQuotientMap_quot_mk.continuous_iff.2 h
  refine continuous_iff_continuousAt.2 fun ⟨g, a⟩ => ?_
  by_cases hg : ∃ q : L × H, ‖q.1‖ < 1 ∧ g = S.s q.1 * q.2
  · -- on the open tube the map is read in the coordinates `(l, h)`
    obtain ⟨⟨l, h⟩, hl, rfl⟩ := hg
    let x : Metric.closedBall (0 : L) 1 × H := (⟨l, mem_closedBall_zero_iff.2 hl.le⟩, h)
    have hx : 𝓝 (S.s l * (h : G)) =
        map (fun p : Metric.closedBall (0 : L) 1 × H => S.s p.1 * (p.2 : G)) (𝓝 x) := by
      refine (hκ.isEmbedding.map_nhds_of_mem x (mem_of_superset (S.isOpen_tube.mem_nhds
        ⟨(l, h), hl, rfl⟩) ?_)).symm
      rintro _ ⟨⟨l', h'⟩, hl', rfl⟩
      exact ⟨(⟨l', mem_closedBall_zero_iff.2 hl'.le⟩, h'), rfl⟩
    have hF : ContinuousAt (fun y : (Metric.closedBall (0 : L) 1 × H) × A => q (Quotient.mk _
        (y.1.2 • y.2, (((1 - ‖(y.1.1 : L)‖)⁻¹ • (y.1.1 : L) : L) : OnePoint L)))) (x, a) := by
      refine hq.continuousAt.comp (ContinuousAt.prodMk (by fun_prop)
        (OnePoint.continuous_coe.continuousAt.comp (ContinuousAt.smul
          (ContinuousAt.inv₀ (by fun_prop) (sub_pos.2 hl).ne') (by fun_prop))))
    rw [ContinuousAt, nhds_prod_eq, hx, prod_map_left, tendsto_map'_iff]
    have h1 : ∀ᶠ y : (Metric.closedBall (0 : L) 1 × H) × A in 𝓝 (x, a), ‖(y.1.1 : L)‖ < 1 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hl
    rw [← nhds_prod_eq]
    refine (hF.tendsto.congr' ?_).trans_eq ?_
    · filter_upwards [h1] with y hy
      exact congrArg q (wirthmuller_tube S ha hy y.1.2 y.2).symm
    · exact congrArg (𝓝 <| q ·) (wirthmuller_tube S ha hl h a).symm
  · -- outside the open tube it is the base point, and near the base point nearby
    rw [ContinuousAt, wirthmuller_of_notMem S ha hg]
    intro W hW
    have h1 : ∀ᶠ p : A × OnePoint L in 𝓝 (a, .infty), ∀ h ∈ (univ : Set H),
        q (Quotient.mk _ (h • p.1, p.2)) ∈ W := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun h _ => ?_
      have h2 : Continuous fun z : (A × OnePoint L) × H => q (Quotient.mk _ (z.2 • z.1.1, z.1.2)) :=
        hq.comp ((continuous_snd.smul (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst))
      refine h2.continuousAt ?_
      have h3 : q (Quotient.mk _ (h • a, .infty)) = q (Quotient.mk _ (a₀, .infty)) :=
        congrArg q (Quotient.sound (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩))
      exact h3 ▸ hW
    rw [nhds_prod_eq] at h1
    obtain ⟨V, hV, N, hN, hVN⟩ := mem_prod_iff.1 h1
    obtain ⟨r, hr, hrN⟩ := exists_lt_one_forall_stretch_mem hN
    have h4 : IsClosed ((fun p : Metric.closedBall (0 : L) 1 × H => S.s p.1 * (p.2 : G)) ''
        {p | ‖(p.1 : L)‖ ≤ r}) := hκ.isClosedMap _ (isClosed_le (by fun_prop) continuous_const)
    have h5 : ∀ᶠ g' in 𝓝 g, g' ∉ (fun p : Metric.closedBall (0 : L) 1 × H => S.s p.1 * (p.2 : G)) ''
        {p | ‖(p.1 : L)‖ ≤ r} := by
      refine h4.isOpen_compl.mem_nhds ?_
      rintro ⟨p, hp, rfl⟩
      exact hg ⟨(p.1, p.2), hp.trans_lt hr, rfl⟩
    rw [mem_map, nhds_prod_eq]
    filter_upwards [prod_mem_prod h5 hV] with ⟨g', a'⟩ ⟨hg', ha'⟩
    by_cases hg2 : ∃ q : L × H, ‖q.1‖ < 1 ∧ g' = S.s q.1 * q.2
    · obtain ⟨⟨l, h⟩, hl, rfl⟩ := hg2
      rw [mem_preimage, wirthmuller_tube S ha hl]
      refine hVN (mk_mem_prod ha' (hrN l (not_le.1 fun hlr => hg' ?_) hl)) h (mem_univ _)
      exact ⟨(⟨l, mem_closedBall_zero_iff.2 hl.le⟩, h), hlr, rfl⟩
    · rw [mem_preimage, wirthmuller_of_notMem S ha hg2]
      exact mem_of_mem_nhds hW

/-- **The Wirthmüller map in coordinates.**  For a homeomorphism of `L` with another space `V`, such
as the coordinates of a Euclidean space, the Wirthmüller map is continuous as a map to the smash
product of `A` and the one-point compactification of `V`. -/
theorem continuous_wirthmuller_smashProduct [CompactSpace G] (hH : IsClosed (H : Set G))
    [FiniteDimensional ℝ L] [ContinuousSMul H A] {V : Type*} [TopologicalSpace V] (e : L ≃ₜ V)
    {q : Quotient (TopCat.kSmashSetoid (X := TopCat.of A) (Y := TopCat.of (OnePoint L)) a₀
      .infty) → SmashProduct a₀ (.infty : OnePoint V)}
    (hq : ∀ a v, q (Quotient.mk _ (a, v)) = SmashProduct.mk _ _ a (OnePoint.map e v)) :
    Continuous fun x => q (S.wirthmuller ha x) := by
  refine continuous_wirthmuller S ha hH ?_
  have h : Continuous fun p : A × OnePoint L =>
      SmashProduct.mk a₀ (.infty : OnePoint V) p.1 (OnePoint.map e p.2) :=
    continuous_quot_mk.comp (continuous_fst.prodMk
      ((OnePoint.continuous_map e.continuous e.map_coclosedCompact.le).comp continuous_snd))
  exact h.congr fun p => (hq p.1 p.2).symm

end ComplementaryLemmas
