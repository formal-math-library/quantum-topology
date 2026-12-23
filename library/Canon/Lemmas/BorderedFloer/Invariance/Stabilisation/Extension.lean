/-
A curve of a diagram with the constant strip at the new crossing is a curve of the stabilisation.
-/
import Canon.Lemmas.BorderedFloer.CurveImage.Basic
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Agreement
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Basic
import Canon.Lemmas.BorderedFloer.TrivialStrip
import Canon.Lemmas.RiemannSurface.Bordered

/-!
# Extending curves to a stabilisation

A curve misses the region of the basepoint, so the identification carries it to a map into the
stabilised surface.  With the constant strip at the new crossing as one more component it is a
curve of the stabilised diagram for every structure that agrees with the old one off that region.

## Main results

* `BorderedFloer.BaseStabilisation.isCurve_sum`: the extended curve.
* `BorderedFloer.BaseStabilisation.image_sum`: its image.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Canon.Models

noncomputable section

namespace BorderedFloer.BaseStabilisation

open AnalyticBorderedDiagram TrivialStrip

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  (e : BaseStabilisation H H')

/-- The derivative of the identification is injective. -/
theorem injective_mfderiv {a : H.Surface} (ha : a ∈ e.map.source) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map a : ℂ →L[ℝ] ℂ) := by
  have key : ∀ L : ℂ →L[ℝ] ℂ, 0 < L.det → Function.Injective L := fun L h0 =>
    LinearMap.ker_eq_bot.1 (not_not.1 fun hk => h0.ne'
      (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk))
  exact key _ (e.positive a ha)

variable {J : H.StructureFamily} {J' : H'.StructureFamily} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

/-- The extended map into the surface. -/
def sumMap (u : X → H.Surface) : X ⊕ CayleyDisc.Surface → H'.Surface :=
  Sum.elim (e.map ∘ u) fun _ => e.crossing

/-- The extended map into the strip. -/
def sumStrip (v : X → ℂ) : X ⊕ CayleyDisc.Surface → ℂ :=
  Sum.elim v (strip 1)

/-- The fibre of a positive finite cardinality, or of none, is finite. -/
theorem finite_fibre_strip (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {w : ℂ}
    (hw : {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard = H.genus) :
    {q | q ∉ Pm ∪ Pp ∧ v q = w}.Finite := by
  rcases Nat.eq_zero_or_pos H.genus with hg | hg
  · have : IsEmpty X := ⟨fun q => by
      obtain ⟨p, -, hp⟩ := h.branchedCover.1 q
      obtain ⟨j, hj⟩ := mem_iUnion.1 (x.2.1 (h.asymptotic.1.2 ▸ mem_image_of_mem u hp)).2
      exact (Fin.cast hg j).elim0⟩
    exact toFinite _
  · exact finite_of_ncard_pos (hw ▸ hg)

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- A neighbourhood in the first summand. -/
theorem image_inl_mem_nhds {q : X} {U : Set X} (hU : U ∈ 𝓝 q) :
    (Sum.inl '' U : Set (X ⊕ CayleyDisc.Surface)) ∈ 𝓝 (Sum.inl q) :=
  Topology.IsOpenEmbedding.inl.isOpenMap.image_mem_nhds hU

/-- Limits within a set are read through an open embedding. -/
theorem tendsto_of_isOpenEmbedding {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {i : A → B} (hi : Topology.IsOpenEmbedding i) {q : A} {s : Set B} {g : B → C} {l : Filter C}
    (h : Tendsto (g ∘ i) (𝓝[i ⁻¹' s] q) l) : Tendsto g (𝓝[s] (i q)) l := by
  intro t ht
  obtain ⟨U, hU, hUt⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h ht)
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨i '' U, hi.isOpenMap.image_mem_nhds hU, ?_⟩
  rintro _ ⟨⟨a, ha, rfl⟩, has⟩
  exact hUt ⟨ha, has⟩

/-- The punctured neighbourhoods in a summand. -/
theorem tendsto_punctured {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] {i : A → B}
    (hi : Topology.IsOpenEmbedding i) {q : A} {g : B → C} {l : Filter C}
    (h : Tendsto (g ∘ i) (𝓝[≠] q) l) : Tendsto g (𝓝[≠] (i q)) l :=
  tendsto_of_isOpenEmbedding hi (by
    rwa [preimage_compl, ← image_singleton, hi.injective.preimage_image])

/-- The chords of the extended curve. -/
theorem hasChord_sum {q : X}
    {c : Fin (4 * k) × Fin (4 * k)} (h : H.HasChord u q c) :
    H'.HasChord (e.sumMap u) (Sum.inl q) c := by
  obtain ⟨hlt, U, hU, θ, hθc, hθ, hends⟩ := h
  refine ⟨hlt, Sum.inl '' U, image_inl_mem_nhds hU, Sum.elim θ fun _ => 0, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨r, hr, rfl⟩, hne⟩
    have hr' : r ∈ U \ {q} := ⟨hr, fun h => hne (congrArg Sum.inl h)⟩
    refine tendsto_of_isOpenEmbedding Topology.IsOpenEmbedding.inl ?_
    rw [preimage_sdiff, Sum.inl_injective.preimage_image, ← image_singleton,
      Sum.inl_injective.preimage_image]
    exact (hθc r hr').tendsto
  · rintro _ ⟨⟨r, hr, rfl⟩, hne⟩
    obtain ⟨h1, h2, h3⟩ := hθ r ⟨hr, fun h => hne (congrArg Sum.inl h)⟩
    refine ⟨e.chart_image ▸ mem_image_of_mem e.map h1, ?_, e.angle_eq ▸ h3⟩
    simp only [sumMap, Sum.elim_inl, Function.comp_apply, e.chart_eq _ h1]
    exact h2
  · intro U' hU' a ha
    rw [e.angle_eq]
    obtain ⟨r, ⟨⟨⟨hrU', hrU⟩, hrb⟩, hrq⟩, hra⟩ :=
      hends (Sum.inl ⁻¹' U') (continuous_inl.continuousAt.preimage_mem_nhds hU') a ha
    refine ⟨Sum.inl r, ⟨⟨⟨hrU', mem_image_of_mem _ hrU⟩, ?_⟩,
      fun h => hrq (Sum.inl_injective h)⟩, hra⟩
    rw [ModelWithCorners.boundary_disjointUnion]
    exact Or.inl (mem_image_of_mem _ hrb)

/-- **The extended curve.** -/
theorem isCurve_sum (hJJ : StructuresAgreeOn e.map H.baseRegionᶜ J J')
    (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) :
    H'.IsEmbeddedCurve J' (e.generatorEquiv x) (e.generatorEquiv y) ρs
      (Sum.inl '' Pm ∪ Sum.inr '' bottom) (Sum.inl '' Pp ∪ Sum.inr '' top) (Sum.inl '' E)
      (e.sumMap u) (sumStrip v) := by
  have hus : ∀ q, u q ∈ e.map.source := fun q => e.mem_source (h.avoids q)
  have hmap : Continuous (e.map ∘ u) := e.map.continuousOn.comp_continuous h.continuous.1 hus
  have hpm : ∀ {q : X},
      (Sum.inl q : X ⊕ CayleyDisc.Surface) ∈
        Sum.inl '' Pm ∪ Sum.inr '' bottom ∪ (Sum.inl '' Pp ∪ Sum.inr '' top) ↔
      q ∈ Pm ∪ Pp := by simp
  have hpmr : ∀ {z : CayleyDisc.Surface},
      (Sum.inr z : X ⊕ CayleyDisc.Surface) ∈
        Sum.inl '' Pm ∪ Sum.inr '' bottom ∪ (Sum.inl '' Pp ∪ Sum.inr '' top) ↔
      z ∈ bottom ∪ top := by simp
  have hpme : ∀ {q : X},
      (Sum.inl q : X ⊕ CayleyDisc.Surface) ∈
        Sum.inl '' Pm ∪ Sum.inr '' bottom ∪ (Sum.inl '' Pp ∪ Sum.inr '' top) ∪ Sum.inl '' E ↔
      q ∈ Pm ∪ Pp ∪ E := by simp
  have hpmer : ∀ {z : CayleyDisc.Surface},
      (Sum.inr z : X ⊕ CayleyDisc.Surface) ∈
        Sum.inl '' Pm ∪ Sum.inr '' bottom ∪ (Sum.inl '' Pp ∪ Sum.inr '' top) ∪ Sum.inl '' E ↔
      z ∈ bottom ∪ top := by simp
  have hbt : bottom ∪ top ⊆ (𝓡∂ 2).boundary CayleyDisc.Surface := by
    rintro z (rfl | rfl) <;> exact (CayleyDisc.mem_boundary_iff _).2 (CayleyDisc.norm_centre _)
  have hdisj : Disjoint bottom top := by
    rw [bottom, top, Set.disjoint_singleton]
    intro h
    have := congrArg CayleyDisc.val h
    norm_num [CayleyDisc.val_pole, CayleyDisc.centre] at this
  have hcr : ∀ {a : H.Surface}, a ∈ e.map.source → e.crossing ≠ e.map a := fun ha h =>
    e.map_ne_crossing ha h.symm
  refine
    { source := ⟨by have := h.source.1; infer_instance, by have := h.source.2; infer_instance⟩
      punctures := ⟨?_, ?_, ?_, ?_⟩
      continuous := ⟨hmap.sumElim continuous_const, ?_⟩
      holomorphic := ?_
      strip := ?_
      boundary := ?_
      eq_puncture_iff := ?_
      tendsto := ⟨?_, ?_⟩
      asymptotic := ⟨⟨?_, ?_⟩, ?_, ?_⟩
      branchedCover := ⟨?_, ?_⟩
      monotone := ?_
      avoids := ?_
      embedded := ?_
      nonempty_chords := h.nonempty_chords
      chords := ?_ }
  · exact ((((h.punctures.1.subset (subset_union_left.trans subset_union_left)).image _).union
      ((finite_singleton _).image _)).union
      (((h.punctures.1.subset (subset_union_right.trans subset_union_left)).image _).union
        ((finite_singleton _).image _))).union
      ((h.punctures.1.subset subset_union_right).image _)
  · rw [ModelWithCorners.boundary_disjointUnion]
    rintro (q | z) hq
    · exact Or.inl (mem_image_of_mem _ (h.punctures.2.1 (hpme.1 hq)))
    · exact Or.inr (mem_image_of_mem _ (hbt (hpmer.1 hq)))
  · rw [disjoint_left]
    rintro _ (⟨q, hq, rfl⟩ | ⟨z, hz, rfl⟩) hp <;> simp at hp
    · exact disjoint_left.1 h.punctures.2.2.1 hq hp
    · exact disjoint_left.1 hdisj hz hp
  · rw [disjoint_left]
    rintro _ hp ⟨q, hq, rfl⟩
    exact disjoint_left.1 h.punctures.2.2.2 (hpm.1 hp) hq
  · rintro (q | z) hq
    · refine tendsto_of_isOpenEmbedding Topology.IsOpenEmbedding.inl ?_
      rw [show Sum.inl ⁻¹' (Sum.inl '' Pm ∪ Sum.inr '' bottom ∪
        (Sum.inl '' Pp ∪ Sum.inr '' top) : Set (X ⊕ CayleyDisc.Surface))ᶜ = (Pm ∪ Pp)ᶜ from
          Set.ext fun r => not_congr hpm]
      exact (h.continuous.2 q fun hq' => hq (hpm.2 hq')).tendsto
    · refine tendsto_of_isOpenEmbedding Topology.IsOpenEmbedding.inr ?_
      rw [show Sum.inr ⁻¹' (Sum.inl '' Pm ∪ Sum.inr '' bottom ∪
        (Sum.inl '' Pp ∪ Sum.inr '' top) : Set (X ⊕ CayleyDisc.Surface))ᶜ = (bottom ∪ top)ᶜ from
          Set.ext fun r => not_congr hpmr]
      exact (continuousOn_strip 1 z fun hz => hq (hpmr.2 hz)).tendsto
  · intro c hc
    rcases ChartedSpace.mem_atlas_sum hc with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
    · intro s U W
      obtain ⟨hsm, hW, heq⟩ := h.holomorphic f hf
      refine ⟨e.smooth.comp hsm fun z _ => hus _, hW, fun z hz => ?_⟩
      obtain ⟨h1, h2⟩ := heq z hz
      have := h.source.2
      have hso : IsOpen s := (isOpen_lt continuous_const Complex.continuous_im).inter
        (f.open_target.preimage EuclideanHalfSpace.continuous_ofComplex)
      have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (u ∘ f.symm ∘ EuclideanHalfSpace.ofComplex) z :=
        (hsm.contMDiffAt (hso.mem_nhds hz)).mdifferentiableAt (by simp)
      have hde : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map
          ((u ∘ f.symm ∘ EuclideanHalfSpace.ofComplex) z) :=
        (e.smooth.contMDiffAt (e.map.open_source.mem_nhds (hus _))).mdifferentiableAt (by simp)
      have hU : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z = _ :=
        mfderiv_comp z (g := e.map) (f := u ∘ f.symm ∘ EuclideanHalfSpace.ofComplex) hde hd
      have hre : ((v ∘ f.symm ∘ EuclideanHalfSpace.ofComplex) z).re ∈ Icc (0 : ℝ) 1 :=
        Ioo_subset_Icc_self (h.re_mem_Ioo
          (BorderedRiemannSurface.insideParam_mem_interior hf hz))
      rw [hU]
      refine ⟨?_, h2.imp_left fun hne h0 => hne ?_⟩
      · exact (congrArg _ h1).trans (hJJ _ hre _ (h.avoids _) _)
      · exact e.injective_mfderiv (hus _) (h0.trans (map_zero _).symm)
    · intro s U W
      obtain ⟨b, rfl⟩ := hf
      refine ⟨contMDiffOn_const,
        fun z hz => (holomorphic_strip_one b hz.1).1.differentiableWithinAt,
        fun z hz => ⟨?_, Or.inr (holomorphic_strip_one b hz.1).2⟩⟩
      have hU : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z = 0 := mfderiv_const
      rw [hU]
      exact (ContinuousLinearMap.map_zero
        (J' _ e.crossing :
          TangentSpace 𝓘(ℝ, ℂ) e.crossing →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) e.crossing)).symm
  · rintro (q | z) hq
    · exact h.strip q fun hq' => hq (hpm.2 hq')
    · exact strip_re_mem 1 z
  · rintro q ⟨hb, hp⟩
    rw [ModelWithCorners.boundary_disjointUnion] at hb
    rcases hb with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
    · exact (h.boundary a ⟨ha, fun h' => hp (hpme.2 h')⟩).imp
        (And.imp_right (e.map_mem_alphaSet_iff (hus a)).2)
        (And.imp_right (e.map_mem_betaSet_iff (hus a)).2)
    · exact (strip_boundary 1 hz).imp
        (fun h' => ⟨h', Or.inl (Or.inr (mem_iUnion.2 ⟨_, e.crossing_mem.1⟩))⟩)
        fun h' => ⟨h', mem_iUnion.2 ⟨_, e.crossing_mem.2⟩⟩
  · rintro (q | z)
    · rw [show e.sumMap u (Sum.inl q) = e.map (u q) from rfl, ← e.map_puncture,
        e.map.injOn.eq_iff (hus q) (e.source_endChart H.endChart_spec.1), h.eq_puncture_iff]
      simp
    · refine iff_of_false (fun h' => hcr (e.source_endChart H.endChart_spec.1)
        (h'.trans e.map_puncture.symm)) (by simp)
  · rintro _ (⟨q, hq, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact tendsto_punctured Topology.IsOpenEmbedding.inl (h.tendsto.1 q hq)
    · exact tendsto_punctured Topology.IsOpenEmbedding.inr ((tendsto_strip one_pos).1 z hz)
  · rintro _ (⟨q, hq, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact tendsto_punctured Topology.IsOpenEmbedding.inl (h.tendsto.2 q hq)
    · exact tendsto_punctured Topology.IsOpenEmbedding.inr ((tendsto_strip one_pos).2 z hz)
  · rintro _ (⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨w, hw, rfl⟩) hab
    · rw [h.asymptotic.1.1 ha hb (e.map.injOn (hus a) (hus b) hab)]
    · exact absurd hab.symm (hcr (hus a))
    · exact absurd hab (hcr (hus b))
    · rw [mem_singleton_iff.1 hz, mem_singleton_iff.1 hw]
  · rw [image_union, e.generatorEquiv_coe, image_image, image_image, ← h.asymptotic.1.2,
      image_image, bottom, image_singleton, union_singleton]
    rfl
  · rintro _ (⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨w, hw, rfl⟩) hab
    · rw [h.asymptotic.2.1 ha hb (e.map.injOn (hus a) (hus b) hab)]
    · exact absurd hab.symm (hcr (hus a))
    · exact absurd hab (hcr (hus b))
    · rw [mem_singleton_iff.1 hz, mem_singleton_iff.1 hw]
  · rw [image_union, e.generatorEquiv_coe, image_image, image_image, ← h.asymptotic.2.2,
      image_image, top, image_singleton, union_singleton]
    rfl
  · rintro (q | z)
    · obtain ⟨p, hpc, hp⟩ := h.branchedCover.1 q
      exact ⟨Sum.inl p, continuous_inl.image_connectedComponent_subset q
        (mem_image_of_mem _ hpc), Or.inl (mem_image_of_mem _ hp)⟩
    · refine ⟨Sum.inr (CayleyDisc.pole true), continuous_inr.image_connectedComponent_subset z
        (mem_image_of_mem _ ?_), Or.inr (mem_image_of_mem _ rfl)⟩
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial
  · obtain ⟨B, hB, hcount⟩ := h.branchedCover.2
    refine ⟨B, hB, fun w hw hwB => ?_⟩
    have hf := finite_fibre_strip h (hcount w hw hwB)
    have hsplit : {q : X ⊕ CayleyDisc.Surface | q ∉ Sum.inl '' Pm ∪ Sum.inr '' bottom ∪
          (Sum.inl '' Pp ∪ Sum.inr '' top) ∧ sumStrip v q = w} =
        Sum.inl '' {q | q ∉ Pm ∪ Pp ∧ v q = w} ∪
          Sum.inr '' {z | z ∉ bottom ∪ top ∧ strip 1 z = w} := by
      ext (q | z)
      · simp only [mem_ofPred_eq, hpm]
        simp [sumStrip]
      · simp only [mem_ofPred_eq, hpmr]
        simp [sumStrip]
    have hone := ncard_fibre one_ne_zero (p := w) (Ioo_subset_Icc_self hw)
    rw [hsplit, ncard_union_eq (disjoint_left.2 (by rintro _ ⟨a, -, rfl⟩ ⟨b, -, ⟨⟩⟩))
        (hf.image _) ((finite_of_ncard_pos (hone.symm ▸ Nat.one_pos)).image _),
      ncard_image_of_injective _ Sum.inl_injective,
      ncard_image_of_injective _ Sum.inr_injective, hcount w hw hwB, hone, e.genus_eq]
  · intro t
    obtain ⟨hb, ha, harc⟩ := h.monotone t
    have new : ∀ (p : ℂ), p.re ∈ Icc (0 : ℝ) 1 → ∀ s ⊆ e.newCurves, e.crossing ∈ s →
        ∃! q, q ∉ Sum.inl '' Pm ∪ Sum.inr '' bottom ∪ (Sum.inl '' Pp ∪ Sum.inr '' top) ∧
          sumStrip v q = p ∧ e.sumMap u q ∈ s := by
      intro p hp s hs hcs
      obtain ⟨z, ⟨h1, h2⟩, hu⟩ := existsUnique_strip (one_ne_zero : (1 : ℝ) ≠ 0) hp
      refine ⟨Sum.inr z, ⟨fun h' => h1 (hpmr.1 h'), h2, hcs⟩, ?_⟩
      rintro (q | z') ⟨hq, hqv, hqs⟩
      · exact absurd (hs hqs) (e.map_notMem_newCurves (hus q))
      · rw [hu z' ⟨fun h' => hq (hpmr.2 h'), hqv⟩]
    have old : ∀ (p : ℂ) (s : Set H.Surface), s ⊆ e.map.source →
        (∃! q, q ∉ Pm ∪ Pp ∧ v q = p ∧ u q ∈ s) →
        ∃! q, q ∉ Sum.inl '' Pm ∪ Sum.inr '' bottom ∪ (Sum.inl '' Pp ∪ Sum.inr '' top) ∧
          sumStrip v q = p ∧ e.sumMap u q ∈ e.map '' s := by
      rintro p s hs ⟨q, ⟨h1, h2, h3⟩, huq⟩
      refine ⟨Sum.inl q, ⟨fun h' => h1 (hpm.1 h'), h2, mem_image_of_mem _ h3⟩, ?_⟩
      rintro (r | z) ⟨hr, hrv, hrs⟩
      · exact congrArg Sum.inl (huq r
          ⟨fun h' => hr (hpm.2 h'), hrv, (e.map_mem_image_iff hs (hus r)).1 hrs⟩)
      · obtain ⟨a, ha, hae⟩ := hrs
        exact absurd hae.symm (hcr (hs ha))
    refine ⟨fun j => ?_, fun i => ?_, fun i => ?_⟩
    · obtain ⟨_ | j, rfl⟩ := e.betaEquiv.surjective j
      · exact new _ (by simp) _ subset_union_right e.crossing_mem.2
      · rw [← e.beta_image]
        exact old _ _ (fun a ha => e.mem_source_of_mem (Or.inr (mem_iUnion.2 ⟨j, ha⟩))) (hb j)
    · obtain ⟨_ | i, rfl⟩ := e.alphaEquiv.surjective i
      · exact new _ (by simp) _ subset_union_left e.crossing_mem.1
      · rw [← e.alpha_image]
        exact old _ _ (fun a ha =>
          e.mem_source_of_mem (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, ha⟩))))) (ha i)
    · have hs : range (H.arc i) ⊆ e.map.source := fun a ha =>
        e.mem_source_of_mem (Or.inl (Or.inr (mem_iUnion.2 ⟨i, ha⟩)))
      rw [← e.arc_image]
      rintro (a | z) ⟨ha', hav, has⟩ (b | w) ⟨hb', hbv, hbs⟩
      · exact congrArg Sum.inl (harc i
          ⟨fun h' => ha' (hpme.2 h'), hav, (e.map_mem_image_iff hs (hus a)).1 has⟩
          ⟨fun h' => hb' (hpme.2 h'), hbv, (e.map_mem_image_iff hs (hus b)).1 hbs⟩)
      all_goals
        first
          | obtain ⟨c, hc, hce⟩ := hbs; exact absurd hce.symm (hcr (hs hc))
          | obtain ⟨c, hc, hce⟩ := has; exact absurd hce.symm (hcr (hs hc))
  · rintro (q | z)
    · exact fun h' => h.avoids q ((e.map_mem_baseRegion_iff (hus q)).1 h')
    · exact notMem_baseRegion H' (e.curves_eq.symm.subset (Or.inr e.crossing_mem_newCurves))
  · rintro (a | z) ha (b | w) hb hab
    · exact congrArg Sum.inl (h.embedded (fun h' => ha (hpme.2 h')) (fun h' => hb (hpme.2 h'))
        (Prod.ext (e.map.injOn (hus a) (hus b) (congrArg Prod.fst hab :))
          (congrArg Prod.snd hab :)))
    · exact absurd (congrArg Prod.fst hab).symm (hcr (hus a))
    · exact absurd (congrArg Prod.fst hab) (hcr (hus b))
    · exact congrArg Sum.inr (injOn_strip one_ne_zero (fun h' => ha (hpmer.2 h'))
        (fun h' => hb (hpmer.2 h')) (congrArg Prod.snd hab :))
  · obtain ⟨t, lab, ht, hlab, hq⟩ := h.chords
    let ι : (Sum.inl '' E : Set (X ⊕ CayleyDisc.Surface)) ≃ E :=
      (Equiv.Set.image Sum.inl E Sum.inl_injective).symm
    refine ⟨t, lab ∘ ι, ht, hlab.comp (ι.bijective.bijOn_univ), ?_⟩
    rintro ⟨_, q, hqE, rfl⟩
    have hι : ι ⟨Sum.inl q, q, hqE, rfl⟩ = ⟨q, hqE⟩ :=
      Equiv.Set.image_symm_apply _ _ _ _ _
    simp only [Function.comp_apply, hι]
    exact ⟨(hq ⟨q, hqE⟩).1,
      e.hasChord_sum (hq ⟨q, hqE⟩).2⟩

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- **The image of the extended curve.** -/
theorem image_sum (u : X → H.Surface) (v : X → ℂ) (Pm Pp E : Set X) :
    (fun q => (e.sumMap u q, sumStrip v q)) ''
        (Sum.inl '' Pm ∪ Sum.inr '' bottom ∪ (Sum.inl '' Pp ∪ Sum.inr '' top) ∪ Sum.inl '' E)ᶜ =
      (fun w : H.Surface × ℂ => (e.map w.1, w.2)) '' ((fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ) ∪
        {e.crossing} ×ˢ {w : ℂ | w.re ∈ Icc (0 : ℝ) 1} := by
  ext ⟨a, w⟩
  constructor
  · rintro ⟨q | z, hq, he⟩
    · exact Or.inl ⟨_, ⟨q, fun h' => hq (by simp at h' ⊢; exact h'), rfl⟩, he⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      exact Or.inr ⟨rfl, strip_re_mem 1 z⟩
  · rintro (⟨_, ⟨q, hq, rfl⟩, he⟩ | ⟨ha, hw⟩)
    · exact ⟨Sum.inl q, fun h' => hq (by simpa using h'), he⟩
    · obtain ⟨z, ⟨hz, hzw⟩, -⟩ := existsUnique_strip (one_ne_zero : (1 : ℝ) ≠ 0) hw
      exact ⟨Sum.inr z, fun h' => hz (by simpa using h'),
        Prod.ext (mem_singleton_iff.1 ha).symm hzw⟩

end BorderedFloer.BaseStabilisation
