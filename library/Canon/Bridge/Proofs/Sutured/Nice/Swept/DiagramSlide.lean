/-
A handleslide of one family of circles in normal position over a region.
-/
import Canon.Bridge.Proofs.Sutured.Nice.CurveImage
import Canon.Bridge.Proofs.Sutured.Nice.Swept.DiagramIsotopy
import Canon.Bridge.Proofs.Sutured.Nice.Swept.Reaches
import Canon.Lemmas.Sutured.Slides.Realise.SideSlide

/-!
# Handleslides that keep normal position

A smooth handleslide of one family of circles of a diagram whose pants miss the avoided edges of
that family is carried out by field and height on the side of that family, with a decomposing
surface kept in normal position over the region: the surface is first moved to the other side over
a compact set around the circles of the family and the pants, and field and height change only at
points swept from there.

## Main results

* `Sutured.Nice.isSwept_neg_of_crossing`: swept points read from a flow.
* `Sutured.Nice.ascendingTrace_congr_of_side`: traces of a side where nothing changes.
* `Sutured.Nice.exists_slid_adapted`: the slide.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open Manifold3 (circleSet)

noncomputable section

namespace Sutured.Nice

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {X : Type*} [TopologicalSpace X]
  {w u v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f f' : M → ℝ} {ι : X → M} {Θ : ℝ → M → M} {s : ℝ}

/-- A point below the level near which the orbits cross the level only in `O` is swept from `O` by
the opposite field. -/
theorem isSwept_neg_of_crossing [T2Space M] (hι : IsLevel ι f) (h : IsHeightField w f)
    (hΘ : IsHeightFlow v f Θ) (hvw : ∀ q, |f q| ≤ s → v q = w q) {O : Set X} {q : M}
    (hq : q ∈ (𝓡∂ 3).interior M) (hq0 : f q < 0) (hqs : |f q| < s)
    (hO : ∀ᶠ y in 𝓝 q, ∀ t, f (Θ t y) = 0 → Θ t y ∈ ι '' O) :
    IsSwept (fun q => -w q) (fun q => -f q) ι O q := by
  refine ⟨hq, neg_pos.2 hq0, ?_⟩
  filter_upwards [hO, h.contMDiff_height.continuous.abs.continuousAt.eventually
    (eventually_lt_nhds hqs)] with y hy hys t p hp
  have he : Θ t y = ι p := by
    rw [← (hι.mem_path_iff h hΘ hvw hys.le).1 (mem_path_neg.1 hp), ← hΘ.map_add, add_neg_cancel,
      hΘ.map_zero]
  obtain ⟨p', hp', hpp⟩ := hy t (by rw [he, hι.height_eq])
  exact hι.isEmbedding.injective (hpp.trans he) ▸ hp'

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Where field and height are unchanged on one closed side of the level, the traces of that side
are unchanged. -/
theorem ascendingTrace_congr_of_side (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hf' : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f')
    (hw : ∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c w t →
      0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) (w (c t))))
    (hu : ∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c u t →
      0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' (c t) (u (c t))))
    (hag : ∀ q, f q ≤ 0 ∨ f' q ≤ 0 → f' q = f q ∧ u q = w q) (p : M) :
    ascendingTrace u f' p = ascendingTrace w f p := by
  have hmono : ∀ {y : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ},
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g → (∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c y t →
        0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (c t) (y (c t)))) →
      ∀ c : ℝ → M, IsMIntegralCurveOn c y (Iic 0) → ∀ t ∈ Iic (0 : ℝ), g (c t) ≤ g (c 0) := by
    intro y g hg hy c hc t ht
    have hat : ∀ r ∈ interior (Iic (0 : ℝ)), IsMIntegralCurveAt c y r := fun r hr =>
      hc.isMIntegralCurveAt (mem_interior_iff_mem_nhds.1 hr)
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
      (hg.continuous.comp_continuousOn hc.continuousOn) (f' := fun r =>
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (c r) (y (c r))))
      (fun r hr => (Manifold.hasDerivAt_comp_of_hasMFDerivAt
        ((hg (c r)).mdifferentiableAt (by simp)) (hat r hr).hasMFDerivAt).hasDerivWithinAt)
      (fun r hr => hy c r (hat r hr)) ht self_mem_Iic ht
  ext q
  refine and_congr_right fun _ => ⟨fun ⟨h0, c, hc, hc0, hlim⟩ => ?_,
    fun ⟨h0, c, hc, hc0, hlim⟩ => ?_⟩
  · refine ⟨(hag q (Or.inr h0.le)).1.symm.trans h0, c, fun t ht => ?_, hc0, hlim⟩
    rw [← (hag _ (Or.inr ((hmono hf' hu c hc t ht).trans (hc0 ▸ h0.le)))).2]
    exact hc t ht
  · refine ⟨(hag q (Or.inl h0.le)).1.trans h0, c, fun t ht => ?_, hc0, hlim⟩
    rw [(hag _ (Or.inl ((hmono hf hw c hc t ht).trans (hc0 ▸ h0.le)))).2]
    exact hc t ht

end

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

/-- **A handleslide that keeps normal position.**  A handleslide of circle `j` of one family over
circle `i` with pants off the avoided edges of that family, after which the families cross, is
carried out by a change of field and height, with the surface moved by an isotopy that fixes the
boundary. -/
theorem exists_slid_adapted (hγ : γ.IsBalanced) (ha : D.IsAdaptedTo C S) (c : Bool)
    {i j : Fin D.size} (hij : i ≠ j) {δ : Circle → D.Surface}
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ) {U : Set ℂ} {P : ℂ → D.Surface}
    (hU : IsOpen U) (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hPd : ∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ))
    (hPE : Disjoint (P '' Manifold3.discWithHoles 2) (avoidedEdge C c))
    (hdis : ∀ l, l ≠ i → l ≠ j →
      Disjoint (P '' Manifold3.discWithHoles 2) (range (family D c l)))
    (hbd : ({P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} :
      Set (Set D.Surface)) = {range (family D c i), range (family D c j), range δ})
    (hcr : HeegaardFloer.CurveFamily.Crosses (update (family D c) j δ) (family D (!c))) :
    ∃ (m : CircleChange D) (G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
      (h : IsDecomposingTube γ fun p => G 1 (S.tube p)),
      γ.IsPreservingIsotopy G ∧ m.diagram.IsAdaptedTo C (S.withTube _ h) ∧
        m.circles c = update (family D c) j δ ∧ m.circles (!c) = family D (!c) := by
  classical
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have : T2Space D.Surface := D.isEmbedding.t2Space
  have hgl := D.isGradientLike
  obtain ⟨hw, -, -, hzero, hlz, huz, ⟨hb, -⟩, -⟩ := id hgl
  have hopen : IsOpen (avoidedEdge C c)ᶜ := by
    cases c
    exacts [C.isClosed_edgeB.isOpen_compl, C.isClosed_edgeA.isOpen_compl]
  have hfam : ∀ l, Disjoint (range (family D c l)) (avoidedEdge C c) := by
    cases c
    exacts [ha.disjoint_lower, ha.disjoint_upper]
  have hsmooth : ∀ b l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (family D b l) := fun b => by
    cases b
    exacts [D.lower_isSmoothEmbedding, D.upper_isSmoothEmbedding]
  set K₀ := P '' Manifold3.discWithHoles 2 ∪ circleSet (family D c)
  have hK₀ : IsCompact K₀ :=
    (FloerAnalysis.isCompact_discWithHoles_two.image_of_continuousOn
      (hP.continuousOn.mono hsub)).union
      (isCompact_iUnion fun l => isCompact_range (hsmooth c l).isEmbedding.continuous)
  obtain ⟨O, hOo, hKO, hOE, hOc⟩ := exists_open_between_and_isCompact_closure hK₀ hopen
    (union_subset hPE.subset_compl_right (iUnion_subset fun l => (hfam l).subset_compl_right))
  have hδE : Disjoint (range δ) (avoidedEdge C c) := by
    refine hPE.mono_left ?_
    have hδmem : range δ ∈ ({range (family D c i), range (family D c j), range δ} :
        Set (Set D.Surface)) := by simp
    rw [← hbd] at hδmem
    simp only [mem_insert_iff, mem_singleton_iff] at hδmem
    rcases hδmem with e | e | e <;> rw [e] <;> refine image_mono fun z hz => ?_ <;>
      rw [mem_sphere_iff_norm] at hz <;>
      refine FloerAnalysis.mem_discWithHoles_two.2 ?_ <;>
      have h1 := norm_sub_norm_le z 1 <;>
      have h2 := norm_sub_norm_le (1 : ℂ) z <;>
      rw [norm_sub_rev] at h2 <;>
      norm_num at hz h1 h2 <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨v, Θ, s, hs0, hs1, hvw, has, Hlow, Hup⟩ := D.exists_isSideFlow
  have hal : ∀ l, |D.height (D.lowerZero l)| < s := fun l => has _ ((hzero _).2 (Or.inl ⟨l, rfl⟩))
  have hau : ∀ l, |D.height (D.upperZero l)| < s := fun l => has _ ((hzero _).2 (Or.inr ⟨l, rfl⟩))
  have hfieldD := isHeightField_diagram D
  have hlevD := isLevel_diagram D
  cases c
  · obtain ⟨G, h, hG, ha', hpos⟩ := exists_raised_of_isAdaptedTo ha hOc
      (subset_compl_iff_disjoint_right.1 hOE)
    have hsad : ∀ l, ∃ k Φ, IsSaddleChart v (D.lowerZero l) k Φ := fun l => by
      obtain ⟨Φ, hΦ, -⟩ := (hlz l).1.exists_isSaddleChart (v := v)
        (isOpen_Iio.preimage hgl.2.1.continuous.abs) (hal l)
        fun q (hq : |D.height q| < s) => hvw q hq.le
      exact ⟨0, Φ, hΦ⟩
    obtain ⟨g', u, Z, hZ, hZsub, hg', hu, hoff, hrate, hnear, hfeet, hdesc⟩ := Hlow.exists_slide o
      D.contMDiff D.injective_mfderiv hsad hw hs1 hvw (fun l => (abs_lt.1 (hal l)).1) hij
      hU hsub hinj hP hPd hdis hbd hOo
      (fun l => ((subset_iUnion (fun k => range (family D false k)) l).trans
        subset_union_right).trans hKO) (subset_union_left.trans hKO)
    have hZneg : ∀ q ∈ Z, D.height q < 0 ∧ g' q < 0 := fun q hq =>
      ⟨(hZsub hq).2.1.2, (hZsub hq).2.2.2⟩
    have hoff0 : ∀ q, 0 ≤ D.height q ∨ 0 ≤ g' q → g' q = D.height q ∧ u q = D.field q :=
      fun q hq => hoff q fun hqZ =>
        hq.elim (fun h => (hZneg q hqZ).1.not_ge h) fun h => (hZneg q hqZ).2.not_ge h
    have hgl' : IsGradientLike γ u g' D.lowerZero D.upperZero := by
      refine hgl.congr_on_compact hZ (fun q hq => (hZsub hq).1) hu hg'
        (fun q hq => (hoff q hq).symm) (fun q hq => ⟨by linarith [(hZsub hq).2.2.1],
          by linarith [(hZsub hq).2.2.2]⟩)
        (fun q h0 => ⟨?_, fun hneg => ?_, fun hpos' => ?_⟩) hrate
      · rcases (hzero q).1 h0 with ⟨l, rfl⟩ | ⟨k, rfl⟩
        · exact hnear l
        · filter_upwards [hZ.isClosed.isOpen_compl.mem_nhds
            fun hq => ((hZneg _ hq).1.trans (huz k).2).false] with y hy using (hoff y hy).2
      · by_cases hq : q ∈ Z
        exacts [(hZneg q hq).2, (hoff q hq).1 ▸ hneg]
      · rwa [(hoff0 q (Or.inl hpos'.le)).1]
    have hal' : ∀ l, |g' (D.lowerZero l)| ≤ s := fun l => by
      by_cases hq : D.lowerZero l ∈ Z
      · exact abs_le.2 ⟨(hZsub hq).2.2.1.le, (hZneg _ hq).2.le.trans hs0⟩
      · rw [(hoff _ hq).1]; exact (hal l).le
    have hA : ∀ l, D.inclusion '' range (update D.lower j δ l) =
        ascendingTrace u g' (D.lowerZero l) := fun l => by
      obtain ⟨v', Ξ, hΞ, hv', -⟩ :=
        hgl'.exists_heightFlow D.tori_eq_empty hs0 hs1 fun q => hgl'.abs_lt_one_of_zero
      rw [hΞ.ascendingTrace_eq hs0 hv' (fun d t hd => hgl'.mfderiv_nonneg_of_curve hd) (hal' l)]
      exact hdesc v' Ξ hΞ hv' l
    have hB : ∀ k, D.inclusion '' range (D.upper k) =
        ascendingTrace (fun q => -u q) (fun q => -g' q) (D.upperZero k) := fun k => by
      rw [ascendingTrace_congr_of_side (w := fun q => -D.field q) (f := fun q => -D.height q)
        hgl.2.1.neg hg'.neg (fun d t hd => hgl.mfderiv_nonneg_of_curve_neg hd)
        (fun d t hd => hgl'.mfderiv_nonneg_of_curve_neg hd) (fun q hq => ?_), D.range_upper,
        D.range_inclusion]
      · exact Set.ext fun q => and_assoc.trans mem_ascendingTrace_neg.symm
      · obtain ⟨h1, h2⟩ := hoff0 q (hq.imp (fun h => by linarith) fun h => by linarith)
        exact ⟨congrArg Neg.neg h1, congrArg Neg.neg h2⟩
    have H := crossed_neg_of_isAdaptedTo (O := O) ha'
      fun p hp a ha'' => hpos p ⟨hp.1, subset_closure hp.2⟩ a ha''
    have hswept : ∀ q ∈ Z, IsSwept (fun q => -D.field q) (fun q => -D.height q) D.inclusion O q :=
      fun q hq => isSwept_neg_of_crossing hlevD hfieldD Hlow.flow hvw (hZsub hq).1 (hZneg q hq).1
        (abs_lt.2 ⟨(hZsub hq).2.1.1, by linarith [(hZneg q hq).1]⟩) (hfeet q hq)
    have huw' : ∀ q ∉ Z, -u q = -D.field q := fun q hq => congrArg Neg.neg (hoff q hq).2
    let m : CircleChange D :=
      { field := u
        height := g'
        circles := fun b => bif b then D.upper else update D.lower j δ
        isSmoothEmbedding := fun b l => by
          cases b
          · simp only [cond_false]
            rcases eq_or_ne l j with rfl | hl
            · rwa [update_self]
            · rw [update_of_ne hl]; exact D.lower_isSmoothEmbedding l
          · exact D.upper_isSmoothEmbedding l
        isGradientLike := hgl'
        height_eventuallyEq := fun q hq => by
          filter_upwards [hZ.isClosed.isOpen_compl.mem_nhds fun hqZ => (hZneg q hqZ).1.ne hq]
            with y hy using (hoff y hy).1
        height_eq_zero := fun q hq => (hoff0 q (Or.inr hq.ge)).1.symm.trans hq
        field_inclusion := fun z => (hoff0 _ (Or.inl (hlevD.height_eq z).ge)).2
        trace_lower := hA
        trace_upper := hB
        crosses := hcr
        reaches := fun b p hp => by
          cases b
          · exact reaches_of_ascendingTrace hgl' D.tori_eq_empty hγ.2.2 D.isEmbedding
              (D.range_inclusion.trans (Set.ext fun q => and_congr_right fun _ =>
                ⟨fun h => (hoff0 q (Or.inl h.ge)).1.trans h,
                  fun h => (hoff0 q (Or.inr h.ge)).1.symm.trans h⟩)) hA hp
          · exact D.upper_reaches p hp }
    refine ⟨m, G, h, hG, m.isAdaptedTo ha' (fun p t q hq => ?_) (fun d a b hda hdb => ?_)
      (fun q hq => ?_) (fun k => ?_) (fun k => ha.disjoint_upper k), rfl, rfl⟩
    · have h1 := H.mem_path_change_iff hZ.isClosed hswept huw' (p := p) (t := -t) hq
      simp only [mem_path_neg, neg_neg] at h1
      exact h1
    · exact isMIntegralCurveOn_iff_of_neg fun e a' b' hb' _ =>
        H.isMIntegralCurveOn_change_iff hZ.isClosed hswept huw' (by rw [hb']; exact hda)
    · exact (hoff q fun hqZ => H.notMem_of_isSwept (hswept q hqZ) hq).2
    · show Disjoint (range (update D.lower j δ k)) C.edgeB
      rcases eq_or_ne k j with rfl | hk
      · rw [update_self]; exact hδE
      · rw [update_of_ne hk]; exact ha.disjoint_lower k
  · obtain ⟨G, h, hG, ha', hneg⟩ := exists_lowered_of_isAdaptedTo ha hOc
      (subset_compl_iff_disjoint_right.1 hOE)
    have hsad : ∀ l, ∃ k Φ, IsSaddleChart (fun q => -v q) (D.upperZero l) k Φ := fun l => by
      obtain ⟨Φ, hΦ, -⟩ := (huz l).1.exists_isSaddleChart_neg (v := fun q => -v q)
        (isOpen_Iio.preimage hgl.2.1.continuous.abs) (hau l)
        fun q (hq : |D.height q| < s) => congrArg Neg.neg (hvw q hq.le)
      exact ⟨2, Φ, hΦ⟩
    have hw' : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        fun q => (⟨q, -D.field q⟩ : TangentBundle (𝓡∂ 3) M) := hfieldD.neg.contMDiff_field
    have hvw' : ∀ q, |-D.height q| ≤ s → -v q = -D.field q := fun q hq =>
      congrArg Neg.neg (hvw q (by simpa using hq))
    obtain ⟨g', u, Z, hZ, hZsub, hg', hu, hoff, hrate, hnear, hfeet, hdesc⟩ := Hup.exists_slide o
      D.contMDiff D.injective_mfderiv hsad hw' hs1 hvw'
      (fun l => neg_lt_neg (abs_lt.1 (hau l)).2) hij hU hsub hinj hP hPd hdis hbd hOo
      (fun l => ((subset_iUnion (fun k => range (family D true k)) l).trans
        subset_union_right).trans hKO) (subset_union_left.trans hKO)
    have hZpos : ∀ q ∈ Z, 0 < D.height q ∧ 0 < -g' q := fun q hq =>
      ⟨neg_lt_zero.1 (hZsub hq).2.1.2, neg_pos.2 (hZsub hq).2.2.2⟩
    have hoff' : ∀ q ∉ Z, -g' q = D.height q ∧ -u q = D.field q := fun q hq =>
      ⟨by rw [(hoff q hq).1, neg_neg], by rw [(hoff q hq).2, neg_neg]⟩
    have hoff0 : ∀ q, D.height q ≤ 0 ∨ -g' q ≤ 0 → -g' q = D.height q ∧ -u q = D.field q :=
      fun q hq => hoff' q fun hqZ =>
        hq.elim (fun h => (hZpos q hqZ).1.not_ge h) fun h => (hZpos q hqZ).2.not_ge h
    have hgl' : IsGradientLike γ (fun q => -u q) (fun q => -g' q) D.lowerZero D.upperZero := by
      refine hgl.congr_on_compact hZ (fun q hq => (hZsub hq).1)
        (by simpa using hu.const_smul_section (a := (-1 : ℝ))) hg'.neg
        (fun q hq => ⟨(hoff' q hq).2, (hoff' q hq).1⟩)
        (fun q hq => ⟨by linarith [(hZsub hq).2.2.2], by linarith [(hZsub hq).2.2.1]⟩)
        (fun q h0 => ⟨?_, fun hneg' => ?_, fun hpos' => ?_⟩) fun q hq hne => ?_
      · rcases (hzero q).1 h0 with ⟨k, rfl⟩ | ⟨l, rfl⟩
        · filter_upwards [hZ.isClosed.isOpen_compl.mem_nhds
            fun hq => ((hlz k).2.trans (hZpos _ hq).1).false] with y hy using (hoff' y hy).2
        · filter_upwards [hnear l] with y hy
          rw [hy, neg_neg]
      · rwa [(hoff0 q (Or.inl hneg'.le)).1]
      · by_cases hq : q ∈ Z
        exacts [(hZpos q hq).2, (hoff' q hq).1.symm ▸ hpos']
      · have key : ∀ X : TangentSpace (𝓡∂ 3) q,
            (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => -g' y) q X) =
              -(show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g' q X) := fun X => by
          rw [show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => -g' y) q =
            -mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g' q from mfderiv_neg]
          rfl
        rw [key]
        show 0 < -(show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g' q (-u q))
        rw [map_neg]
        show 0 < -(-(show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g' q (u q)))
        rw [neg_neg]
        exact hrate q hq (neg_ne_zero.2 hne)
    have hau' : ∀ l, |g' (D.upperZero l)| ≤ s := fun l => by
      by_cases hq : D.upperZero l ∈ Z
      · exact abs_le.2 ⟨(hZsub hq).2.2.1.le, (hZsub hq).2.2.2.le.trans hs0⟩
      · rw [(hoff _ hq).1, abs_neg]; exact (hau l).le
    have hB : ∀ l, D.inclusion '' range (update D.upper j δ l) =
        ascendingTrace (fun q => - -u q) (fun q => - -g' q) (D.upperZero l) := fun l => by
      obtain ⟨v', Ξ, hΞ, hv', -⟩ :=
        hgl'.exists_heightFlow D.tori_eq_empty hs0 hs1 fun q => hgl'.abs_lt_one_of_zero
      rw [hΞ.neg.ascendingTrace_eq (w := fun q => - -u q) hs0
        (fun q hq => congrArg Neg.neg (hv' q (by simpa using hq)))
        (fun d t hd => hgl'.mfderiv_nonneg_of_curve_neg hd) (by simpa using hau' l)]
      have hΞ' : IsHeightFlow (fun q => -v' q) g' fun t q => Ξ (-t) q := by simpa using hΞ.neg
      have h1 := hdesc (fun q => -v' q) (fun t q => Ξ (-t) q) hΞ'
        (fun q hq => by rw [hv' q (by simpa using hq), neg_neg]) l
      simpa using h1
    have hA : ∀ k, D.inclusion '' range (D.lower k) =
        ascendingTrace (fun q => -u q) (fun q => -g' q) (D.lowerZero k) := fun k => by
      rw [ascendingTrace_congr_of_side hgl.2.1 hg'.neg
        (fun d t hd => hgl.mfderiv_nonneg_of_curve hd)
        (fun d t hd => hgl'.mfderiv_nonneg_of_curve hd) hoff0, D.range_lower, D.range_inclusion]
      exact Set.ext fun q => and_assoc
    have H := crossed_of_isAdaptedTo (O := O) ha'
      fun p hp a ha'' => hneg p ⟨hp.1, subset_closure hp.2⟩ a ha''
    have hswept : ∀ q ∈ Z, IsSwept D.field D.height D.inclusion O q := fun q hq => by
      have h1 := isSwept_neg_of_crossing (O := O) hlevD.neg hfieldD.neg Hup.flow hvw' (hZsub hq).1
        (hZsub hq).2.1.2 (abs_lt.2 ⟨(hZsub hq).2.1.1, by linarith [(hZsub hq).2.1.2]⟩)
        (hfeet q hq)
      simpa using h1
    let m : CircleChange D :=
      { field := fun q => -u q
        height := fun q => -g' q
        circles := fun b => bif b then update D.upper j δ else D.lower
        isSmoothEmbedding := fun b l => by
          cases b
          · exact D.lower_isSmoothEmbedding l
          · simp only [cond_true]
            rcases eq_or_ne l j with rfl | hl
            · rwa [update_self]
            · rw [update_of_ne hl]; exact D.upper_isSmoothEmbedding l
        isGradientLike := hgl'
        height_eventuallyEq := fun q hq => by
          filter_upwards [hZ.isClosed.isOpen_compl.mem_nhds fun hqZ => (hZpos q hqZ).1.ne' hq]
            with y hy using (hoff' y hy).1
        height_eq_zero := fun q hq => (hoff0 q (Or.inr hq.le)).1.symm.trans hq
        field_inclusion := fun z => (hoff0 _ (Or.inl (hlevD.height_eq z).le)).2
        trace_lower := hA
        trace_upper := hB
        crosses := crosses_symm hcr
        reaches := fun b p hp => by
          cases b
          · exact D.lower_reaches p hp
          · exact reaches_of_descendingTrace hgl' D.tori_eq_empty hγ.2.2 D.isEmbedding
              (D.range_inclusion.trans (Set.ext fun q => and_congr_right fun _ =>
                ⟨fun h => (hoff0 q (Or.inl h.le)).1.trans h,
                  fun h => (hoff0 q (Or.inr h.le)).1.symm.trans h⟩)) hB hp }
    refine ⟨m, G, h, hG, m.isAdaptedTo ha' (fun p t q hq => ?_) (fun d a b hda hdb => ?_)
      (fun q hq => ?_) (fun k => ha.disjoint_lower k) (fun k => ?_), rfl, rfl⟩
    · exact H.mem_path_change_iff hZ.isClosed hswept (fun q hq => (hoff' q hq).2) (p := p) (t := t)
        hq
    · exact H.isMIntegralCurveOn_change_iff hZ.isClosed hswept (fun q hq => (hoff' q hq).2) hdb
    · exact (hoff' q fun hqZ => H.notMem_of_isSwept (hswept q hqZ) hq).2
    · show Disjoint (range (update D.upper j δ k)) C.edgeA
      rcases eq_or_ne k j with rfl | hk
      · rw [update_self]; exact hδE
      · rw [update_of_ne hk]; exact ha.disjoint_upper k

end Sutured.Nice
